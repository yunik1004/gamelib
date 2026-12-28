import Gamelib.Simulation.Momentum
import Gamelib.Verification.Balance.Party

/-! Balls and crashes without an engine: friction, bounces, throws to a place, bodies that brake, crashes by mass, and a small game of bumper carts for two. -/

namespace GamelibTest.Momentum
open Gamelib Gamelib.Momentum

def rink : Court := {long := 10000,wide := 5000,sides := .wall 800,ends := .wall 800}
def shut (_ : Spot) (_ : Int) : Bool := false
def wood : Motion := {fall := 98,drag := 25,bounce := 600,slide := 800}
def rest (b : Ball) (c : Court := rink) (gap : Spot → Int → Bool := shut) : Ball := (wood.course c gap b 400).back!

-- Friction stops a ball, a wall sends it back slower, and an open gap lets it out.
#guard (rest {vel := ⟨500,0⟩}).at_.x.natAbs < 5400 && (rest {vel := ⟨500,0⟩}).vel == {}
#guard let b := rest {at_ := ⟨9000,0⟩,vel := ⟨500,0⟩}; b.at_.x < 10000 && b.vel == {}
#guard !rink.holds (rest {at_ := ⟨9000,0⟩,vel := ⟨900,0⟩} rink (fun p _ => p.y.natAbs < 500)).at_ && rink.holds (rest {at_ := ⟨9000,2000⟩,vel := ⟨900,0⟩} rink (fun p _ => p.y.natAbs < 500)).at_
-- A throw lands near its place, and a roll arrives with its speed.
#guard let (vel,up) := wood.flyTo {} 1000 ⟨6000,-2000⟩ 0 20; let b := (wood.course rink shut {z := 1000,vel,up} 20)[20]!; b.at_.far ⟨6000,-2000⟩ ≤ 40 && b.z ≤ 150
#guard ((wood.course rink shut {vel := wood.rollTo {} ⟨5000,0⟩ 200} 60).any fun b => b.at_.far ⟨5000,0⟩ ≤ 150 && (b.vel.size : Int)-200 < 40)
/-- A body that runs to a place for `n` ticks. -/
def runner (n : Nat) (aim : Spot) : Spot × Spot := n.fold (init := (({} : Spot),({} : Spot))) fun _ _ (p,v) => let v := steer p v (some aim) 300 40; (p.add v,v)
#guard (runner 4 ⟨4000,0⟩).2.size ≤ 160 && (runner 60 ⟨4000,0⟩).1.far ⟨4000,0⟩ ≤ 40 && (runner 60 ⟨4000,0⟩).2.size ≤ 40

/-! ## Crashes -/

def cart (x : Int) (v : Int) (mass : Nat := 100) : Body := {at_ := ⟨x,0⟩,vel := ⟨v,0⟩,mass,girth := 500}
/-- The speeds after a crash from the left. -/
def after (a b : Body) (bounce : Nat := 0) : Option (Int × Int) := (collide bounce (a.at_.sub a.vel) (b.at_.sub b.vel) a b).map fun (a,b,_,_) => (a.vel.x,b.vel.x)
#guard after (cart 0 400) (cart 900 0) == some (200,200) && after (cart 0 400) (cart 900 0) 1000 == some (0,400) && after (cart 0 400) (cart 2000 0) == none
-- A heavy cart goes on, and both keep their distance after the push.
#guard after (cart 0 400 300) (cart 900 0) == some (300,300)
#guard (collide 0 ⟨-400,0⟩ ⟨900,0⟩ (cart 0 400) (cart 900 0)).any fun (a,b,_,_) => 995 ≤ a.at_.far b.at_
-- Fast carts do not pass through each other in one tick.
#guard (after (cart 3000 6000) (cart 0 0)).isSome

/-! ## Bumper carts: push the other cart out of the ring, without an engine -/

open Lab
structure Ring where
  time : Nat := 0
  carts : Array Body := #[{at_ := ⟨-3000,0⟩,girth := 500,mass := 100},{at_ := ⟨3000,0⟩,girth := 500,mass := 100}]
def step (s : Ring) (aims : Array (Option Spot)) : Ring :=
  let old := s.carts
  let l := old.mapIdx fun i c => let v := steer c.at_ c.vel (aims.getD i none) 400 25; {c with at_ := c.at_.add v,vel := v}
  {time := s.time+1,carts := match collide 700 old[0]!.at_ old[1]!.at_ l[0]! l[1]! with | some (a,b,_,_) => #[a,b] | none => l}
def ring : Party Ring Spot Ring where
  view _ s := s
  step := step
  over s := let l := (List.range 2).filter fun i => s.carts[i]!.at_.size ≤ 5000; if l.length < 2 then some l else if 1000 ≤ s.time then some [] else none
/-- Runs through the other cart. -/
def bully (i : Nat) : Player Ring Spot := .rule "bully" fun s => let (a,b) := (s.carts[i]!,s.carts[1-i]!); some (b.at_.add ((b.at_.sub a.at_).sized 3000))
def stands : Player Ring Spot := .rule "stands" fun _ => none
def duel (a b : Player Ring Spot) (heavy : Nat := 100) : Option (List Nat) := (ring.play #[a,b] {({} : Ring) with carts := ({} : Ring).carts.modify 1 ({· with mass := heavy})} (.ofSeed 1) 1100).won
-- The runner pushes a cart that stands still over the edge. A cart with ten times the mass stays.
#guard duel (bully 0) stands == some [0] && duel stands (bully 1) == some [1] && duel (bully 0) stands 2000 != some [0]
end GamelibTest.Momentum
