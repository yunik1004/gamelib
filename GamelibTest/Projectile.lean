import Gamelib.Simulation.Projectile
import Gamelib.Verification.Balance.Party

/-! Shots without an engine: `Ball.tick` with passes, chains, walls, blasts, homing, blades and conditions, the push of a crowd, and a whole duel of two ships that uses only shared parts. -/

namespace GamelibTest.Projectile
open Gamelib Gamelib.Projectile

def open_ : FlatGround := {}
def posts (l : List Point) : Array Target := (l.zipIdx.map fun (p,i) => {id := i+1,at_ := p,radius := 500}).toArray
/-- The bodies that the shots of owner 0 at the middle hit in `n` ticks, in their order. -/
def hits (s : Shot) (l : List Point) (n : Nat := 20) (g : FlatGround := open_) (a : Int := 0) (count : Nat := 1) (spread : Nat := 0) : List (Nat × Nat) := Id.run do
  let mut balls := fan s {} (0,0) a count spread
  let mut out := []
  for _ in [0:n] do
    let (b,h) := Ball.tick g balls (fun _ => some (0,0)) (posts l) (fun o id => o != id)
    balls := b
    out := out ++ h.toList.map fun x => (x.id,x.damage)
  return out
def bullet : Shot := {damage := 10,speed := 1000,radius := 100,life := 30}
def line : List Point := [(3000,0),(6000,0),(9000,0)]

#guard hits bullet line == [(1,10)] && hits {bullet with pierce := 1} line == [(1,10),(2,10)]
#guard hits {bullet with chain := 1,leap := 3500} [(3000,0),(3000,3000),(9000,0)] == [(1,10),(2,10)] && hits {bullet with chain := 1,leap := 2500} [(3000,0),(3000,3000)] == [(1,10)]
-- A fast shot passes neither a body nor a thin wall. A ghost passes the wall.
#guard hits {bullet with speed := 9000} [(4500,0)] == [(1,10)]
def fence : FlatGround := {walls := #[⟨(1500,-2000),(1600,2000)⟩]}
#guard hits bullet line (g := fence) == [] && hits {bullet with ghost := true} line (g := fence) == [(1,10)] && hits {bullet with bounce := 1} [(-3000,0)] (g := fence) == [(1,10)]
-- A blast hits all bodies near the end of a shot. A fan of three reaches three sides.
#guard hits {speed := 1000,life := 3,blast := 1500,blastDamage := 7} [(3000,1000),(3000,-1900),(3000,3000)] == [(1,7),(2,7)]
#guard hits bullet [(3000,0),(0,3000),(0,-3000)] (count := 3) (spread := 900) == [(3,10),(1,10),(2,10)]
-- A homing shot turns around. A blade hits each third tick and ends.
#guard hits {bullet with motion := .homing 300} [(6000,0)] 60 (a := 1800) == [(1,10)]
#guard (hits {damage := 4,motion := .carried,life := 9,pulse := 3,radius := 3000} [(2000,0)]).length = 3
-- The owner is never hit, and a condition comes with the hit.
#guard ((Ball.tick open_ (fan {bullet with status := some {name := "chill",ticks := 5}} {owner := 1} (0,0) 0) (fun _ => none) (posts [(1000,0),(1100,0)]) (fun o id => o != id)).2.toList.map fun h => (h.id,h.condition.map (·.name))) == [(2,some "chill")]

/-! ## A crowd -/

/-- Bodies that start together push each other apart. -/
def crowd (n : Nat) (l : Array Point) : Array Point := (List.range n).foldl (init := l) fun l _ =>
  let g := FlatGround.grid l id (fun _ => 300)
  l.mapIdx fun i p => let v := g.push i p 300 i fun j => (l[j]!,300); (p.1+v.1,p.2+v.2)
def overlaps (l : Array Point) : Nat := (List.range l.size).countP fun i => (List.range l.size).any fun j => i < j && l[i]!.far l[j]! < 550
#guard overlaps (.replicate 12 (0,0)) = 11 && overlaps (crowd 60 (.replicate 12 (0,0))) = 0
#guard crowd 5 #[(0,0),(600,0)] == #[(0,0),(600,0)]

/-! ## Two ships without an engine -/
open Lab

structure Ships where
  at_ : Array Point := #[(2000,5000),(18000,5000)]
  health : Array Nat := #[3,3]
  balls : Array Ball := #[]
  time : Nat := 0
def sky : FlatGround := {arena := some ⟨(0,0),(20000,10000)⟩}
/-- A move is a height to fly to. Both ships shoot each eighth tick. After 300 ticks, the ship with more health wins. -/
def Ships.step (s : Ships) (l : Array (Option Int)) : Ships :=
  let at_ := s.at_.mapIdx fun i p => match l.getD i none with | some y => sky.walk p.1 p.2 0 (max (-250) (min 250 (y-p.2))) 400 | none => p
  let new := if s.time%8 = 0 then fan {bullet with speed := 700,life := 60} {owner := 0} at_[0]! 0 ++ fan {bullet with speed := 700,life := 60} {owner := 1} at_[1]! 1800 else #[]
  let (balls,hits) := Ball.tick sky (s.balls++new) (fun i => at_[i]?) (at_.mapIdx fun i p => {id := i,at_ := p,radius := 400}) (· != ·)
  {at_,balls,time := s.time+1,health := hits.foldl (fun h x => h.modify x.id (·-1)) s.health}
def duel : Party Ships Int Ships where
  view _ s := s
  step := Ships.step
  over s := if s.health.any (· = 0) || 300 ≤ s.time then some ((List.range 2).filter fun i => s.health.getD (1-i) 0 < s.health.getD i 0) else none
/-- A ship that flies up and down does not stay in the line of a shot. -/
def dodger (seat : Nat) : Player Ships Int := .rule "dodger" fun s =>
  let near := s.balls.find? fun b => b.owner != seat && (b.y-s.at_[seat]!.2).natAbs < 900 && (b.x-s.at_[seat]!.1).natAbs < 9000
  match near with
  | some b => some (if s.at_[seat]!.2 ≤ b.y then 400 else 9600)
  | none => some s.at_[1-seat]!.2
def still : Player Ships Int := .rule "still" fun _ => none
-- Two ships that stand still fall together. A ship that dodges beats one that stands still in both seats.
#guard (duel.play #[still,still] {} (.ofSeed 1) 400).won == some []
#guard (duel.play #[dodger 0,still] {} (.ofSeed 1) 600).won == some [0] && (duel.play #[still,dodger 1] {} (.ofSeed 1) 600).won == some [1]
end GamelibTest.Projectile
