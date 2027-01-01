import Gamelib.Space.Blockout.Solid
import Gamelib.World.Map.Limits
import Gamelib.World.Rules.MatterLogic
import Gamelib.World.Rules.Walk

/-! The proof that no input leads past a gap, a wall or a door, read from a world, and the comparison of its limits with runs of the real rules. -/

namespace GamelibTest.WorldMapLimits
open Gamelib World World.Map Blockout

def hero (stats : List (String × Float) := [("walk",5),("jump",5),("climb",3)]) : Thing :=
  {name := "a",parts := #[{shape := .capsule 0.35 1.45}],mass := 70,frame := {at_ := ⟨0,0,1.075⟩},upright := true,legs := 0.35,stats}
def box (name : String) (x0 x1 z0 z1 : Float) : Thing := Solid.slab name x0 x1 (-2) 2 z0 z1
def west := box "west" (-6) 6 (-3) 0
def east (x : Float) := box "east" x (x+10) (-3) 0
def goal (x : Float) : Area := {name := "goal",kind := "goal",at_ := ⟨x,0,1⟩,size := ⟨4,4,3⟩}
def course (things : List Thing) (x : Float) (body : Thing := hero) : Obstacle Unit := {rules := Rules.walk,start := {things := (body :: things).toArray},who := 0,goal := goal x}
def part (x1 : Float) (z1 : Float := 7) : Region := {low := ⟨-20,0,-3⟩,high := ⟨x1,0,z1⟩,pit := -2}
def proof {σ : Type} (o : Obstacle σ) (r : Region) : String := match o.bars r with | .proved => "proved" | .open_ _ => "open" | .unbounded e => s!"{repr e}" | .cutoff => "cutoff"
/-- Seeds of random runs that break the limits before they leave the region. -/
def strays {σ : Type} (o : Obstacle σ) (r : Region) (runs : Nat := 12) : List Nat := match o.limits r with
  | .error _ => [99]
  | .ok e => (List.range runs).filter fun k => (o.strays r e (mash 0 k 300 r.side)).isSome

/-! ## Gaps and walls in a side view -/
def gap (x : Float) := course [west,east x] (x+4)
#guard proof (gap 20) (part 32) == "proved" && proof (gap 9) (part 21) == "open"
-- A better jump needs a wider gap.
#guard proof (course [west,east 20] 24 (hero [("walk",5),("jump",9)])) (part 32 12) == "open"
def wall (h : Float) (more : List Thing := []) := course ([west,east 6,box "wall" 8 10 0 h] ++ more) 13
#guard proof (wall 4) (part 18) == "proved" && proof (wall 1) (part 18) == "open" && strays (wall 4) (part 18) == []
-- Stairs, a ladder, a moving lift and a belt are ways that count. Their runs keep the limits.
def stairs := [box "s1" 1 9 0 0.3,box "s2" 2 9 0 0.6,box "s3" 3 9 0 0.9]
def high : Region := {low := ⟨-30,0,-4⟩,high := ⟨40,0,20⟩,pit := -3}
def helped := [wall 7 (stairs ++ [{box "ladder" 7.5 8 0.9 7 with stats := [("ladder",1)]}]),wall 4 [{box "lift" 6 8 (-1) 0.1 with drive := .path #[⟨7,0,-0.45⟩,⟨7,0,4⟩] 6}],
  course [west,{box "belt" 6 20 (-1) 0 with parts := #[{shape := .box ⟨14,4,1⟩,belt := ⟨3,0,0⟩}]},east 20] 24]
#guard helped.all fun o => proof o high == "open" && strays o high 6 == []
#guard proof (wall 7 stairs) high == "proved"
-- `barred` asks the proof, random runs and a search for a fast run. A way through that somebody finds is an open way of the proof too.
#guard (wall 4).barred {part 18 with high := ⟨18,0,7⟩} 6 && !(wall 1).barred (part 18) 2
def quick (o : Obstacle Unit) : Bool := ({rules := o.rules,start := o.start,who := 0,goal := o.goal.at_,near := 1.5,width := 8,rounds := 40} : Run Unit).best?.isSome
#guard quick (gap 9) && quick (wall 1) && !quick (gap 20)

/-! ## The guard: no order leads past the wall -/
example (e : Envelope) (h : (wall 4).closes (part 18) e = .proved) (s : (Guarded.rest (part 18) e (wall 4).feet).isEmpty = false) (orders : List (Array Order)) :
    (wall 4).escapes (part 18) ((part 18).key (Guarded.run (wall 4) (part 18) e orders).at_) = false := Guarded.never_escapes _ _ _ h s orders
-- A rule that the limits do not know throws the body over the wall. The guard sends it back. With its speed in `toss` the way counts as open.
def spring : Rule Unit := .of "spring" fun w => if w.steps % 40 == 39 then #[.kick 0 ⟨0,0,12⟩] else #[]
def sprung : Obstacle (Unit × Unit) := {rules := Rules.walk ++ spring,start := (wall 4).start,who := 0,goal := goal 13}
#guard (strays sprung (part 18 12) 3).length == 3 && proof sprung {part 18 12 with toss := 12} == "open"

/-! ## A room with a roof, and a door that slides up behind a beam -/
def hall (more : List Thing := []) := course ([Solid.slab "floor" (-2) 10 (-2) 2 (-1) 0,Solid.slab "west" (-2.5) (-2) (-2.5) 2.5 (-1) 3,
   Solid.slab "north" (-2.5) 10 2 2.5 (-1) 3,Solid.slab "south" (-2.5) 10 (-2.5) (-2) (-1) 3,
   Solid.slab "left" 2 2.5 (-2) (-0.6) 0 3,Solid.slab "right" 2 2.5 0.6 2 0 3,Solid.slab "beam" 1.75 2.5 (-1) 1 2.4 3,Solid.slab "roof" (-2.5) 10 (-2.5) 2.5 3 4,
   {Solid.slab "door" 2 2.5 (-0.6) 0.6 0 2.4 with stats := [("door",1),("slidez",2.2)]}] ++ more) 6
def inside : Region := {low := ⟨-4,-4,-3⟩,high := ⟨4,4,5⟩,side := false,shut := ["door"]}
#guard proof hall inside == "proved" && proof hall {inside with shut := []} == "open"
#guard strays hall inside 4 == [] && strays hall {inside with shut := []} 4 == []

/-! ## Worlds without limits have a reason -/
def reason (e : Unbounded) : String := s!"{repr e}"
def crate : Thing := {box "crate" 2 3 0 1 with mass := 20}
#guard proof (wall 4 [crate]) (part 18) == reason (.thing "crate") && proof (wall 4 [{crate with frame.at_.x := 90}]) (part 18) == "proved"
#guard proof (wall 4 [{box "pad" 2 3 0 0.1 with parts := #[{shape := .box ⟨1,4,0.1⟩,bounce := 1}]}]) (part 18) == reason (.thing "pad")
#guard proof {wall 4 with start.areas := #[{name := "sea",kind := "water",at_ := {},size := ⟨9,9,9⟩,density := 1000}]} (part 18) == reason (.area "sea")
#guard proof (course [west,box "wall" 8 10 0 4] 13 {hero with upright := false}) (part 18) == reason .body && proof (wall 4) {part 18 with cell := 0} == reason .region
#guard proof (course [box "wall" 8 10 0 4] 13) (part 18) == reason .start && proof (wall 4) {part 18 with push := 1e9} == reason .speed

end GamelibTest.WorldMapLimits
