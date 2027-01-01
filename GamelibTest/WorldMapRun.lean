import Gamelib.World.Map.House
import Gamelib.World.Map.Run
import Gamelib.World.Rules.FightSense
import Gamelib.World.Rules.MatterLogic
import Gamelib.World.Rules.Walk

/-! Runs through maps with the real rules: gaps, a ferry, a guard, two players who need each other, and a ladder. -/

namespace GamelibTest.WorldMapRun
open Gamelib World World.Map Blockout

/-- A runner who jumps 1.3 meters high and 4.9 meters far. The feet stand at `at_`. -/
def hero (name : String) (at_ : Vec) (jump : Float := 5) : Thing :=
  {name,side := "crew",parts := #[{shape := .capsule 0.35 1.45}],mass := 70,frame := {at_ := at_ + ⟨0,0,1.075⟩},upright := true,legs := 0.35,stats := [("walk",5),("jump",jump),("climb",3)]}
def level (more : List Thing) : World := {things := (hero "a" ⟨1,2,0⟩ :: Solid.slab "west" 0 10 0 4 :: more).toArray}
def run (w : World) (goal : Vec) : Run Unit := {rules := Rules.walk,start := w,who := 0,goal}
def time (r : Run Unit) : Float := ((r.best?).map (·.seconds)).getD 0

/-! ## One body -/
-- Eighteen meters, a gap of three meters and a step of one meter take four seconds and a little more.
def course (gap : Float) : World := level [Solid.slab "east" (10+gap) (22+gap) 0 4,Solid.box "step" ⟨16+gap,2,0.4⟩ ⟨2,4,0.8⟩]
#guard let t := time (run (course 3) ⟨21,2,0⟩); 3.8 < t && t < 5
#guard (run (course 7) ⟨24,2,0⟩).best?.isNone
-- Around a wall: the net knows the way.
#guard let t := time (run (level [Solid.slab "yard" 0 10 4 20,Solid.slab "wall" 5 5.4 0 16 0 3]) ⟨9,2,0⟩); 5.8 < t && t < 7.5
-- A ferry crosses nine meters. The net does not see its way, but the rules carry the runner.
def ferry : World := level [Solid.slab "east" 19 29 0 4,{Solid.slab "ferry" 10.2 13 0.5 3.5 (-0.4) 0 with drive := .path #[{},⟨5.8,0,0⟩] 8}]
#guard let t := time (run ferry ⟨21,2,0⟩); 3.5 < t && t < 8
#guard (run {ferry with things := ferry.things.pop} ⟨21,2,0⟩).best?.isNone

/-! ## A ladder to a roof four meters high. The ladder is needed, and the jump is not. -/
def roof : World := level [Solid.slab "house" 5 10 0 4 0 4,{Solid.box "ladder" ⟨4.95,2,2.2⟩ ⟨0.1,1,4.4⟩ with stats := [("ladder",1)]}]
def climb (w : World) : Run Unit := {run w ⟨8,2,4⟩ with rules := Rules.walk,more := #[("climb",#[{who := 0,verb := "climb",aim := ⟨0,0,1⟩},{who := 0,verb := "go",aim := ⟨1,0,0⟩}])]}
#guard (climb roof).best?.isSome && (climb {roof with things := roof.things.pop}).best?.isNone
#guard powerNeeds (climb roof).search [(0,"jump"),(0,"walk")] == [(0,"jump",.spare),(0,"walk",.needed)]

/-! ## A guard who looks along the way, and a wall to hide behind -/
def watched (more : List Thing) : Run (Unit × Unit) :=
  let guard_ : Thing := {hero "guard" ⟨9,8,0⟩ with side := "town",frame := {at_ := ⟨9,8,1.075⟩,ex := ⟨-1,0,0⟩,ey := ⟨0,-1,0⟩},stats := [("sight",20),("cone",150)]}
  {rules := Rules.walk ++ Rules.Fight.senses,start := level (Solid.slab "yard" 0 10 4 20 :: guard_ :: more),who := 0,goal := ⟨9.5,0.5,0⟩,near := 0.7}
def quiet (more : List Thing) : Bool := let x := unseen (watched more).search 0; (x.reach? x.explore).isSome
#guard (watched []).best?.isSome && !quiet []
#guard quiet [Solid.slab "hedge" 0 10 5 5.3 0 2]

/-! ## Two players. A door stays open only while somebody stands on a plate. -/
def gate : Thing := {Solid.slab "gate" 9.8 10 0 4 0 3 with stats := [("door",0.5),("slidez",3)],facts := [("logic","plate")]}
def plate : Thing := {Solid.slab "plate" 2.5 3.5 0.5 1.5 (-0.5) 0.02 with stats := [("plate",30)]}
def pair (more : List Thing) : World := level ([hero "b" ⟨1,3,0⟩,Solid.slab "east" 10 20 0 4,plate] ++ more)
def crew (w : World) : Check.Search ((Unit × Unit × Array Matter.Gate) × Unit) :=
  let to (i : Id) : Array Check.Choice := #[goes i s!"{i} to the plate" ⟨3,1,0⟩ 2.5,goes i s!"{i} to the goal" ⟨15,1.5+i.real/2,0⟩ 2.5]
  {rules := Rules.walk ++ (Matter.plates ++ Matter.logic) ++ Matter.doors,start := w,choices := together (to 0) (to 2)
   key := fun w => s!"{(w.things.toList.filter (0 < ·.mass)).map fun t => (t.foot.x.round,t.foot.y.round)}"
   goal := fun w => w.things[0]?.any fun t => 14 < t.foot.x}
#guard (crew (pair [gate])).reach? (crew (pair [gate])).explore |>.isSome
#guard crewNeeds (crew (pair [gate])) [0,2] == [(0,.needed),(2,.needed)]
#guard crewNeeds (crew (pair [])) [0,2] == [(0,.needed),(2,.spare)]
-- Nobody gets stuck here. With a pit of three meters between the plate and the gate, whoever walks toward the gate never comes back.
#guard (crew (pair [gate])).explore.trapped == []
def pitfall : World :=
  let w := pair [gate]
  {w with things := (w.things.set! 1 (Solid.slab "west" 0 6 0 4)) ++ #[Solid.slab "pit" 6 10 0 4 (-4) (-3),Solid.slab "back" 10 11 0 4 (-4) (-1)]}
#guard let f := (crew pitfall).explore; ((crew pitfall).reach? f).isNone && !f.trapped.isEmpty

end GamelibTest.WorldMapRun
