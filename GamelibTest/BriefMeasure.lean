import Gamelib.Tactic.Brief.Measure

namespace GamelibTest.BriefMeasure
open Gamelib Blockout

private def box (name : String) (x0 x1 : Float) : Solid := {name, shape := .box ⟨x1-x0,6,1⟩, at_ := ⟨(x0+x1)/2,0,-0.5⟩}
/-- A run, a gap of `wide` meters and another run. -/
private def course (wide : Float) : Trail := {
  level := {solids := #[box "west" (-4) 10,box "east" (10+wide) (24+wide)]}, start := {}
  marks := [⟨8,0,0⟩,⟨13+wide,0,0⟩], near := 1, finish := ⟨⟨21+wide,0,1⟩,⟨4,6,3⟩⟩, takes := ["coin"]}

-- Targets: the start, two marks and the finish.
#guard let p := (course 2).between 0 1; p.start.x == 0 && p.marks.isEmpty && p.finish.at_.x == 8 && p.takes.isEmpty
#guard let p := (course 2).between 1 2; p.start.x == 8 && p.marks.isEmpty && p.finish.at_.x == 15
#guard let p := (course 2).between 1 3; p.start.x == 8 && p.marks.length == 1 && p.finish.at_.x == 23
#guard let p := (course 2).between 0 2; p.marks.length == 1 && p.finish.at_.x == 15

private def hunt : Hunt := {angles := [0,180]}
#guard let m := ((course 2).between 0 1).measure "run" hunt [50,90] 10
  m.beat == "run" && m.best.any (fun x => 0.9 < x && x < 2) && m.trouble == some 0 && !m.stuck
-- Nobody crosses twelve meters. The search and the bots agree.
#guard let m := ((course 12).between 1 2).measure "gap" hunt [50,90] 6
  m.best == none && m.usual == none && m.stuck && m.trouble.any (1 ≤ ·)
#guard let m := (course 2).between 1 2 |>.measure "search" hunt []
  m.best.isSome && m.trouble == none && !m.stuck

/-! ## Patient bots wait for a ferry and turn back from a dead end. -/
private def ferry : Trail := {(course 16) with level := {(course 16).level with
  solids := (course 16).level.solids.push {box "ferry" 10.5 15.5 with drive := .path #[{},⟨0.4,0,0⟩,⟨10,0,0⟩,⟨9.6,0,0⟩] 10}}}
private def ends (c : Trail) (patient : Bool) (time : Float) : Nat :=
  ((List.range 4).filter fun k => !(c.race [{start := c.start,skill := 80,aim := 0,patient}] time (k+1)).finished.isEmpty).length
#guard ends ferry false 40 < ends ferry true 40
/-- A cloud leads over the wall. A player who misses it stands at the foot of the wall. -/
private def wall : Trail := {
  level := {solids := #[box "west" (-4) 14,{box "cloud" 4 8 with at_ := ⟨6,0,1⟩,shape := .box ⟨4,6,0.3⟩,kind := .cloud},
    {box "wall" 9 10 with at_ := ⟨9.5,0,1.1⟩,shape := .box ⟨1,6,2.2⟩}]}
  start := {}, marks := [⟨6,0,1.2⟩], near := 1.5, finish := ⟨⟨12.5,0,1⟩,⟨3,6,3⟩⟩}
#guard ends wall false 30 < ends wall true 30
end GamelibTest.BriefMeasure
