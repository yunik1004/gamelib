import Gamelib.Physics.PID

namespace GamelibTest.PID
open Gamelib

private def drive : Gamelib.PID := ⟨1,1/2,1/4⟩
private def first := drive.step {} 6 4 1
private def second := drive.step first.state 6 5 (1/2)
private def reverse := drive.step second.state 6 7 (1/2)

-- An unknown previous error differs from an explicit zero.
#guard first == ⟨⟨some 2,2⟩,3⟩
#guard (drive.step {previous := some 0} 6 4 1).output == 7/2
#guard second == ⟨⟨some 1,5/2⟩,7/4⟩
#guard reverse == ⟨⟨some (-1),2⟩,-1⟩

-- A target change affects the derivative even if the sensor does not move.
#guard (drive.step first.state 4 4 1).output == 1/2
#guard drive.step? first.state 6 5 (1/2) == some second
#guard (drive.step? first.state 6 5 0).isNone
#guard (drive.step? first.state 6 5 (-1/2)).isNone

private def range : Interval Rat := ⟨0,2,by decide⟩
#guard first.command range == 2
#guard second.command range == 7/4
#guard reverse.command range == 0
#guard second.command ⟨1,1,by decide⟩ == 1
#guard (drive.step {} 0 0 1).command range == 0
#guard (drive.step {} 1 0 2).command range == 2

-- The next sample still uses the full integral after clipping.
#guard (drive.step first.state 6 4 1).output == 4
example (s : Gamelib.PID.State) (target measured dt : Rat) :
    drive.step? s target measured dt = none ↔ dt ≤ 0 :=
  drive.step?_eq_none s target measured dt
example (s : Gamelib.PID.Sample) : range.contains (s.command range) :=
  s.command_bounds range
example (s : Gamelib.PID.Sample) : s.command range = s.output ↔ range.contains s.output :=
  s.command_eq_iff range

end GamelibTest.PID
