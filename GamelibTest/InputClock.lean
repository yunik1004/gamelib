import Gamelib.Time.InputClock

namespace GamelibTest.InputClock
open Gamelib Gamelib.UnitClock

/-! A button must be held for one second of active time. The ring counts one second after the release. Pauses move both. -/

inductive Button | down | up | ring
inductive Phase | ready | charging (sinceTime : Rat) | flying (due : Rat) | done

private def course : Gamelib.System Phase (Timed Seconds Button) String where
  initial := .ready
  step state e := do
    match state,e.event with
    | .ready,.down => return ⟨.charging e.atTime.value,["pose"]⟩
    | .charging t,.up =>
      guard (e.atTime.value - t == 1)
      return ⟨.flying (e.atTime.value+1),["jump"]⟩
    | .flying due,.ring =>
      guard (due ≤ e.atTime.value)
      return ⟨.done,["land","bell"]⟩
    | _,_ => none

private def clock : UnitClock Tick := {rate := ⟨4⟩}
private def play (path : Timeline Nat (InputClock.Control Button)) :=
  ((InputClock.system course).replay (InputClock.controls clock
    (path.map fun e => ⟨⟨e.atTime⟩,e.event⟩))).map fun out =>
      (out.state.1.active.value,out.signals)

private def finish := some ((2 : Rat),["pose","jump","land","bell"])
#guard play [⟨0,.input .down⟩,⟨4,.input .up⟩,⟨8,.input .ring⟩] == finish
#guard play [⟨0,.input .down⟩,⟨2,.pause⟩,⟨7,.resume⟩,⟨9,.input .up⟩,⟨13,.input .ring⟩] == finish
#guard play [⟨0,.input .down⟩,⟨5,.input .up⟩,⟨9,.input .ring⟩] == none
#guard play [⟨0,.input .down⟩,⟨4,.input .up⟩,⟨7,.input .ring⟩] == none
#guard play [⟨0,.input .down⟩,⟨3,.input .up⟩] == none
#guard play [⟨0,.pause⟩,⟨0,.input .down⟩] == none
#guard play [⟨0,.resume⟩] == none
#guard play [⟨1,.pause⟩,⟨0,.resume⟩] == none
#guard play [⟨1,.pause⟩,⟨1,.resume⟩] == some (1/4,[])

end GamelibTest.InputClock
