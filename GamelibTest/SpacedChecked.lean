import Gamelib.Interaction.TapPlan.Held

namespace GamelibTest.SpacedChecked
open Gamelib Gamelib.InputCue

private def early : InputCue Nat :=
  .press { key := 0, start := 0, target := ⟨1,1,by decide⟩, stop := 1 }
private def late : InputCue Nat :=
  .press { key := 0, start := 2, target := ⟨2,4,by decide⟩, stop := 4 }
private def other : InputCue Nat :=
  .press { key := 1, start := 0, target := ⟨1,1,by decide⟩, stop := 1 }
private def pause : InputCue Nat := .rest 0 ⟨3,4,by decide⟩

private def gap (k : Nat) : Timing := {gap := if k == 0 then 2 else 0}

#guard (planHeldChecked gap []).toOption == some []
#guard (planHeldChecked gap [late,early]).toOption == some [⟨3,0⟩,⟨1,0⟩]
#guard match planHeldChecked gap [late,early,other,pause,early] with
  | .error i => i == 3
  | .ok _ => false
#guard match planHeldChecked gap [early,early] with
  | .error i => i == 1
  | .ok _ => false
#guard (planHeldChecked (fun _ => {}) [early,early]).toOption == some [⟨1,0⟩,⟨1,0⟩]

#guard heldConflict? gap [late,early,other,pause] == some [0,1,3]
#guard heldRepairs? gap [late,early,other,pause] == some [0,1,3]
#guard heldRepairs? gap [late,early,other,pause,.rest 0 ⟨1,1,by decide⟩] == some [1]
#guard heldRepairs? gap [early,early,early] == some []
#guard heldRepairs? gap [late,early] == none

private def agrees (timing : Nat → Timing) (rows : List (InputCue Nat)) :=
  let g := fun k => (timing k).gap
  let indices := List.range rows.length
  let conflict := heldConflict? timing rows
  let repairs := heldRepairs? timing rows
  match planHeldChecked timing rows with
  | .ok taps => planSpaced g rows == some taps && conflict.isNone && repairs.isNone
  | .error i =>
    let first := indices.find? fun j => (planSpaced g (rows.take (j+1))).isNone
    let fixes := indices.filter fun j => (planSpaced g (rows.eraseIdx j)).isSome
    first == some i && repairs == some fixes && conflict.any fun (ids : List Nat) =>
      let part := ids.filterMap fun j => rows[j]?
      ids.getLast? == some i && indices.filter (ids.contains ·) == ids &&
        (planSpaced g part).isNone &&
        (List.range part.length).all fun j => (planSpaced g (part.eraseIdx j)).isSome

-- Include a rest that can invalidate an earlier tap and a rest on the other key.
#guard Id.run do
  let choices := [early,late,other,pause,.rest 1 ⟨1,1,by decide⟩]
  for a in choices do
    for b in choices do
      for c in choices do
        for d in choices do
          for timing in [gap,fun _ => {},fun _ => {gap := 3}] do
            unless agrees timing [a,b,c,d] do return false
  return true

end GamelibTest.SpacedChecked
