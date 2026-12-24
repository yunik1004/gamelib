import Gamelib.Verification.Save.Storage

namespace GamelibTest.SaveStorage
open Gamelib

private def empty : SaveSlot Nat := {}
private def base := empty.write 1 .persisted
private def draft := base.write 2 .sessionOnly
private def committed := draft.write 3 .persisted

#guard empty.read == none
#guard empty.write 1 .failed == empty
#guard (empty.write 1 .sessionOnly).restart == empty
#guard draft.read == some 2
#guard draft.write 3 .failed == draft
#guard (draft.write 3 .sessionOnly).read == some 3
#guard (draft.write 3 .sessionOnly).restart == base
#guard draft.restart.restart == base
#guard committed == ({durable := some 3} : SaveSlot Nat)
#guard committed.restart.read == some 3
private def owned : SaveSlot (Nat × String) := {durable := some (1,"dock"),temporary := some (2,"gate")}
#guard owned.readOwned? 2 == some "gate"
-- A temporary record of another owner hides the durable record.
#guard owned.readOwned? 1 == none
#guard owned.restart.readOwned? 1 == some "dock"
#guard owned.restart.readOwned? 2 == none
#guard ({} : SaveSlot (Nat × String)).readOwned? 1 == none

#guard draft.writes [] == draft
#guard draft.writes [(4,.failed),(5,.failed)] == draft
#guard draft.writes [(3,.persisted),(4,.sessionOnly),(5,.failed)] ==
  ({durable := some 3,temporary := some 4} : SaveSlot Nat)

-- A saved empty payload still shadows the durable record.
private def optional : SaveSlot (Option Nat) := {durable := some (some 1)}
#guard (optional.write none .sessionOnly).read == some none
#guard (optional.write none .sessionOnly).restart.read == some (some 1)

private inductive Action where
  | save (value : Bool) (outcome : SaveSlot.Outcome)
  | restart

private def step (slot : SaveSlot Bool) : Action → SaveSlot Bool
  | .save value outcome => slot.write value outcome
  | .restart => slot.restart

private def traces : Nat → List (List Action)
  | 0 => [[]]
  | n+1 =>
    let tails := traces n
    let choices : List Action := [.restart,.save true .failed,.save false .failed,
      .save true .persisted,.save false .persisted,.save true .sessionOnly,.save false .sessionOnly]
    choices.flatMap fun a => tails.map (a :: ·)

-- Read the log backwards. A restart or durable write ends the search for a draft.
private def compare (xs : List Action) :=
  let slot := xs.foldl step {}
  let durable := xs.reverse.findSome? fun
    | .save value .persisted => some value
    | _ => none
  let temporary := (xs.reverse.findSome? fun
    | .save value .sessionOnly => some (some value)
    | .save _ .failed => none
    | _ => some none).join
  slot.durable == durable && slot.temporary == temporary &&
    slot.read == temporary.or durable && slot.restart.read == durable

#guard ((List.range 6).flatMap traces).all compare

private def destination : SaveSlot String := {}
private def upgrade (room : Nat) := if room == 1 then some "hall" else none
#guard destination.importIfEmpty? empty upgrade .persisted == none
#guard destination.importIfEmpty? draft upgrade .persisted == none
#guard destination.importIfEmpty? draft.restart upgrade .persisted ==
  some {durable := some "hall"}
#guard destination.importIfEmpty? base upgrade .failed == some destination
#guard destination.importIfEmpty? base upgrade .sessionOnly ==
  some {temporary := some "hall"}
#guard base.importIfEmpty? draft some .persisted == none
#guard draft.importIfEmpty? base some .persisted == none
#guard (empty.write 0 .sessionOnly).importIfEmpty? base some .failed == none
#guard ({durable := some none} : SaveSlot (Option Nat)).importIfEmpty?
  base (fun n => some (some n)) .persisted == none

end GamelibTest.SaveStorage
