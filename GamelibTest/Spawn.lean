import Lean.Elab.Command
import Gamelib.Core.Spawn
import Gamelib.Verification.Balance.Lab
import Gamelib.Verification.Balance.Sample

namespace GamelibTest.Spawn
open Gamelib

private def small : Array Nat := #[1,2]
example (i : Nat) : (spawn fun _ => small[i]!).get = small[i]! := rfl

/-- The value and the text on the error stream. -/
private def heard {A : Type} (f : Unit → A) : BaseIO (A × String) := do
  let text ← IO.mkRef ""
  let to : IO.FS.Stream := {flush := pure (), read := fun _ => pure .empty, write := fun b => text.modify (· ++ String.fromUTF8! b), getLine := pure "", putStr := fun s => text.modify (· ++ s), isTty := pure false}
  let a ← withErrors to (BaseIO.mapTask (fun _ => return f ()) (.pure ()) (sync := true))
  return (a.get,← text.get)

-- The message of a task reaches the stream of the caller, for one task and for a sweep.
run_cmd do
  let (a,text) ← heard fun _ => (spawn fun _ => small[5]!).get
  unless a == 0 && (text.splitOn "index out of bounds").length == 2 do throwError text
  let (a,text) ← heard fun _ => (spawn fun _ => small[1]!).get
  unless a == 2 && text == "" do throwError text
  let (l,text) ← heard fun _ => Lab.sweep 20 fun i => small[i]!
  unless l == [1,2] ++ List.replicate 18 0 && (text.splitOn "index out of bounds").length == 19 do throwError text
-- A caller that needs no answer refuses each text. A sweep then leaves out its rest. With any other stream it does all steps.
run_cmd do
  let refuse : IO.FS.Stream := {flush := pure (), read := fun _ => pure .empty, write := fun _ => throw (.userError "stopped"), getLine := pure "", putStr := fun _ => pure (), isTty := pure false}
  let n (_ : Unit) := (Lab.sweep 100 id).length + (Lab.sweepWith 100 (fun _ => 0) (· + ·)).length
  let left ← withErrors refuse (BaseIO.mapTask (fun _ => return n ()) (.pure ()) (sync := true))
  let (all,_) ← heard n
  unless left.get == 0 && all == 200 do throwError "{left.get} {all}"
-- A copy equals its original, and a change of the copy does not touch the original.
#guard let l := #[[1,2],[3]]; let x := anew (l,"a",2.5); x.1 == l && x.2.1 == "a" && x.2.2 == 2.5 && (anew l).push [] != l && l.size == 2
end GamelibTest.Spawn
