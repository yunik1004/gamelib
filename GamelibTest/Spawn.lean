import Lean.Elab.Command
import Gamelib.Core.Spawn
import Gamelib.Verification.Balance.Lab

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
end GamelibTest.Spawn
