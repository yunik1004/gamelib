import Lean.Elab.Command
import Gamelib

/-! Check the table "Find a check for a design question" in `docs/Modules.md`: each name exists, and each module holds all names of its row or loads them from its own folder.
Lake does not follow the text file. After a change of the table alone, run `lake lean GamelibTest/QuestionTable.lean`. -/

namespace GamelibTest.QuestionTable
open Lean

/-- The question, the names and the module of a row with four cells. -/
private def row? (line : String) : Option (String × List String × String) :=
  match (line.splitOn " | ").map fun s => s.trimAscii.toString with
  | [_,ask,names,link] => match link.splitOn "](../Gamelib/" with
    | [_,path] => some (ask,(names.splitOn ", ").map fun s => (s.replace "`" ""),"Gamelib." ++ ((path.splitOn ".lean").headD "").replace "/" ".")
    | _ => none
  | _ => none

/-- The faults of a table. `home` gives the module of a name. -/
private def faults (home : Name → Option Name) (rows : List (String × List String × String)) : List String :=
  rows.flatMap fun (ask,names,mod) =>
    (if ask.length < 8 then [s!"'{ask}' is no question"] else []) ++ names.filterMap fun n => match home (s!"Gamelib.{n}").toName with
      | none => some s!"{n} does not exist"
      | some m => if m.toString == mod || (mod ++ ".").isPrefixOf m.toString then none else some s!"{n} is in {m} and not in {mod}"

run_cmd do
  let env ← getEnv
  let home (n : Name) := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
  -- A wrong name and a wrong module are faults.
  let bad := faults home [("a wrong example",["Lab.trial","Lab.nothing"],"Gamelib.Core.Deck")]
  unless bad == ["Lab.trial is in Gamelib.Verification.Balance.Lab and not in Gamelib.Core.Deck","Lab.nothing does not exist"] do throwError "{bad}"
  let text ← IO.FS.readFile "docs/Modules.md"
  let some part := (text.splitOn "### Find a check for a design question")[1]? | throwError "the table is missing"
  let lines := (((part.splitOn "\n### ").headD "").splitOn "\n").filter (·.startsWith "| ")
  let rows := (lines.drop 1).filterMap row?
  unless rows.length == lines.length-1 && 60 ≤ rows.length do throwError "{rows.length} rows of {lines.length-1} have the right form"
  let bad := faults home rows
  unless bad.isEmpty do throwError "{"\n".intercalate bad}"
end GamelibTest.QuestionTable
