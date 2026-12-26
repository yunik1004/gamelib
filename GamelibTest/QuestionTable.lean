import Lean.Elab.Command
import Gamelib

/-! Check the tables under "Find a check for a design question" in `docs/Modules.md`: each name exists, each module holds all names of its row or loads them from its own folder, and no question occurs twice.
Lake does not follow the text file. After a change of the tables alone, run `lake lean GamelibTest/QuestionTable.lean`. -/

namespace GamelibTest.QuestionTable
open Lean

/-- The question, the names and the module of a row with three cells. -/
private def row? (line : String) : Option (String × List String × String) :=
  match (line.splitOn " | ").map fun s => (((s.dropPrefix "| ").dropSuffix " |").trimAscii).toString with
  | [ask,names,link] => match link.splitOn "](../Gamelib/" with
    | [_,path] => some (ask,(names.splitOn ", ").map fun s => (s.replace "`" ""),"Gamelib." ++ ((path.splitOn ".lean").headD "").replace "/" ".")
    | _ => none
  | _ => none

/-- The head of each table. -/
private def head : String := "| I want to check … | Use | Module |"

/-- The issues of the tables. `home` gives the module of a name. -/
private def issues (home : Name → Option Name) (rows : List (String × List String × String)) : List String :=
  rows.flatMap fun (ask,names,mod) =>
    (if ask.length < 8 then [s!"'{ask}' is no question"] else []) ++ names.filterMap fun n => match home (s!"Gamelib.{n}").toName with
      | none => some s!"{n} does not exist"
      | some m => if m.toString == mod || (mod ++ ".").isPrefixOf m.toString then none else some s!"{n} is in {m} and not in {mod}"

run_cmd do
  let env ← getEnv
  let home (n : Name) := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
  -- A wrong name and a wrong module are issues.
  let bad := issues home [("a wrong example",["Lab.trial","Lab.nothing"],"Gamelib.Core.Deck")]
  unless bad == ["Lab.trial is in Gamelib.Verification.Balance.Lab and not in Gamelib.Core.Deck","Lab.nothing does not exist"] do throwError "{bad}"
  let text ← IO.FS.readFile "docs/Modules.md"
  let some part := (text.splitOn "### Find a check for a design question")[1]? | throwError "the tables are missing"
  let lines := (((part.splitOn "\n### ").headD "").splitOn "\n").filter (·.startsWith "| ")
  -- Each heading has one table with a head.
  let topics := (part.splitOn "\n### ").headD "" |>.splitOn "\n#### " |>.drop 1
  for topic in topics do
    unless (topic.splitOn head).length == 2 do throwError "the topic '{(topic.splitOn "\n").headD ""}' needs one table"
  let lines := lines.filter (· != head)
  let rows := lines.filterMap row?
  unless rows.length == lines.length && 60 ≤ rows.length do throwError "{rows.length} rows of {lines.length} have the right form"
  let asks := rows.map (·.1)
  unless asks.eraseDups.length == asks.length do throwError "a question occurs twice"
  let bad := issues home rows
  unless bad.isEmpty do throwError "{"\n".intercalate bad}"
end GamelibTest.QuestionTable
