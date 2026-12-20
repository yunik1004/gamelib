import EvaluationTool.Session
import Std.Data.HashMap.Basic

/-! Compare observed choices across saved rounds. Count missing or uncertain
answers separately. Use independent expected choices to measure accuracy. -/

namespace EvaluationTool
open Lean System Gamelib.Evaluation

private def expectedChoices (request : Request) (file : FilePath) : IO Json := do
  let data ← readJson file
  ensure ((← IO.ofExcept data.getObj?).size == request.criteria.length)
    "Supply one expected answer per criterion"
  for c in request.criteria do
    let value ← IO.ofExcept (data.getObjValAs? String c.key)
    ensure (c.choices.contains value) s!"Unknown expected choice for '{c.key}'"
  return data

private abbrev Votes := Std.HashMap String Observation

private def indexVotes (report : Report) : Std.HashMap String Votes :=
  Std.HashMap.ofList (report.results.map fun row => (row.key, Std.HashMap.ofList row.votes))

private def choice : Option Observation → Option String
  | some o => if o.status == .observed then some o.value else none
  | none => none

private def sample (o : Option Observation) : Json :=
  Json.mkObj [("status", (o.map fun v => toJson v.status).getD "absent"),
              ("value", toJson (choice o))]

private def disagree (values : List String) : Bool :=
  match values with
  | [] => false
  | first :: rest => rest.any (· != first)

private def agreementSummary (index : Nat) (report : Report) : Json :=
  let distribution := report.agreementDistribution
  let choices := distribution.filterMap fun (rating, n) => match rating with
    | .unanimous value => some (value, n)
    | _ => none
  Json.mkObj [("roundIndex", toJson index), ("unanimous", toJson (choices.map Prod.snd).sum),
    ("byChoice", Json.mkObj (choices.map fun (value,n) => (value, toJson n))),
    ("split", toJson ((distribution.lookup .split).getD 0)),
    ("incomplete", toJson ((distribution.lookup .incomplete).getD 0))]

/-- Replay distinct directories from the same request and bound revision.
Return a JSON summary and a flag for complete, consistent observations.
With a supplied answer file, also require every observed choice to match.
Round indices start at zero in argument order. Ignore changes in wording. -/
def compareRounds (replay : FilePath → IO (Request × Report)) (folders : List FilePath)
    (expected : Option FilePath) : IO (Bool × Json) := do
  ensure (folders.length ≥ 2 || (!folders.isEmpty && expected.isSome))
    "Supply two rounds or use --expected with at least one round"
  let paths ← folders.mapM IO.FS.realPath
  ensure (paths.eraseDups == paths) "Supply distinct round directories"
  let rounds ← folders.mapM replay
  let some (req, _) := rounds.head? | throw (IO.userError "No saved rounds")
  ensure (rounds.all fun (r, report) => r == req && report.revision == req.revision)
    "Use the same request, artifact and evaluator configuration (including CLI versions) for all rounds"
  let truth ← expected.mapM (expectedChoices req)
  let agreement := rounds.mapIdx fun i (_, report) => agreementSummary i report
  let indexed := rounds.map fun (_,report) => indexVotes report
  let mut rows := #[]
  let mut conflicts := #[]
  let mut observed := 0
  let mut gaps := 0
  let mut unstable := 0
  let mut wrong := 0
  for c in req.criteria do
    let votes := indexed.map (·.getD c.key ∅)
    for group in votes, i in [:votes.length] do
      if disagree (group.toList.filterMap fun (_,o) => choice (some o)) then
        conflicts := conflicts.push (Json.mkObj [("key", c.key), ("roundIndex", toJson i)])
    for name in req.policy.evaluators do
      let samples := votes.map (·.get? name)
      let values := samples.filterMap choice
      let missing := votes.length - values.length
      let changed := disagree values
      observed := observed + values.length
      gaps := gaps + missing
      if changed then unstable := unstable + 1
      let mut fields := [("key", toJson c.key), ("evaluator", toJson name),
        ("samples", toJson (samples.map sample)), ("gaps", toJson missing),
        ("observed", toJson values.length), ("unstable", toJson changed)]
      if let some answers := truth then
        let answer ← IO.ofExcept (answers.getObjValAs? String c.key)
        let errors := values.countP (· != answer)
        wrong := wrong + errors
        fields := ("expected", toJson answer) :: ("wrong", toJson errors) :: fields
      rows := rows.push (Json.mkObj fields)
  let ok := gaps == 0 && unstable == 0 && conflicts.isEmpty && wrong == 0
  let accuracy := if truth.isSome then
    [("correct", toJson (observed - wrong)), ("wrong", toJson wrong)] else []
  return (ok, Json.mkObj (accuracy ++ [("ok", toJson ok), ("requestId", req.requestId),
    ("artifact", req.artifact), ("revision", req.revision), ("rounds", toJson folders),
    ("rows", toJson rows), ("disagreements", toJson conflicts), ("observed", toJson observed),
    ("gaps", toJson gaps), ("unstable", toJson unstable), ("agreement", toJson agreement)]))

end EvaluationTool
