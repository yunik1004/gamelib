import EvaluationTool.Calls
import EvaluationTool.Command
import Gamelib.Verification.Evaluation.Reading.Json

/-! Ask readers about the scenes of a set, and compute opinions from their answers. Each question is one call with its own short passage. -/

namespace EvaluationTool
open Lean System Gamelib.Evaluation
open Gamelib.Evaluation.Reading (Set Mode Rule)

structure ReadingPlan where
  mode : Mode
  rule : Rule := {}
  panel : Panel := []
  timeout : Nat := 120
  deriving Repr

private def readSet (file : FilePath) : IO Set := do
  let set ← IO.ofExcept (Set.ofJson (← readJson file))
  return set

private def checkSet (set : Set) (rule : Rule) : IO Unit := do
  let issues := set.issues rule.plants
  ensure issues.isEmpty s!"The set has issues: {"; ".intercalate (issues.map reprStr)}"

def ReadingPlan.calls (p : ReadingPlan) (set : Set) : Nat := p.panel.length * p.rule.rounds * set.size p.mode

private def planJson (p : ReadingPlan) : Json :=
  Json.mkObj [("mode",toJson p.mode),("rule",toJson p.rule),("judges",panelJson p.panel)]

private def folderOf (out : FilePath) (round : Nat) : FilePath := out / s!"repeat-{round}"

/-- Write the request, the text and the passages as input files for `evaluate`. -/
private def writeInputs (dir : FilePath) (set : Set) (p : ReadingPlan) : IO (FilePath × FilePath × FilePath) := do
  let passages := set.passages p.mode
  let request := dir / "questions.json"
  let text := dir / "passages.txt"
  let excerpts := dir / "passages.json"
  writeJson request (toJson (set.request p.mode (p.panel.map (·.1))))
  IO.FS.writeFile text ("\n\n".intercalate (passages.map (·.2)))
  writeJson excerpts (Json.mkObj (passages.map fun (k,v) => (k,Json.str v)))
  return (request,text,excerpts)

private def askRound (ask : Ask) (set : Set) (p : ReadingPlan) (dir out : FilePath) (version : Version) : IO Report := do
  let (request,text,excerpts) ← writeInputs dir set p
  evaluate (forgiving ask) {panel := p.panel, timeout := p.timeout, isolate := true, resume := true, excerpts := some excerpts} request text out version

private def answersOf (round : Nat) (r : Report) : List Reading.Answer :=
  r.results.flatMap fun x => x.votes.map fun (judge,o) => ⟨judge,round,x.key,o.value,o.reference,o.reason⟩

private def summary (set : Set) (p : ReadingPlan) (answers : List Reading.Answer) : Json × Reading.Report :=
  let r := set.report p.mode p.rule answers
  (r.toJson,r)

/-- Show each call of one round. The other rounds send the same. Call no provider. -/
def dryReading (say : String → IO Unit) (set : Set) (p : ReadingPlan) : IO (Nat × Nat) := IO.FS.withTempDir fun dir => do
  let seen ← IO.mkRef (0,0)
  discard <| askRound (dryAsk say seen) set p dir (dir / "out") fun _ _ => pure "dry run"
  let (calls,bytes) ← seen.get
  let (calls,bytes) := (calls*p.rule.rounds,bytes*p.rule.rounds)
  say s!"Dry run. Nothing was sent. A real run makes {calls} calls in {p.rule.rounds} equal rounds and sends {bytes} bytes."
  return (calls,bytes)

/-- Ask all judges in each round. Save each answer at once. Use the same directory again to go on after a failure. -/
def readingRun (ask : Ask) (set : Set) (p : ReadingPlan) (most : Nat) (out : FilePath) (date : String) (version : Version) : IO (Json × Reading.Report) := do
  checkSet set p.rule
  ensure (p.rule.judges ≤ p.panel.length) s!"An opinion needs {p.rule.judges} judges"
  ensure (0 < p.rule.rounds) "Use at least one round"
  ensure (p.calls set ≤ most) s!"This run needs {p.calls set} calls, and the cap is {most}"
  let files := [("set.json",toJson set),("plan.json",planJson p)]
  if ← out.pathExists then
    for (name,value) in files do
      ensure (← (out / name).pathExists) "Use a new output directory"
      ensure ((← readJson (out / name)) == value) s!"The saved {name} differs"
  else
    if let some dir := out.parent then IO.FS.createDirAll dir
    discard <| IO.Process.run {cmd := "mkdir", args := #["-m","700","--",out.toString]}
    for (name,value) in files do writeJson (out / name) value
  let used ← IO.mkRef 0
  -- Calls above the plan can repeat an answer that nobody can read.
  let ask := patient (← IO.mkRef (most-p.calls set)) (capped most used ask)
  let mut answers := []
  for round in List.range p.rule.rounds do
    answers := answers ++ answersOf round (← askRound ask set p out (folderOf out round) version)
  let (json,report) := summary set p answers
  writeJson (out / "result.json") json
  -- This file is Lean text for the list of stored opinions in a brief.
  IO.FS.writeFile (out / "opinions.txt") (reprStr (report.opinions set p.mode date) ++ "\n")
  return (json,report)

/-- Compute the result again from the saved answers. -/
def readingReplay (out : FilePath) (timeout := 120) : IO (Json × Reading.Report) := do
  let set ← readSet (out / "set.json")
  let plan ← readJson (out / "plan.json")
  let mode : Mode ← IO.ofExcept (plan.getObjValAs? Mode "mode")
  let rule : Rule ← IO.ofExcept (plan.getObjValAs? Rule "rule")
  let mut answers := []
  for round in List.range rule.rounds do
    let folder := folderOf out round / "round-0"
    let (request,report) ← replay folder timeout
    let expected := set.request mode request.policy.evaluators
    ensure ((← readJson (folder / "source.json")) == toJson expected) "The saved questions differ from the set"
    ensure ((← readJson (folder / "excerpts.json")) == Json.mkObj ((set.passages mode).map fun (k,v) => (k,Json.str v))) "The saved passages differ from the set"
    answers := answers ++ answersOf round report
  let (json,report) := summary set {mode, rule} answers
  ensure ((← readJson (out / "result.json")) == json) "The saved result differs"
  return (json,report)

structure ReadingOptions where
  plan : ReadingPlan
  file : Option FilePath := none
  out : Option FilePath := none
  replay : Option FilePath := none
  most : Option Nat := none
  dry : Bool := false

def readingUsage : String := "evaluate pairs|read SET --judge ID=provider[:MODEL] --judge ID=provider[:MODEL] --max-calls N --out DIRECTORY\n" ++
  "  [--rounds N] [--timeout SECONDS] [--dry-run]\nevaluate pairs|read --replay DIRECTORY"

private def positive (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "Expected a natural number")
  ensure (0 < n) "Expected a positive number"
  return n

def readingOptions : List String → ReadingOptions → IO ReadingOptions
  | [],o => do
    if o.replay.isSome then ensure (o.file.isNone && o.out.isNone && o.plan.panel.isEmpty && !o.dry && o.most.isNone) "Use --replay alone"
    else
      ensure (o.file.isSome && !o.plan.panel.isEmpty) readingUsage
      ensure (o.dry || (o.out.isSome && o.most.isSome)) "A real run needs --out and --max-calls"
    return o
  | "--judge" :: arg :: rest,o => do readingOptions rest {o with plan.panel := o.plan.panel ++ [← assignment arg]}
  | "--out" :: dir :: rest,o => do
    ensure o.out.isNone "Supply --out only once"
    readingOptions rest {o with out := some dir}
  | "--replay" :: dir :: rest,o => do
    ensure o.replay.isNone "Supply --replay only once"
    readingOptions rest {o with replay := some dir}
  | "--max-calls" :: n :: rest,o => do
    ensure o.most.isNone "Supply --max-calls only once"
    readingOptions rest {o with most := some (← positive n)}
  | "--rounds" :: n :: rest,o => do readingOptions rest {o with plan.rule.rounds := ← positive n}
  | "--timeout" :: n :: rest,o => do readingOptions rest {o with plan.timeout := ← positive n}
  | "--dry-run" :: rest,o => readingOptions rest {o with dry := true}
  | arg :: rest,o => do
    ensure (!arg.startsWith "--") s!"Unknown or incomplete option: {arg}"
    ensure o.file.isNone readingUsage
    readingOptions rest {o with file := some arg}

/-- Run `pairs` or `read`. The exit code is zero if each version has an opinion. -/
def readingMain (ask : Ask) (version : Version) (say : String → IO Unit) (mode : Mode) (args : List String) (date : IO String) : IO UInt32 := do
  let o ← readingOptions args {plan := {mode}}
  let done := fun ((json,report) : Json × Reading.Report) => do
    say json.compress
    return if report.rows.all fun r => !(r.outcome matches .undecided _) then 0 else 1
  if let some dir := o.replay then return ← done (← readingReplay dir o.plan.timeout)
  let some file := o.file | throw (IO.userError readingUsage)
  let set ← readSet file
  if o.dry then
    checkSet set o.plan.rule
    discard <| dryReading say set o.plan
    return 0
  let (some out,some most) := (o.out,o.most) | throw (IO.userError readingUsage)
  done (← readingRun ask set o.plan most out (← date) version)

end EvaluationTool
