import EvaluationTool.CrossCheck

/-! Check both text rounds against independent reviews of their claims. -/

namespace EvaluationTool
open Lean System Gamelib.Evaluation

private def fullText (dir : FilePath) : IO String := do
  ensure (!(← (dir / "excerpts.json").pathExists)) "Use full text rounds"
  IO.FS.readFile (dir / "input.txt")

private def checkReview (dir : FilePath) (original : String) (source : Request)
    (panel : Panel) (report : Report) (text : String) : IO (Std.HashMap String Verdict) := do
  let (_, review) ← replay dir
  ensure ((← (dir / "strict").pathExists) && (← fullText dir) == text)
    "Use a strict review of the original text"
  let task ← readRequest (← readJson (dir / "source.json"))
  let [(name, engine, _)] ← readPanel task (← readJson (dir / "judges.json")) |
    throw (IO.userError "Use one reviewer per evaluator")
  let some (old, _) := panel.lookup original | throw (IO.userError "Unknown original evaluator")
  ensure (engine != old) "The original evaluator cannot review its own claims"
  ensure (task == (← IO.ofExcept (challengeRequest source report original name)))
    s!"The review does not match the original claims for '{original}'"
  return Std.HashMap.ofList (review.results.map fun r => (r.key, r.verdict))

private def respondents (req : Request) (report : Report) : List String :=
  let observed := Std.HashSet.ofList (report.results.flatMap fun r =>
    r.votes.filterMap fun (name, o) => if o.status == .observed then some name else none)
  req.policy.evaluators.filter observed.contains

private abbrev Support := Std.HashMap String (Std.HashMap String Verdict)

private def unsupported (support : Support) (result : Result) : Bool :=
  result.votes.any fun (name, o) => o.status == .observed &&
    (support[name]?.bind fun index => index[result.key]?) != some .passed

-- Keep reason order stable for saved comparisons.
private def reasonsFor (initial repeated : Report) (firstSupport secondSupport : Support)
    (lines : List String) (limits : Option (Nat × Nat)) (a b : Result) : Array String := Id.run do
  let mut reasons : Array String := #[]
  if a.verdict != .passed || b.verdict != .passed then reasons := reasons.push "policy"
  let ratings := [initial.agreement a, repeated.agreement b]
  if ratings.contains .incomplete then reasons := reasons.push "incomplete"
  if votesDisagree a.votes || votesDisagree b.votes then reasons := reasons.push "split"
  let votes := Std.HashMap.ofList b.votes
  if a.votes.any (fun (name, x) => votes[name]?.any fun y =>
      x.status == .observed && y.status == .observed && x.value != y.value) then
    reasons := reasons.push "changed"
  let quotes := (a.votes ++ b.votes).filterMap fun (_,o) =>
    if o.status == .observed then some o.reference else none
  if quotes.any (fun q => !substantive lines q) then
    reasons := reasons.push "citation"
  if let some (lo,hi) := limits then
    if quotes.any (fun q => !withinWordLimits q lo hi) then
      reasons := reasons.push "length"
  if unsupported firstSupport a || unsupported secondSupport b then
    reasons := reasons.push "support"
  return reasons

/-- Supply the first round's reviews followed by the second round's reviews.
For each round, follow policy order and skip evaluators with no observed claims.
Hold a key if evidence changes, fails the policy or lacks support. No provider calls occur here. -/
def gate (first second : FilePath) (reviews : List FilePath)
    (limits : Option (Nat × Nat) := none) : IO (Bool × Json) := do
  checkQuoteWords true limits
  checkDistinctRounds (first :: second :: reviews)
  let (req, initial) ← replay first
  let (other, repeated) ← replay second
  ensure (req == other) "Use the same request and revision"
  let text ← fullText first
  ensure ((← fullText second) == text) "Use the same text"
  let panel ← readPanel req (← readJson (first / "judges.json"))
  let names := respondents req initial
  let others := respondents req repeated
  ensure (names.length + others.length == reviews.length)
    "Supply one review per evaluator with claims for each round in policy order"
  let load := fun (report : Report) (ids : List String) (dirs : List FilePath) => do
    let entries ← (ids.zip dirs).mapM fun (name, dir) => do
      return (name, ← checkReview dir name req panel report text)
    return Std.HashMap.ofList entries
  let firstSupport ← load initial names (reviews.take names.length)
  let secondSupport ← load repeated others (reviews.drop names.length)
  let lines := citationPassages text
  let holdReasons := reasonsFor initial repeated firstSupport secondSupport lines limits
  let mut rows := #[]
  let mut approved := 0
  for a in initial.results, b in repeated.results do
    let reasons := holdReasons a b
    if reasons.isEmpty then approved := approved + 1
    rows := rows.push (Json.mkObj [("key", a.key), ("approved", toJson reasons.isEmpty),
      ("reasons", toJson reasons)])
  let ok := approved == rows.size
  return (ok, Json.mkObj [("requestId", req.requestId), ("revision", req.revision),
    ("quoteWords", toJson limits),
    ("ok", toJson ok), ("approved", toJson approved), ("held", toJson (rows.size - approved)),
    ("results", toJson rows)])

end EvaluationTool
