import Gamelib.Core.Grouping.Hashed
import Gamelib.Verification.Evaluation.Basic

/-! Compare independent observations with the accepted choices for each criterion.
A verdict describes agreement among the supplied evaluators. It does not verify the artifact. -/

namespace Gamelib.Evaluation

namespace Criterion

variable (criterion : Criterion) (minVotes : Nat) (votes : List (String × Observation))

/-- Count observed choices that meet the criterion. Use validated votes for this key. -/
def approvals : Nat :=
  let accepted := Std.HashSet.ofList criterion.accepted
  votes.countP fun (_,o) => o.status == .observed && accepted.contains o.value

/-- Count observed choices outside the accepted set. Missing and uncertain rows abstain. -/
def rejections : Nat :=
  let accepted := Std.HashSet.ofList criterion.accepted
  votes.countP fun (_,o) => o.status == .observed && !accepted.contains o.value

/-- Use one validated vote per evaluator. Opposing observations prevent a decision,
even with a quorum. An uncertain answer differs from a missing observation. -/
def classify : Verdict :=
  let yes := criterion.approvals votes
  let no := criterion.rejections votes
  if yes > 0 then
    if no == 0 && minVotes ≤ yes then .passed else .inconclusive
  else if no > 0 then
    if minVotes ≤ no then .failed else .inconclusive
  else if votes.any fun (_,o) => o.status == .uncertain then .inconclusive
  else .missingEvidence

theorem classify_passed_iff :
    criterion.classify minVotes votes = .passed ↔
      0 < criterion.approvals votes ∧ minVotes ≤ criterion.approvals votes ∧
      criterion.rejections votes = 0 := by
  simp [classify]
  grind

theorem classify_failed_iff :
    criterion.classify minVotes votes = .failed ↔
      0 < criterion.rejections votes ∧ minVotes ≤ criterion.rejections votes ∧
      criterion.approvals votes = 0 := by
  simp [classify]
  grind

theorem classify_conflict (yes : 0 < criterion.approvals votes)
    (no : 0 < criterion.rejections votes) :
    criterion.classify minVotes votes = .inconclusive := by
  simp [classify, yes, Nat.ne_of_gt no]

end Criterion

/-- A failure takes precedence over missing evidence. Missing evidence takes
precedence over an inconclusive result. An empty report cannot pass. -/
def Report.overall (results : List Result) : Verdict :=
  if results.any (·.verdict == .failed) then .failed
  else if results.isEmpty || results.any (·.verdict == .missingEvidence) then .missingEvidence
  else if results.any (·.verdict == .inconclusive) then .inconclusive
  else .passed

theorem Report.overall_passed_iff (results : List Result) :
    overall results = .passed ↔ results ≠ [] ∧ ∀ r ∈ results, r.verdict = .passed := by
  simp [overall]
  split
  · grind
  split
  · grind
  split
  · grind
  refine ⟨fun _ => ⟨by grind, ?_⟩, fun _ => rfl⟩
  intro r hr
  cases h : r.verdict <;> grind

/-- Compare exact choices across the full panel. An absent evaluator or any
missing or uncertain vote takes precedence over a split. -/
inductive Agreement where
  | unanimous (value : String)
  | split
  | incomplete
  deriving Repr, DecidableEq, Hashable

/-- Compare the votes for a result in this report. A single evaluator can
give a unanimous answer if the policy names only that evaluator. -/
def Report.agreement (report : Report) (result : Result) : Agreement :=
  match result.votes with
  | [] => .incomplete
  | (_,first) :: rest =>
    if !report.absent.isEmpty || first.status != .observed ||
        rest.any (fun (_,o) => o.status != .observed) then .incomplete
    else if rest.all (fun (_,o) => o.value == first.value) then .unanimous first.value
    else .split

/-- Count each agreement category in first occurrence order. Ignore the
quorum and accepted sets. Two accepted choices can still split the panel. -/
def Report.agreementDistribution (report : Report) : List (Agreement × Nat) :=
  let ratings := report.results.map report.agreement
  let counts := countByKey id ratings
  (distinctFirst ratings).map fun rating => (rating,counts[rating]?.getD 0)

namespace Request

variable (req : Request) (batch : List Evidence)

private def collect (panel : List (String × Std.HashMap String Observation))
    (criterion : Criterion) : Result :=
  let votes := panel.filterMap fun (name,rows) =>
    rows[criterion.key]?.map (name,·)
  ⟨criterion.key, criterion.classify req.policy.minVotes votes, votes⟩

/-- Validate the request and each response. Reject the entire batch for any
invalid response or repeated evaluator. Keep criteria in request order.
List votes and absent evaluators in policy order. -/
def evaluate : Except String Report :=
  match req.indexResponses batch with
  | .error message => .error message
  | .ok responses =>
    let panel := req.policy.evaluators.filterMap fun name => responses[name]?.map (name,·)
    let results := req.criteria.map (req.collect panel)
    let absent := req.policy.evaluators.filter (!responses.contains ·)
    .ok ⟨req.requestId,req.revision,req.artifact,Report.overall results,results,absent⟩

/-- A report has distinct respondents and one result per requested key in order.
Its verdict follows from its results. -/
theorem evaluate_spec {report : Report} (ok : req.evaluate batch = .ok report) :
    (batch.map Evidence.evaluator).Nodup ∧
    report.results.map Result.key = req.criteria.map Criterion.key ∧
    report.verdict = Report.overall report.results := by
  unfold evaluate at ok
  split at ok
  · contradiction
  · cases ok
    exact ⟨indexResponses_nodup (by assumption), by simp [List.map_map, Function.comp_def, collect], rfl⟩

end Request

end Gamelib.Evaluation
