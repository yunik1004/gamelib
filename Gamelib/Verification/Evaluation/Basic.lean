import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Blank
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-! Describe an observation task without selecting an evaluator or running a service. -/

namespace Gamelib.Evaluation

/-- Ask one question about an artifact. Keep the accepted answers private
when a provider observes the artifact. Match answer strings exactly. -/
structure Criterion where
  key : String
  question : String
  choices : List String
  accepted : List String
  deriving Repr, DecidableEq

/-- Each evaluator ID can vote once per criterion. The order fixes the
order of votes in the report. A quorum counts observations only. -/
structure Policy where
  evaluators : List String
  minVotes : Nat
  deriving Repr, DecidableEq

/-- Use a fresh revision when the input, criteria or policy changes.
The artifact field identifies the subject of the observations. -/
structure Request where
  requestId : String
  revision : String
  artifact : String
  criteria : List Criterion
  policy : Policy
  deriving Repr, DecidableEq

/-- A missing input differs from an input that permits no clear answer. -/
inductive Status where
  | observed
  | missing
  | uncertain
  deriving Repr, DecidableEq

/-- An observed answer names a choice and cites a passage or location.
Other statuses use an empty value. Every observation needs a reason. -/
structure Observation where
  key : String
  status : Status
  value : String
  reason : String
  reference : String
  deriving Repr, DecidableEq

/-- One response from one evaluator. An explicit missing or uncertain
observation keeps the response complete without inventing an answer. -/
structure Evidence where
  requestId : String
  revision : String
  artifact : String
  evaluator : String
  observations : List Observation
  deriving Repr, DecidableEq

/-- The policy decides how the observations compare with the requirements.
A pass does not establish that the observations are accurate. -/
inductive Verdict where
  | passed
  | failed
  | missingEvidence
  | inconclusive
  deriving Repr, DecidableEq

/-- Keep the evaluator ID and all submitted observations for this key. -/
structure Result where
  key : String
  verdict : Verdict
  votes : List (String × Observation)
  deriving Repr, DecidableEq

/-- List the criterion results and evaluators that supplied no response. -/
structure Report where
  requestId : String
  revision : String
  artifact : String
  verdict : Verdict
  results : List Result
  absent : List String
  deriving Repr, DecidableEq

/-- Return true for empty text or text that contains only spaces, controls,
selected invisible formatting marks or Hangul fillers. Keep all marks in nonblank text. -/
abbrev isBlank := Gamelib.Text.isBlank

/-- Ask for a prediction from a written design. Only a favorable rating
meets this criterion. A rating gives no evidence of actual player behavior. -/
def Criterion.designReview (key question : String) : Criterion where
  key := key
  question := if isBlank question then question else
    "Predict the experience from the written design. " ++
    "Give your own rating, even without playtest data. " ++
    "Explain how a specific design choice affects the experience. " ++
    "Do not claim that you ran a test, played the game or heard the audio. " ++
    "Use missing if the design gives no basis for a prediction. " ++ question
  choices := ["favorable", "mixed", "unfavorable"]
  accepted := ["favorable"]

private def distinct (label : String) (items : List String) : Except String (Std.HashSet String) := do
  if items.isEmpty then throw s!"empty {label} list"
  let mut seen : Std.HashSet String := ∅
  for item in items do
    if isBlank item then throw s!"blank {label}"
    if seen.contains item then throw s!"duplicate {label} '{item}'"
    seen := seen.insert item
  return seen

private def Criterion.checkedChoices (c : Criterion) : Except String (Std.HashSet String) := do
  if isBlank c.question then throw s!"blank question for '{c.key}'"
  let choices ← distinct s!"choice for '{c.key}'" c.choices
  discard <| distinct s!"accepted value for '{c.key}'" c.accepted
  for value in c.accepted do
    unless choices.contains value do throw s!"unknown accepted value '{value}' for '{c.key}'"
  if c.accepted.length == c.choices.length then throw s!"all choices pass for '{c.key}'"
  return choices

/-- Check a single key, question, choice list and set of accepted values. -/
def Criterion.validate (c : Criterion) : Except String Unit := do
  if isBlank c.key then throw "blank criterion"
  discard c.checkedChoices

private structure RequestIndex where
  evaluators : Std.HashSet String
  choices : Std.HashMap String (Std.HashSet String)

private def Request.checkedIndex (req : Request) : Except String RequestIndex := do
  if isBlank req.requestId then throw "blank request ID"
  if isBlank req.revision then throw "blank revision"
  if isBlank req.artifact then throw "blank artifact"
  let evaluators ← distinct "evaluator" req.policy.evaluators
  if req.policy.minVotes == 0 || req.policy.minVotes > evaluators.size then
    throw "quorum outside evaluator count"
  discard <| distinct "criterion" (req.criteria.map (·.key))
  let mut choices := ∅
  for c in req.criteria do
    choices := Std.HashMap.insert choices c.key (← c.checkedChoices)
  return ⟨evaluators,choices⟩

/-- Require unique keys and evaluators, a feasible positive quorum and at
least one accepted and one rejected choice per question. -/
def Request.validate (req : Request) : Except String Unit := discard req.checkedIndex

private def Request.checkedResponse (req : Request) (index : RequestIndex) (ev : Evidence) :
    Except String (Std.HashMap String Observation) := do
  unless ev.requestId == req.requestId do throw "request ID mismatch"
  unless ev.revision == req.revision do throw "revision mismatch"
  unless ev.artifact == req.artifact do throw "artifact mismatch"
  unless index.evaluators.contains ev.evaluator do throw s!"unknown evaluator '{ev.evaluator}'"
  discard <| distinct "observation" (ev.observations.map (·.key))
  let mut rows : Std.HashMap String Observation := ∅
  for o in ev.observations do
    let some choices := index.choices[o.key]? | throw s!"unknown criterion '{o.key}'"
    if isBlank o.reason then throw s!"missing reason for '{o.key}'"
    match o.status with
    | .observed =>
      unless choices.contains o.value do throw s!"invalid choice for '{o.key}'"
      if isBlank o.reference then throw s!"missing reference for '{o.key}'"
    | .missing | .uncertain =>
      unless o.value.isEmpty do throw s!"unexpected value for '{o.key}'"
    rows := rows.insert o.key o
  for c in req.criteria do
    unless rows.contains c.key do throw s!"missing observation for '{c.key}'"
  return rows

/-- Validate the request and one response. Accept observations in any order.
Reject blank reasons and blank references for observed answers. Spaces,
directional controls and joiners alone count as blank. A caller with the artifact
can also check whether the reference occurs in it. -/
def Request.validateEvidence (req : Request) (ev : Evidence) : Except String Unit := do
  discard <| req.checkedResponse (← req.checkedIndex) ev

private def Request.checkedResponses (req : Request) (batch : List Evidence) :
    Except String (Std.HashMap String (Std.HashMap String Observation)) := do
  let index ← req.checkedIndex
  let mut responses := ∅
  for ev in batch do
    responses := Std.HashMap.insert responses ev.evaluator (← req.checkedResponse index ev)
  return responses

/-- Validate the request once and check responses in input order. Reject repeated
evaluator IDs after checking every response. Index votes by evaluator and key. -/
def Request.indexResponses (req : Request) (batch : List Evidence) :
    Except String (Std.HashMap String (Std.HashMap String Observation)) :=
  match req.checkedResponses batch with
  | .error message => .error message
  | .ok responses =>
    if nodupIndexed (batch.map Evidence.evaluator) then .ok responses
    else .error "duplicate evaluator"

theorem Request.indexResponses_nodup {req : Request} {batch : List Evidence} {responses}
    (ok : req.indexResponses batch = .ok responses) : (batch.map Evidence.evaluator).Nodup := by
  unfold indexResponses at ok
  split at ok
  · contradiction
  split at ok
  · exact (nodupIndexed_iff _).mp (by assumption)
  · contradiction

end Gamelib.Evaluation
