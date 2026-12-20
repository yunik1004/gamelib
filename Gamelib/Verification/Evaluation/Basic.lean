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
def isBlank (s : String) : Bool :=
  s.toList.all fun c =>
    let n := c.toNat
    n ≤ 0x20 || (0x7f ≤ n && n ≤ 0xa0) || n == 0xad || n == 0x061c ||
    n == 0x115f || n == 0x1160 || n == 0x1680 || n == 0x180e ||
    (0x2000 ≤ n && n ≤ 0x200f) || (0x2028 ≤ n && n ≤ 0x202f) ||
    (0x205f ≤ n && n ≤ 0x206f) || n == 0x3000 || n == 0x3164 ||
    (0xfe00 ≤ n && n ≤ 0xfe0f) || n == 0xfeff || n == 0xffa0 ||
    (0xe0100 ≤ n && n ≤ 0xe01ef)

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

private def distinct (label : String) (items : List String) : Except String Unit := do
  if items.isEmpty then throw s!"empty {label} list"
  let mut seen : Std.HashSet String := ∅
  for item in items do
    if isBlank item then throw s!"blank {label}"
    if seen.contains item then throw s!"duplicate {label} '{item}'"
    seen := seen.insert item

/-- Require unique keys and evaluators, a feasible positive quorum and at
least one accepted and one rejected choice per question. -/
def Request.validate (req : Request) : Except String Unit := do
  if isBlank req.requestId then throw "blank request ID"
  if isBlank req.revision then throw "blank revision"
  if isBlank req.artifact then throw "blank artifact"
  distinct "evaluator" req.policy.evaluators
  if req.policy.minVotes == 0 || req.policy.minVotes > req.policy.evaluators.length then
    throw "quorum outside evaluator count"
  distinct "criterion" (req.criteria.map (·.key))
  for c in req.criteria do
    if isBlank c.question then throw s!"blank question for '{c.key}'"
    distinct s!"choice for '{c.key}'" c.choices
    distinct s!"accepted value for '{c.key}'" c.accepted
    for value in c.accepted do
      unless c.choices.contains value do throw s!"unknown accepted value '{value}' for '{c.key}'"
    if c.accepted.length == c.choices.length then throw s!"all choices pass for '{c.key}'"

/-- Validate the request and one response. Accept observations in any order.
Reject blank reasons and blank references for observed answers. Spaces,
directional controls and joiners alone count as blank. A caller with the artifact
can also check whether the reference occurs in it. -/
def Request.validateEvidence (req : Request) (ev : Evidence) : Except String Unit := do
  req.validate
  unless ev.requestId == req.requestId do throw "request ID mismatch"
  unless ev.revision == req.revision do throw "revision mismatch"
  unless ev.artifact == req.artifact do throw "artifact mismatch"
  unless req.policy.evaluators.contains ev.evaluator do throw s!"unknown evaluator '{ev.evaluator}'"
  distinct "observation" (ev.observations.map (·.key))
  for o in ev.observations do
    let some c := req.criteria.find? (·.key == o.key) | throw s!"unknown criterion '{o.key}'"
    if isBlank o.reason then throw s!"missing reason for '{o.key}'"
    match o.status with
    | .observed =>
      unless c.choices.contains o.value do throw s!"invalid choice for '{o.key}'"
      if isBlank o.reference then throw s!"missing reference for '{o.key}'"
    | .missing | .uncertain =>
      unless o.value.isEmpty do throw s!"unexpected value for '{o.key}'"
  for c in req.criteria do
    unless ev.observations.any (·.key == c.key) do throw s!"missing observation for '{c.key}'"

end Gamelib.Evaluation
