import Gamelib.Tactic.Brief
import Gamelib.Verification.Evaluation.Basic

/-! Convert manual checks in a design brief to questions about the written design.
The ratings predict an outcome. A manual check still needs its own evidence. -/

namespace Gamelib.DesignDoc
open Gamelib.Evaluation

/-- Keep each review in row and finding order. Pass the row key and the zero-based
review index within that row to `key`. Other findings do not affect the index.
Keep blank instructions and repeated keys so `Request.validate` can reject them. -/
def Brief.designReviews {K : Type} (rows : List (Brief K)) (key : K → Nat → String) :
    List Criterion :=
  rows.flatMap fun row =>
    let instructions := row.findings.filterMap fun
      | .review instruction => some instruction
      | _ => none
    instructions.mapIdx fun index instruction =>
      let question := if isBlank instruction then instruction else
        s!"Rate the likely outcome for row {row.title}. Predict the following scenario from the rules: {instruction}"
      Criterion.designReview (key row.key index) question

end Gamelib.DesignDoc

namespace Gamelib.Evaluation

/-- Specify the score or explain why the scene needs silence.
Use `unspecified` when the design has no direction for this scene. -/
inductive MusicChoice where
  | score (cue : String)
  | silence (reason : String)
  | unspecified
  deriving Repr, DecidableEq

/-- Describe one scene, the intended mood and the condition for changing the music. -/
structure MusicDirection where
  scene : String
  mood : String
  transition : String
  choice : MusicChoice
  deriving Repr, DecidableEq

/-- List missing fields in declaration order. This check cannot assess musical quality. -/
def MusicDirection.missingFields (music : MusicDirection) : List String :=
  let choice := match music.choice with
    | .score cue => ("cue",cue)
    | .silence reason => ("silence reason",reason)
    | .unspecified => ("score or intentional silence","")
  [("scene",music.scene),("mood",music.mood),("transition",music.transition),choice].filterMap
    fun (name,value) => if isBlank value then some name else none

/-- Ask an evaluator for a prediction or a fact. Keep executable tests and
lists of missing fields local. A structural check passes when its list is empty. -/
inductive ReviewKind where
  | prediction
  | fact (choices accepted : List String)
  | executable (passed : Bool)
  | structural (missingFields : List String)
  deriving Repr, DecidableEq

/-- Give each check a permanent key. Use a question for an external check
and a description for a local check. -/
structure Review where
  key : String
  instruction : String
  kind : ReviewKind
  deriving Repr, DecidableEq

/-- Keep input order within each list. Each local result retains its review key. -/
structure ReviewPlan where
  criteria : List Criterion
  executable : List (String × Bool)
  structural : List (String × List String)
  deriving Repr, DecidableEq

/-- Check only the local results. An empty list of local checks has no failures. -/
def ReviewPlan.localPassed (plan : ReviewPlan) : Bool :=
  plan.executable.all Prod.snd && plan.structural.all (·.2.isEmpty)

/-- Reject blank or duplicate keys across all checks. Require every saved key
to remain present. New checks and changes in order do not change other keys.
Send only the criteria to `Request.task` after you set the policy. -/
def Review.route (reviews : List Review) (required : List String := []) :
    Except String ReviewPlan := do
  let mut seen : Std.HashSet String := ∅
  let mut criteria := []
  let mut executable := []
  let mut structural := []
  for r in reviews do
    if isBlank r.key then throw "blank review key"
    if seen.contains r.key then throw s!"duplicate review '{r.key}'"
    seen := seen.insert r.key
    if isBlank r.instruction then throw s!"blank instruction for '{r.key}'"
    match r.kind with
    | .prediction =>
      criteria := Criterion.designReview r.key r.instruction :: criteria
    | .fact choices accepted =>
      let c : Criterion := ⟨r.key,r.instruction,choices,accepted⟩
      c.validate
      criteria := c :: criteria
    | .executable passed =>
      executable := (r.key,passed) :: executable
    | .structural missing =>
      if missing.any isBlank then throw s!"blank field name for '{r.key}'"
      structural := (r.key,missing) :: structural
  if let some (_,key) := firstDuplicateIndexed? required then
    throw s!"duplicate saved review '{key}'"
  for key in required do
    unless seen.contains key do throw s!"missing review '{key}'"
  return ⟨criteria.reverse,executable.reverse,structural.reverse⟩

end Gamelib.Evaluation
