import Gamelib.Tactic.Brief.Aims
import Gamelib.Verification.Evaluation.Basic

/-! Convert manual checks and weak limits in a design brief to questions about the written design.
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

/-! ## Weak limits. Send only the few lines that a judgment needs, not the brief. -/

/-- One assumed or fitted limit for a review by evaluators. `context` tells what they must know about the game. Leave out names of
people and projects. `limit` states the limit in full if the label of the sample is too short. -/
structure Brief.LimitCase (K : Type) where
  key : K
  sample : String
  context : String
  limit : String := sample
  /-- Other limits for the same aim, in full. Without them an evaluator can miss that the design already covers a problem. -/
  related : List String := []
  /-- Wrong versions of the limit. An evaluator who accepts them does not read carefully. -/
  decoys : List String := []
  deriving Repr, DecidableEq

/-- What one evaluator call receives: the passage and the criterion. `source` and `decoy` stay local. -/
structure Brief.LimitQuestion (K : Type) where
  source : K × String
  decoy : Bool
  passage : String
  criterion : Criterion
  deriving Repr, DecidableEq

/-- The assumed, the advised and the fitted limits. A sample without any basis is not in the list. Write its basis first.
`guardBriefAims` keeps its row unconfirmed until then. -/
def Brief.weakLimits {K : Type} (rows : List (Brief K)) (aims : List (Aim K)) : List (K × String) :=
  (rows.zip aims).flatMap fun (row,aim) => (aim.doubts row "").filterMap fun
    | .assumed s | .advised s | .fitted s => some (row.key,s)
    | _ => none

def Brief.limitChoices : List String := ["fits","too loose","too strict","misses the aim"]

/-- Make one question for each weak limit and each decoy. Every weak limit needs a case or an entry in `skipped` with a reason. The order
depends only on the texts, so the place of a question does not show a decoy, and the keys are plain numbers. Rows and aims must have the same keys in
the same order, without repeats. Two equal passages are an error, because the answer to one of them would decide about the other. The passage holds the context, the aim, the related limits and the limit. It names neither the row nor the brief. -/
def Brief.limitQuestions {K : Type} [DecidableEq K] [ToString K] (rows : List (Brief K)) (aims : List (Aim K))
    (cases_ : List (LimitCase K)) (skipped : List (K × String × String) := []) : Except String (List (LimitQuestion K)) := do
  unless rows.map (·.key) == aims.map (·.key) do throw "rows and aims differ"
  unless (rows.map (·.key)).eraseDups.length == rows.length do throw "repeated row key"
  let weak := weakLimits rows aims
  let named := cases_.map (fun c => (c.key,c.sample)) ++ skipped.map fun s => (s.1,s.2.1)
  for (k,s) in weak do
    unless named.contains (k,s) do throw s!"weak limit '{s}' of row '{toString k}' has no case"
  for (k,s) in named do
    unless weak.contains (k,s) do throw s!"'{s}' is no weak limit of row '{toString k}'"
  unless named.eraseDups.length == named.length do throw "repeated limit"
  for (_,s,reason) in skipped do if Text.isBlank reason then throw s!"skipped limit '{s}' needs a reason"
  let mut out : List (LimitQuestion K) := []
  for c in cases_ do
    let some aim := aims.find? (·.key == c.key) | throw s!"no aim for row '{toString c.key}'"
    if (c.context :: c.limit :: c.related ++ c.decoys).any (Text.isBlank ·) then throw s!"blank text for '{c.sample}'"
    if c.decoys.contains c.limit then throw s!"a decoy of '{c.sample}' equals the limit"
    for (text,decoy) in (c.limit,false) :: c.decoys.map (·,true) do
      let others := if c.related.isEmpty then "" else s!"\nOther limits that the design meets: {" ".intercalate c.related}"
      let passage := s!"Game: {c.context}\nAim for the player: {aim.player}{others}\nLimit: {text}"
      out := out ++ [⟨(c.key,c.sample),decoy,passage,⟨"",
        "The limit is a number or a rule that the design must meet. Does it fit the aim for the player? Give your own judgment from the passage, " ++
        "even without playtest data. Explain what the player would notice. Do not claim that you ran a test or played the game. " ++
        "Use missing if the passage gives no basis for a judgment.",limitChoices,["fits"]⟩⟩]
  let passages := out.map (·.passage.trimAscii.toString)
  for p in passages.eraseDups do if 1 < passages.count p then throw s!"two questions have the same passage:\n{p}"
  let sorted := out.mergeSort fun a b => hash a.passage ≤ hash b.passage
  return sorted.mapIdx fun i q => {q with criterion := {q.criterion with key := s!"q{i+1}"}}

/-- Decoys that an evaluator accepted, by key. With such an entry, do not trust the other answers of this evaluator. `answers` lists the
chosen value for each key. Only an answer that names a fault catches a decoy. So a missing or an unknown answer counts as accepted. -/
def Brief.missedDecoys {K : Type} (questions : List (LimitQuestion K)) (answers : List (String × String)) : List String :=
  questions.filterMap fun q =>
    let caught := (answers.lookup q.criterion.key).any fun a => a != "fits" && limitChoices.contains a
    if q.decoy && !caught then some q.criterion.key else none

/-- Identify the exact text of a question. -/
def Brief.LimitQuestion.asked {K : Type} (q : LimitQuestion K) : String := toString (hash (q.passage ++ "\n" ++ q.criterion.question))

/-- The current texts for `Brief.standing`. A change of the aim, the limit, the context or the related limits changes the text. -/
def Brief.askedNow {K : Type} (questions : List (LimitQuestion K)) : List (K × String × String) :=
  (questions.filter (!·.decoy)).map fun q => (q.source.1,q.source.2,q.asked)

/-- Turn the answers of one evaluator into opinions. `answers` holds the key, the value and the reason of each answer. Refuse all of them if the
evaluator accepted a decoy, or if the questions hold no decoy. An unknown or repeated key and an unknown value are errors too.
A question without an answer or with a blank value gives no entry. Call this once, after the
evaluation, and write the result into the brief. A check that calls it again would connect old answers to the new text. -/
def Brief.opinions {K : Type} (questions : List (LimitQuestion K)) (evaluator date : String)
    (answers : List (String × String × String)) : Except String (List (K × String × Opinion)) := do
  unless questions.any (·.decoy) do throw "no decoy tests the evaluator"
  for (k,value,_) in answers do
    unless questions.any (·.criterion.key == k) do throw s!"answer for unknown question '{k}'"
    unless Text.isBlank value || limitChoices.contains value do throw s!"unknown value '{value}' for question '{k}'"
  unless (answers.map (·.1)).eraseDups.length == answers.length do throw "repeated answer"
  let missed := missedDecoys questions (answers.map fun a => (a.1,a.2.1))
  unless missed.isEmpty do throw s!"'{evaluator}' accepted the decoys {missed}"
  return (questions.filter (!·.decoy)).filterMap fun q => ((answers.lookup q.criterion.key).filter (!Text.isBlank ·.1)).map fun (value,reason) =>
    (q.source.1,q.source.2,⟨evaluator,date,q.asked,value,reason⟩)

/-- Add stored opinions to the aims, with one entry for each sample. Opinions that an aim already holds stay and do not repeat. An opinion for an
unknown row is an error. -/
def Brief.hear {K : Type} [BEq K] [ToString K] (aims : List (Aim K)) (heard : List (K × String × Opinion)) : Except String (List (Aim K)) := do
  for (k,s,_) in heard do unless aims.any (·.key == k) do throw s!"opinion on '{s}' names unknown row '{toString k}'"
  return aims.map fun a =>
    let mine := (heard.filter (·.1 == a.key)).map (·.2)
    let about (s : String) := ((mine.filter (·.1 == s)).map (·.2)).eraseDups
    let old := a.evidence.map fun
      | .opinion s l => .opinion s (l ++ (about s).filter (!l.contains ·))
      | e => e
    let fresh := (mine.map (·.1)).eraseDups.filter fun s => !a.evidence.any fun | .opinion t _ => s == t | _ => false
    {a with evidence := old ++ fresh.map fun s => .opinion s (about s)}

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
