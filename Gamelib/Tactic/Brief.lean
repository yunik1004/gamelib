import Gamelib.Core.Blank
import Lean.Elab.Command
import Lean.Data.Json

/-! Link each item in a source brief to Lean declarations. List decisions and
manual checks separately from the results of executable checks. -/

namespace Gamelib.DesignDoc
open Lean

/-- A sample checks one Boolean expression. The other entries document a
manual check, an alternative or a conflict in the source. -/
inductive Finding where
  | sample (label : String) (passed : Bool)
  | review (instruction : String)
  | option (choice : String)
  | conflict (description : String)
  deriving Repr, DecidableEq, ToJson

/-- Use one row per source key. A row can link to several declarations
and include several kinds of findings. -/
structure Brief (K : Type) where
  key : K
  title : String
  links : List Name
  findings : List Finding
  deriving Repr, DecidableEq, ToJson

variable {K : Type}

/-- Keep all findings except successful samples. Preserve row and finding
order. A decision or a manual check stays visible even if a sample passes. -/
def Brief.outstanding (rows : List (Brief K)) : List (K × Finding) :=
  rows.flatMap fun row => row.findings.filterMap fun f =>
    match f with
    | .sample _ true => none
    | _ => some (row.key,f)

/-- Stop with all problems of a check, one on each line. Do nothing if there is none. -/
def throwIssues (issues : List String) : Elab.Command.CommandElabM Unit :=
  unless issues.isEmpty do throwError "{"\n".intercalate issues}"

/-- Run several checks and stop with the problems of all of them. Without it, the first check that fails hides the others, and each repair needs a new run. Example:
`Brief.together [guardBrief keys rows,guardBriefTopics rows topics keysOfTopics]`. -/
def Brief.together (checks : List (Elab.Command.CommandElabM Unit)) : Elab.Command.CommandElabM Unit := do
  let mut found : Array MessageData := #[]
  for check in checks do
    try check catch e =>
      if e.isRuntime || e.isInterrupt then throw e
      found := found.push e.toMessageData
  unless found.isEmpty do throwError MessageData.joinSep found.toList "\n"

/-- The full label for a short one: `Practiced players win…` stands for the only label with this beginning. End the short label with `…`. Without this sign, with no such label or with
several of them, the text stays as it is. So a changed limit at the end of a label needs a change in one place. -/
def Brief.fullLabel (labels : List String) (s : String) : String :=
  if !s.endsWith "…" then s else
  match labels.eraseDups.filter (·.startsWith (s.dropEnd 1).toString) with | [l] => l | _ => s

/-- The entries that a list has more than once, each of them once. -/
private def repeated {A : Type} [BEq A] (l : List A) : List A := l.eraseDups.filter (1 < l.count ·)

/-- Return the sample labels in the order of the findings. Include failed samples. -/
def Brief.sampleLabels (row : Brief K) : List String :=
  row.findings.filterMap fun
    | .sample label _ => some label
    | _ => none

/-- The problems of one row: blank text, missing links or findings, unknown declarations, repeated labels and failed samples. -/
private def rowIssues [ToString K] (known : Name → Bool) (requireSamplesOnly : Bool) (row : Brief K) : List String :=
  let text := (if Text.isBlank row.title then ["has no title"] else []) ++
    (if row.links.isEmpty then ["has no links"] else []) ++
    (row.links.filter (!known ·)).map (s!"refers to unknown declaration '{·}'") ++
    (if row.findings.isEmpty then ["has no findings"] else []) ++
    ((repeated row.sampleLabels).filter (!Text.isBlank ·)).map (s!"repeats sample '{·}'") ++
    row.findings.filterMap fun f =>
      let label := match f with | .sample s _ | .review s | .option s | .conflict s => s
      if Text.isBlank label then some "has a blank finding" else match f with
      | .sample _ true => none
      | .sample _ false => some s!"failed sample '{label}'"
      | _ => if requireSamplesOnly then some s!"needs review: {label}" else none
  text.map (s!"row '{row.key}' {·}")

/-- List the problems of a brief. `keys` gives the keys of the source in their order. The problems of the keys come first, then those of each row. -/
def Brief.issues [DecidableEq K] [ToString K] (known : Name → Bool) (keys : List K) (rows : List (Brief K))
    (requireSamplesOnly := false) : List String :=
  let found := rows.map (·.key)
  let order := (if keys.isEmpty then ["the source has no keys"] else []) ++
    (if keys.any fun k => Text.isBlank (toString k) then ["a source key is blank"] else []) ++
    (repeated keys).map (s!"source key '{·}' is repeated") ++
    (keys.filter (!found.contains ·)).map (s!"row '{·}' is missing") ++
    (found.filter (!keys.contains ·)).map (s!"row '{·}' has no source key") ++
    (repeated found).map (s!"row '{·}' is repeated")
  let order := if order.isEmpty && found != keys then ["the rows do not follow the order of the source keys"] else order
  order ++ rows.flatMap (rowIssues known requireSamplesOnly)

/-- Check that a brief has one row for each source key in the same order. Reject blank or repeated keys, blank titles or findings,
rows without links or findings, unknown declarations, repeated sample labels within a row and failed samples. One error lists all problems. `Brief.draft` shows the values of a failed sample.
By default, allow manual checks, options and conflicts. Set `requireSamplesOnly`
to reject those entries. Neither mode checks the meaning of a link. -/
def guardBrief [DecidableEq K] [ToString K] (keys : List K) (rows : List (Brief K))
    (requireSamplesOnly := false) : Elab.Command.CommandElabM Unit := do
  throwIssues (Brief.issues (← getEnv).contains keys rows requireSamplesOnly)

/-- Record the source key, title and sample labels that a revision must keep. -/
structure Brief.Baseline (K : Type) where
  key : K
  title : String
  samples : List String
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Capture a baseline after review. Store it separately from later revisions. -/
def Brief.baseline (row : Brief K) : Brief.Baseline K :=
  ⟨row.key, row.title, row.sampleLabels⟩

/-- Find rows without an executable check. A failed sample still counts as a check. -/
def Brief.unsampled (rows : List (Brief K)) : List K :=
  (rows.filter fun row => row.sampleLabels.isEmpty).map (·.key)

/-- Give the old and new sample labels in one row. State why the label changed. -/
structure Brief.Correction (K : Type) where
  key : K
  before : String
  after : String
  reason : String
  deriving Repr, DecidableEq, ToJson, FromJson

/-- List what a revision lost against its baseline. Each correction replaces one label of the baseline. -/
def Brief.revisionIssues [DecidableEq K] [ToString K] (saved : List (Baseline K)) (rows : List (Brief K))
    (changes : List (Correction K) := []) : List String :=
  let old := saved.map (·.key)
  let kept := (rows.map (·.key)).filter old.contains
  let order := (if saved.isEmpty then ["the baseline has no rows"] else []) ++
    (old.filter (!kept.contains ·)).map (s!"row '{·}' of the baseline is missing") ++
    (repeated old).map (s!"row '{·}' of the baseline is repeated")
  (if order.isEmpty && kept != old then ["the rows do not follow the order of the baseline"] else order) ++
  (changes.flatMap fun c =>
    (if [c.before,c.after,c.reason].any Text.isBlank then [s!"the correction of row '{c.key}' has a blank field"] else []) ++
    match saved.find? (·.key == c.key) with
    | none => [s!"the correction of row '{c.key}' has no row in the baseline"]
    | some b => if b.samples.contains c.before && !b.samples.contains c.after then []
        else [s!"the correction of row '{c.key}' needs an old label and a new label"]) ++
  ((repeated (changes.map fun c => (c.key,c.before))).map fun (k,s) => s!"row '{k}' has two corrections of sample '{s}'") ++
  saved.flatMap fun b =>
    let labels := b.samples.map fun s => ((changes.find? fun c => c.key == b.key && c.before == s).map (·.after)).getD s
    (repeated labels).map (s!"the baseline of row '{b.key}' repeats sample '{·}'") ++
    match rows.find? (·.key == b.key) with
    | none => []
    | some row => (if row.title == b.title then [] else [s!"row '{b.key}' expected title '{b.title}', got '{row.title}'"]) ++
        (labels.filter (!row.sampleLabels.contains ·)).map (s!"row '{b.key}' lost sample '{·}'") ++
        ((b.samples.filter fun s => !labels.contains s && row.sampleLabels.contains s).map (s!"row '{b.key}' still has sample '{·}'"))

/-- Check a brief with `guardBrief` and against a saved baseline. Each saved row keeps its title, its sample labels and its
place among the other saved rows. New samples and manual findings can appear in any order.
For new rows, give all expected keys in `keys`. The new rows can stand before, between or after the saved ones.
For a new label, give the change and its reason in `changes`. Each change replaces one label of the baseline in the same row.
The check compares labels only. It cannot see a change of the expression behind a label or judge a reason. -/
def guardBriefRevision [DecidableEq K] [ToString K] (saved : List (Brief.Baseline K)) (rows : List (Brief K))
    (keys : List K := saved.map (·.key)) (changes : List (Brief.Correction K) := []) : Elab.Command.CommandElabM Unit := do
  throwIssues (Brief.issues (← getEnv).contains keys rows ++ Brief.revisionIssues saved rows changes)

end Gamelib.DesignDoc
