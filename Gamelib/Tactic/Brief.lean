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

/-- Check a nonempty source list and its rows in the same order. Reject
duplicate keys, blank key text, blank findings or titles, missing declarations
and failed samples. One error lists the failed samples of all rows in row order. If the rows have another fault too,
the first such fault comes last. Require distinct sample labels within each row.
By default, allow manual checks, options and conflicts. Set `requireSamplesOnly`
to reject those entries. Neither mode checks the meaning of a link. -/
def guardBrief [DecidableEq K] [ToString K] (keys : List K) (rows : List (Brief K))
    (requireSamplesOnly := false) : Elab.Command.CommandElabM Unit := do
  let failed := rows.flatMap fun row => row.findings.filterMap fun
    | .sample label false => if Text.isBlank label then none else some s!"brief row '{row.key}' failed sample '{label}'"
    | _ => none
  match ← fault with
  | some text => throwError "{"\n".intercalate (failed ++ [text])}"
  | none => unless failed.isEmpty do throwError "{"\n".intercalate failed}"
where fault : Elab.Command.CommandElabM (Option String) := do
  if keys.isEmpty then return some s!"empty source brief"
  let env ← getEnv
  let mut seen := []
  let mut rest := rows
  for k in keys do
    let id := toString k
    if Text.isBlank id then return some s!"blank source key"
    if seen.contains k then return some s!"duplicate source key '{id}'"
    seen := k :: seen
    let row :: tail := rest | return some s!"missing brief row '{id}'"
    rest := tail
    if row.key != k then return some s!"expected brief row '{id}', got '{toString row.key}'"
    if Text.isBlank row.title then return some s!"brief row '{id}' has no title"
    if row.links.isEmpty then return some s!"brief row '{id}' has no links"
    for n in row.links do
      unless env.contains n do return some s!"brief row '{id}' refers to unknown declaration '{n}'"
    if row.findings.isEmpty then return some s!"brief row '{id}' has no findings"
    let mut samples : Std.HashSet String := ∅
    for f in row.findings do
      let label := match f with
        | .sample s _ | .review s | .option s | .conflict s => s
      if Text.isBlank label then return some s!"brief row '{id}' has a blank finding"
      match f with
      | .sample _ true =>
        if samples.contains label then return some s!"brief row '{id}' has duplicate sample labels"
        samples := samples.insert label
      | .sample _ false => pure ()
      | _ => if requireSamplesOnly then return some s!"brief row '{id}' needs review: {label}"
  if let row :: _ := rest then return some s!"unexpected brief row '{toString row.key}'"
  return none

/-- Record the source key, title and sample labels that a revision must keep. -/
structure Brief.Baseline (K : Type) where
  key : K
  title : String
  samples : List String
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Return sample labels in finding order. Include failed samples. -/
def Brief.sampleLabels (row : Brief K) : List String :=
  row.findings.filterMap fun
    | .sample label _ => some label
    | _ => none

/-- Capture a baseline after review. Store it separately from later revisions. -/
def Brief.baseline (row : Brief K) : Brief.Baseline K :=
  ⟨row.key, row.title, row.sampleLabels⟩

/-- Find rows without an executable check. A failed sample still counts as a check. -/
def Brief.unsampled (rows : List (Brief K)) : List K :=
  (rows.filter fun row => row.sampleLabels.isEmpty).map (·.key)

private def checkSavedRows [DecidableEq K] [ToString K] (saved : List (Brief.Baseline K))
    (rows : List (Brief K)) : Elab.Command.CommandElabM Unit := do
  let mut remaining := rows
  for old in saved do
    let id := toString old.key
    let row :: rest := remaining.dropWhile (·.key != old.key) |
      throwError "baseline row '{id}' is missing or out of order"
    remaining := rest
    if old.title != row.title then
      throwError "brief row '{id}' expected title '{old.title}', got '{row.title}'"
    let labels := row.sampleLabels
    if old.samples.eraseDups != old.samples then
      throwError "baseline row '{id}' has duplicate sample labels"
    for label in old.samples do
      unless labels.contains label do
        throwError "brief row '{id}' lost sample '{label}'"

/-- Run `guardBrief` against a saved baseline. Keep the same titles and all
required sample labels per key. Labels must be unique within a row. New
samples and manual findings can appear in any order. The check compares
labels only. It cannot detect a change to the expression behind a label. -/
def guardBriefRevision [DecidableEq K] [ToString K] (saved : List (Brief.Baseline K))
    (rows : List (Brief K)) : Elab.Command.CommandElabM Unit := do
  guardBrief (saved.map (·.key)) rows
  checkSavedRows saved rows

/-- Check the full new key list with `guardBrief`. Allow new rows before,
between or after the saved rows. Keep each saved key in its original relative
order with its title and sample labels. Supply a nonempty baseline and an
independent list of all expected keys. This check does not compare expressions,
links or review instructions across revisions. -/
def guardBriefExtension [DecidableEq K] [ToString K] (saved : List (Brief.Baseline K))
    (keys : List K) (rows : List (Brief K)) : Elab.Command.CommandElabM Unit := do
  if saved.isEmpty then throwError "empty brief baseline"
  guardBrief keys rows
  checkSavedRows saved rows

/-- Give the old and new sample labels in one row. State why the label changed. -/
structure Brief.Correction (K : Type) where
  key : K
  before : String
  after : String
  reason : String
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Apply explicit label changes to a saved baseline and check the extension.
Each change must replace one old label with a new label in the same row.
Reject blank reasons, repeated changes, merged labels and chains of changes.
This check does not verify the reason or compare the two expressions. -/
def guardBriefCorrections [DecidableEq K] [ToString K] (saved : List (Brief.Baseline K))
    (changes : List (Brief.Correction K)) (keys : List K) (rows : List (Brief K)) :
    Elab.Command.CommandElabM Unit := do
  let mut revised := saved
  for change in changes do
    let id := toString change.key
    if Text.isBlank change.reason || Text.isBlank change.before || Text.isBlank change.after then
      throwError "brief row '{id}' has a blank correction field"
    let some old := saved.find? (·.key == change.key) |
      throwError "unknown baseline row '{id}'"
    if old.samples.eraseDups != old.samples then
      throwError "baseline row '{id}' has duplicate sample labels"
    unless old.samples.contains change.before && !old.samples.contains change.after do
      throwError "brief row '{id}' needs an old label and a new label"
    if rows.any fun row => row.key == change.key && row.sampleLabels.contains change.before then
      throwError "brief row '{id}' still has sample '{change.before}'"
    let next := revised.map fun row =>
      if row.key != change.key then row
      else { row with samples := row.samples.replace change.before change.after }
    if next == revised then throwError "repeated correction in brief row '{id}'"
    revised := next
  guardBriefExtension revised keys rows

end Gamelib.DesignDoc
