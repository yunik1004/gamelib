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
and failed samples. Require distinct sample labels within each row.
By default, allow manual checks, options and conflicts. Set `requireSamplesOnly`
to reject those entries. Neither mode checks the meaning of a link. -/
def guardBrief [DecidableEq K] [ToString K] (keys : List K) (rows : List (Brief K))
    (requireSamplesOnly := false) : Elab.Command.CommandElabM Unit := do
  if keys.isEmpty then throwError "empty source brief"
  let env ← getEnv
  let mut seen := []
  let mut rest := rows
  for k in keys do
    let id := toString k
    if Text.isBlank id then throwError "blank source key"
    if seen.contains k then throwError "duplicate source key '{id}'"
    seen := k :: seen
    let row :: tail := rest | throwError "missing brief row '{id}'"
    rest := tail
    if row.key != k then throwError "expected brief row '{id}', got '{toString row.key}'"
    if Text.isBlank row.title then throwError "brief row '{id}' has no title"
    if row.links.isEmpty then throwError "brief row '{id}' has no links"
    for n in row.links do
      unless env.contains n do throwError "brief row '{id}' refers to unknown declaration '{n}'"
    if row.findings.isEmpty then throwError "brief row '{id}' has no findings"
    let mut samples : Std.HashSet String := ∅
    for f in row.findings do
      let label := match f with
        | .sample s _ | .review s | .option s | .conflict s => s
      if Text.isBlank label then throwError "brief row '{id}' has a blank finding"
      match f with
      | .sample _ true =>
        if samples.contains label then throwError "brief row '{id}' has duplicate sample labels"
        samples := samples.insert label
      | .sample _ false => throwError "brief row '{id}' failed sample '{label}'"
      | _ => if requireSamplesOnly then throwError "brief row '{id}' needs review: {label}"
  if let row :: _ := rest then throwError "unexpected brief row '{toString row.key}'"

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

/-- Run `guardBrief` against a saved baseline. Keep the same titles and all
required sample labels per key. Labels must be unique within a row. New
samples and manual findings can appear in any order. The check compares
labels only. It cannot detect a change to the expression behind a label. -/
def guardBriefRevision [DecidableEq K] [ToString K] (saved : List (Brief.Baseline K))
    (rows : List (Brief K)) : Elab.Command.CommandElabM Unit := do
  guardBrief (saved.map (·.key)) rows
  for old in saved, row in rows do
    let id := toString old.key
    if old.title != row.title then
      throwError "brief row '{id}' expected title '{old.title}', got '{row.title}'"
    let labels := row.sampleLabels
    if old.samples.eraseDups != old.samples then
      throwError "baseline row '{id}' has duplicate sample labels"
    for label in old.samples do
      unless labels.contains label do
        throwError "brief row '{id}' lost sample '{label}'"

end Gamelib.DesignDoc
