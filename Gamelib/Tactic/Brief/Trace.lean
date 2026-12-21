import Gamelib.Tactic.Brief
import Gamelib.Tactic.Capture

/-! Track a brief and the local declarations it mentions across edits. -/

namespace Gamelib.DesignDoc
open Lean

/-- A brief snapshot needs a named definition with an explicit list type. -/
inductive Brief.SnapshotError where
  | invalidRoot (name : Name)
  | capture (issue : CaptureError)
  deriving Repr, DecidableEq

private def snapshotLinks (env : Environment) (scopes : List Name) (root : Name)
    (budget : Nat) (links : List Name) (key : Option Expr) :
    Except Brief.SnapshotError (List Source) := do
  let some info := env.find? root | throw (.capture (.unknown root))
  let .defnInfo decl := info | throw (.invalidRoot root)
  unless decl.type.isAppOfArity ``List 1 && decl.type.appArg!.isAppOfArity ``Brief 1 &&
      key.all (· == decl.type.appArg!.appArg!) do
    throw (.invalidRoot root)
  let localLinks := links.filter fun n =>
    scopes.any (·.isPrefixOf (privateToUserName n))
  let sources ← (capture env scopes (root :: localLinks) budget).mapError Brief.SnapshotError.capture
  return sources.mergeSort fun a b => a.key ≤ b.key

private def briefLinks {K : Type} (rows : List (Brief K)) : List Name :=
  rows.flatMap (·.links)

/-- Capture the brief definition, its dependencies and local links in the supplied rows.
The root must declare `List (Brief K)` with the exact key type from `Lean.toTypeExpr K`.
The check does not unfold aliases or compare row values. Use `Brief.snapshotOf` to
obtain the rows from the root or to use a key type without a `Lean.ToExpr` instance. -/
def Brief.snapshot {K : Type} [ToExpr K] (rows : List (Brief K)) (env : Environment)
    (scopes : List Name) (root : Name) (budget : Nat := 10000) :
    Except SnapshotError (List Source) :=
  snapshotLinks env scopes root budget (briefLinks rows) (some (toTypeExpr K))

/-- Links from the named brief. Let Lean supply this argument to `Brief.snapshotOf`. -/
structure Brief.Root (name : Name) where
  private mk ::
  links : List Name

open Lean.Elab.Tactic in
/-- Resolve the root argument of `Brief.snapshotOf` from its quoted definition name. -/
def Brief.Root.resolve : TacticM Unit := do
  let target ← getMainTarget
  unless target.isAppOfArity ``Brief.Root 1 do throwError "Expected a brief root"
  let term := target.appArg!
  let some name := term.name? | throwError "Supply the quoted name of a brief definition"
  let links ← Meta.mkAppM ``briefLinks #[← mkConstWithLevelParams name]
  closeMainGoal `snapshotOf (mkApp2 (mkConst ``Brief.Root.mk) term links)

/-- Capture the definition and local links from one quoted name. Supply a closed
definition with an explicit `List (Brief K)` type. Lean resolves the name during elaboration.
Pass the current environment. The snapshot reads the links from the named definition.
Keep the toolchain and scopes fixed. A change calls for review. It does not establish
that a rule became weaker. External links stay outside the snapshot. -/
def Brief.snapshotOf (env : Environment) (scopes : List Name) (root : Name)
    (budget : Nat := 10000) (source : Root root := by run_tac Gamelib.DesignDoc.Brief.Root.resolve) :
    Except SnapshotError (List Source) :=
  snapshotLinks env scopes root budget source.links none

/-- The first invalid source or citation in input order. -/
inductive Brief.CitationError (K S : Type) where
  | duplicateSource (source : S)
  | duplicateRow (key : K)
  | missingRow (key : K)
  | wrongRow (expected actual : K)
  | extraRow (key : K)
  | empty (key : K)
  | unknown (key : K) (source : S)
  | repeated (key : K) (source : S)
  deriving Repr, DecidableEq

/-- Check one nonempty citation list per row, in brief order. A source
can support several rows. Return uncited sources in catalog order.
The catalog and row keys must each be unique. The check verifies IDs
only. It cannot establish that a source supports a claim. -/
def Brief.auditCitations {S : Type} [DecidableEq K] [Hashable K] [DecidableEq S] [Hashable S]
    (rows : List (Brief K)) (catalog : List S) (citations : List (K × List S)) :
    Except (CitationError K S) (List S) := do
  let mut known : Std.HashSet S := ∅
  for source in catalog do
    if known.contains source then throw (.duplicateSource source)
    known := known.insert source
  let mut used : Std.HashSet S := ∅
  let mut keys : Std.HashSet K := ∅
  let mut rest := citations
  for row in rows do
    if keys.contains row.key then throw (.duplicateRow row.key)
    keys := keys.insert row.key
    let (k,refs) :: tail := rest | throw (.missingRow row.key)
    rest := tail
    if row.key != k then throw (.wrongRow row.key k)
    if refs.isEmpty then throw (.empty k)
    let mut seen : Std.HashSet S := ∅
    for source in refs do
      unless known.contains source do throw (.unknown k source)
      if seen.contains source then throw (.repeated k source)
      seen := seen.insert source
      used := used.insert source
  if let (k,_) :: _ := rest then throw (.extraRow k)
  return catalog.filter (!used.contains ·)

/-- One entry per topic. An empty key list indicates a missing topic.
Keep failed samples, reviews, options and conflicts in finding order. -/
structure Brief.TopicReport (K T : Type) where
  topic : T
  keys : List K
  unsampled : List K
  outstanding : List (K × Finding)
  deriving Repr, DecidableEq, ToJson

/-- Group rows by topics from an independent checklist. Assign at least one
topic to each row in brief order. Use the same validation as `auditCitations`,
with topics as source IDs. Return topics in checklist order and keys in brief
order. The check cannot tell whether a sample tests the assigned topic. -/
def Brief.auditTopics {T : Type} [DecidableEq K] [Hashable K] [DecidableEq T] [Hashable T]
    (rows : List (Brief K)) (topics : List T) (assignments : List (K × List T)) :
    Except (CitationError K T) (List (TopicReport K T)) := do
  let _ ← auditCitations rows topics assignments
  let mut groups : Std.HashMap T (List (Brief K)) := ∅
  for row in rows, (_, tags) in assignments do
    for tag in tags do
      groups := groups.insert tag (row :: groups.getD tag [])
  return topics.map fun topic =>
    let group := (groups.getD topic []).reverse
    ⟨topic, group.map (·.key), Brief.unsampled group, Brief.outstanding group⟩

/-- Separate a source statement from a modeling assumption or an open question.
Use a page, section or time range to locate the statement. -/
inductive Brief.Note (S : Type) where
  | reported (source : S) (locator statement : String)
  | assumed (statement : String)
  | unknown (question : String)
  /-- Name the sources in conflict. Leave the local decision empty until you choose a rule. -/
  | dispute (first second : S) (issue : String) (decision : Option String)
  /-- Record a disagreement between two statements in one source. -/
  | disputeWithin (source : S) (issue : String) (decision : Option String)
  deriving Repr, DecidableEq, ToJson

/-- Return row keys in input order when the row has at least one report and
every report matches the supplied source and locator predicate. Ignore other
notes. Run `auditNotes` first to check row keys and source IDs. This filter
does not read the statements or decide whether they support the sample. -/
def Brief.rowsCitingOnly {S : Type} (notes : List (K × List (Note S)))
    (accept : S → String → Bool) : List K :=
  notes.filterMap fun (key, entries) => Id.run do
    let mut found := false
    for entry in entries do
      if let .reported source locator _ := entry then
        unless accept source locator do return none
        found := true
    return if found then some key else none

/-- Find the rows that report a statement at each requested source and locator.
Match both fields exactly. Keep request order and repeats. Each row contributes
once per location, in note-list order. A missing location has an empty row list.
Run `auditNotes` first to check the catalog, row keys and statements.
This lookup does not check the meaning of the statement or sample results. -/
def Brief.rowsByLocation {S : Type} [DecidableEq S] [Hashable S]
    (notes : List (K × List (Note S))) (locations : List (S × String)) :
    List ((S × String) × List K) := Id.run do
  let mut index : Std.HashMap (S × String) (List K) := ∅
  for loc in locations do index := index.insert loc []
  for (key, entries) in notes.reverse do
    let mut seen : Std.HashSet (S × String) := ∅
    for entry in entries do
      let .reported source locator _ := entry | continue
      let loc := (source, locator)
      if seen.contains loc then continue
      let some keys := index[loc]? | continue
      seen := seen.insert loc
      index := index.insert loc (key :: keys)
  return locations.map fun loc => (loc, index.getD loc [])

/-- Find rows that cite every key in each nonempty group. Use `identify` to
map a report's source and locator to a key, or return `none` to skip it.
Keep group order, repeated groups and row order. A repeated key needs only
one report. An empty group matches no rows. Run `auditNotes` first.
Co-occurrence does not establish that a sample tests the interaction. -/
def Brief.rowsByReportGroup {S A : Type} [DecidableEq A] [Hashable A]
    (notes : List (K × List (Note S))) (identify : S → String → Option A)
    (groups : List (List A)) : List (List K) := Id.run do
  let mut index : Std.HashMap A (List (K × Std.HashSet A)) := ∅
  for group in groups do
    if let first :: _ := group then index := index.insert first []
  if index.isEmpty then return groups.map fun _ => []
  for (row,entries) in notes.reverse do
    let mut keys : Std.HashSet A := ∅
    for entry in entries do
      let .reported source locator _ := entry | continue
      if let some key := identify source locator then keys := keys.insert key
    for first in keys do
      if let some hits := index[first]? then
        index := index.insert first ((row,keys) :: hits)
  return groups.map fun
    | [] => []
    | first :: rest => (index.getD first []).filterMap fun (row,keys) =>
      if rest.all keys.contains then some row else none

/-- Return each required row, source and locator that has no matching report.
Keep input order and repeats. One report satisfies all identical requests.
Run `auditNotes` first. The check ignores statement text and extra reports. -/
def Brief.missingReports {S : Type} [DecidableEq K] [Hashable K] [DecidableEq S] [Hashable S]
    (notes : List (K × List (Note S))) (required : List (K × S × String)) :
    List (K × S × String) := Id.run do
  let mut missing := Std.HashSet.ofList required
  for (key, entries) in notes do
    if missing.isEmpty then return []
    for entry in entries do
      if let .reported source locator _ := entry then
        missing := missing.erase (key, source, locator)
  return required.filter missing.contains

/-- Find reports from one source whose row and locator are absent from the
allowed list. Keep note order and repeats. Ignore other sources and note kinds.
Run `auditNotes` first. Use `missingReports` to check required citations.
Neither check compares statement text. -/
def Brief.unexpectedReports {S : Type} [DecidableEq K] [Hashable K] [DecidableEq S]
    (notes : List (K × List (Note S))) (source : S) (allowed : List (K × String)) :
    List (K × String) := Id.run do
  let known := Std.HashSet.ofList allowed
  let mut extra := #[]
  for (key, entries) in notes do
    for entry in entries do
      if let .reported id locator _ := entry then
        if id = source ∧ ¬known.contains (key, locator) then
          extra := extra.push (key, locator)
  return extra.toList

/-- For each pair of locations, check every row that cites the first location.
Return a missing report for the second location on each such row that lacks it.
Keep pair order, repeated pairs and row order. An uncited first location adds
no requirement. Use `rowsByLocation` to check that location separately.
Run `auditNotes` first. This check compares locations only. -/
def Brief.missingRelatedReports {S : Type} [DecidableEq K] [Hashable K]
    [DecidableEq S] [Hashable S] (notes : List (K × List (Note S)))
    (pairs : List ((S × String) × (S × String))) : List (K × S × String) :=
  let rows := rowsByLocation notes (pairs.map Prod.fst)
  let required := rows.zipWith (fun (_, keys) (_, target) => keys.map (·, target)) pairs
  missingReports notes required.flatten

/-- Require a citation to each first location and its companion on the same row.
Return `(none, pair)` if no row cites the first location. Otherwise, return
`(some key, pair)` for each row that cites only the first location of the pair.
Keep pair order, repeats and row order. Extra citations to the second location
do not add requirements. Run `auditNotes` first. This checks locations only. -/
def Brief.missingCitationPairs {S : Type} [DecidableEq K] [Hashable K]
    [DecidableEq S] [Hashable S] (notes : List (K × List (Note S)))
    (pairs : List ((S × String) × (S × String))) :
    List (Option K × (S × String) × (S × String)) := Id.run do
  let rows := rowsByLocation notes (pairs.map Prod.fst)
  let mut cited : Std.HashSet (K × S × String) := ∅
  for (key, entries) in notes do
    for entry in entries do
      if let .reported source locator _ := entry then
        cited := cited.insert (key, source, locator)
  let mut gaps := #[]
  for (_, keys) in rows, pair in pairs do
    if keys.isEmpty then gaps := gaps.push (none, pair)
    for key in keys do
      unless cited.contains (key, pair.2) do
        gaps := gaps.push (some key, pair)
  return gaps.toList

/-- List open questions and disputes without a local decision. Preserve row and note order.
Run `auditNotes` first to reject malformed entries. -/
def Brief.openNotes {S : Type} (notes : List (K × List (Note S))) : List (K × Note S) :=
  notes.flatMap fun (k, entries) => entries.filterMap fun entry =>
    match entry with
    | .unknown _ | .dispute _ _ _ none | .disputeWithin _ _ none => some (k,entry)
    | _ => none

/-- Return each row key with a conflict finding or a dispute without a decision.
Run `auditNotes` first to check row keys. Keep brief order. Multiple conflicts
on one row give one key. A decision closes only its own dispute. -/
def Brief.conflictKeys {S : Type} [DecidableEq K] [Hashable K]
    (rows : List (Brief K)) (notes : List (K × List (Note S))) : List K := Id.run do
  let mut disputed : Std.HashSet K := ∅
  for (key,entries) in notes do
    if entries.any fun
      | .dispute _ _ _ none | .disputeWithin _ _ none => true
      | _ => false
    then disputed := disputed.insert key
  return rows.filterMap fun row =>
    if disputed.contains row.key || row.findings.any (fun
      | .conflict _ => true
      | _ => false) then some row.key else none

/-- Note indices start at zero within a row. -/
inductive Brief.NoteError (K S : Type) where
  | blankSource (source : S)
  | blankLocator (key : K) (index : Nat)
  | blankText (key : K) (index : Nat)
  | sameSource (key : K) (index : Nat)
  | missingStatement (key : K) (index : Nat) (source : S)
  | missingAlternative (key : K) (index : Nat) (source : S)
  | citation (issue : CitationError K S)
  deriving Repr, DecidableEq

/-- Check the source catalog and the notes for each row in brief order.
Each row needs a reported statement. Several statements can cite one source.
For a dispute across sources, include a statement from each source in the row.
For a dispute within a source, include two statements that differ after ASCII trimming.
Assumptions and questions do not count as evidence. Return unused source IDs
in catalog order. This check does not read the sources or verify the claims. -/
def Brief.auditNotes {S : Type} [DecidableEq K] [Hashable K] [DecidableEq S] [Hashable S]
    (rows : List (Brief K)) (catalog : List (S × String)) (notes : List (K × List (Note S))) :
    Except (NoteError K S) (List S) := do
  for (id, location) in catalog do
    if Text.isBlank location then throw (.blankSource id)
  let citations ← notes.mapM fun (key, entries) => do
    let mut refs : Array S := #[]
    let mut first : Std.HashMap S String := ∅
    let mut alternatives : Std.HashSet S := ∅
    for entry in entries, i in [:entries.length] do
      match entry with
      | .reported id locator statement =>
        if Text.isBlank locator then throw (.blankLocator key i)
        if Text.isBlank statement then throw (.blankText key i)
        let text := statement.trimAscii.toString
        if let some prior := first[id]? then
          if text != prior then alternatives := alternatives.insert id
        else
          first := first.insert id text
          refs := refs.push id
      | .assumed text | .unknown text =>
        if Text.isBlank text then throw (.blankText key i)
      | .dispute a b issue decision =>
        if a == b then throw (.sameSource key i)
        if Text.isBlank issue || decision.any Text.isBlank then throw (.blankText key i)
      | .disputeWithin _ issue decision =>
        if Text.isBlank issue || decision.any Text.isBlank then throw (.blankText key i)
    for entry in entries, i in [:entries.length] do
      match entry with
      | .dispute a b _ _ =>
        for id in [a,b] do
          unless first.contains id do throw (.missingStatement key i id)
      | .disputeWithin id _ _ =>
        unless first.contains id do throw (.missingStatement key i id)
        unless alternatives.contains id do throw (.missingAlternative key i id)
      | _ => pure ()
    return (key, refs.toList)
  (auditCitations rows (catalog.map Prod.fst) citations).mapError NoteError.citation

private def Brief.NoteError.describe {S : Type} [ToString K] [ToString S] :
    NoteError K S → String
  | .blankSource s => s!"source '{s}' has no location"
  | .blankLocator k i => s!"row '{k}' note {i} has no locator"
  | .blankText k i => s!"row '{k}' note {i} contains blank text"
  | .sameSource k i => s!"row '{k}' note {i} repeats a source in a dispute"
  | .missingStatement k i s => s!"row '{k}' note {i} needs a statement from source '{s}'"
  | .missingAlternative k i s => s!"row '{k}' note {i} needs two distinct statements from source '{s}'"
  | .citation (.duplicateSource s) => s!"duplicate source '{s}'"
  | .citation (.duplicateRow k) => s!"duplicate brief row '{k}'"
  | .citation (.missingRow k) => s!"missing notes for row '{k}'"
  | .citation (.wrongRow k actual) => s!"expected notes for row '{k}', got '{actual}'"
  | .citation (.extraRow k) => s!"extra notes for row '{k}'"
  | .citation (.empty k) => s!"row '{k}' has no reported statement"
  | .citation (.unknown k s) => s!"row '{k}' cites unknown source '{s}'"
  | .citation (.repeated k s) => s!"row '{k}' repeats source '{s}'"

/-- Run `Brief.auditNotes` and require a citation for every source.
Report the first error or list all unused IDs in catalog order.
Note indices start at zero. Use `guardBrief` separately to check the rows and samples. -/
def guardBriefNotes {K S : Type} [DecidableEq K] [Hashable K] [ToString K]
    [DecidableEq S] [Hashable S] [ToString S] (rows : List (Brief K))
    (catalog : List (S × String)) (notes : List (K × List (Brief.Note S))) :
    Elab.Command.CommandElabM Unit := do
  match Brief.auditNotes rows catalog notes with
  | .error issue => throwError "{issue.describe}"
  | .ok [] => pure ()
  | .ok unused => throwError "uncited source IDs: {String.intercalate ", " (unused.map toString)}"

private def topicError {K T : Type} [ToString K] [ToString T] :
    Brief.CitationError K T → String
  | .duplicateSource t => s!"duplicate topic '{t}'"
  | .duplicateRow k => s!"duplicate brief row '{k}'"
  | .missingRow k => s!"missing topics for row '{k}'"
  | .wrongRow k actual => s!"expected topics for row '{k}', got '{actual}'"
  | .extraRow k => s!"extra topics for row '{k}'"
  | .empty k => s!"row '{k}' has no topics"
  | .unknown k t => s!"row '{k}' has unknown topic '{t}'"
  | .repeated k t => s!"row '{k}' repeats topic '{t}'"

/-- Require a nonempty checklist, a row for each topic and a sample in each row.
Report the first assignment error. For valid assignments, list all missing topics
in checklist order and all rows without samples in brief order.
Run `guardBrief` separately to check sample results and declaration links. -/
def guardBriefTopics {K T : Type} [DecidableEq K] [Hashable K] [ToString K]
    [DecidableEq T] [Hashable T] [ToString T] (rows : List (Brief K))
    (topics : List T) (assignments : List (K × List T)) : Elab.Command.CommandElabM Unit := do
  if topics.isEmpty then throwError "empty topic checklist"
  match Brief.auditTopics rows topics assignments with
  | .error issue => throwError "{topicError issue}"
  | .ok reports =>
    let missing := reports.filterMap fun r => if r.keys.isEmpty then some r.topic else none
    let unsampled := Brief.unsampled rows
    let mut issues := #[]
    unless missing.isEmpty do
      issues := issues.push ("topics without rows: " ++ String.intercalate ", " (missing.map toString))
    unless unsampled.isEmpty do
      issues := issues.push ("rows without samples: " ++ String.intercalate ", " (unsampled.map toString))
    unless issues.isEmpty do throwError "{String.intercalate "\n" issues.toList}"

end Gamelib.DesignDoc
