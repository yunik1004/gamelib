import Gamelib.Tactic.Brief

/-! State what each part of a brief is for. Give a basis for each limit and record the play tests.
A passed sample shows that the design meets a limit. It does not show that the limit is right. -/

namespace Gamelib.DesignDoc
open Lean

/-- Where the limit of a sample comes from. An assumed, an advised or a fitted limit still needs support.
* `derived` follows from other declarations of the design.
* `reported` comes from a source, such as a measurement or a play test. Give its place. Do not use it for the answer of an AI evaluator.
* `assumed` is a choice of the designer.
* `advised` was chosen because an AI evaluator said so. This is an opinion, not a source.
* `fitted` was set after the result was known, so a pass is weak evidence. -/
inductive Brief.Basis where
  | derived (names : List Name) (reason : String)
  | reported (locator statement : String)
  | assumed (reason : String)
  | advised (reason : String)
  | fitted (reason : String)
  deriving Repr, DecidableEq

/-- The usual reason of a limit that follows a result. Write `.fitted` with your own reason if you know the first wish. -/
def Brief.Basis.seen : Brief.Basis := .fitted "The limit was set after the simulation or the calculation showed the value."
/-- The reason of a limit when nobody knows whether the limit or the result came first. It counts as fitted, because this is the weaker claim. -/
def Brief.Basis.unrecorded : Brief.Basis := .fitted "No record tells whether the limit or the result came first."
/-- The usual reason of a limit that the designer chose before any result. -/
def Brief.Basis.chosen : Brief.Basis := .assumed "A choice of the designer. No play test supports it yet."

/-- The result of one play test. `version` identifies the design that was played. Use a role or a
code for `tester`, not a name. `held` tells whether the aim held. -/
structure Brief.Play where
  version : String
  date : String
  tester : String
  held : Bool
  observed : String
  deriving Repr, DecidableEq

/-- The answer of an AI evaluator about one limit. `evaluator` names the program and its version. `asked` identifies the exact text that it
read, so an answer about an older text becomes outdated. An opinion never confirms an aim. -/
structure Brief.Opinion where
  evaluator : String
  date : String
  asked : String
  value : String
  reason : String
  deriving Repr, DecidableEq

/-- Evidence for an aim. `limit` names a sample of the row. `play` names a review of the row and
lists its results in the order of the tests. A sample without an entry has no basis, and a review
without an entry is not played. `opinion` keeps the answers of AI evaluators about a sample. It changes no doubt. -/
inductive Brief.Evidence where
  | limit (sample : String) (basis : Basis)
  | play (review : String) (results : List Play := [])
  | opinion (sample : String) (results : List Opinion)
  deriving Repr, DecidableEq

/-- The aim of one brief row. `player` states what the player learns, decides or feels. `gaps`
lists known parts of the aim that the design does not meet yet. -/
structure Brief.Aim (K : Type) where
  key : K
  player : String
  evidence : List Evidence
  gaps : List String := []
  deriving Repr, DecidableEq

/-- Write the full labels of the row in place of the short ones that end with `…`. -/
def Brief.Aim.resolve {K : Type} (a : Aim K) (row : Brief K) : Aim K :=
  let samples := Brief.fullLabel row.sampleLabels
  {a with evidence := a.evidence.map fun
    | .limit s b => .limit (samples s) b
    | .opinion s l => .opinion (samples s) l
    | .play s l => .play (Brief.fullLabel (row.findings.filterMap fun | .review t => some t | _ => none) s) l}

/-- A reason why an aim is not confirmed. -/
inductive Brief.Doubt where
  /-- The aim gives no basis for the sample. -/
  | unstated (sample : String)
  | assumed (sample : String)
  /-- Only an AI evaluator supports the limit. -/
  | advised (sample : String)
  | fitted (sample : String)
  /-- Nobody has played the current or an earlier version. -/
  | unplayed (review : String)
  /-- The design has changed since the last play test. -/
  | outdated (review : String)
  /-- The aim did not hold in the last play test of the current version. -/
  | failed (review : String)
  /-- No review of the row asks a person to play. -/
  | noPlay
  | gap (text : String)
  deriving Repr, DecidableEq

/-- A short version of a design. A change of the shown value changes the version, so old play tests
become outdated. Include all values that the play test depends on. A `Float` shows six decimal places, so a smaller change keeps the version.
Pass `Float.toBits` if such a change matters. -/
def Brief.version {α : Type} [Repr α] (design : α) : String := toString (hash (reprStr design))

/-- The last result for the current version. -/
def Brief.latest (version : String) (results : List Play) : Option Play :=
  (results.filter (·.version == version)).getLast?

/-- List the reasons in the order of the findings, then the gaps. An empty list means that all
limits have a basis outside their own result and that a person confirmed the aim in the current version. -/
def Brief.Aim.doubts {K : Type} (a : Aim K) (row : Brief K) (version : String) : List Doubt :=
  let a := a.resolve row
  let basis (s : String) := a.evidence.findSome? fun | .limit t b => if s == t then some b else none | _ => none
  let played (s : String) := (a.evidence.findSome? fun | .play t l => if s == t then some l else none | _ => none).getD []
  (row.findings.filterMap fun
    | .sample s _ => match basis s with
      | none => some (.unstated s)
      | some (.assumed _) => some (.assumed s)
      | some (.advised _) => some (.advised s)
      | some (.fitted _) => some (.fitted s)
      | some _ => none
    | .review s =>
      if let some r := latest version (played s) then if r.held then none else some (.failed s)
      else some (if (played s).isEmpty then .unplayed s else .outdated s)
    | _ => none) ++
  (if row.findings.any (· matches .review _) then [] else [.noPlay]) ++ a.gaps.map .gap

/-- List the unconfirmed aims with their reasons. Rows and aims must have the same order. -/
def Brief.unconfirmed {K : Type} (rows : List (Brief K)) (aims : List (Aim K)) (version : String) : List (K × List Doubt) :=
  (rows.zip aims).filterMap fun (r,a) => match a.doubts r version with
    | [] => none
    | l => some (a.key,l)

/-- What supports one row, with one list for each kind of evidence. A sample can be in several lists. For example, it passes, but nothing supports its limit. -/
structure Brief.Standing (K : Type) where
  key : K
  /-- Linked theorems. Lean checked their proofs. -/
  proved : List Name := []
  /-- Samples that pass. The same design always gives the same answer. -/
  calculated : List String := []
  /-- Reviews that a person played in the current version, and the aim held. -/
  played : List String := []
  /-- Answers of AI evaluators about the current text: sample, evaluator and value. They are opinions. -/
  opinions : List (String × String × String) := []
  /-- Answers about an older text, or about a text that `asked` does not name. -/
  outdated : List (String × String × String) := []
  /-- Samples whose limit has no basis or an assumed, an advised or a fitted one, and reviews without a current play test or
  with a failed one. -/
  unsupported : List String := []
  deriving Repr, DecidableEq

/-- Sort the evidence of all rows by its kind. `asked` gives the current text of the question for a sample, as `Opinion.asked` stores it. Rows and
aims must have the same order. An opinion moves nothing out of `unsupported`. -/
def Brief.standing {K : Type} [BEq K] (env : Environment) (rows : List (Brief K)) (aims : List (Aim K)) (version : String)
    (asked : List (K × String × String) := []) : List (Standing K) :=
  (rows.zip aims).map fun (row,aim) =>
    let aim := aim.resolve row
    let opinions := aim.evidence.flatMap fun | .opinion s l => l.map (s,·) | _ => []
    let (fresh,old) := opinions.partition fun (s,o) => asked.any fun (k,t,a) => k == row.key && t == s && a == o.asked
    let short := List.map fun ((s,o) : String × Opinion) => (s,o.evaluator,o.value)
    { key := row.key
      proved := row.links.filter fun n => match env.find? n with | some (.thmInfo _) => true | _ => false
      calculated := row.findings.filterMap fun | .sample s true => some s | _ => none
      played := aim.evidence.filterMap fun | .play s l => if (latest version l).any (·.held) then some s else none | _ => none
      opinions := short fresh
      outdated := short old
      unsupported := (aim.doubts row version).filterMap fun
        | .unstated s | .assumed s | .advised s | .fitted s | .unplayed s | .outdated s | .failed s => some s
        | .noPlay | .gap _ => none }

/-- Require one aim for each brief row in the same order. A sample without a basis and a review without
a play entry leave the row unconfirmed. Reject evidence for an unknown finding, blank text, unknown declarations and a failed play test of the
current version. A label can be short if it ends with `…`. `admitted` lists the rows that are not confirmed. The check fails if the
list hides such a row or still contains a confirmed one. Run `guardBrief` too. The check cannot read an
aim or judge a reason. -/
def guardBriefAims {K : Type} [DecidableEq K] [ToString K] (rows : List (Brief K))
    (aims : List (Brief.Aim K)) (version : String) (admitted : List K := []) :
    Elab.Command.CommandElabM Unit := do
  if Text.isBlank version then throwError "the design version is blank"
  let env ← getEnv
  let mut issues := #[]
  if aims.map (·.key) != rows.map (·.key) then
    throwError "the aims {aims.map (toString ·.key)} do not match the rows {rows.map (toString ·.key)}"
  for (row,aim) in rows.zip aims do
    let aim := aim.resolve row
    let id := toString row.key
    if Text.isBlank aim.player then issues := issues.push s!"row '{id}' has no aim for the player"
    if aim.gaps.any Text.isBlank then issues := issues.push s!"row '{id}' has a blank gap"
    let samples := row.sampleLabels
    let reviews := row.findings.filterMap fun | .review s => some s | _ => none
    let limits := aim.evidence.filterMap fun | .limit s _ => some s | _ => none
    let plays := aim.evidence.filterMap fun | .play s _ => some s | _ => none
    let opinions := aim.evidence.filterMap fun | .opinion s l => some (s,l) | _ => none
    for (kind,have_,known) in [("limit",limits,samples),("play entry",plays,reviews),("opinion",opinions.map (·.1),samples)] do
      for s in have_.eraseDups do
        unless known.contains s do issues := issues.push s!"row '{id}' has a {kind} for unknown '{s}'"
        if 1 < have_.count s then issues := issues.push s!"row '{id}' repeats the {kind} for '{s}'"
    for e in aim.evidence do
      match e with
      | .limit s basis =>
        let texts := match basis with
          | .derived _ r | .assumed r | .advised r | .fitted r => [r]
          | .reported l t => [l,t]
        if texts.any Text.isBlank then issues := issues.push s!"row '{id}' gives no reason for '{s}'"
        if let .derived names _ := basis then
          if names.isEmpty then issues := issues.push s!"row '{id}' derives '{s}' from nothing"
          for n in names do
            unless env.contains n do issues := issues.push s!"row '{id}' derives '{s}' from unknown '{n}'"
        if let .reported l _ := basis then
          if opinions.any (·.2.any (·.evaluator == l)) then
            issues := issues.push s!"row '{id}' reports the AI evaluator '{l}' as a source for '{s}'"
      | .opinion s results =>
        if results.isEmpty || results.any fun r => [r.evaluator,r.date,r.asked,r.value,r.reason].any Text.isBlank then
          issues := issues.push s!"row '{id}' has an incomplete opinion on '{s}'"
      | .play s results =>
        if results.any fun r => [r.version,r.date,r.tester,r.observed].any Text.isBlank then
          issues := issues.push s!"row '{id}' has an incomplete play test for '{s}'"
        if let some r := Brief.latest version results then
          unless r.held do issues := issues.push s!"row '{id}' failed the play test '{s}': {r.observed}"
  let doubtful := (Brief.unconfirmed rows aims version).map (·.1)
  for k in doubtful do
    unless admitted.contains k do issues := issues.push s!"row '{toString k}' is not confirmed"
  for k in admitted do
    unless doubtful.contains k do issues := issues.push s!"row '{toString k}' is listed as not confirmed, but it is confirmed or missing"
  throwIssues issues.toList

end Gamelib.DesignDoc
