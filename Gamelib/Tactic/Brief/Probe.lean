import Gamelib.Tactic.Brief.Probe.Edit
import Gamelib.Tactic.Brief.Probe.Run

/-! Find samples that test nothing. The check changes one number, list entry or truth value of the design at a time,
builds the design again and runs the sample. A sample that passes with every change says nothing about these places. -/

namespace Gamelib.DesignDoc
open Lean Meta

/-- What the check learned about a sample. -/
inductive Brief.Pulse where
  /-- The sample fails after this change, so it tests the design. -/
  | alive (change : String)
  /-- The sample reads no definition of the design. It is true whatever the design says. -/
  | detached
  /-- The sample passed after all changes that were tried. -/
  | idle (tried : Nat)
  /-- No change made the sample fail, but some changes gave no answer in time. The check cannot decide. -/
  | late (tried unanswered : Nat)
  /-- No change made the sample fail, but the check could not build all changes. The sample reads a recursive or a
  `partial` definition, or a change breaks a type or a proof. The check cannot decide. -/
  | unbuilt (tried : Nat)
  /-- The sample failed after this change, but only because the changed design read outside of a list or stopped in
  another way with a default value. All other changes passed. Such a failure shows that the sample reads this place. It
  does not show that the sample tests the rule. -/
  | shaken (change : String)
  /-- The changes needed more memory than the check allows, so the check stopped. -/
  | heavy
  deriving Repr, DecidableEq, Inhabited

namespace Brief.Probe
/-- The changes to try. Take the first place of each definition, then the second one, and so on. The last part gives the
texts and constants of the definition that a name can become. -/
private def plan (names : Array Name) (body : Name → Expr) (env : Environment) (turns : Array Turn) :
    Array (Name × Turn × Nat × Array Expr) :=
  -- No definition has this many places, so the pass only counts and leaves the definition as it is.
  let count := 1000000000
  let places := names.flatMap fun c =>
    let pool := if turns.contains .name then let l := labels env (body c); l.filter fun e => l.any (kin e) else #[]
    turns.map fun t => (c,t,((edit t count (body c) pool).run (0,none)).2.1,pool)
  let depth := places.foldl (fun m p => max m p.2.2.1) 0
  (Array.range depth).flatMap fun k => (places.filter (k < ·.2.2.1)).map fun (c,t,_,pool) => (c,t,k,pool)

/-- What the search for a failure knows so far. -/
private structure Search where
  tried : Nat := 0
  /-- Changes of texts and constants. They have an own number of tries, so they take none from the other changes. -/
  named : Nat := 0
  /-- Copies of list entries, also with an own number of tries. -/
  twins : Nat := 0
  /-- The first failure with an error message. -/
  shaken : Option String := none
  /-- The check could not build some change. -/
  blocked : Bool
  /-- Definitions with a late answer. The search leaves them alone. -/
  slow : Array Name := #[]
  /-- Changes that wait for their batch to be full. -/
  jobs : Array Job := #[]
  /-- The milliseconds for one batch, as soon as an answer came late. -/
  limit : Option Nat := none
  /-- The sample without a change. It runs only if a late answer or a message needs it for a comparison. -/
  own : Option Run := none
  /-- The number of changes in the next batch. The first change is often enough, so the batches start small. -/
  size : Nat := 2

/-- Wait for the current batch. Return a result if it ends the search. `first` starts the sample without a change. -/
private def Search.collect (s : Search) (h : Host) (first : BaseIO Run) : BaseIO (Option Pulse × Search) := do
  let mut s := s
  let mut b ← h.settle s.jobs ((← h.clock.now) + s.limit.getD (1000*h.patience))
  -- The unchanged sample tells how long an answer can take, and whether it writes messages too.
  if b.failed.isNone && s.own.isNone && (!b.late.isEmpty || b.shaken.isSome) then
    let start ← h.clock.now
    let own ← first
    h.jobs.modify (·.push (.anonymous,"",own))
    let limit ← h.pace own start
    s := {s with own := some own, limit := some limit}
    if !b.late.isEmpty && !b.heavy then b ← h.settle s.jobs (start + limit)
  h.jobs.modify (· ++ s.jobs)
  s := {s with jobs := #[], shaken := s.shaken <|> b.shaken, slow := s.slow ++ b.late, size := min 8 (2*s.size)}
  -- If the unchanged sample writes messages too, a message says nothing about the change.
  let loudAnyway ← match s.own with | some own => pure ((← IO.hasFinished own.answer) && own.answer.get.noisy) | none => pure false
  if let some text := b.failed <|> (if loudAnyway then s.shaken else none) then return (some (.alive text),s)
  return (if b.heavy || (← h.heavy) then some .heavy else none,s)

private def pulse (h : Host) (sample : Expr) (tries : Nat) (tools : List Name) : MetaM Pulse := do
  let env ← getEnv
  let names := reach env sample
  if names.isEmpty then return .detached
  let body (c : Name) : Expr := ((env.find? c).bind (·.value?)).getD (.bvar 0)
  let plan := plan (names.filter (!tools.contains ·)) body env
  if ← h.heavy then return .heavy
  -- Changes of an earlier sample can still run.
  let wait := (← h.clock.now) + 1000*h.patience
  while 8 ≤ (← h.running) && (← h.clock.now) < wait do IO.sleep 20
  if 8 ≤ (← h.running) then return .late 0 0
  let some name ← rebuild #[] .anonymous sample sample | return .unbuilt 0
  let opts ← getOptions
  let env' ← getEnv
  setEnv env
  let first := launch env' opts name
  let mut s : Search := {blocked := names.any fun c => (env.find? c) matches some (.opaqueInfo _)}
  -- Texts and names come after the values, and copies of entries come last.
  for (c,t,k,pool) in plan #[.more,.none,.drop,.flip] ++ (if tries = 0 then #[] else plan #[.name] ++ plan #[.twin]) do
    if t == .name then
      if s.named ≥ (tries+1)/2 then continue
    else if t == .twin then
      if s.twins ≥ (tries+1)/2 then break
    else if s.tried ≥ tries then continue
    if s.slow.contains c then continue
    let (v,_,change) := (edit t k (body c) pool).run (0,none)
    let some change := change | continue
    let built ← rebuild names c v sample
    let env' ← getEnv
    setEnv env
    if let some name := built then
      s := if t == .name then {s with named := s.named+1} else if t == .twin then {s with twins := s.twins+1} else {s with tried := s.tried+1}
      s := {s with jobs := s.jobs.push (c,s!"{privateToUserName c}: {change}",← launch env' opts name)}
    -- A text in a proof or in a type cannot change alone. That says nothing about the numbers.
    else if t != .name && t != .twin then s := {s with blocked := true}
    if s.jobs.size ≥ s.size then
      let (result,s') ← s.collect h first
      s := s'
      if let some p := result then return p
      if 8 ≤ (← h.running) then return .late (s.tried+s.named+s.twins) s.slow.size
  let (result,s') ← s.collect h first
  s := s'
  if let some p := result then return p
  if let some text := s.shaken then return .shaken text
  let tried := s.tried+s.named+s.twins
  return if !s.slow.isEmpty then .late tried s.slow.size else if s.blocked then .unbuilt tried else .idle tried

/-- Test one sample. Several changes can share too little memory bandwidth and make each answer late. So wait for the late
answers, five times as long. If all of them come, test the sample once more with this limit. If one still runs, it can be
endless, and the first result stays. -/
private def patient (h : Host) (sample : Expr) (tries : Nat) (tools : List Name) : MetaM Pulse := do
  let first ← pulse h sample tries tools
  let .late .. := first | return first
  let stop := (← h.clock.now) + 5000*h.patience
  while 0 < (← h.running) && (← h.clock.now) < stop do
    IO.sleep 50
    if ← h.heavy then return first
  if 0 < (← h.running) then return first
  pulse {h with patience := 5*h.patience} sample tries tools

/-- Name a sample on the error stream as soon as it takes longer than `loud` seconds. A command gives its messages only
at its end, so a run that a time limit stops would show nothing. A new thread writes to the real error stream of the process at once. -/
private def watch (now : IO.Ref (Option (String × Nat))) (stop : IO.Ref Bool) (loud : Nat) : IO Unit := do
  let mut told : Option (String × Nat) := none
  while !(← stop.get) do
    let one ← now.get
    if let some (label,start) := one then
      if one != told && start + 1000*loud ≤ (← IO.monoMsNow) then
        IO.eprintln s!"guardBriefSamples: sample '{label}' has already taken {loud} s"
        (← IO.getStderr).flush
        told := one
    IO.sleep 100

/-- Test each sample of the named brief, apart from the labels in `skip`, with up to `tries` changes. The numbers in
`tools` stay as they are. The function also writes the samples that take longer than `loud` seconds to the error stream
and to the messages. This never changes a result. -/
def survey (root : Name) (tries : Nat := 48) (tools : List Name := []) (patience : Nat := 4)
    (skip : List String := []) (room : Nat := 6) (loud : Nat := 20) : MetaM (Array (String × Pulse)) := do
  let some (.defnInfo d) := (← getEnv).find? root | throwError "'{root}' is not a definition"
  let env ← getEnv
  let chosen := (samples d.value).filter fun c => !skip.contains c.1
  let bound := chosen.filter (·.2.hasLooseBVars)
  unless bound.isEmpty do
    throwError "{"\n".intercalate (bound.toList.map fun c => s!"sample '{c.1}' depends on a local variable of '{root}'")}"
  -- `tries` limits the work, so each change needs no limit of its own.
  withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) <| withOptions (fun o => o.setBool `Elab.async false) do
    let now ← IO.mkRef none
    let stop ← IO.mkRef false
    let times ← IO.mkRef (#[] : Array (String × Nat))
    let _ ← IO.asTask (watch now stop loud) .dedicated
    let host : Host := ⟨← Clock.start,patience,(← memory) + 1000*room,← IO.mkRef #[]⟩
    try chosen.mapM fun (label,e) => do
          let start ← IO.monoMsNow
          now.set (some (label,start))
          let result ← patient host e tries tools
          quit (← host.jobs.get)
          times.modify (·.push (label,(← IO.monoMsNow) - start))
          return (label,result)
    finally
      stop.set true
      host.clock.stop.set true
      setEnv env
      let slow := (← times.get).filter (1000*loud ≤ ·.2)
      unless slow.isEmpty do
        let list := ", ".intercalate (slow.toList.map fun (l,t) => s!"'{l}' {t/1000} s")
        logInfo m!"slow samples: {list}. A broken version in `broken` saves this time"

/-- Whether a part of the sample compares an expression with itself. -/
private def mirrored (e : Expr) : Bool := (e.find? fun e =>
  (e.isAppOfArity ``BEq.beq 4 || e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``HEq 4) && e.getArg! 2 == e.getArg! 3 || e.isAppOfArity ``Eq 3 && e.getArg! 1 == e.getArg! 2).isSome

/-- The samples in `labels` that cannot depend on the design, whatever a broken version says. -/
def hollow (root : Name) (labels : List String) : MetaM (List String) := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? root | return []
  return (samples d.value).toList.filterMap fun (l,e) => if !labels.contains l then none else
    if (reach env e).isEmpty then some s!"sample '{l}' reads nothing from the design"
    else if mirrored e then some s!"sample '{l}' compares a value with itself" else none

/-- Run a sample with the definition `draft` in place of `target`. Return a problem unless the sample then fails. -/
def swapped (root : Name) (label : String) (target draft : Name) : MetaM (Option String) := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? root | throwError "'{root}' is not a definition"
  let some (_,e) := (samples d.value).find? (·.1 == label) | return some s!"unknown swapped sample '{label}'"
  let some old := env.find? target | return some s!"unknown definition '{privateToUserName target}'"
  let some new := env.find? draft | return some s!"unknown definition '{privateToUserName draft}'"
  unless ← isDefEq old.type new.type do return some s!"'{privateToUserName draft}' and '{privateToUserName target}' have different types"
  let names := reach env e
  unless names.contains target do return some s!"sample '{label}' does not read '{privateToUserName target}'"
  withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) <| withOptions (fun o => o.setBool `Elab.async false) do
    let built ← rebuild names target (mkConst draft) e
    let env' ← getEnv
    setEnv env
    let some name := built | return some s!"sample '{label}' cannot run with '{privateToUserName draft}'. Give a broken version"
    let run ← launch env' (← getOptions) name
    let a := run.answer.get
    return match a.holds with
      | some true => some s!"sample '{label}' also passes with '{privateToUserName draft}' in place of '{privateToUserName target}'"
      | some false => if a.noisy then some s!"sample '{label}' fails with '{privateToUserName draft}' only with another error message" else none
      | none => some s!"sample '{label}' cannot run with '{privateToUserName draft}'. Give a broken version"

end Brief.Probe
/-- An entry for `broken` in `guardBriefSamples`: the label of a sample and its statement about a broken version of the
design. The list can have any length. -/
def Brief.fails (label : String) (holds : Bool) : String × Bool := (label,holds)

/-- The problem of a sample, or nothing if some change makes it fail. `patience` and `room` are the limits of the check. -/
private def Brief.Pulse.issue? (label : String) (patience room : Nat) : Pulse → Option String
  | .alive _ => none
  | .detached => some s!"sample '{label}' reads nothing from the design"
  | .idle n => some s!"sample '{label}' passed after {n} changes of the design"
  | .late 0 _ => undecided "eight changes of earlier samples still run. Raise `patience` or give a broken version"
  | .late n k =>
    undecided s!"{k} of {n} changes gave no answer in {patience} seconds. Raise `patience` or give a broken version"
  | .shaken c => undecided <| "it fails only when the changed design reads outside of a list or stops with another " ++
      s!"error message, first after {c}. Give a broken version"
  | .heavy => undecided <| s!"the changes needed more than {room} GB of memory. " ++
      "List the numbers of runs in `tools` or give a broken version"
  | .unbuilt n => undecided <| s!"it passed after {n} changes, but it also reads parts that the check cannot change. " ++
      "Give a broken version"
where undecided (why : String) : Option String := some s!"sample '{label}' is not decided: {why}"

/-- Reject samples that pass whatever the design says. The check changes the definitions that a sample reads and expects
that some change makes the sample fail. A sample that fails for one change can still be weak.

**Changes.** A change makes one number larger or zero, takes one entry out of a list, turns one truth value around, or
replaces a text or a constant such as `Color.red` by another one of the same definition, so that two entries are equal.
Last, it replaces a list entry by a copy of the entry before it. This finds samples such as "each action has its own key".
`tries` limits the changes of one sample. The replacements of texts and constants and the copies come last, each at most half as many as `tries`.
The check reads the definitions of the current file and of modules in the same folder that the file imports. So a large
design can have several files. Use `lake lean` or `lake build`, because `lake env lean` does not know the name of the module. Write each sample in the definition of the brief itself, and use
each label once. In the options, a label can be short if it ends with `…`.

**Options.**
- `tools`: definitions with numbers that belong to the test and not to the design, such as the number of runs. A test with
  zero runs fails for no useful reason.
- `broken`: for a sample that needs a special change, such as a lock that disappears, its label and the same statement
  about a broken version of the design. That statement must be false. Write each entry with `Brief.fails`, because Lean
  reads a comparison such as `a < b` in a list of 33 or more plain pairs as a `Prop` and gives an error.
- `swaps`: the better way for a slow sample. An entry such as ("Practiced players win…",``rules,``draft) runs the same sample once more, with the definition `draft` in place of `rules`, and the
  sample must fail. Nobody retypes the statement, so the broken version cannot test something else. The changed copies are not compiled, so keep the number of games small.
  In `broken` the check sees only a false statement and cannot compare it with the sample. It rejects such a sample only if the sample reads nothing from the design or compares a value with itself.
- `fixed`: samples that no change can break. Give the reason next to the list. The check cannot confirm the reason if a
  change has no answer or cannot be built.

**Samples that are not decided.** The check reports them as a problem in these cases. A broken version decides them.
- A change breaks a type or a proof, or reaches a recursive definition, and all other changes pass.
- A changed list is too short for a read such as `a[i]!`. Lean then writes a message and goes on with a default value, so
  the failure can come from that value and not from the rule. The check keeps these messages quiet, also in tasks that the
  sample starts with `Task.spawn` or `Gamelib.spawn`.
- A change gives no answer in time. The check runs two changes at first and up to eight at once later. It waits `patience` seconds for them, or three
  times the time of the unchanged sample if that is longer. These are seconds on a processor, so the load of the computer
  does not decide the result. After a late answer the check leaves that definition alone. At the end it waits five times
  as long. If all late answers come, it tests the sample once more with this longer limit. A change that
  nobody needs any more ends at the next step of its `Lab.sweep`. Nothing can stop another search, so the check starts no more changes while eight of them have no answer.
- The process needs `room` gigabytes more than at the start. The check can read this only on a system with `/proc`, such
  as Linux. A change that already runs keeps its memory until the process ends.

**Slow samples.** A sample that takes longer than `loud` seconds appears on the error stream at once, so you see its name
even if a time limit stops the run. A message at the end lists these samples with their times. Both leave the result as it
is. Lean runs each sample once to build `rows`, before this check starts. That time has no names. -/
def guardBriefSamples {K : Type} (rows : List (Brief K)) (root : Name) (fixed : List String := [])
    (tries : Nat := 48) (tools : List Name := []) (patience : Nat := 4) (broken : List (String × Bool) := [])
    (room : Nat := 6) (loud : Nat := 20) (swaps : List (String × Name × Name) := []) : Elab.Command.CommandElabM Unit := do
  let labels := rows.flatMap (·.sampleLabels)
  let broken := broken.map fun (l,b) => (Brief.fullLabel labels l,b)
  let swaps := swaps.map fun (l,s) => (Brief.fullLabel labels l,s)
  let fixed := fixed.map (Brief.fullLabel labels)
  let given := broken.map (·.1) ++ swaps.map (·.1)
  let found ← Elab.Command.liftTermElabM (Brief.Probe.survey root tries tools patience given room loud)
  let env ← getEnv
  let hollow ← Elab.Command.liftTermElabM (Brief.Probe.hollow root given)
  let mut issues := if labels.isEmpty then #["the brief has no sample"] else hollow.toArray
  for (l,target,draft) in swaps do
    if let some issue ← Elab.Command.liftTermElabM (Brief.Probe.swapped root l target draft) then issues := issues.push issue
  for l in labels.eraseDups do
    if 1 < labels.count l then issues := issues.push s!"sample label '{l}' is repeated"
    unless found.any (·.1 == l) || given.contains l do
      issues := issues.push s!"sample '{l}' is not written in '{privateToUserName root}'"
  for (l,holds) in broken do
    unless labels.contains l do issues := issues.push s!"unknown broken sample '{l}'"
    if holds then issues := issues.push s!"sample '{l}' also passes for the broken version"
  for n in tools do unless env.contains n do issues := issues.push s!"unknown tool '{n}'"
  for l in fixed do
    match found.find? (·.1 == l) with
    | none => issues := issues.push s!"unknown fixed sample '{l}'"
    | some (_,.alive c) => issues := issues.push s!"sample '{l}' is not fixed. It fails after {c}"
    | some _ => pure ()
  let open_ := found.filter (!fixed.contains ·.1)
  throwIssues (issues ++ open_.filterMap fun (l,p) => p.issue? l patience room).toList

end Gamelib.DesignDoc
