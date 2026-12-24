import Gamelib.Tactic.Brief

/-! Find samples that test nothing. The check changes one number, list entry or truth value of the design at a time, builds the design again and runs the
sample. A sample that passes with every change says nothing about these places. -/

namespace Gamelib.DesignDoc
open Lean Meta

/-- What the check learned about a sample. -/
inductive Brief.Pulse where
  /-- The sample fails after this change, so it tests the design. -/
  | alive (change : String)
  /-- The sample reads no definition of the file. It is true whatever the design says. -/
  | detached
  /-- The sample passed after all changes that were tried. -/
  | idle (tried : Nat)
  /-- No change made the sample fail, but some changes gave no answer in time. The check cannot decide. -/
  | late (tried unanswered : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Brief.Probe

private unsafe def runUnsafe (env : Environment) (opts : Options) (name : Name) : Option Bool :=
  match env.evalConst Bool opts name with | .ok b => some b | .error _ => none
@[implemented_by runUnsafe]
private opaque run (env : Environment) (opts : Options) (name : Name) : Option Bool

/-- A number in the source, such as `12` or `1.5`. -/
private def isNumber (e : Expr) : Bool := match e with
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal _))) _ => true
  | _ => e.isAppOfArity ``OfScientific.ofScientific 5 && ((e.getArg! 2).nat?.isSome || (e.getArg! 2).isRawNatLit)

/-- One kind of change. A number becomes larger or zero, a list loses an entry, or a truth value turns around. -/
private inductive Turn where | more | none | drop | flip
  deriving BEq

/-- Positions seen so far and the change that was made. -/
private abbrev Edit := StateM (Nat × Option String)

/-- Change the place at position `k` and count the places of this kind. Skip types of binders. -/
private partial def edit (turn : Turn) (k : Nat) (e : Expr) : Edit Expr := do
  /- Take the next position. -/
  let next : Edit Bool := modifyGet fun (n,s) => (n = k,n+1,s)
  let done (text : String) : Edit Unit := modify fun (n,_) => (n,some text)
  if isNumber e then
    unless turn == .more || turn == .none do return e
    unless ← next do return e
    let raw := if e.isAppOf ``OfNat.ofNat then e.getArg! 1 else e.getArg! 2
    let old := match raw with | .lit (.natVal v) => v | r => (r.nat?).getD 0
    let new := if turn == .more then 3*old+1 else if old = 0 then 7 else 0
    done s!"{old} → {new}"
    return e.replace fun | .lit (.natVal v) => if v = old then some (.lit (.natVal new)) else none | _ => none
  if turn == .flip && (e.isConstOf ``Bool.true || e.isConstOf ``Bool.false) then
    unless ← next do return e
    let was := e.isConstOf ``Bool.true
    done s!"{was} → {!was}"
    return mkConst (if was then ``Bool.false else ``Bool.true)
  if turn == .drop && e.isAppOfArity ``List.cons 3 then
    let here := (← get).1
    if ← next then
      done s!"without entry {here+1}"
      return e.appArg!
  match e with
  | .app g a => return e.updateApp! (← edit turn k g) (← edit turn k a)
  | .lam _ t b i => return e.updateLambda! i t (← edit turn k b)
  | .letE _ t v b nd => return e.updateLet! t (← edit turn k v) (← edit turn k b) nd
  | .mdata _ b => return e.updateMData! (← edit turn k b)
  | .proj _ _ b => return e.updateProj! (← edit turn k b)
  | e => return e

/-- Definitions of this file that an expression reads, the nearest first. -/
private partial def reach (env : Environment) (e : Expr) : Array Name := Id.run do
  let own (e : Expr) := e.getUsedConstants.filter fun c =>
    (env.getModuleIdxFor? c).isNone && match env.find? c with | some (.defnInfo _) => true | _ => false
  let mut out := own e
  let mut i := 0
  while h : i < out.size do
    if let some v := (env.find? out[i]).bind (·.value?) then
      for c in own v do unless out.contains c do out := out.push c
    i := i+1
  return out

/-- Add copies of the definitions that read `target`, with a new value for it, and of the sample. -/
private def rebuild (names : Array Name) (target : Name) (value : Expr) (sample : Expr) : MetaM (Option Name) := do
  let env ← getEnv
  let touched := names.filter fun c => c == target || ((env.find? c).bind (·.value?)).any fun v => (reach env v).contains target
  -- Definitions come after the definitions that they read.
  let sorted := touched.qsort fun a b =>
    let ra := ((env.find? a).bind (·.value?)).map (reach env) |>.getD #[]
    let rb := ((env.find? b).bind (·.value?)).map (reach env) |>.getD #[]
    ra.size < rb.size || (ra.size == rb.size && rb.contains a)
  let copy (c : Name) := Name.str c "_probe"
  let swap (e : Expr) := e.replace fun | .const c us => if touched.contains c then some (.const (copy c) us) else none | _ => none
  try
    for c in sorted do
      let some (.defnInfo d) := env.find? c | return none
      let v := swap (if c == target then value else d.value)
      addAndCompile <| .defnDecl {d with name := copy c, type := swap d.type, value := v, all := [copy c]}
    let name := `_probe_sample
    addAndCompile <| .defnDecl (← mkDefinitionValInferringUnsafe name [] (mkConst ``Bool) (swap sample) .opaque)
    return some name
  catch _ => return none

/-- The samples in the source of a brief. -/
private partial def samples (e : Expr) (out : Array (String × Expr) := #[]) : Array (String × Expr) :=
  if e.isAppOfArity ``Finding.sample 2 then
    match e.getArg! 0 with
    | .lit (.strVal s) => out.push (s,e.getArg! 1)
    | _ => out
  else match e with
  | .app f a => samples a (samples f out)
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => samples b out
  | .letE _ _ v b _ => samples b (samples v out)
  | _ => out

/-- Wait for the answers of the changed samples in their order, at most `patience` seconds for all of them. Return the first change that makes
the sample fail and the definitions without an answer in time. The order does not depend on which answer comes first. -/
private def settle (jobs : Array (Name × String × Task (Option Bool))) (patience : Nat) :
    BaseIO (Option String × Array Name) := do
  let stop := (← IO.monoMsNow) + 1000*patience
  let mut late := #[]
  for (c,text,job) in jobs do
    while !(← IO.hasFinished job) && (← IO.monoMsNow) < stop do IO.sleep 2
    if ← IO.hasFinished job then
      if job.get == some false then return (some text,late)
    else late := late.push c
  return (none,late)

private def pulse (sample : Expr) (tries : Nat) (tools : List Name) (patience : Nat) : MetaM Pulse := do
  let env ← getEnv
  let names := reach env sample
  if names.isEmpty then return .detached
  let body (c : Name) : Expr := ((env.find? c).bind (·.value?)).getD (.bvar 0)
  -- No definition has this many places, so the pass only counts and leaves the definition as it is.
  let count := 1000000000
  -- Take the first place of each definition, then the second one, and so on.
  let places := (names.filter (!tools.contains ·)).flatMap fun c => #[Turn.more,.none,.drop,.flip].map fun t =>
    (c,t,((edit t count (body c)).run (0,none)).2.1)
  let most := places.foldl (fun m p => max m p.2.2) 0
  let plan := (Array.range most).flatMap fun k => (places.filter (k < ·.2.2)).map fun (c,t,_) => (c,t,k)
  let opts ← getOptions
  let mut tried := 0
  let mut slow : Array Name := #[]
  let mut jobs : Array (Name × String × Task (Option Bool)) := #[]
  for (c,t,k) in plan do
    if tried ≥ tries then break
    if slow.contains c then continue
    let (v,_,change) := (edit t k (body c)).run (0,none)
    let some change := change | continue
    if let some name ← rebuild names c v sample then
      let env' ← getEnv
      setEnv env
      tried := tried+1
      jobs := jobs.push (c,s!"{privateToUserName c}: {change}",Task.spawn (fun _ => run env' opts name) .dedicated)
    else setEnv env
    if jobs.size ≥ 8 then
      let (found,late) ← settle jobs patience
      if let some text := found then return .alive text
      slow := slow ++ late
      jobs := #[]
  let (found,late) ← settle jobs patience
  if let some text := found then return .alive text
  slow := slow ++ late
  return if slow.isEmpty then .idle tried else .late tried slow.size

/-- Test each sample of the named brief, apart from the labels in `skip`, with up to `tries` changes. The numbers in `tools` stay as they are. -/
def survey (root : Name) (tries : Nat := 48) (tools : List Name := []) (patience : Nat := 4)
    (skip : List String := []) : MetaM (Array (String × Pulse)) := do
  let some (.defnInfo d) := (← getEnv).find? root | throwError "'{root}' is not a definition"
  let env ← getEnv
  -- `tries` limits the work, so each change needs no limit of its own.
  withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) <| withOptions (fun o => o.setBool `Elab.async false) do
    try ((samples d.value).filter fun c => !skip.contains c.1).mapM fun (label,e) => do
          if e.hasLooseBVars then throwError "sample '{label}' depends on a local variable of '{root}'"
          return (label,← pulse e tries tools patience)
    finally setEnv env

end Brief.Probe

/-- Reject samples that pass whatever the design says. The check changes the definitions that a sample reads and
expects that some change makes the sample fail. A change makes one number larger or zero, takes one entry out of a list or turns one
truth value around. List a sample in `fixed` if none of these changes
can break it, and give the reason next to the list. For a sample that needs a special change, such as a
lock that disappears, give its label and the same statement about a broken version of the design in `broken`. That statement must be false. List a definition in `tools` if its numbers belong to the test and not to the design, such as
the number of runs. A test with zero runs fails for no useful reason. A sample that fails for one change can still be weak, and `tries` limits the search.
The check runs eight changes at once and waits `patience` seconds for them, because a change can make a search endless.
After a late answer it leaves that definition alone and reports the sample as not decided. So a slow computer can stop the check, but it cannot
call a good sample empty.
It reads only definitions of the current file and skips a change that breaks the types or a recursive definition.
Write each sample in the definition of the brief itself. -/
def guardBriefSamples {K : Type} (rows : List (Brief K)) (root : Name) (fixed : List String := []) (tries : Nat := 48) (tools : List Name := [])
    (patience : Nat := 4) (broken : List (String × Bool) := []) : Elab.Command.CommandElabM Unit := do
  let labels := rows.flatMap (·.sampleLabels)
  let found ← Elab.Command.liftTermElabM (Brief.Probe.survey root tries tools patience (broken.map (·.1)))
  let mut issues := #[]
  if labels.isEmpty then issues := issues.push "the brief has no sample"
  for l in labels do
    unless found.any (·.1 == l) || broken.any (·.1 == l) do issues := issues.push s!"sample '{l}' is not written in '{privateToUserName root}'"
  for (l,holds) in broken do
    unless labels.contains l do issues := issues.push s!"unknown broken sample '{l}'"
    if holds then issues := issues.push s!"sample '{l}' also passes for the broken version"
  for n in tools do unless (← getEnv).contains n do issues := issues.push s!"unknown tool '{n}'"
  for l in fixed do
    match found.find? (·.1 == l) with
    | none => issues := issues.push s!"unknown fixed sample '{l}'"
    | some (_,.alive c) => issues := issues.push s!"sample '{l}' is not fixed. It fails after {c}"
    | some _ => pure ()
  for (l,p) in found do
    if fixed.contains l then continue
    match p with
    | .alive _ => pure ()
    | .detached => issues := issues.push s!"sample '{l}' reads nothing from the design"
    | .late n k =>
      issues := issues.push s!"sample '{l}' is not decided: {k} of {n} changes gave no answer in {patience} seconds. Raise `patience` or give a broken version"
    | .idle n => issues := issues.push s!"sample '{l}' passed after {n} changes of the design"
  unless issues.isEmpty do throwError "{String.intercalate "\n" issues.toList}"

end Gamelib.DesignDoc
