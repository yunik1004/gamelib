import Gamelib.Core.Spawn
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
  /-- No change made the sample fail, but the check could not build all changes. The sample reads a recursive or a `partial` definition, or a
  change breaks a type or a proof. The check cannot decide. -/
  | unbuilt (tried : Nat)
  /-- The sample failed after this change, but only because the changed design read outside of a list or stopped in another way with a default value. All
  other changes passed. Such a failure shows that the sample reads this place. It does not show that the sample tests the rule. -/
  | shaken (change : String)
  /-- The changes needed more memory than the check allows, so the check stopped. -/
  | heavy
  deriving Repr, DecidableEq, Inhabited

namespace Brief.Probe

private unsafe def runUnsafe (env : Environment) (opts : Options) (name : Name) : Option Bool :=
  match env.evalConst Bool opts name with | .ok b => some b | .error _ => none
@[implemented_by runUnsafe]
private opaque run (env : Environment) (opts : Options) (name : Name) : Option Bool

/-- The answer of a changed sample, and whether the run wrote an error message. -/
private structure Answer where
  holds : Option Bool
  noisy : Bool

@[noinline] private def answer (env : Environment) (opts : Options) (name : Name) : BaseIO (Option Bool) := do return run env opts name

/-- Run a changed sample in its own thread. A read outside of a list prints a long message each time, so the messages only set a mark. -/
private def launch (env : Environment) (opts : Options) (name : Name) : BaseIO (Task Answer) :=
  BaseIO.asTask (prio := .dedicated) do
    let mark ← IO.mkRef false
    let quiet : IO.FS.Stream := {flush := pure (), read := fun _ => pure .empty, write := fun _ => mark.set true, getLine := pure "", putStr := fun _ => mark.set true, isTty := pure false}
    let holds ← withErrors quiet (answer env opts name)
    return ⟨holds,← mark.get⟩

/-- A number in the source, such as `12` or `1.5`. -/
private def isNumber (e : Expr) : Bool := match e with
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal _))) _ => true
  | _ => e.isAppOfArity ``OfScientific.ofScientific 5 && ((e.getArg! 2).nat?.isSome || (e.getArg! 2).isRawNatLit)

/-- The number as text, with `v` in place of its digits. The digits `15` with one decimal place are `1.5`. -/
private def shown (e : Expr) (v : Nat) : String :=
  if e.isAppOf ``OfScientific.ofScientific && (e.getArg! 3).isConstOf ``Bool.true then
    let places := match e.getArg! 4 with | .lit (.natVal n) => n | r => r.nat?.getD 0
    let digits := toString v
    let digits := "".pushn '0' (places+1-digits.length) ++ digits
    if places = 0 then digits else s!"{digits.dropEnd places}.{digits.takeEnd places}"
  else toString v

/-- One kind of change. A number becomes larger or zero, a list loses an entry, a truth value turns around, or a text or
a constant such as `Color.red` becomes another one of the same definition. -/
private inductive Turn where | more | none | drop | flip | name
  deriving BEq

/-- Two texts, or two constants of one type. -/
private def kin (a b : Expr) : Bool := match a,b with
  | .lit (.strVal x),.lit (.strVal y) => x != y
  | .const x _,.const y _ => x != y && x.getPrefix == y.getPrefix
  | _,_ => false
private def called : Expr → String
  | .lit (.strVal s) => s!"'{s}'"
  | .const n _ => n.getString!
  | _ => "?"

/-- The texts and the constants without fields in a definition, each once and in their order. A constant must belong to a type in which no constant has fields. -/
private partial def labels (env : Environment) (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  let add := if out.contains e then out else out.push e
  match e with
  | .lit (.strVal _) => add
  | .const n _ => match env.find? n with
    | some (.ctorInfo c) =>
      if c.induct == ``Bool || c.numFields != 0 || c.numParams != 0 then out else
      match env.find? c.induct with
      | some (.inductInfo i) => if 1 < i.ctors.length && i.ctors.all fun k => (env.find? k) matches some (.ctorInfo {numFields := 0, ..}) then add else out
      | _ => out
    | _ => out
  | .app f a => labels env a (labels env f out)
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => labels env b out
  | .letE _ _ v b _ => labels env b (labels env v out)
  | _ => out

/-- Positions seen so far and the change that was made. -/
private abbrev Edit := StateM (Nat × Option String)

/-- The position of the instance after a condition: `decide p inst` and `if c then a else b`. The instance repeats the values of the condition. -/
private def judged? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``Decidable.decide 2 then some 1 else if e.isAppOf ``ite || e.isAppOf ``dite then (if 3 ≤ e.getAppNumArgs then some 2 else none) else none

/-- Stands for the instance of a changed condition until `mend` finds the new one. -/
private def stale : Name := `_probe_stale

/-- Change the place at position `k` and count the places of this kind. Skip types of binders and the instances of conditions. -/
private partial def edit (turn : Turn) (k : Nat) (e : Expr) (pool : Array Expr := #[]) : Edit Expr := do
  /- Take the next position. -/
  let next : Edit Bool := modifyGet fun (n,s) => (n = k,n+1,s)
  let done (text : String) : Edit Unit := modify fun (n,_) => (n,some text)
  if isNumber e then
    unless turn == .more || turn == .none do return e
    unless ← next do return e
    let whole := e.isAppOf ``OfNat.ofNat
    let raw := if whole then e.getArg! 1 else e.getArg! 2
    let old := match raw with | .lit (.natVal v) => v | r => (r.nat?).getD 0
    let new := if turn == .more then 3*old+1 else if old = 0 then 7 else 0
    done s!"{shown e old} → {shown e new}"
    let swap (e : Expr) := e.replace fun | .lit (.natVal v) => if v = old then some (.lit (.natVal new)) else none | _ => none
    -- The instance of a whole number repeats the number. The decimal places of a fraction must stay.
    return if whole then mkApp3 e.getAppFn (e.getArg! 0) (swap raw) (swap (e.getArg! 2))
      else mkAppN e.getAppFn (e.getAppArgs.set! 2 (swap raw))
  if turn == .flip && (e.isConstOf ``Bool.true || e.isConstOf ``Bool.false) then
    unless ← next do return e
    let was := e.isConstOf ``Bool.true
    done s!"{was} → {!was}"
    return mkConst (if was then ``Bool.false else ``Bool.true)
  if turn == .name && pool.contains e then
    unless ← next do return e
    -- The entry before it is the best choice, because it often makes a pair of equal entries.
    let i := (pool.idxOf? e).getD 0
    let some new := (pool.extract 0 i).reverse.find? (kin e) <|> (pool.extract (i+1)).find? (kin e) | return e
    done s!"{called e} → {called new}"
    return new
  if turn == .drop && e.isAppOfArity ``List.cons 3 then
    let here := (← get).1
    if ← next then
      done s!"without entry {here+1}"
      return e.appArg!
  if let some i := judged? e then
    let mut args := e.getAppArgs
    for j in [0:args.size] do
      if j != i then args := args.set! j (← edit turn k args[j]! pool)
    if args[i-1]! != e.getArg! (i-1) then args := args.set! i (mkConst stale)
    return mkAppN e.getAppFn args
  match e with
  | .app g a => return e.updateApp! (← edit turn k g pool) (← edit turn k a pool)
  | .lam _ t b i => return e.updateLambda! i t (← edit turn k b pool)
  | .letE _ t v b nd => return e.updateLet! t (← edit turn k v pool) (← edit turn k b pool) nd
  | .mdata _ b => return e.updateMData! (← edit turn k b pool)
  | .proj _ _ b => return e.updateProj! (← edit turn k b pool)
  | e => return e

/-- Find the instance of each changed condition again. -/
private def mend (e : Expr) : MetaM Expr := do
  if (e.find? (·.isConstOf stale)).isNone then return e
  Meta.transform e (post := fun e => do
    let some i := judged? e | return .continue
    if !(e.getArg! i).isConstOf stale then return .continue
    let inst ← synthInstance (mkApp (mkConst ``Decidable) (e.getArg! (i-1)))
    return .done (mkAppN e.getAppFn (e.getAppArgs.set! i inst)))

/-- Definitions of this file that an expression reads, the nearest first. A `partial` definition hides what it reads. -/
private partial def reach (env : Environment) (e : Expr) : Array Name := Id.run do
  let own (e : Expr) := e.getUsedConstants.filter fun c =>
    (env.getModuleIdxFor? c).isNone && match env.find? c with | some (.defnInfo _) | some (.opaqueInfo _) => true | _ => false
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
    ra.size < rb.size
  let copy (c : Name) := Name.str c "_probe"
  -- A task of the sample writes its messages to the quiet stream too.
  let swap (e : Expr) := e.replace fun | .const c us => if touched.contains c then some (.const (copy c) us) else if c == ``Task.spawn && us == [.zero] then some (.const ``Gamelib.spawn []) else none | _ => none
  -- A change can break a type. The kernel then compares two different values, and that can need years, so it stops early.
  tryCatchRuntimeEx (withOptions (fun o => o.set `maxHeartbeats 4000) do
    let value ← mend value
    for c in sorted do
      let some (.defnInfo d) := env.find? c | return none
      let v := swap (if c == target then value else d.value)
      addAndCompile <| .defnDecl {d with name := copy c, type := swap d.type, value := v, all := [copy c]}
    let name := `_probe_sample
    addAndCompile <| .defnDecl (← mkDefinitionValInferringUnsafe name [] (mkConst ``Bool) (swap sample) .opaque)
    return some name) fun _ => return none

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

/-- A changed sample that runs: its definition, the change and the answer. -/
private abbrev Job := Name × String × Task Answer

/-- The memory of this process in megabytes. It is 0 on a system without `/proc`. -/
private def memory : BaseIO Nat := do
  match ← (IO.FS.readFile "/proc/self/status").toBaseIO with
  | .error _ => return 0
  | .ok text =>
    let line := (text.splitOn "VmRSS:").getD 1 ""
    return ((line.toList.dropWhile (!·.isDigit)).takeWhile (·.isDigit)).foldl (fun n c => 10*n + (c.toNat - 48)) 0 / 1024

/-- A clock for a busy computer. Its thread works all the time and counts the milliseconds that it really gets on a processor. If the computer is busy, the clock is slow, just as the
changes are slow. So the load of the computer does not decide which change is late. The clock is never slower than a thirtieth of the real time, so each wait ends.
Without `/proc` it shows the real time. -/
private structure Clock where
  time : IO.Ref Nat
  stop : IO.Ref Bool

/-- Milliseconds that this thread has spent on a processor. -/
private def worked : BaseIO (Option Nat) := do
  match ← (IO.FS.readFile "/proc/thread-self/schedstat").toBaseIO with
  | .error _ => return none
  | .ok text => return ((text.splitOn " ").head?.bind (·.toNat?)).map (·/1000000)

private def Clock.start : BaseIO Clock := do
  let clock : Clock := ⟨← IO.mkRef 0,← IO.mkRef false⟩
  let tick : BaseIO Unit := do
    let real ← IO.monoMsNow
    let own ← worked
    while !(← clock.stop.get) do
      let past := (← IO.monoMsNow) - real
      match own,← worked with
      -- A system that does not count gives zero all the time.
      | some a,some b =>
        if b = 0 && 1000 < past then clock.time.set past else clock.time.set (max (b-a) (past/30))
      | _,_ =>
        IO.sleep 1
        clock.time.set past
  let _ ← BaseIO.asTask tick .dedicated
  return clock

private def Clock.now (c : Clock) : BaseIO Nat := c.time.get

/-- Wait for the answers of the changed samples in their order, at most until the clock shows `stop` or until the process needs `most` megabytes. Return the first change that makes
the sample fail without an error message, the first one with a message, the definitions without an answer in time and whether the memory ended the wait. The order does not depend on which answer comes first. -/
private def settle (clock : Clock) (jobs : Array Job) (stop most : Nat) : BaseIO (Option String × Option String × Array Name × Bool) := do
  let mut late := #[]
  let mut shaken := none
  let mut heavy := false
  let mut look ← IO.monoMsNow
  for (c,text,job) in jobs do
    while !heavy && !(← IO.hasFinished job) && (← clock.now) < stop do
      IO.sleep 2
      if look + 100 ≤ (← IO.monoMsNow) then
        look ← IO.monoMsNow
        heavy := most < (← memory)
    if ← IO.hasFinished job then
      let a := job.get
      if a.holds == some false then
        if a.noisy then shaken := shaken <|> some text else return (some text,shaken,late,heavy)
    else late := late.push c
  return (none,shaken,late,heavy)

/-- The milliseconds that one batch gets: at least `patience` seconds, and three times the time of the sample without a
change. -/
private def pace (clock : Clock) (own : Task Answer) (start patience most : Nat) : BaseIO Nat := do
  let mut look ← IO.monoMsNow
  while !(← IO.hasFinished own) && (← clock.now) < start + 15000*patience do
    IO.sleep 2
    if look + 100 ≤ (← IO.monoMsNow) then
      look ← IO.monoMsNow
      if most < (← memory) then break
  return max (1000*patience) (3*((← clock.now) - start))

/-- Nothing can stop a change that runs. Count those that still run, so that the check does not start more and more of them. -/
private def running (open_ : IO.Ref (Array Job)) : BaseIO Nat := do
  let left ← (← open_.get).filterM fun (_,_,job) => return !(← IO.hasFinished job)
  open_.set left
  return left.size

private def pulse (clock : Clock) (sample : Expr) (tries : Nat) (tools : List Name) (patience most : Nat) (open_ : IO.Ref (Array Job)) : MetaM Pulse := do
  let env ← getEnv
  let names := reach env sample
  if names.isEmpty then return .detached
  let body (c : Name) : Expr := ((env.find? c).bind (·.value?)).getD (.bvar 0)
  -- No definition has this many places, so the pass only counts and leaves the definition as it is.
  let count := 1000000000
  -- Take the first place of each definition, then the second one, and so on.
  let plan (turns : Array Turn) : Array (Name × Turn × Nat × Array Expr) :=
    let places := (names.filter (!tools.contains ·)).flatMap fun c =>
      let pool := if turns.contains .name then let l := labels env (body c); l.filter fun e => l.any (kin e) else #[]
      turns.map fun t => (c,t,((edit t count (body c) pool).run (0,none)).2.1,pool)
    let depth := places.foldl (fun m p => max m p.2.2.1) 0
    (Array.range depth).flatMap fun k => (places.filter (k < ·.2.2.1)).map fun (c,t,_,pool) => (c,t,k,pool)
  -- Texts and names come last with an extra number of tries, so they take no try from the other changes.
  let first := (plan #[.more,.none,.drop,.flip])
  let second := if tries = 0 then #[] else plan #[.name]
  let opts ← getOptions
  let mut tried := 0
  let mut named := 0
  let mut shaken : Option String := none
  let mut blocked := names.any fun c => match env.find? c with | some (.opaqueInfo _) => true | _ => false
  let mut slow : Array Name := #[]
  let mut jobs : Array Job := #[]
  if most < (← memory) then return .heavy
  -- Changes of an earlier sample can still run.
  let wait := (← clock.now) + 1000*patience
  while 8 ≤ (← running open_) && (← clock.now) < wait do IO.sleep 20
  if 8 ≤ (← running open_) then return .late 0 0
  let some name ← rebuild #[] .anonymous sample sample | return .unbuilt 0
  let env' ← getEnv
  setEnv env
  let start ← clock.now
  let own ← launch env' opts name
  open_.modify (·.push (name,"",own))
  -- If the unchanged sample writes messages too, a message says nothing about the change.
  let loudAnyway : BaseIO Bool := do return (← IO.hasFinished own) && own.get.noisy
  let mut time : Option Nat := none
  for (c,t,k,pool) in first ++ second do
    if t == .name then
      if named ≥ (tries+1)/2 then break
    else if tried ≥ tries then continue
    if slow.contains c then continue
    let (v,_,change) := (edit t k (body c) pool).run (0,none)
    let some change := change | continue
    if let some name ← rebuild names c v sample then
      let env' ← getEnv
      setEnv env
      if t == .name then named := named+1 else tried := tried+1
      jobs := jobs.push (c,s!"{privateToUserName c}: {change}",← launch env' opts name)
    else
      setEnv env
      -- A text in a proof or in a type cannot change alone. That says nothing about the numbers.
      if t != .name then blocked := true
    if jobs.size ≥ 8 then
      let begun ← if time.isNone then pure start else clock.now
      let limit ← match time with | some x => pure x | none => pace clock own start patience most
      time := some limit
      let (found,weak,late,heavy) ← settle clock jobs (begun + limit) most
      open_.modify (· ++ jobs)
      shaken := shaken <|> weak
      if let some text := found <|> (if ← loudAnyway then weak else none) then return .alive text
      slow := slow ++ late
      jobs := #[]
      if heavy || most < (← memory) then return .heavy
      if 8 ≤ (← running open_) then return .late (tried+named) slow.size
  let begun ← if time.isNone then pure start else clock.now
  let limit ← match time with | some x => pure x | none => pace clock own start patience most
  let (found,weak,late,heavy) ← settle clock jobs (begun + limit) most
  open_.modify (· ++ jobs)
  shaken := shaken <|> weak
  if let some text := found <|> (if ← loudAnyway then shaken else none) then return .alive text
  slow := slow ++ late
  if heavy || most < (← memory) then return .heavy
  if let some text := shaken then return .shaken text
  return if !slow.isEmpty then .late (tried+named) slow.size else if blocked then .unbuilt (tried+named) else .idle (tried+named)

/-- Test one sample. Several changes can share too little memory bandwidth and make each answer late. So wait for the late answers, five times as long. If all of them come, test
the sample once more with this limit. If one still runs, it can be endless, and the first result stays. -/
private def patient (clock : Clock) (sample : Expr) (tries : Nat) (tools : List Name) (patience most : Nat) (open_ : IO.Ref (Array Job)) : MetaM Pulse := do
  let first ← pulse clock sample tries tools patience most open_
  let .late .. := first | return first
  let stop := (← clock.now) + 5000*patience
  while 0 < (← running open_) && (← clock.now) < stop do
    IO.sleep 50
    if most < (← memory) then return first
  if 0 < (← running open_) then return first
  pulse clock sample tries tools (5*patience) most open_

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

/-- Test each sample of the named brief, apart from the labels in `skip`, with up to `tries` changes. The numbers in `tools` stay as they are.
The function also writes the samples that take longer than `loud` seconds to the error stream and to the messages. This never changes a result. -/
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
    let open_ ← IO.mkRef #[]
    let most := (← memory) + 1000*room
    let now ← IO.mkRef none
    let stop ← IO.mkRef false
    let times ← IO.mkRef (#[] : Array (String × Nat))
    let _ ← IO.asTask (watch now stop loud) .dedicated
    let clock ← Clock.start
    try chosen.mapM fun (label,e) => do
          let start ← IO.monoMsNow
          now.set (some (label,start))
          let result ← patient clock e tries tools patience most open_
          times.modify (·.push (label,(← IO.monoMsNow) - start))
          return (label,result)
    finally
      stop.set true
      clock.stop.set true
      setEnv env
      let slow := (← times.get).filter (1000*loud ≤ ·.2)
      unless slow.isEmpty do
        logInfo m!"slow samples: {", ".intercalate (slow.toList.map fun (l,t) => s!"'{l}' {t/1000} s")}. A broken version in `broken` saves this time"

end Brief.Probe

/-- An entry for `broken` in `guardBriefSamples`: the label of a sample and its statement about a broken version of the design. The list can have any length. -/
def Brief.fails (label : String) (holds : Bool) : String × Bool := (label,holds)

/-- Reject samples that pass whatever the design says. The check changes the definitions that a sample reads and
expects that some change makes the sample fail. A change makes one number larger or zero, takes one entry out of a list, turns one
truth value around, or replaces a text or a constant such as `Color.red` by another one of the same definition, so that two entries are equal.
The replacements of texts and constants come last. There are at most half as many of them as `tries`. List a sample in `fixed` if none of these changes
can break it, and give the reason next to the list. For a sample that needs a special change, such as a
lock that disappears, give its label and the same statement about a broken version of the design in `broken`. That statement must be false. Write each entry with `Brief.fails`,
because Lean reads a comparison such as `a < b` in a list of 33 or more plain pairs as a `Prop` and gives an error. List a definition in `tools` if its numbers belong to the test and not to the design, such as
the number of runs. A test with zero runs fails for no useful reason. A sample that fails for one change can still be weak, and `tries` limits the search.
A changed list can be too short for a read such as `a[i]!`. Lean then writes a message and goes on with a default value. The check keeps these messages of the changed
samples quiet, also in tasks that the sample starts with `Task.spawn` or `Gamelib.spawn`. If a sample fails only together with such messages, the check reports it as not decided, because the failure can come from the default value and not from the rule.
The check runs eight changes at once, because a change can make a search endless. It waits `patience` seconds for them, or three times the time of
the unchanged sample if that is longer. The seconds are time on a processor, so on a busy computer the check waits longer, and its result does not depend on the load. After a late answer it leaves that definition alone. At the end it waits five times as long for the late answers. If all of them
come, it tests the sample once more with this longer limit. Otherwise it reports the sample as not decided. Nothing can stop
a change that runs, so the check starts no more changes while eight of them have no answer. It then reports the sample as not decided too.
The check also stops when the process needs `room` gigabytes more than at the start. It can read this only on a system with `/proc`, such as Linux.
A change that already runs keeps its memory until the process ends.
It reads only definitions of the current file. It cannot build a change that breaks a type or a proof, or that reaches a recursive definition.
If only such changes remain, it reports the sample as not decided. Give a broken version of the design then.
For a sample in `fixed`, the check cannot confirm the reason if a change has no answer or cannot be built.
A sample that takes longer than `loud` seconds appears on the error stream at once, so you see its name even if a time limit stops the run.
Lean runs each sample once to build `rows`, before this check starts. That time has no names.
A message at the end lists these samples with their times. Both leave the result as it is.
Write each sample in the definition of the brief itself, and use each label once. -/
def guardBriefSamples {K : Type} (rows : List (Brief K)) (root : Name) (fixed : List String := []) (tries : Nat := 48) (tools : List Name := [])
    (patience : Nat := 4) (broken : List (String × Bool) := []) (room : Nat := 6)
    (loud : Nat := 20) : Elab.Command.CommandElabM Unit := do
  let labels := rows.flatMap (·.sampleLabels)
  let found ← Elab.Command.liftTermElabM (Brief.Probe.survey root tries tools patience (broken.map (·.1)) room loud)
  let mut issues := #[]
  if labels.isEmpty then issues := issues.push "the brief has no sample"
  for l in labels.eraseDups do
    if 1 < labels.count l then issues := issues.push s!"sample label '{l}' is repeated"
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
    | .late 0 _ =>
      issues := issues.push s!"sample '{l}' is not decided: eight changes of earlier samples still run. Raise `patience` or give a broken version"
    | .late n k =>
      issues := issues.push s!"sample '{l}' is not decided: {k} of {n} changes gave no answer in {patience} seconds. Raise `patience` or give a broken version"
    | .shaken c =>
      issues := issues.push s!"sample '{l}' is not decided: it fails only when the changed design reads outside of a list or stops with another error message, first after {c}. Give a broken version"
    | .heavy =>
      issues := issues.push s!"sample '{l}' is not decided: the changes needed more than {room} GB of memory. List the numbers of runs in `tools` or give a broken version"
    | .unbuilt n =>
      issues := issues.push s!"sample '{l}' is not decided: it passed after {n} changes, but it also reads parts that the check cannot change. Give a broken version"
    | .idle n => issues := issues.push s!"sample '{l}' passed after {n} changes of the design"
  unless issues.isEmpty do throwError "{String.intercalate "\n" issues.toList}"

end Gamelib.DesignDoc
