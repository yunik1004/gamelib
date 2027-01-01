import Gamelib.Core.Spawn
import Gamelib.Tactic.Brief

/-! Change one number, list entry, truth value, text or constant of a definition, and build a sample again with the
changed copy. `Gamelib.Tactic.Brief.Probe` uses this to find samples that test nothing. -/

namespace Gamelib.DesignDoc.Brief.Probe
open Lean Meta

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

/-- One kind of change. A number becomes larger or zero, a list loses an entry, a truth value turns around, a text or
a constant such as `Color.red` becomes another one of the same definition, or a list entry becomes a copy of the entry before it. -/
inductive Turn where | more | none | drop | flip | name | twin
  deriving BEq

/-- Two texts, or two constants of one type. -/
def kin (a b : Expr) : Bool := match a,b with
  | .lit (.strVal x),.lit (.strVal y) => x != y
  | .const x _,.const y _ => x != y && x.getPrefix == y.getPrefix
  | _,_ => false
private def called : Expr → String
  | .lit (.strVal s) => s!"'{s}'"
  | .const n _ => n.getString!
  | _ => "?"

/-- The texts and the constants without fields in a definition, each once and in their order. A constant must belong to
a type in which no constant has fields. -/
partial def labels (env : Environment) (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  let add := if out.contains e then out else out.push e
  match e with
  | .lit (.strVal _) => add
  | .const n _ => match env.find? n with
    | some (.ctorInfo c) =>
      if c.induct == ``Bool || c.numFields != 0 || c.numParams != 0 then out else
      match env.find? c.induct with
      | some (.inductInfo i) =>
        let plain (k : Name) := (env.find? k) matches some (.ctorInfo {numFields := 0, ..})
        if 1 < i.ctors.length && i.ctors.all plain then add else out
      | _ => out
    | _ => out
  | .app f a => labels env a (labels env f out)
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => labels env b out
  | .letE _ _ v b _ => labels env b (labels env v out)
  | _ => out

/-- Positions seen so far and the change that was made. -/
private abbrev Edit := StateM (Nat × Option String)

/-- The position of the instance after a condition: `decide p inst` and `if c then a else b`. The instance
repeats the values of the condition. -/
private def judged? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``Decidable.decide 2 then some 1
  else if (e.isAppOf ``ite || e.isAppOf ``dite) && 3 ≤ e.getAppNumArgs then some 2 else none

/-- Stands for the instance of a changed condition until `mend` finds the new one. -/
private def stale : Name := `_probe_stale

/-- Change the place at position `k` and count the places of this kind. Skip types of binders and the instances of conditions. -/
partial def edit (turn : Turn) (k : Nat) (e : Expr) (pool : Array Expr := #[]) : Edit Expr := do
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
    let swap (e : Expr) := e.replace fun
      | .lit (.natVal v) => if v = old then some (.lit (.natVal new)) else none
      | _ => none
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
  if turn == .twin && e.isAppOfArity ``List.cons 3 && e.appArg!.isAppOfArity ``List.cons 3 && e.getArg! 1 != e.appArg!.getArg! 1 then
    let here := (← get).1
    if ← next then
      done s!"entry {here+2} → a copy of entry {here+1}"
      return e.updateApp! e.appFn! (e.appArg!.updateApp! (mkApp2 e.appArg!.getAppFn (e.getArg! 0) (e.getArg! 1)) e.appArg!.appArg!)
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

/-- A definition belongs to the design if it stands in the current file or in a module of the same folder. The files `Game.Rules` and
`Game.Levels.One` belong to one design, and a file without a folder stands alone. -/
def owned (env : Environment) (c : Name) : Bool := match env.getModuleIdxFor? c with
  | none => true
  | some i => let folder := env.mainModule.getPrefix
    !folder.isAnonymous && folder.isPrefixOf (env.header.moduleNames[i.toNat]!)

/-- Definitions of the design that an expression reads, the nearest first. A `partial` definition hides what it reads. -/
partial def reach (env : Environment) (e : Expr) : Array Name := Id.run do
  let own (e : Expr) := e.getUsedConstants.filter fun c =>
    owned env c && match env.find? c with | some (.defnInfo _) | some (.opaqueInfo _) => true | _ => false
  let mut out := own e
  let mut i := 0
  while h : i < out.size do
    if let some v := (env.find? out[i]).bind (·.value?) then
      for c in own v do unless out.contains c do out := out.push c
    i := i+1
  return out

/-- Add copies of the definitions that read `target`, with a new value for it, and of the sample. -/
def rebuild (names : Array Name) (target : Name) (value : Expr) (sample : Expr) : MetaM (Option Name) := do
  let env ← getEnv
  let touched := names.filter fun c => c == target || ((env.find? c).bind (·.value?)).any fun v => (reach env v).contains target
  -- Definitions come after the definitions that they read.
  let sorted := touched.qsort fun a b =>
    let ra := ((env.find? a).bind (·.value?)).map (reach env) |>.getD #[]
    let rb := ((env.find? b).bind (·.value?)).map (reach env) |>.getD #[]
    ra.size < rb.size
  let copy (c : Name) := Name.str c "_probe"
  -- A task of the sample writes its messages to the quiet stream too.
  let swap (e : Expr) := e.replace fun
    | .const c us => if touched.contains c then some (.const (copy c) us)
        else if c == ``Task.spawn && us == [.zero] then some (.const ``Gamelib.spawn []) else none
    | _ => none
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
partial def samples (e : Expr) (out : Array (String × Expr) := #[]) : Array (String × Expr) :=
  if e.isAppOfArity ``Finding.sample 2 then
    match e.getArg! 0 with
    | .lit (.strVal s) => out.push (s,e.getArg! 1)
    | _ => out
  else match e with
  | .app f a => samples a (samples f out)
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => samples b out
  | .letE _ _ v b _ => samples b (samples v out)
  | _ => out

end Gamelib.DesignDoc.Brief.Probe
