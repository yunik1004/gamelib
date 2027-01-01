import Gamelib.Tactic.Brief.Probe.Edit
import Lean.Meta.Eval

/-! Run a part of a brief while you work on it. A brief with simulations can need minutes, and most changes touch only some rows. -/

namespace Gamelib.DesignDoc
open Lean Meta

/-- The rows in the source of a brief: the key and the findings, both as expressions. -/
private partial def rowsOf (e : Expr) (out : Array (Expr × Expr) := #[]) : Array (Expr × Expr) :=
  if e.isAppOfArity ``Brief.mk 5 then out.push (e.getArg! 1,e.getArg! 4)
  else match e with
  | .app f a => rowsOf a (rowsOf f out)
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => rowsOf b out
  | .letE _ _ v b _ => rowsOf b (rowsOf v out)
  | _ => out

private unsafe def readUnsafe (α : Type) [Inhabited α] (type e : Expr) : MetaM α := evalExpr α type e
@[implemented_by readUnsafe] private opaque readValue (α : Type) [Inhabited α] (type e : Expr) : MetaM α

/-- A value as text, at most 200 characters, or nothing if Lean cannot print it. -/
private def valueOf (e : Expr) : MetaM (Option String) := do
  if e.hasLooseBVars then return none
  try
    let s ← readValue String (mkConst ``String) (← mkAppM ``reprStr #[e])
    let s := " ".intercalate ((s.splitOn "\n").map (·.trimAscii.toString))
    return some (if s.length ≤ 200 then s else (s.take 200).toString ++ " …")
  catch _ => return none

/-- The values that a failed sample compares. The search opens `&&`, `||`, `!` and conditions, and shows the parts that are false. -/
private partial def explain (e : Expr) (wish : Bool := true) : MetaM (Array String) := do
  if e.isAppOfArity ``Decidable.decide 2 then return ← explain (e.getArg! 0) wish
  if e.isAppOfArity ``Bool.and 2 || e.isAppOfArity ``Bool.or 2 || e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
    return (← explain (e.getArg! 0) wish) ++ (← explain (e.getArg! 1) wish)
  if e.isAppOfArity ``Bool.not 1 || e.isAppOfArity ``Not 1 then return ← explain (e.getArg! 0) !wish
  if e.isAppOfArity ``Eq 3 && (e.getArg! 2).isConstOf ``Bool.true then return ← explain (e.getArg! 1) wish
  if e.hasLooseBVars then return #[]
  let isProp ← isProp e
  let truth ← try readValue Bool (mkConst ``Bool) (← if isProp then mkAppOptM ``Decidable.decide #[some e,none] else pure e) catch _ => return #[]
  if truth == wish then return #[]
  let sign := if e.isAppOf ``LE.le then some "≤" else if e.isAppOf ``LT.lt then some "<" else if e.isAppOf ``BEq.beq || e.isAppOf ``Eq then some "==" else none
  let args := e.getAppArgs
  if let some sign := sign then
    let shown ← (args.extract (args.size-2)).mapM fun a => return (← valueOf a).getD "?"
    return #[s!"{shown[0]!} {sign} {shown[1]!} is {truth}"]
  let mut shown := #[]
  for a in args do
    let type ← inferType a
    if type.isSort || type.isForall || (← isProp? type) || (← isClass? type).isSome then continue
    if let some s ← valueOf a then shown := shown.push s
  return #[s!"{e.getAppFn.constName?.getD `it} is {truth} for {", ".intercalate shown.toList}"]
where isProp? (t : Expr) : MetaM Bool := return (← whnf t).isProp

/-- Run only the samples of the rows in `keys` and show the result and the time of each one. `root` names the definition of the brief. Write a key as text, for example
`"3"`. With an empty list, the command runs all samples and so shows which ones are slow. A failed sample also shows the values that it compares, for example `75 ≤ 70 is false`.

Put the line after the definition of the brief and before the guards, and write `#exit` below it, so that Lean stops there. The answer is a warning, and a build with `warningAsError` stops
at it. So nobody forgets the line in a finished brief. The command does not look for weak samples and checks no topics. -/
def Brief.draft (root : Name) (keys : List String := []) : Elab.Command.CommandElabM Unit := Elab.Command.liftTermElabM <|
  withTheReader Core.Context (fun c => {c with maxHeartbeats := 0}) do
  let some (.defnInfo d) := (← getEnv).find? root | throwError "'{root}' is not a definition"
  let text := mkConst ``String
  let rows ← (rowsOf d.value).mapM fun (k,f) => do
    if k.hasLooseBVars then throwError "a key of '{root}' depends on a local variable"
    return (← readValue String text (← mkAppM ``toString #[k]),f)
  for k in keys do unless rows.any (·.1 == k) do throwError "'{root}' has no row '{k}'. Its keys: {rows.map (·.1)}"
  let mut lines := #[]
  for (k,f) in rows do
    unless keys.isEmpty || keys.contains k do continue
    for (label,e) in Brief.Probe.samples f do
      if e.hasLooseBVars then
        lines := lines.push s!"row {k}, not run, because it depends on a local variable: {label}"
        continue
      let start ← IO.monoMsNow
      let holds ← withOptions (fun o => o.setBool `Elab.async false) (readValue Bool (mkConst ``Bool) e)
      let ms := (← IO.monoMsNow) - start
      lines := lines.push s!"row {k}, {if holds then "passed" else "FAILED"} in {ms/1000}.{ms%1000/100} s: {label}"
      unless holds do
        for s in ← withOptions (fun o => o.setBool `Elab.async false) (explain e) do lines := lines.push s!"    {s}"
  logWarning m!"draft of '{root}'. Delete this line before the build.\n{"\n".intercalate lines.toList}"

end Gamelib.DesignDoc
