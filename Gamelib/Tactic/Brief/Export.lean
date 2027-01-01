import Gamelib.Tactic.Brief.Aims
import Gamelib.Verification.Balance.Stored
import Lean.Meta.Eval

/-! Turn a complete brief into text for a reader who does not run Lean. No design needs an exporter of its own: the command reads the rows, the aims and the source of each linked definition.

The text holds the definitions as they stand in the source, with their docstrings. If a row links a list or another value that a calculation makes, the text also shows the value, up to a limit.
A value without `Repr` shows the fields that have one, and a list its length. Below each sample stand the numbers that it compares: shares, counts, means, limits and stored trials, also those inside
of the checks of the design that it calls. At most eight of them stand there, each with at most 300 letters. A check of all entries of a list shows the number of each entry. Numbers under other
bound variables, and those of recursive checks, stay out. To read
them, the command calculates them a second time. This module sends nothing.
`evaluate review` of the evaluation project calls the command on a copy of the file. In this copy the guards do nothing, so a brief with a failing guard can be read too. -/

namespace Gamelib.DesignDoc
open Lean Meta

/-! ## Data -/

/-- A sample with its result and the basis of its limit. -/
structure Brief.Export.Sample where
  label : String
  passed : Bool
  basis : String := ""
  /-- The measured numbers behind the result, such as `rate main = 41`. -/
  numbers : List String := []
  deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- One row in words. `links` names definitions of `Brief.Export.items`. -/
structure Brief.Export.Row where
  key : String
  title : String
  aim : String := ""
  samples : List Sample := []
  reviews : List String := []
  /-- Open choices and conflicts of the source. -/
  open_ : List String := []
  /-- Holes that the author already admits. -/
  gaps : List String := []
  links : List String := []
  deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- The text of one definition. `uses` names other definitions of the design. -/
structure Brief.Export.Item where
  name : String
  text : String
  uses : List String := []
  deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- A whole brief in words. `intro` holds the introductions of its files. -/
structure Brief.Export where
  name : String
  intro : String := ""
  rows : List Export.Row
  items : List Export.Item := []
  deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

namespace Brief.Export

private def basisText : Basis → String
  | .derived _ r => s!"derived: {r}"
  | .reported place r => s!"reported in {place}: {r}"
  | .assumed r => s!"assumed: {r}"
  | .advised r => s!"advised by an AI evaluator: {r}"
  | .fitted r => s!"set after the result: {r}"

/-- The rows in words. Rows and aims belong together by the text of their keys. -/
def rowsOf {K : Type} [ToString K] (rows : List (Brief K)) (aims : List (Aim K)) : List Row := rows.map fun r =>
  let aim := (aims.find? fun a => toString a.key == toString r.key).map (·.resolve r)
  let evidence := (aim.map (·.evidence)).getD []
  let played (t : String) := " ".intercalate ((evidence.flatMap fun | .play u l => if t == u then l else [] | _ => []).map fun p =>
    s!"[Played on {p.date}: the aim {if p.held then "held" else "did not hold"}. {p.observed}]")
  { key := toString r.key, title := r.title, aim := (aim.map (·.player)).getD "", gaps := (aim.map (·.gaps)).getD [], links := r.links.map toString
    samples := r.findings.filterMap fun
      | .sample l b => some ⟨l,b,(evidence.findSome? fun | .limit s x => if s == l then some (basisText x) else none | _ => none).getD "",[]⟩
      | _ => none
    reviews := r.findings.filterMap fun | .review t => some (if (played t).isEmpty then t else s!"{t} {played t}") | _ => none
    open_ := r.findings.filterMap fun | .option t => some s!"Open choice: {t}" | .conflict t => some s!"Conflict: {t}" | _ => none }

/-! ## Text -/

variable (x : Brief.Export)

private def bullets (title : String) (l : List String) : String := if l.isEmpty then "" else s!"{title}\n" ++ String.join (l.map fun t => s!"- {t}\n")

/-- The titles and the aims, for a reader of one part. -/
def summary : String := s!"Brief: {x.name}\n{x.intro}\n\nAll rows:\n" ++ String.join (x.rows.map fun r => s!"- Row {r.key}, {r.title}. Aim: {if r.aim.isEmpty then "none" else r.aim}\n")
/-- A row without its definitions. Without `bases`, the limits have no basis and the samples no numbers. -/
def Row.head (r : Row) (bases : Bool := true) : String :=
  let measured (s : Sample) := if bases && !s.numbers.isEmpty then s!"{s.label}\n  Measured: {"; ".intercalate s.numbers}" else s.label
  s!"# Row {r.key}: {r.title}\nAim: the player … {if r.aim.isEmpty then "(no aim)" else r.aim}\n" ++
  bullets "Calculated and true:" ((r.samples.filter (·.passed)).map fun s => if bases && !s.basis.isEmpty then measured {s with label := s!"{s.label} ({s.basis})"} else measured s) ++
  bullets "Calculated and FALSE:" ((r.samples.filter (!·.passed)).map measured) ++ bullets "A person must still check:" r.reviews ++ bullets "Open:" r.open_ ++ bullets "The author admits:" r.gaps
/-- All rows with the names of their definitions, for a reader who looks at the whole. -/
def overview : String := s!"Brief: {x.name}\n{x.intro}\n\n" ++ "\n".intercalate (x.rows.map fun r =>
  r.head false ++ if r.links.isEmpty then "" else s!"Definitions: {", ".intercalate (r.links.map fun n => (n.splitOn ".").getLastD n)}\n")

/-- The definitions of a row: first the linked ones, then those that they use, the nearest first. -/
def reach (r : Row) : List Item × List Item := Id.run do
  let find (n : String) := x.items.find? (·.name == n)
  let direct := r.links.eraseDups.filterMap find
  let mut out := direct.toArray
  let mut i := 0
  while h : i < out.size do
    for n in out[i].uses do
      if !out.any (·.name == n) then if let some y := find n then out := out.push y
    i := i+1
  return (direct,out.toList.drop direct.length)

/-- Cut a long text at the ends of lines. A line that is longer than `most` letters stays whole. -/
def pieces (most : Nat) (t : String) : List String :=
  if t.length ≤ most then [t] else
  let (out,now) := (t.splitOn "\n").foldl (init := (#[],"")) fun ((out,now) : Array String × String) l =>
    if !now.isEmpty && most < now.length+l.length then (out.push now,l++"\n") else (out,now++l++"\n")
  (out.push now).toList

/-- One part for one reader: the rows in it and their text. -/
structure Part where
  rows : List String
  text : String
  deriving Repr, DecidableEq, Inhabited

/-- Split the brief by rows into parts of about `most` letters. Each linked definition stands with each row that links it, but only one time in a part. Definitions behind them stand one time in the
whole, at most `extra` letters for each row, and the text names those that are left out. A row that is too long goes on in the next part, and a short rest joins the last part. -/
def parts (most : Nat := 150000) (extra : Nat := 12000) : List Part := Id.run do
  let mut out : Array Part := #[]
  let mut rows : Array String := #[]
  let mut text := ""
  let mut here : List String := []
  let mut shown : List String := []
  for r in x.rows do
    let (direct,behind) := x.reach r
    let head := r.head
    if !text.isEmpty && most < text.length+head.length then
      out := out.push ⟨rows.toList,text⟩
      rows := #[]; text := ""; here := []
    rows := rows.push r.key
    text := text++"\n"++head
    let mut left := extra
    let mut missing : List String := []
    let mut todo : Array (String × String) := #[]
    for y in direct do
      if here.contains y.name then todo := todo.push (y.name,s!"`{y.name}` stands above.")
      else for p in pieces most y.text do todo := todo.push (y.name,p)
    for y in behind do
      if here.contains y.name || shown.contains y.name || direct.any (·.name == y.name) then continue
      if y.text.length ≤ left then
        left := left-y.text.length
        todo := todo.push (y.name,y.text)
      else missing := y.name :: missing
    for (n,t) in todo do
      if most < text.length+t.length && text.length != head.length+1 then
        out := out.push ⟨rows.toList,text⟩
        rows := #[r.key]; here := []
        text := s!"\n# Row {r.key}: {r.title} (the next part of its definitions)\nAim: the player … {r.aim}\n"
      text := text++"\n"++t++"\n"
      here := n :: here
      shown := n :: shown
    if !missing.isEmpty then text := text++s!"\nNot shown here: {", ".intercalate missing.reverse}.\n"
  if !text.isEmpty then
    -- A short rest joins the part before it.
    match out.back? with
    | some p => if 4*text.length < most then out := out.pop.push ⟨(p.rows ++ rows.toList).eraseDups,p.text++text⟩ else out := out.push ⟨rows.toList,text⟩
    | none => out := out.push ⟨rows.toList,text⟩
  return out.toList

/-- The whole text. Quotes of a reader must come from it. -/
def text : String := x.summary ++ "\n" ++ x.overview ++ "\n" ++ "\n".intercalate ((x.rows.map (·.head)) ++ x.items.map (·.text))
/-- A mark of all rows and definitions. Another text gives another mark. -/
def mark : String := toString (hash (toJson x).compress)

/-! ## Read a compiled design -/

/-- The module of a constant, or `here` for the present file. -/
private def home (env : Environment) (here c : Name) : Name := match env.getModuleIdxFor? c with | some i => env.header.moduleNames[i.toNat]! | none => here

/-- The definition of the source that made a constant. A field or a constructor belongs to its type, and generated parts belong to nothing. -/
private partial def origin? (env : Environment) (c : Name) : MetaM (Option Name) := do
  let c := if let some (.ctorInfo i) := env.find? c then i.induct else if let some p := env.getProjectionFnInfo? c then p.ctorName.getPrefix else c
  if c.isInternalDetail || c.hasMacroScopes || (← isInstance c) then return none
  if (← findDeclarationRanges? c).isSome then return some c
  return none

/-- The source of a definition, with its docstring. -/
private def source? (root : System.FilePath) (here : Name) (files : IO.Ref (NameMap FileMap)) (c : Name) : MetaM (Option String) := do
  let some r ← findDeclarationRanges? c | return none
  let m := home (← getEnv) here c
  let map ← if (← getEnv).getModuleIdxFor? c |>.isNone then getFileMap else match (← files.get).find? m with
    | some x => pure x
    | none =>
      let x := (← IO.FS.readFile (modToFilePath root m "lean")).toFileMap
      files.modify (·.insert m x)
      pure x
  return some (String.Pos.Raw.extract map.source (map.ofPosition r.range.pos) (map.ofPosition r.range.endPos))

/-- A value in at most `most` letters. -/
def value {A : Type} [Repr A] (most : Nat) (a : A) : String :=
  let t := (repr a).pretty 180
  if t.length ≤ most then t else s!"{t.take most} … ({t.length} letters)"
/-- A list in at most `most` letters. Of a long list, for example a trial, only the first three entries. -/
def values {A : Type} [Repr A] (most : Nat) (l : List A) : String :=
  let all := if l.length ≤ 200 then value most l else ""
  if l.length ≤ 20 || (l.length ≤ 200 && !all.endsWith " letters)") then s!"{l.length} entries: {all}" else s!"{l.length} entries, and the first three are {value most (l.take 3)}"

/-- A list whose entries have no `Repr`. `show_` gives a text for one entry. -/
def valuesBy {A : Type} (most : Nat) (show_ : A → String) (l : List A) : String :=
  let t := ", ".intercalate ((l.take 3).map show_)
  let t := if t.length ≤ most then t else s!"{t.take most} …"
  if l.length ≤ 3 then s!"{l.length} entries: [{t}]" else s!"{l.length} entries, and the first three are [{t}]"

/-- An expression for the text of a value. Without `Repr`, a structure shows its fields and a list its length. `none`: nothing of it is readable. -/
private partial def shown? (most : Nat) (a : Expr) (depth : Nat := 3) : MetaM (Option Expr) := do
  let type ← whnf (← inferType a)
  if type.isForall || type.isSort || (← isProof a) then return none
  let readable (t : Expr) : MetaM Bool := do try return (← synthInstance? (← mkAppM ``Repr #[t])).isSome catch _ => return false
  if type.isAppOfArity ``Array 1 then return ← shown? most (← mkAppM ``Array.toList #[a]) depth
  if type.isAppOfArity ``List 1 then
    if ← readable type.appArg! then return some (← mkAppM ``values #[mkNatLit most,a])
    let f ← withLocalDeclD `x type.appArg! fun x => do
      let t := (← if depth == 0 then pure none else shown? most x (depth-1)).getD (mkStrLit "…")
      mkLambdaFVars #[x] t
    return some (← mkAppM ``valuesBy #[mkNatLit most,f,a])
  if ← readable type then return some (← mkAppM ``value #[mkNatLit most,a])
  let .const n _ := type.getAppFn | return none
  let env ← getEnv
  if depth == 0 || !isStructure env n || isClass env n then return none
  let mut out : Array Expr := #[]
  for f in getStructureFields env n do
    try
      if let some t ← shown? most (← mkProjection a f) (depth-1) then out := out.push (← mkAppM ``HAppend.hAppend #[mkStrLit s!"{f} := ",t])
    catch _ => pure ()
  if out.isEmpty then return none
  return some (← mkAppM ``String.intercalate #[mkStrLit ", ",← mkListLit (mkConst ``String) out.toList])

/-- Whether the source does not show the value: it calls a function. Numbers, signs and fractions are no functions here. -/
private def calculated (v : Expr) : MetaM Bool := do
  let env ← getEnv
  let plain := [``OfNat.ofNat,``OfScientific.ofScientific,``Neg.neg,``HDiv.hDiv,``Div.div,``List.toArray,``Nat.cast,``Int.cast]
  -- Default values of fields and the parts of numbers and names are no calculation.
  let hidden (c : Name) : Bool := c.components.any (fun n => n.toString.endsWith "_default") || (c.components.getLast?.any (·.toString.startsWith "inst")) || [`Float,`Rat,`Lean].contains c.getRoot
  v.getUsedConstants.anyM fun c => do
    if plain.contains c || hidden c || c.isInternalDetail || (← isInstance c) then return false
    let some (.defnInfo i) := env.find? c | return false
    return i.type.isForall

/-- The value of a linked definition, if it has one that the source does not show. `cut` is the namespace that the text leaves out. -/
private def worth? (c : Name) (cut : String) (most : Nat := 4000) : MetaM (Option String) := do
  let some (.defnInfo i) := (← getEnv).find? c | return none
  if i.type.isForall || !i.levelParams.isEmpty || !(← calculated i.value) then return none
  try
    let some text ← shown? most (mkConst c) | return none
    let t ← unsafe Meta.evalExpr String (mkConst ``String) text
    let t := (t.replace cut "").replace ".000000" ""
    return some (if t.length ≤ 2*most then t else s!"{t.take (2*most)} …")
  catch _ => return none

/-! ## The numbers behind a sample -/

/-- Whether a type holds numbers, and whether all its parts are numbers, names or signs. -/
private partial def numeric (type : Expr) (depth : Nat := 4) : MetaM (Bool × Bool) := do
  let type ← whnfR type
  let .const n _ := type.getAppFn | return (false,false)
  if [``Nat,``Int,``Rat,``Float].contains n then return (true,true)
  if [``String,``Bool,``Char].contains n then return (false,true)
  if depth == 0 then return (false,false)
  if [``List,``Array,``Option].contains n then return ← numeric type.appArg! (depth-1)
  let env ← getEnv
  if (← isEnumType n) then return (false,true)
  if !isStructure env n || isClass env n then return (false,false)
  let c := getStructureCtor env n
  let mut t ← instantiateForall (← inferType (mkConst c.name type.getAppFn.constLevels!)) (type.getAppArgs.take c.numParams)
  let mut some_ := false
  while t.isForall do
    if t.bindingBody!.hasLooseBVars then return (false,false)
    let (a,b) ← numeric t.bindingDomain! (depth-1)
    if !b then return (false,false)
    some_ := some_ || a
    t := t.bindingBody!
  return (some_,true)

/-- A pair as a pair of its parts, so that a pattern can open it. -/
private partial def opened (e : Expr) : MetaM Expr := do
  let type ← whnfR (← inferType e)
  if type.isAppOfArity ``Prod 2 then mkAppM ``Prod.mk #[← opened (← mkAppM ``Prod.fst #[e]),← opened (← mkAppM ``Prod.snd #[e])] else return e

/-- The stored shares with these names, in words. -/
def shares {S : Type} (t : Lab.StoredTrials S) (names : List String) : List String := names.map fun n => match t.rows.find? (·.name == n) with
  | some r => s!"{n}: {Lab.of100 r.wins.rate} in {r.games} games"
  | none => s!"{n}: no trial"
/-- The stored means with these names, in words. -/
def means {S : Type} (t : Lab.StoredMeans S) (names : List String) : List String := names.map fun n => match t.rows.find? (·.name == n) with
  | some r => s!"{n}: mean {Lab.decimal (r.sum/(max 1 r.games : Nat))} in {r.games} games"
  | none => s!"{n}: no trial"

/-- A pair of the two parts of one pair is that pair again. -/
private def closed (e : Expr) : Expr :=
  if !e.isAppOfArity ``Prod.mk 4 then e else
  let (a,b) := (e.appFn!.appArg!,e.appArg!)
  if a.isAppOfArity ``Prod.fst 3 && b.isAppOfArity ``Prod.snd 3 && a.appArg! == b.appArg! then a.appArg! else e

/-- The numbers for each entry: `each` holds the variables with their lists, the outer one first. The result is the name and the list of all numbers. -/
private def overall (cut : String) (each : Array (Expr × Expr)) (m : Expr) : MetaM (String × Expr) := do
  let show_ (e : Expr) : MetaM String := do
    let t := " ".intercalate (((((← ppExpr e).pretty 180).replace cut "").splitToList (·.isWhitespace)).filter (!·.isEmpty))
    return if t.length ≤ 120 then t else s!"{t.take 120} …"
  let m ← Core.transform m (post := fun e => return .done (closed e))
  let mut name ← show_ m
  let mut e := m
  let mut many := false
  for (x,l) in each.reverse do
    if e.containsFVar x.fvarId! then
      name := s!"{name} for each {← show_ x} of {← show_ l}"
      e ← mkAppM (if many then ``List.flatMap else ``List.map) #[← mkLambdaFVars #[x] e,l]
      many := true
  return (name,e)

/-- The value of which this is a part. -/
private partial def part (e : Expr) : Expr := if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then part e.appArg! else e

/-- The largest parts of a check that hold numbers and need a calculation, with their names. Checks and verdicts of the design open up, at most `depth` deep. -/
private partial def measures (owned : Name → Bool) (cut : String) (e : Expr) (depth : Nat := 3) (each : Array (Expr × Expr) := #[]) (found : Array (String × Expr) := #[]) :
    MetaM (Array (String × Expr)) := do
  if 24 ≤ found.size then return found
  let go (e : Expr) (depth : Nat) (found : Array (String × Expr)) := measures owned cut e depth each found
  match e with
  | .mdata _ b => go b depth found
  | .letE _ _ v b _ => go (b.instantiate1 v) depth found
  | .lam _ _ b _ => go b depth found
  | .bvar _ | .sort _ | .lit _ | .forallE .. | .mvar _ => return found
  | _ =>
    let parts (found : Array (String × Expr)) : MetaM (Array (String × Expr)) := do
      let mut found := found
      if let .proj _ _ b := e then found ← go b depth found
      if e.getAppFn.isLambda then found ← go e.getAppFn depth found
      for a in e.getAppArgs do found ← go a depth found
      return found
    if e.hasLooseBVars then return ← parts found
    let type ← whnfR (← inferType e)
    if let .reduced e ← reduceMatcher? e then return ← go e depth found
    if (e.isAppOf ``List.all || e.isAppOf ``List.any) && e.getAppNumArgs == 3 then
      let l := e.getAppArgs[1]!
      let found ← go l depth found
      let .forallE n d _ _ ← whnf (← inferType e.appArg!) | return found
      return ← withLocalDeclD n.eraseMacroScopes d fun x => do measures owned cut (e.appArg!.beta #[← opened x]) depth (each.push (x,l)) found
    if type.isSort && !type.isProp then return found
    let verdict ← match type with | .const n _ => isEnumType n | _ => pure false
    for (holds,told) in [(``Lab.StoredTrials.holds,``shares),(``Lab.StoredMeans.holds,``means)] do
      if e.isAppOfArity holds 4 then
        let m ← overall cut each (← mkAppM told #[e.getAppArgs[1]!,e.getAppArgs[2]!])
        return ← go e.appArg! depth (found.push ("stored trials",m.2))
    if type.isProp || verdict then
      if let .const c us := e.getAppFn then
        if let some (.defnInfo i) := (← getEnv).find? c then
          -- The compiled form of a recursion says nothing to a reader.
          let recursive := i.value.getUsedConstants.any fun k => k == ``WellFounded.fix || k == ``WellFounded.Nat.fix || k.getString! == "brecOn" || k.getString! == "rec"
          if depth != 0 && owned c && !recursive then
            return ← go ((i.value.instantiateLevelParams i.levelParams us).beta e.getAppArgs) (depth-1) found
      return ← parts found
    if (← isProof e) || (← isClass? type).isSome || type.isForall then return found
    let (some_,all) ← numeric type
    if !(some_ && all) then return ← parts found
    let known ← match e with
      | .const c _ => match (← getEnv).find? c with | some (.defnInfo i) => pure (!(← calculated i.value)) | _ => pure true
      | _ => pure (!(← calculated e))
    if known || (part e).isFVar then return found
    let m ← overall cut each e
    return if found.any (·.2 == m.2) then found else found.push m

/-- For each sample of a term: an expression with its label and the texts of its numbers. -/
private partial def numbersOf (owned : Name → Bool) (cut : String) (e : Expr) : MetaM (Array Expr) := do
  let samples ← IO.mkRef (#[] : Array Expr)
  let seen ← IO.mkRef ({} : NameSet)
  let rec visit (e : Expr) : MetaM Unit := do
    if e.isAppOfArity ``Finding.sample 2 then samples.modify (·.push e)
    else match e with
      | .app f a => visit f; visit a
      | .lam _ _ b _ | .mdata _ b | .proj _ _ b => visit b
      | .letE _ _ v b _ => visit v; visit b
      | .const c _ =>
        if owned c && !(← seen.get).contains c then
          seen.modify (·.insert c)
          if let some (.defnInfo i) := (← getEnv).find? c then
            if (i.type.getUsedConstants.any fun k => k == ``Brief || k == ``Finding) then visit i.value
      | _ => pure ()
  visit e
  let mut out := #[]
  for e in ← samples.get do
    if e.hasLooseBVars then continue
    try
      let mut texts : Array Expr := #[]
      for (name,m) in ← measures owned cut e.appArg! do
        if texts.size == 8 then break
        if let some t ← shown? 300 m then
          texts := texts.push (← mkAppM ``HAppend.hAppend #[mkStrLit s!"{name} = ",t])
      if !texts.isEmpty then out := out.push (← mkAppM ``Prod.mk #[e.appFn!.appArg!,← mkListLit (mkConst ``String) texts.toList])
    catch _ => pure ()
  return out

/-- A definition of the library: its type and the first part of its docstring. -/
private def foreign (c : Name) : MetaM (Option String) := do
  let some i := (← getEnv).find? c | return none
  let doc := ((← findDocString? (← getEnv) c).getD "").trimAscii.toString
  let type := (← ppExpr i.type).pretty 180
  let cut (n : Nat) (s : String) := if s.length ≤ n then s else (s.take n).toString ++ " …"
  return some s!"/-- From the library gamelib. {cut 500 doc} -/\n{c} : {cut 500 type}"

/-- Read the briefs of a file. `module` is its real name, and `root` is the folder of its project. All definitions in the folder of the module count as the design. `pick` chooses one brief by a
part of
its namespace if the file has several. -/
def read (module : Name) (root : System.FilePath) (pick : String := "") : MetaM Brief.Export := do
  let env ← getEnv
  let folder := module.getPrefix
  let owned (c : Name) := let m := home env module c; m == module || (!folder.isAnonymous && folder.isPrefixOf m)
  let constants := env.constants.foldStage2 (fun l c i => (c,i) :: l) []
  let elements (c : ConstantInfo) (of_ : Name) : Bool := match c.type with | .app (.const ``List _) (.app (.const n _) _) => n == of_ | _ => false
  let found := constants.filter fun (c,i) => elements i ``Brief && !c.isInternalDetail
  let roots := found.filter fun (c,_) => c.getString! == "brief" && (pick.isEmpty || c.getPrefix.components.any (·.toString == pick))
  let roots := if roots.isEmpty && pick.isEmpty then found else roots
  let [(brief,_)] := roots
    | throwError "{if roots.isEmpty then "This file has no brief" else "This file has several briefs"}{if pick.isEmpty then "" else s!" '{pick}'"}. Choose one with --brief: \
        {(found.filter (·.1.getString! == "brief")).map fun (c,_) => c.getPrefix.getString!}"
  let aims := constants.filter fun (c,i) => elements i ``Brief.Aim && c.getPrefix == brief.getPrefix && !c.isInternalDetail
  let aims := (aims.find? (·.1.getString! == "aims")).or aims.head?
  let list ← match aims with
    | some (a,_) => mkAppM ``rowsOf #[mkConst brief,mkConst a]
    | none => do
      let b ← inferType (mkConst brief)
      mkAppM ``rowsOf #[mkConst brief,← mkAppOptM ``List.nil #[some (mkApp (mkConst ``Brief.Aim) b.appArg!.appArg!)]]
  let cut := brief.getPrefix.toString ++ "."
  let pair ← mkAppM ``Prod #[mkConst ``String,← mkAppM ``List #[mkConst ``String]]
  let measured ← numbersOf owned cut (mkConst brief)
  let rowType ← mkAppM ``List #[mkConst ``Row]
  -- One evaluation calculates the constants of the design only one time. If a number cannot be calculated, each one goes alone.
  let (rows,numbers) ← try
      unsafe Meta.evalExpr (List Row × List (String × List String)) (← mkAppM ``Prod #[rowType,← mkAppM ``List #[pair]]) (← mkAppM ``Prod.mk #[list,← mkListLit pair measured.toList])
    catch _ => do
      let rows ← unsafe Meta.evalExpr (List Row) rowType list
      let numbers ← measured.filterMapM fun m => do try return some (← unsafe Meta.evalExpr (String × List String) pair m) catch _ => return none
      pure (rows,numbers.toList)
  -- If two samples share a label, nobody can tell their numbers apart.
  let labels := rows.flatMap fun r => r.samples.map (·.label)
  let fill (s : Sample) : Sample := if labels.count s.label != 1 then s else
    {s with numbers := ((numbers.lookup s.label).getD []).map fun t => " ".intercalate ((((t.replace cut "").replace ".000000" "").splitToList (·.isWhitespace)).filter (!·.isEmpty))}
  let rows := rows.map fun r => {r with samples := r.samples.map fill}
  let files ← IO.mkRef {}
  let mut items : Array Item := #[]
  let mut seen : NameSet := {}
  let mut todo : Array (Name × Name) := #[]
  for l in (rows.flatMap (·.links)).eraseDups do
    let c := l.toName
    -- A link to a field shows its type, under the name of the link.
    let o := (← origin? env c).getD c
    todo := todo.push (o,c)
  let linked := todo.map (·.2)
  -- All values together get this many letters.
  let mut room := 40000
  let mut i := 0
  while h : i < todo.size do
    let (c,name) := todo[i]
    i := i+1
    if seen.contains name then continue
    seen := seen.insert name
    if !owned c then
      if let some t ← foreign c then items := items.push ⟨name.toString,t,[]⟩
      continue
    let some t ← source? root module files c | continue
    let info := env.find? c
    let body := match info with
      | some (.inductInfo v) => (v.ctors.filterMap env.find?).foldl (fun l (k : ConstantInfo) => l ++ k.type.getUsedConstants) #[]
      | some v => v.type.getUsedConstants ++ ((v.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
      | none => #[]
    let mut uses : Array Name := #[]
    for k in body do
      if owned k then if let some o ← origin? env k then if o != c && !uses.contains o then uses := uses.push o
    let value ← if linked.contains name && room != 0 then worth? c cut (min room 4000) else pure none
    room := room-((value.map (·.length)).getD 0)
    let t := match value with | some v => s!"{t}\nValue of `{c.getString!}`: {v}" | none => t
    items := items.push ⟨name.toString,t,uses.toList.map toString⟩
    for o in uses do todo := todo.push (o,o)
  let docs (m : Name) := ((getModuleDoc? env m).getD #[]).map (·.doc)
  let own := (getMainModuleDoc env).toArray.map (·.doc)
  let near := env.header.moduleNames.filter fun m => !folder.isAnonymous && folder.isPrefixOf m
  let first (l : Array String) := (l.find? fun d => !d.trimAscii.toString.startsWith "##").map (·.trimAscii.toString)
  let intro := ((first own).toList ++ near.toList.filterMap fun m => first (docs m)).eraseDups
  return {name := brief.getPrefix.toString, intro := "\n".intercalate intro, rows, items := items.toList}

/-- Write the brief of this file as JSON: the file, the folder of the project, the real name of the module, and a part of the namespace or an empty text. -/
syntax (name := exportBrief) "#export_brief " str str ident str : command
@[command_elab exportBrief] private def elabExport : Elab.Command.CommandElab := fun
  | `(#export_brief $out:str $root:str $m:ident $pick:str) => do
    if (← MonadLog.hasErrors) then throwError "The file has errors, so the brief is not complete"
    let x ← Elab.Command.liftTermElabM (read m.getId root.getString pick.getString)
    IO.FS.writeFile out.getString ((toJson x).compress ++ "\n")
  | _ => Elab.throwUnsupportedSyntax

end Brief.Export

/-! ## A copy without guards -/

namespace Brief.Export.Quiet
/-- With `open scoped Gamelib.DesignDoc.Brief.Export.Quiet`, the checks of a file do nothing. Only the exporter opens this. -/
scoped macro_rules
  | `(run_cmd $_:doSeq) => return mkNullNode
  | `(#guard $_:term) => return mkNullNode
end Brief.Export.Quiet

end Gamelib.DesignDoc
