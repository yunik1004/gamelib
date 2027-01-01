import Gamelib.Tactic.Brief.Probe.Edit
import Gamelib.World.Check.Seen

/-! Find the words that the rules and the tables of a design share, in the source of the definitions. Words are the only link between rules, so a typing mistake breaks a game without any error.

`Words.find` starts at some definitions, for example the list of rules, and follows all definitions of the design and of `Gamelib.World`. It knows which functions read a word, such as
`World.stat`, and
which changes write one, such as an order. It follows a word through arguments, results, fields of records, lists and pairs. So the verb in the data of an attack counts as a verb that a rule reads.

Limits: a text that the program puts together counts by its first part, such as `take:*`. A word whose use the search cannot follow is `loose`, and it never causes a problem. A word in a
field that serves several tables counts for all of them, so a mistake there can stay unseen. -/

namespace Gamelib.DesignDoc.Words
open Lean Gamelib.World.Check

/-- One word and the definitions that hold it in a place where rules read it or write it. `sure` are those of `reads` and `writes` whose place belongs to one table only. A name that is a text on the
screen and a good at the same time is not sure. -/
structure Use where
  word : Word
  reads : List Name := []
  writes : List Name := []
  sure : List Name := []
  deriving Repr, Inhabited

/-- The result of a search. `loose` are texts whose use is unknown. -/
structure Uses where
  all : List Use := []
  loose : List String := []
  deriving Repr, Inhabited

private inductive Role where
  | read | write
  deriving BEq

private structure State where
  parent : Array Nat := #[]
  texts : Array (Nat × String × Name) := #[]
  marks : Array (Nat × Table × Role) := #[]
  named : Std.HashMap (Name × Nat) Nat := {}
  /-- The arguments of a local function, by the node of its result. -/
  inner : Std.HashMap Nat (Array Nat) := {}
  seen : NameSet := {}
  todo : List Name := []

private abbrev M := StateM State

private def fresh : M Nat := modifyGet fun s => (s.parent.size,{s with parent := s.parent.push s.parent.size})
private partial def top (p : Array Nat) (i : Nat) : Nat := let j := p.getD i i; if j == i then i else top p j
private def join (a b : Nat) : M Unit := modify fun s => let (i,j) := (top s.parent a,top s.parent b); if i == j then s else {s with parent := s.parent.set! i j}
private def joinAll (l : List (Option Nat)) : M (Option Nat) := do
  let l := l.filterMap id
  let some a := l.head? | return none
  for b in l.drop 1 do join a b
  return some a
private def mark (i : Option Nat) (t : Table) (r : Role) : M Unit := do if let some i := i then modify fun s => {s with marks := s.marks.push (i,t,r)}
/-- The node of an argument, a result or a field. -/
private def place (c : Name) (k : Nat) : M Nat := do
  if let some i := (← get).named[(c,k)]? then return i
  let i ← fresh
  modify fun s => {s with named := s.named.insert (c,k) i}
  return i

/-- Functions of the world that read a word, with the place of the argument. -/
private def readers : List (Name × Nat × Table) := [
  (``World.stat,2,.stat),(``World.Thing.base,1,.stat),(``World.order?,2,.verb),(``World.Thing.meter?,1,.meter),(``World.Thing.level,1,.meter),(``World.Thing.count,1,.good),
  (``World.Thing.fact?,1,.fact),(``World.Thing.tie,2,.tie),(``World.areasAt,1,.area),(``World.fill,2,.meter),(``World.Change.fill,1,.meter),(``World.Gift.mk,2,.good)]
/-- Constructors that write a word. -/
private def writers : List (Name × Nat × Table) := [
  (``World.Order.mk,1,.verb),(``World.Event.mk,0,.event),(``World.Mark.mk,1,.stat),(``World.Area.mk,1,.area),
  (``World.Change.meter,1,.meter),(``World.Change.stat,1,.stat),(``World.Change.learn,1,.fact),
  (``World.Change.tie,2,.tie),(``World.Gift.mk,2,.good)]
/-- Fields that hold words. -/
private def fields : List (Name × Table) := [
  (``World.Order.verb,.verb),(``World.Event.kind,.event),(``World.Mark.stat,.stat),(``World.Area.kind,.area),(``World.Gift.good,.good),
  (``World.Thing.stats,.stat),(``World.Thing.meters,.meter),(``World.Thing.goods,.good),(``World.Thing.facts,.fact),(``World.soak,.meter)]

private def core (c : Name) : Bool := (``World).isPrefixOf c && [``World,``World.Thing,``World.Order,``World.Event,``World.Mark,``World.Area,``World.Gift,``World.Hit,``World.Touch,``World.Part,
  ``World.Meter,``World.Support,``World.Change,``World.Wave].contains c.getPrefix

/-- The text at the begin of a joined text. -/
private partial def begins (e : Expr) : Option String := match e.getAppFn.constName?,e.getAppArgs with
  | some ``HAppend.hAppend,#[_,_,_,_,a,_] => (begins a).map fun s => if s.endsWith "*" then s else s ++ "*"
  | some ``Append.append,#[_,_,a,_] | some ``String.append,#[a,_] => (begins a).map fun s => if s.endsWith "*" then s else s ++ "*"
  | some ``ToString.toString,#[_,_,a] => begins a
  | _,_ => match e.consumeMData with | .lit (.strVal s) => if s == "" then none else some s | _ => none

/-- A value of this type can carry a word: a text, a pair, a list or an option of them. -/
private partial def carries (t : Expr) : Bool := t.isConstOf ``String || (t.isApp && [``Prod,``List,``Array,``Option].any t.isAppOf && t.getAppArgs.any carries)

/-- Values of these types can hold no word of their own: numbers, things, worlds and records. The fields of a record have their own nodes. -/
private partial def mute (env : Environment) (t : Expr) : Bool := match t.consumeMData with
  | .const c _ => c != ``String && match env.find? c with
    | some (.defnInfo d) => mute env d.value
    | some (.inductInfo _) => true
    | _ => false
  | .sort _ => true
  | .app .. => if [``Prod,``List,``Array,``Option].any t.isAppOf then t.getAppArgs.all (mute env) else
    (t.getAppFn.constName?.bind env.find?).any (· matches .inductInfo _)
  | _ => false
/-- The type of an argument, from 1 on, or of the result, 0. -/
private def typeOf (k : Nat) (t : Expr) : Expr := match k,t with
  | 1,.forallE _ t _ _ => t
  | 0,.forallE _ _ t _ => typeOf 0 t
  | k+2,.forallE _ _ t _ => typeOf (k+1) t
  | _,t => t

private def owned (env : Environment) (c : Name) : Bool := Brief.Probe.owned env c ||
  (env.getModuleIdxFor? c).any fun i => (env.header.moduleNames[i.toNat]?).any fun m => (`Gamelib.World).isPrefixOf m && !(`Gamelib.World.Check).isPrefixOf m

private partial def visit (env : Environment) (home : Name) (e : Expr) (ctx : List Nat) : M (Option Nat) := do
  let text (s : String) : M (Option Nat) := do
    let i ← fresh
    modify fun st => {st with texts := st.texts.push (i,s,home)}
    return some i
  match e with
  | .mdata _ b => visit env home b ctx
  | .lit (.strVal s) => if s == "" then return none else text s
  | .bvar i => return ctx[i]?
  | .lam _ _ b _ =>
    let i ← fresh
    visit env home b (i :: ctx)
  | .letE _ _ v b _ =>
    let i ← if v.consumeMData.isLambda then local_ v ctx else match ← visit env home v ctx with | some i => pure i | none => fresh
    visit env home b (i :: ctx)
  | .proj s i b =>
    let n ← visit env home b ctx
    if s == ``Prod then return n
    match (getStructureFields env s)[i]? with
    | some f => field (s ++ f)
    | none => return none
  | .const c _ => call c #[]
  | .app .. =>
    if let some s := begins e then if s.endsWith "*" then return ← text s
    let f := e.getAppFn
    match f.consumeMData with
    | .const c _ => call c e.getAppArgs
    | f =>
      let n ← visit env home f ctx
      let inner := (n.bind ((← get).inner[·]?)).getD #[]
      for a in e.getAppArgs, k in [0:e.getAppNumArgs] do if let some i := ← visit env home a ctx then if let some j := inner[k]? then join i j
      return n
  | _ => return none
where
  field (f : Name) : M (Option Nat) := do
    if let some (_,t) := fields.find? (·.1 == f) then
      let i ← fresh
      mark (some i) t .read
      return some i
    -- Pairs and other tools of Lean hold words of all tables.
    if core f || !(`Gamelib).isPrefixOf ((env.getModuleIdxFor? f).elim `Gamelib fun i => env.header.moduleNames[i.toNat]!) then return none
    if (env.find? f).any fun i => mute env (typeOf 0 i.type) then return none
    return some (← place f 0)
  /-- A local function or a branch of a match: a node for each argument, and one for the result. -/
  local_ (v : Expr) (ctx : List Nat) : M Nat := do
    let rec go (v : Expr) (l : Array Nat) (ctx : List Nat) : M Nat := match v with
      | .mdata _ b => go b l ctx
      | .lam _ _ b _ => do let i ← fresh; go b (l.push i) (i :: ctx)
      | v => do
        let i ← fresh
        if let some n := ← visit env home v ctx then join n i
        modify fun s => {s with inner := s.inner.insert i l}
        return i
    go v #[] ctx
  /-- The node of an argument of a constructor. A tool of Lean such as a pair or a list has none. -/
  part (c : ConstructorVal) (k : Nat) : M (Option Nat) := do
    if let some (_,_,t) := writers.find? fun w => w.1 == c.name && w.2.1 == c.numParams + k then
      let i ← fresh
      mark (some i) t .read
      return some i
    if !(`Gamelib).isPrefixOf ((env.getModuleIdxFor? c.name).elim `Gamelib fun i => env.header.moduleNames[i.toNat]!) then return none
    if isStructure env c.induct then match (getStructureFields env c.induct)[k]? with
      | some f => field (c.induct ++ f)
      | none => return none
    else if (``World).isPrefixOf c.induct && core c.name then return some (← fresh)
    else if mute env (typeOf (c.numParams+k+1) c.type) then return none else return some (← place c.name (k+1))
  /-- The branches of a match get the parts of the value. -/
  cases (i : InductiveVal) (l : Array Expr) : M (Option Nat) := do
    let first := i.numParams + 1 + i.numIndices
    let whole ← match l[first]? with | some e => visit env home e ctx | none => pure none
    let mut out := []
    for c in i.ctors, k in [0:i.ctors.length] do
      let some (.ctorInfo c) := env.find? c | continue
      let some b := l[first+1+k]? | continue
      let mut b := b.consumeMData
      let mut inner := ctx
      for j in [0:c.numFields] do
        match b with
        | .lam _ _ body _ =>
          let n ← match ← part c j with | some n => pure n | none => match whole with | some n => pure n | none => fresh
          inner := n :: inner
          b := body.consumeMData
        | _ => break
      out := (← visit env home b inner) :: out
    for e in l.extract (first+1+i.ctors.length) l.size do discard <| visit env home e ctx
    joinAll out
  /-- Arguments that are functions see the words of the other arguments. -/
  args (apart : Bool) (l : Array Expr) : M (Array (Option Nat)) := do
    let mut out : Array (Option Nat) := .replicate l.size none
    for h : i in [0:l.size] do unless l[i].consumeMData.isLambda do out := out.set! i (← visit env home l[i] ctx)
    let shared ← if apart then pure none else joinIf l out
    for h : i in [0:l.size] do if l[i].consumeMData.isLambda then out := out.set! i (← under l[i] shared ctx)
    return out
  joinIf (l : Array Expr) (out : Array (Option Nat)) : M (Option Nat) := do
    if l.any (·.consumeMData.isLambda) then joinAll out.toList else return none
  under (e : Expr) (shared : Option Nat) (ctx : List Nat) : M (Option Nat) := match e with
    | .mdata _ b => under b shared ctx
    | .lam _ t b _ => do
      let i ← match shared with | some s => if carries t then pure s else fresh | none => fresh
      under b shared (i :: ctx)
    | e => visit env home e ctx
  call (c : Name) (l : Array Expr) : M (Option Nat) := do
    if let .str i "casesOn" := c then if let some (.inductInfo i) := env.find? i then return ← cases i l
    -- Several definitions share one matcher, so each use reads its body anew.
    if Meta.isMatcherCore env c then
      let some v := (env.find? c).bind (·.value? (allowOpaque := true)) | return none
      let mut v := v
      let mut inner := []
      for e in l do
        unless v.consumeMData.isLambda do break
        let n ← if e.consumeMData.isLambda then local_ e ctx else match ← visit env home e ctx with | some i => pure i | none => fresh
        inner := n :: inner
        v := v.consumeMData.bindingBody!
      return ← visit env home v inner
    let out ← args (owned env c) l
    let arg (k : Nat) : Option Nat := (out[k]?).join
    for (f,k,t) in readers do if f == c then mark (arg k) t .read
    for (f,k,t) in writers do if f == c then mark (arg k) t .write
    if readers.any (·.1 == c) || writers.any (·.1 == c) then return none
    if c == ``World.Thing.mk then
      for (f,i) in (getStructureFields env ``World.Thing).toList.zipIdx do
        if let some (_,t) := fields.find? (·.1 == ``World.Thing ++ f) then mark (arg i) t .write
        if f == `ties then mark (arg i) .tie .write
      return none
    -- The parts of a joined text are no words.
    if (c == ``HAppend.hAppend || c == ``Append.append) && (l[0]?).any (·.isConstOf ``String) then return none
    match c with
    | ``BEq.beq | ``bne | ``Eq | ``Ne | ``instDecidableEqString | ``String.decEq | ``HEq =>
      discard <| joinAll out.toList
      return none
    -- These functions give a part of what they get.
    | ``Option.some | ``Option.getD | ``ite | ``dite | ``cond | ``List.cons | ``List.toArray | ``Array.toList | ``Prod.fst | ``Id.run | ``Pure.pure | ``HAppend.hAppend | ``Append.append |
    ``List.append
    | ``List.contains | ``List.elem | ``Array.contains | ``ToString.toString | ``Option.or | ``HOrElse.hOrElse | ``List.head? | ``List.filter | ``Array.filter | ``List.headD | ``List.getD |
    ``id | ``Array.push
    | ``List.eraseDups | ``List.reverse => joinAll out.toList
    | ``Prod.mk => match arg 2,arg 3 with
      | some a,_ => return some a
      | _,b => return b
    | _ =>
    if let some info := env.getProjectionFnInfo? c then
      if !info.fromClass then return ← field c
    if let some (.ctorInfo i) := env.find? c then
      if !isStructure env i.induct && !core c then
        for k in [0:i.numFields] do if let some n := arg (i.numParams + k) then if let some m := ← part i k then join n m
        return none
      if core c || !isStructure env i.induct || !(`Gamelib).isPrefixOf ((env.getModuleIdxFor? c).elim `Gamelib fun i => env.header.moduleNames[i.toNat]!) then return none
      for (f,k) in (getStructureFields env i.induct).toList.zipIdx do
        if let some n := arg (i.numParams + k) then join n (← place (i.induct ++ f) 0)
      return none
    unless owned env c && ((env.find? c).bind (·.value? (allowOpaque := true))).isSome do return none
    unless (← get).seen.contains c do modify fun s => {s with seen := s.seen.insert c,todo := c :: s.todo}
    -- A function for all types, such as a search in a list, gets words of several tables, so its arguments say nothing about each other.
    if (env.find? c).any fun i => i.type.isForall && i.type.bindingDomain!.isSort then return none
    let some type := (env.find? c).map (·.type) | return none
    for h : k in [0:out.size] do if let some n := out[k] then if !mute env (typeOf (k+1) type) then join n (← place c (k+1))
    if mute env (typeOf 0 type) then return none
    return some (← place c 0)

/-- Search one definition after the other. -/
private partial def work (env : Environment) : M Unit := do
  let c :: rest := (← get).todo | return
  modify fun s => {s with todo := rest}
  if let some v := (env.find? c).bind (·.value? (allowOpaque := true)) then
    let mut v := v
    let mut ctx := []
    let mut k := 1
    while v.consumeMData.isLambda do
      ctx := (← place c k) :: ctx
      v := v.consumeMData.bindingBody!
      k := k+1
    if let some n := ← visit env c v ctx then join n (← place c 0)
  work env

/-- A matcher or a helper of a definition counts as the definition. -/
private partial def owner (c : Name) : Name := match c with
  | .str p s => if s.startsWith "match_" || s.startsWith "_" && !s.startsWith "_private" || s.startsWith "proof_" then owner p else c
  | c => c

/-- The words in all definitions that `roots` use, and in the laws of the world. -/
def find (env : Environment) (roots : List Name) : Uses := Id.run do
  let roots := ``World.step :: roots
  let (_,s) := (work env).run {todo := roots,seen := roots.foldl .insert {}}
  let mut all : Std.HashMap Word (List Name × List Name × List Name) := {}
  let mut known : Std.HashMap Nat (List (Table × Role)) := {}
  for (i,t,r) in s.marks do
    let j := top s.parent i
    let l := known.getD j []
    unless l.contains (t,r) do known := known.insert j ((t,r) :: l)
  let mut loose := []
  for (i,x,c) in s.texts do
    match known.getD (top s.parent i) [] with
    | [] => unless loose.contains x do loose := x :: loose
    | l => for (t,r) in l do
      let (a,b,sure) := all.getD ⟨t,x⟩ ([],[],[])
      let c := owner c
      let put (l : List Name) := if l.contains c then l else c :: l
      all := all.insert ⟨t,x⟩ (let sure := if l.all (·.1 == t) then put sure else sure; if r == .read then (put a,b,sure) else (a,put b,sure))
  let list := all.toList.map fun (w,reads,writes,sure) => ({word := w,reads,writes,sure} : Use)
  return ⟨list.mergeSort fun a b => toString a.word ≤ toString b.word,loose⟩

/-- `take:*` stands for all words that begin with `take:`. -/
def fits (pattern name : String) : Bool := pattern == name || pattern.endsWith "*" && name.startsWith (pattern.dropEnd 1).toString

/-- The kind of an area without its side and its number: `box` for `box1:red`. Rules put these parts together. -/
private def bare (w : Word) : String := if w.table == .area then ((w.name.splitOn ":").headD "").toList.filter (fun c => !c.isDigit && c != '#') |> String.ofList else w.name
private def same (a b : Word) : Bool := a.table == b.table && (fits a.name b.name || fits b.name a.name || a.table == .area && bare a == bare b)

namespace Uses
variable (u : Uses)
def reads (w : Word) : Bool := u.all.any fun x => !x.reads.isEmpty && same x.word w
def writes (w : Word) : Bool := u.all.any fun x => !x.writes.isEmpty && same x.word w
end Uses

private def distance (a b : String) : Nat :=
  let b := b.toList
  let first := List.range (b.length+1)
  let last := a.toList.foldl (init := first) fun row c =>
    let start := row.headD 0 + 1
    ((row.zip (row.drop 1)).zip b).foldl (init := (start,[start])) (fun (left,out) ((slant,up),d) =>
      let n := min (min left up + 1) (slant + if c == d then 0 else 1)
      (n,n :: out)) |>.2.reverse
  last.getLast?.getD 0

/-- The known word that differs least, by at most two letters or by their order. -/
def like? (name : String) (known : List String) : Option String :=
  let sorted (s : String) : List Char := s.toList.mergeSort fun a b => a.val ≤ b.val
  let far (k : String) : Nat := if sorted k == sorted name then 1 else distance k name
  let l := known.filter fun k => k != name && 3 < k.length && far k ≤ (if k.length < 5 then 1 else 2)
  l.foldl (fun best k => if best.all (far k < far ·) then some k else best) none

/-- The mistakes in the words of a game.
* A word stands in the world or in an order, but no rule reads it. This check covers verbs, stats, meters, facts, ties and kinds of areas. Goods and events can be useful without a rule that
knows them.
* A definition of the design reads a word, but nobody writes it. `own` tells which definitions belong to the design. A rule of the library can read words that a game does not use.

`verbs` are the orders that a person can give. `inUse` are the words of real runs, see `Seen.words`. `soak` are the meters that hits empty. -/
def faults (u : Uses) (own : Name → Bool) (inUse : List Word) (verbs soak : List String) : List Fault :=
  -- A rule of the library can tell something that only people read, so a word that only the library writes is no mistake of the design.
  let foreign (w : Word) : Bool := let l := u.all.filter fun x => !x.writes.isEmpty && same x.word w; !l.isEmpty && l.all (!·.writes.any own)
  let inUse := inUse.filter (!foreign ·) ++ verbs.map (⟨.verb,·⟩)
  let hint (w : Word) (known : List String) : String := match like? w.name known with | some k => s!". Did you mean '{k}'?" | none => ""
  let read (t : Table) : List String := u.all.filterMap fun x => if x.word.table == t && !x.reads.isEmpty then some x.word.name else none
  let written : List Word := (inUse ++ u.all.filterMap fun x => if x.writes.isEmpty then none else some x.word).eraseDups
  let here : List Word := (inUse ++ u.all.filterMap fun x => if x.writes.any fun n => own n && x.sure.contains n then some x.word else none).eraseDups
  (here.filter fun w => !(w.table matches .good | .event) && !w.name.endsWith "*" && !u.reads w && !u.loose.contains w.name && !(w.table == .meter && soak.contains w.name)).map (fun w =>
    ⟨toString w,s!"no rule reads the {w}{hint w (read w.table)}"⟩) ++
  u.all.filterMap fun x =>
    let mine := x.reads.filter fun n => own n && x.sure.contains n
    if !mine.isEmpty && !x.word.name.endsWith "*" && !written.any (same · x.word) then
      let who := ", ".intercalate (mine.map (toString ∘ privateToUserName))
      let near := hint x.word (written.filterMap fun w => if w.table == x.word.table then some w.name else none)
      some ⟨s!"missing {x.word}",s!"{who} asks for the {x.word}, but nobody {if x.word.table == .verb then "gives this order" else "writes it"}{near}"⟩
    else none

end Gamelib.DesignDoc.Words
