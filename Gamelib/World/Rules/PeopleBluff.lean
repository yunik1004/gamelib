import Gamelib.World.Rules.PeopleBase

/-! Hidden roles and hidden cards: which ones are possible, and moves that somebody claims to be allowed to do.

The first part counts all ways in which the roles can be dealt and weighs each one by the claims that somebody has heard. It is exact for the model of the speakers, and its cost grows with the number
of ways, so a limit stops it. The second part is a rule for claims about cards, doubts and blocks, with a computer player that uses only its own cards, the open cards and the claims. -/

namespace Gamelib.World.Rules.People

/-! ## All possible roles -/

/-- How many of each role there are among `n` seats. One role with a count of zero gets the rest. -/
def Role.counts (l : List Role) (n : Nat) : List (Role × Nat) :=
  let sum := l.foldl (fun s r => s + r.count) 0
  l.map fun r => (r,if r.count == 0 then n - sum else r.count)

/-- All ways to deal the roles to the seats that `fits` allows, and nothing if there are more than `most` of them without `fits`. -/
def casts (l : List Role) (seats : List Id) (fits : Id → Role → Bool := fun _ _ => true) (most : Nat := 20000) : List (List (Id × Role)) :=
  let counts := Role.counts l seats.length
  let fact (n : Nat) : Nat := (List.range n).foldl (fun p k => p*(k+1)) 1
  if most < fact seats.length / counts.foldl (fun p (_,n) => p*fact n) 1 then [] else go counts seats where
  go (c : List (Role × Nat)) : List Id → List (List (Id × Role))
    | [] => [[]]
    | i :: rest => c.flatMap fun (r,n) => if n == 0 || !fits i r then [] else (go (c.map fun (q,m) => if q.name == r.name then (q,m-1) else (q,m)) rest).map ((i,r) :: ·)

/-- The chance that somebody has a role or a team of `names`, over ways with their weights. -/
def chanceOf (ways : List (Float × List (Id × Role))) (i : Id) (names : List String) : Float :=
  let (yes,all) := ways.foldl (init := ((0 : Float),(0 : Float))) fun (y,a) (x,l) => (if l.any fun (j,r) => j == i && (names.contains r.name || names.contains r.team) then y + x else y,a + x)
  if all ≤ 0 then 0 else yes/all

/-- A claim about a role or a team: who says it, about whom, and the word. -/
abbrev Word := Id × Id × String
/-- How well the claims fit to one way. Somebody of `bad` lies with the chance `lies`, and the others are wrong with the chance `error`. -/
def weigh (bad : List String) (error lies : Float) (words : List Word) (way : List (Id × Role)) : Float := words.foldl (init := 1) fun x (i,j,v) =>
  let evil := way.any fun (k,r) => k == i && (bad.contains r.team || bad.contains r.name)
  let true_ := way.any fun (k,r) => k == j && (r.name == v || r.team == v)
  x*(if evil then if true_ then 1 - lies else lies else if true_ then 1 - error else error)

/-- A computer player with the stat `thinker` keeps all claims `role:ID=VALUE` and `team:ID=VALUE` that it is told and sets its tie `suspect` to each member of its group of this kind. The value is ten
times the logarithm of the odds that the member is of `bad`, from -30 to 30. It knows the list of roles, its own role, and its facts `knows:role:ID` and `knows:team:ID`. Use it in place of
`suspicions`, which is quicker and less exact. -/
def deductions (l : List Role) (bad : List String) (kind : String := "group") (error : Float := 0.05) (lies : Float := 0.7) (most : Nat := 20000) : Rule (List (Id × Word)) :=
    .keep "deductions" (fun _ => []) fun w s => Id.run do
  let mut s := s
  let mut fresh : List Id := []
  for e in w.events do
    if e.kind == "looked" then if let some i := e.who then fresh := i :: fresh
    if e.kind == "cast" then
      -- A new game begins, so old words do not count.
      if let some g := e.who then
        let all := members w g
        s := s.filter fun (i,_) => !all.any (·.1 == i)
        fresh := (all.map (·.1)).toList ++ fresh
    if e.kind != "told" then continue
    let (some i,some j) := (e.who,e.whom) | continue
    if !(w.thing? j).any (0 < ·.base "thinker") then continue
    let [k,v] := e.what.splitOn "=" | continue
    let [what,who] := k.splitOn ":" | continue
    let some a := who.toNat? | continue
    if what != "role" && what != "team" || s.contains (j,i,a,v) then continue
    s := (j,i,a,v) :: s
    fresh := j :: fresh
  let mut out := #[]
  for i in fresh.eraseDups do
    let some t := w.thing? i | continue
    if t.base "thinker" ≤ 0 then continue
    let some g := (t.ties.find? fun (g,a,x) => a == "member" && 0 < x && (w.thing? g).any (·.kind == kind)).map (·.1) | continue
    let seats := ((members w g).map (·.1)).toList
    let fits (j : Id) (r : Role) : Bool :=
      let same (key v : String) : Bool := (t.fact? key).all fun x => x == "" || x == v
      (j != i || same "role" r.name) && same s!"knows:role:{j}" r.name && same s!"knows:team:{j}" r.team
    let words := s.filterMap fun (k,x) => if k == i && x.1 != i then some x else none
    let ways := (casts l seats fits most).map fun way => (weigh bad error lies words way,way)
    if ways.isEmpty then continue
    for j in seats do
      if j == i then continue
      let p := max 0.001 (min 0.999 (chanceOf ways j bad))
      out := out.push (setTie w i j "suspect" (10*Float.log10 (p/(1 - p))))
  return (out,s)

/-! ## Claims about cards -/

/-- The good of a card. -/
def card (name : String) : String := s!"card:{name}"
def cardsOf (t : Thing) : List (String × Nat) := t.goods.filterMap fun (g,n) => if 0 < n && g.startsWith "card:" then some ((g.drop 5).toString,n) else none
private def size (l : List (String × Nat)) : Nat := l.foldl (fun n (_,k) => n + k) 0
/-- One card by chance, each with the same chance. -/
private def draw (l : List (String × Nat)) (d : Lab.Dice) : Option String × Lab.Dice := pick d (l.flatMap fun (c,n) => List.replicate n c).toArray

/-- A move `verb` that only the owner of `card` is allowed to do, or everybody if `card` is empty. Nobody needs to show the card. `price` is due at once. `stops` lists cards whose owners can block it.
With `aims` it needs another member as the target, and with `costs` the target then loses a card. With `swap` the one who moves draws so many cards from the deck and puts as many back, all by
chance. `must` names a good and a number: who holds so many
can do nothing but this move. -/
structure Ploy where
  verb : String
  card : String := ""
  price : Bill := []
  stops : List String := []
  aims : Bool := false
  costs : Bool := false
  swap : Nat := 0
  must : Option (String × Nat) := none
  does : World → Id → Option Id → List Change := fun _ _ _ => []

/-- A move that waits for a doubt or a block. -/
structure Claim where
  group : Id
  who : Id
  target : Option Id
  verb : String
  ends : Float
  block : Option (Id × String) := none
  sure : Bool := false
  deriving Repr, Inhabited, BEq

/-- Somebody shows a card and loses it: the one of the fact `spare` if it still has it, or one by chance. The open card is the good `shown:NAME`. -/
private def lose (t : Thing) (i : Id) (d : Lab.Dice) : Array Change × Lab.Dice :=
  let all := cardsOf t
  let (c,d) := draw all d
  let c := ((t.fact? "spare").filter fun s => all.any (·.1 == s)).orElse fun _ => c
  match c with
  | none => (#[],d)
  | some c => (#[.pay [⟨some i,none,card c,1⟩,⟨none,some i,s!"shown:{c}",1⟩] (#[.event {kind := "shows",who := some i,what := c}] ++ if size all ≤ 1 then
    #[.event {kind := "out",who := some i}] else #[])],d)

/-- The members of a group of the kind `kind` hold cards as goods `card:NAME`, and the group itself holds the deck. Each move waits `wait` seconds.
* Another member gives the order `doubt`. If the last claim was true, the one who doubts loses a card, and the card that was shown goes into the deck for a new one. If it was false, the liar loses
  a card and
  the claim falls. A move that falls gives its price back.
* The target, or anybody if there is none, gives the order `block` with a card of `stops` in `what`. Others can doubt this too.
Who may move is the matter of the stat `act`. Doubts and blocks need none. The fact `claim` of the group holds the open move, such as `7 rob`, or nothing. Events: `claims` with the card, `doubted`,
`shows`, `out`, and at the end `carried`, `countered` or `foiled` with the verb. -/
def ploys (l : List Ploy) (wait : Float := 5) (kind : String := "group") : Rule (List Claim) := .keep "ploys" (fun _ => []) fun w s => if s.isEmpty &&
  !w.orders.any (fun o => l.any (·.verb == o.verb)) then (#[],s) else Id.run do
  let groups0 := s.map (·.group)
  let mut s := s
  let mut out := #[]
  let mut dice := w.dice "ploys"
  let groupOf (i : Id) : Option Id := (w.thing? i).bind fun t => (t.ties.find? fun (g,a,x) => a == "member" && 0 < x && (w.thing? g).any (·.kind == kind)).map (·.1)
  let alive (i : Id) : Bool := (w.thing? i).any fun t => !(cardsOf t).isEmpty
  let back (c : Claim) : Array Change := match l.find? (·.verb == c.verb) with | some p => if p.price.isEmpty then #[] else #[.deal (gifts none (some c.who) p.price)] | none => #[]
  for o in w.orders do
    let i := o.who
    let no (why : String) : Change := .event {kind := "unable",who := some i,whom := o.target,what := why}
    if let some p := l.find? (·.verb == o.verb) then
      let some g := groupOf i | continue
      let some t := w.thing? i | continue
      let forced := l.any fun q => q.verb != p.verb && q.must.any fun (good,n) => n ≤ t.count good
      if s.any (·.group == g) || !alive i || w.stat i "act" 1 ≤ 0 || forced || !holds t p.price || p.aims && !o.target.any (fun j => j != i && alive j && groupOf j == some g) then
        out := out.push (no o.verb); continue
      s := {group := g,who := i,target := o.target,verb := p.verb,ends := w.time + wait,sure := p.card == ""} :: s
      out := out.push (.pay (gifts (some i) none p.price) #[.event {kind := "claims",who := some i,whom := o.target,what := p.card}])
    else if o.verb == "doubt" || o.verb == "block" then
      let some g := groupOf i | continue
      let some c := s.find? (·.group == g) | out := out.push (no o.verb); continue
      let some p := l.find? (·.verb == c.verb) | continue
      let rest := s.filter (·.group != g)
      if !alive i then out := out.push (no o.verb); continue
      if o.verb == "block" then
        if c.block.isSome || i == c.who || !p.stops.contains o.what || p.aims && c.target != some i then out := out.push (no "block"); continue
        s := {c with block := some (i,o.what),ends := w.time + wait,sure := false} :: rest
        out := out.push (.event {kind := "claims",who := some i,whom := some c.who,what := o.what})
        continue
      let (who,name) := c.block.getD (c.who,p.card)
      if c.sure || i == who then out := out.push (no "doubt"); continue
      let some t := w.thing? who | continue
      let honest := 0 < t.count (card name)
      out := out.push (.event {kind := "doubted",who := some i,whom := some who,what := name,amount := if honest then 1 else 0})
      let loser := if honest then i else who
      let (x,d) := lose (w.things.getD loser default) loser dice
      dice := d
      out := out ++ x
      if honest then
        let (new,d) := draw ((name,1) :: (((w.thing? g).map cardsOf).getD [])) dice
        dice := d
        if let some new := new then if new != name then out := out.push (.deal [⟨some who,some g,card name,1⟩,⟨some g,some who,card new,1⟩])
        if c.block.isNone then s := {c with sure := true,ends := w.time + wait} :: rest
        else s := {c with sure := true,ends := w.time} :: rest
      else if c.block.isSome then s := {c with block := none,sure := true,ends := w.time} :: rest
      else
        s := rest
        out := out ++ back c ++ #[.event {kind := "foiled",who := some c.who,whom := c.target,what := c.verb}]
  let mut left := []
  for c in s do
    if w.time < c.ends || (c.sure && c.ends == w.time) then
      left := c :: left
      continue
    let some p := l.find? (·.verb == c.verb) | continue
    if (w.thing? c.who).isNone then continue
    if c.block.isSome then out := out.push (.event {kind := "countered",who := some c.who,whom := c.block.map (·.1),what := c.verb}); continue
    if p.aims && !c.target.any alive then out := out.push (.event {kind := "foiled",who := some c.who,whom := c.target,what := c.verb}); continue
    if p.costs then if let some j := c.target then
      let (x,d) := lose (w.things.getD j default) j dice
      dice := d
      out := out ++ x
    if 0 < p.swap then
      -- The new cards come from the deck. Then as many go back from the whole hand.
      let mut hand := ((w.thing? c.who).map cardsOf).getD []
      let mut deck := ((w.thing? c.group).map cardsOf).getD []
      let take (l : List (String × Nat)) (x : String) := l.filterMap fun (y,n) => if x == y then (if n ≤ 1 then none else some (y,n-1)) else some (y,n)
      let add (l : List (String × Nat)) (x : String) := if l.any (·.1 == x) then l.map fun (y,n) => if x == y then (y,n+1) else (y,n) else (x,1) :: l
      let before := hand
      let mut drawn := 0
      for _ in [0:p.swap] do
        let (x,d) := draw deck dice
        dice := d
        if let some x := x then deck := take deck x; hand := add hand x; drawn := drawn + 1
      for _ in [0:drawn] do
        let (x,d) := draw hand dice
        dice := d
        if let some x := x then hand := take hand x
      let count (l : List (String × Nat)) (x : String) : Nat := ((l.find? (·.1 == x)).map (·.2)).getD 0
      let deal := ((before ++ hand).map (·.1)).eraseDups.flatMap fun x => gifts (some c.group) (some c.who) [(card x,count hand x - count before x)] ++
        gifts (some c.who) (some c.group) [(card x,count before x - count hand x)]
      if !deal.isEmpty then out := out.push (.deal deal)
    out := out ++ (p.does w c.who c.target).toArray ++ #[.event {kind := "carried",who := some c.who,whom := c.target,what := c.verb}]
  -- Everybody can see whether a move is open.
  for g in ((groups0 ++ left.map (·.group)).eraseDups) do
    let text := match left.find? (·.group == g) with | some c => s!"{c.who} {c.verb}" | none => ""
    if ((w.thing? g).bind (·.fact? "claim")).getD "" != text then out := out.push (.learn g "claim" text)
  return (out,left)

/-- The chance that `hand` cards out of `all`, of which `good` are of one kind, have at least one of this kind. -/
def holdsOne (all good hand : Nat) : Float := 1 - (List.range hand).foldl (fun p k => p*max 0 ((all - good - k : Nat).real)/max 1 (all - k : Nat).real) 1

/-- The chance, for `i`, that `j` has a card. `copies` lists how many of each card exist. `i` sees its own cards and the open ones. Each claim of the card by `j` in the past multiplies the odds by
`trust`. -/
def cardChance (copies : List (String × Nat)) (w : World) (i j : Id) (name : String) (claimed : Nat := 0) (trust : Float := 2) : Float := match w.thing? i,w.thing? j with
  | some t,some u =>
    let open_ := w.things.foldl (fun n v => if v.gone then n else n + v.goods.foldl (fun n (g,k) => if g.startsWith "shown:" then n + k else n) 0) 0
    let seen := w.things.foldl (fun n v => if v.gone then n else n + v.count s!"shown:{name}") 0 + t.count (card name)
    let p := holdsOne (size copies - open_ - size (cardsOf t)) ((((copies.find? (·.1 == name)).map (·.2)).getD 0) - seen) (size (cardsOf u))
    if p ≤ 0 then 0 else if 1 ≤ p then 1 else let o := p/(1-p)*trust.pow claimed.real; o/(1+o)
  | _,_ => 0

/-- A computer player with the stat `bluffer`. Each `every` seconds, while it may act, it takes the move with the highest `worth` above zero, if no other move is open. The worth of a move that
needs a card which it does not have counts only
with the chance `bluffs`. It doubts a claim if the chance that it is true is below `doubts`, and the target of a move doubts at a chance of 0.2 more. It blocks with a card that it has. -/
structure Bluffer where
  copies : List (String × Nat)
  worth : World → Id → Ploy → Option Id → Float
  bluffs : Float := 0.3
  doubts : Float := 0.25
  trust : Float := 2
  every : Float := 1

/-- The memory counts who has claimed which card. -/
def bluffers (l : List Ploy) (c : Bluffer) (kind : String := "group") : Rule (List (Id × String × Nat)) := .keep "bluffers" (fun _ => []) fun w s => Id.run do
  let mut out := #[]
  let mut s := s
  let mut dice := w.dice "bluffers"
  let groupOf (i : Id) : Option Id := (w.thing? i).bind fun t => (t.ties.find? fun (g,a,x) => a == "member" && 0 < x && (w.thing? g).any (·.kind == kind)).map (·.1)
  let players := w.things.zipIdx.filterMap fun (t,i) => if !t.gone && !(cardsOf t).isEmpty then (groupOf i).map fun g => (i,t,g) else none
  for e in w.events do
    if e.kind == "shows" then if let some i := e.who then s := s.filter fun (j,n,_) => !(j == i && n == e.what)
    if e.kind != "claims" || e.what == "" then continue
    let some i := e.who | continue
    let old := ((s.find? fun (j,n,_) => j == i && n == e.what).map (·.2.2)).getD 0
    let some g := groupOf i | continue
    let mut done := false
    for (j,t,h) in players do
      if h != g || j == i || t.base "bluffer" ≤ 0 || done then continue
      let p := cardChance c.copies w j i e.what old c.trust
      if p < c.doubts + if e.whom == some j then 0.2 else 0 then
        out := out.push (.order {who := j,verb := "doubt",target := some i})
        done := true
      else if e.whom == some j || e.whom.isNone then
        -- The event names no verb, so the card tells which move it is.
        if let some x := (l.find? fun q => q.card == e.what).bind fun q => q.stops.find? fun x => 0 < t.count (card x) then
          out := out.push (.order {who := j,verb := "block",target := some i,what := x})
          done := true
    s := (i,e.what,old + 1) :: s.filter fun (j,n,_) => !(j == i && n == e.what)
  if !due w c.every then return (out,s)
  let asked := w.orders.toList.filterMap fun o => if l.any (·.verb == o.verb) then groupOf o.who else none
  for (i,t,g) in players do
    if t.base "bluffer" ≤ 0 || w.stat i "act" 1 ≤ 0 || ((w.thing? g).bind (·.fact? "claim")).any (· != "") || asked.contains g then continue
    let forced := l.find? fun q => q.must.any fun (good,n) => n ≤ t.count good
    let mut best : Option (Float × Ploy × Option Id) := none
    for p in (match forced with | some q => [q] | none => l) do
      if !holds t p.price then continue
      if p.card != "" && t.count (card p.card) == 0 then
        let (yes,d) := odds dice c.bluffs
        dice := d
        -- Nobody believes in a card when all copies lie open.
        if !yes || ((c.copies.find? (·.1 == p.card)).map (·.2)).getD 0 ≤ w.things.foldl (fun n v => if v.gone then n else n + v.count s!"shown:{p.card}") 0 then continue
      for target in (if p.aims then (players.toList.filter fun (j,_,h) => j != i && h == g).map fun (j,_) => some j else [none]) do
        let v := c.worth w i p target
        if 0 < v && best.all (·.1 < v) then best := some (v,p,target)
    if let some (_,p,target) := best then out := out.push (.order {who := i,verb := p.verb,target})
  return (out,s)

end Gamelib.World.Rules.People
