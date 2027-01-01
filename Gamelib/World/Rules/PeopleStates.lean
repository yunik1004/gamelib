import Gamelib.World.Rules.PeopleBase

/-! Nations, towns, land, war and ruling families.

A nation is a thing without parts whose name is the side of its people, towns and armies. Land is a thing with the stat `land`, and its `side` is its owner. The good `deed:NAME` is the right to own
it. So every trade, gift and treaty can move
a town, and every rule that changes the side of a thing can conquer it. The rules know no map: a nation can also be a crew with two ships.

Agreements such as peace, war, leagues, marriages and loyalty are data for a rule about agreements. The public facts are the sides of land, the ties between nations and the events. A computer ruler
reads only these, its own goods and a rough number for the strength of others. -/

namespace Gamelib.World.Rules.People
open Blockout (Vec)

/-! ## Land -/

def deed (name : String) : String := s!"deed:{name}"
/-- The land of a side. -/
def lands (w : World) (side : String) : Array Id := if side == "" then #[] else w.things.zipIdx.filterMap fun (t,i) => if !t.gone && t.side == side && 0 < t.base "land" then some i else none

/-- The deed follows the land, and the land follows the deed. If the side of a land changes, the nation with that name gets the deed. If a deed changes its holder, the land takes the side of the
new one. Events: `lost` with the land, the old nation and the new side, `ceded` for a deal, and `fallen` for
a nation without land. The memory holds the last side of each land and its last holder. -/
def deeds : Rule (List (Id × String × Option Id)) := .keep "deeds" (fun _ => []) fun w s => if !due w 1 && !w.events.any (·.kind == "dealt") then (#[],s) else Id.run do
  let mut out := #[]
  let mut next := []
  let mut count : List (String × Nat) := []
  let owns := w.things.zipIdx.foldl (init := ([] : List (String × Id))) fun l (t,i) => if t.gone then l else t.goods.foldl (fun l (g,n) => if 0 < n && g.startsWith "deed:" then (g,i) :: l else l) l
  let mut hurt : List (Id × String) := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "land" ≤ 0 then continue
    let d := deed t.name
    let holder := (owns.find? (·.1 == d)).map (·.2)
    let old := s.find? (·.1 == i)
    let head := w.head? t.side
    let sideOf (j : Id) : String := ((w.thing? j).map fun u => if u.parts.isEmpty && u.side == "" then u.name else u.side).getD ""
    let moved := old.any (·.2.1 != t.side)
    let mut side := t.side
    let mut own := holder
    if moved || holder.isNone then
      if holder != head then
        own := head
        if let some j := holder then out := out.push (.deal [⟨some j,none,d,1⟩])
        if let some j := head then out := out.push (.deal [⟨none,some j,d,1⟩])
      if moved then
        let before := (old.map (·.2.1)).getD ""
        hurt := (i,before) :: hurt
        out := out.push (.event {kind := "lost",who := some i,whom := w.head? before,at_ := t.at_,what := t.side})
    else if let some j := holder then
      if sideOf j != t.side then
        side := sideOf j
        hurt := (i,t.side) :: hurt
        out := out ++ #[.side i side,.event {kind := "ceded",who := some i,whom := head,at_ := t.at_,what := side}]
    next := (i,side,own) :: next
    count := match count.find? (·.1 == side) with | some _ => count.map fun (n,k) => if n == side then (n,k+1) else (n,k) | none => (side,1) :: count
  for (i,before) in hurt do
    if before != "" && !count.any (·.1 == before) then if let some h := w.head? before then
      if !out.any (fun c => match c with | .event e => e.kind == "fallen" && e.who == some h | _ => false) then out := out.push (.event {kind := "fallen",who := some h,whom := some i})
  return (out,next)

/-! ## Towns -/

/-- People in a place eat `eats` of `food` each in a day. If the store holds more than `first` and `more` for each person, one more person comes and the store loses this food. Without food a part
`starve` leaves in a day. A mood under `low` takes the part `gloom` of the stat `skill` for each point, and the place leaves its side
with the chance `revolt` in a day. The stat `places` limits the people. -/
structure Town where
  food : String := "food"
  eats : Float := 2
  first : Nat := 10
  more : Nat := 5
  starve : Float := 0.1
  low : Float := 50
  gloom : Float := 0.01
  revolt : Float := 0

/-- The change of the mood in a large and crowded nation, for `Mood.more`: `town` points for each land behind the first and `head` points for each person in this place. -/
def crowding (town head : Float) (w : World) (i : Id) : Float := match w.thing? i with
  | some t => -town*((lands w t.side).size - 1).real - head*t.level "people"
  | none => 0

/-- Towns are the things with the meter `people`. The memory holds the parts of a meal that were not whole. -/
def towns (day every : Float) (c : Town := {}) : Rule (List (Id × Float)) := .keep "towns" (fun _ => []) fun w s => Id.run do
  let now := due w every
  let mut out := #[]
  let mut s := s
  let mut dice := w.dice "towns"
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    let some p := t.meter? "people" | continue
    let sad : Float := match t.meter? "mood" with | some m => max 0 (c.low - m.value) | none => 0
    if 0 < sad then out := out.push (.mark {who := i,stat := "skill",times := max 0 (1 - c.gloom*sad),plus := 0})
    if !now then continue
    let part := every/day
    let need := p.value*c.eats*part + ((s.find? (·.1 == i)).map (·.2)).getD 0
    let meal := (need + 1e-9).floor.toUInt64.toNat
    s := (i,max 0 (need - meal.real)) :: s.filter (·.1 != i)
    let store := t.count c.food
    let eaten := min store meal
    if 0 < eaten then out := out.push (.deal [⟨some i,none,c.food,eaten⟩])
    let grow := c.first + c.more*p.value.floor.toUInt64.toNat
    let room := w.stat i "places"
    if 0 < need && store < max 1 meal then
      let (n,d) := whole dice (p.value*c.starve*part)
      dice := d
      out := out ++ #[.fill i "people" (-n.real),.event {kind := "hunger",who := some i,amount := n.real}]
    else if grow ≤ store - eaten && p.value + 1 ≤ p.most && (room ≤ 0 || p.value + 1 ≤ room) then out := out ++ #[.deal [⟨some i,none,c.food,grow⟩],.fill i "people" 1,
        .event {kind := "grown",who := some i,amount := p.value + 1}]
    if 0 < sad && t.side != "" then
      let (yes,d) := odds dice (1 - (1 - min 1 c.revolt).pow part)
      dice := d
      if yes then out := out ++ #[.side i "",.event {kind := "revolt",who := some i,whom := w.head? t.side,at_ := t.at_}]
  return (out,s)

/-! ## War -/

/-- Two things are at war by their own ties. -/
def atWar (w : World) (i j : Id) : Bool := (w.thing? i).any fun t => t.tie j "peace" < 0

/-- War makes tired. The meter `weary` of a nation rises in a day by `attacker` or `defender` while it has a war, and falls by `rest` in peace. It rises by `loss` for each thing of its side that
goes or whose health gets empty, and by `fall` for each lost land. -/
structure War where
  attacker : Float := 2
  defender : Float := 1
  rest : Float := 3
  loss : Float := 4
  fall : Float := 8
  calls : List String := ["league"]

/-- When a war begins, by the event `agreed` of `war`, the friends of the attacked one by the ties `calls` and those who have the tie `lord` to one of the two join it. They are then at war too, but
no friend fights a friend. When peace comes by `agreed` of `peace`, the ones with a lord stop too. -/
def wars (day every : Float) (c : War := {}) : Rule Unit := .of "wars" fun w => Id.run do
  let mut out := #[]
  let friends (i : Id) (axes : List String) : List Id := ((w.thing? i).map fun t =>
      (t.ties.filterMap fun (j,a,x) => if axes.contains a && 0 < x && (w.thing? j).isSome then some j else none).eraseDups).getD []
  let vassals (i : Id) : List Id := w.heads.toList.filter fun j => (w.thing? j).any (0 < ·.tie i "lord")
  let tire (i : Id) (x : Float) : Change := .fill i "weary" x
  for e in w.events do
    if e.kind == "agreed" && (e.what == "war" || e.what == "peace") then
      let (some a,some b) := (e.who,e.whom) | continue
      if e.what == "war" then
        out := out ++ #[setTie w a b "began" 1]
        let left := a :: vassals a
        let right := b :: (friends b c.calls ++ friends b ["lord"] ++ vassals b).filter fun j => !left.contains j && !(friends j c.calls).contains a
        for i in left do
          for j in right do
            if i == a && j == b || i == j || (friends i c.calls).contains j then continue
            out := out ++ #[setTie w i j "peace" (-1),setTie w j i "peace" (-1),.event {kind := "called",who := some i,whom := some j,what := "war"}]
      else
        out := out ++ #[setTie w a b "began" 0,setTie w b a "began" 0]
        for i in a :: vassals a do for j in b :: vassals b do if !(i == a && j == b) && i != j && atWar w i j then out := out ++ #[setTie w i j "peace" 1,setTie w j i "peace" 1]
    else if e.kind == "lost" then if let some j := e.whom then out := out.push (tire j c.fall)
    else if e.kind == "gone" || e.kind == "empty" && e.what == "health" then
      if let some h := (e.who.bind (w.things[·]?)).bind fun t => if t.side == "" then none else w.head? t.side then if e.who != some h then out := out.push (tire h c.loss)
  if due w every then
    let part := every/day
    for i in w.heads do
      let some t := w.thing? i | continue
      if (t.meter? "weary").isNone then continue
      let foes := t.ties.filter fun (j,a,x) => a == "peace" && x < 0 && (w.thing? j).isSome
      out := out.push (tire i (part*(if foes.isEmpty then -c.rest else if foes.any fun (j,_,_) => 0 < t.tie j "began" then c.attacker else c.defender)))
  return out

/-! ## Ruling families -/

/-- A family. Its people are things with the meter `age` in years and a tie `member` to the nation, and a child has the tie `parent` to its parent. The nation has the tie `ruler` to one person, and
can have the tie `heir`.
Above the age `old`, the chance of death in a year grows by `dies` for each year. A ruler gets a child with the chance `born` in a year from `adult` to `late`, and at most `most` live children.
`next` makes the child.
After the death of a ruler the named heir follows, then the oldest child, and then the oldest other person of the family. A crisis comes with the chance `crisis`, and `cousin` more without a child,
`young` more for a child under `adult` and `named` less for a named heir.
In a crisis, the nation has the meter `turmoil` for `lasts` seconds. Its people and towns then have the part `weak` of the stat `skill`, and each land but the first leaves with the chance `leaves`. -/
structure House where
  year : Float
  every : Float
  old : Float := 40
  dies : Float := 0.006
  adult : Float := 16
  late : Float := 45
  born : Float := 0.16
  most : Nat := 3
  next : World → Id → Thing
  crisis : Float := 0.05
  cousin : Float := 0.5
  young : Float := 0.3
  named : Float := 0.1
  lasts : Float := 60
  weak : Float := 0.7
  leaves : Float := 0.25

/-- The chance of a crisis when this one follows. -/
def House.risk (h : House) (child named : Bool) (age : Float)
    : Float := max 0 (min 1 (h.crisis + (if child then 0 else h.cousin) + (if age < h.adult then h.young else 0) - (if named then h.named else 0)))

/-- The memory holds the children who are about to come: the name, the parent and the nation. Events: `died`, `crowned`, `crisis` and `extinct`. -/
def houses (c : House) : Rule (List (String × Id × Id)) := .keep "houses" (fun _ => []) fun w s => Id.run do
  let mut out := #[]
  let mut s := s
  if !s.isEmpty then
    for e in w.events do
      if e.kind == "born" then if let (some i,some (_,p,h)) := (e.who,s.find? (·.1 == e.what)) then
        s := s.filter (·.1 != e.what)
        out := out ++ #[.tie i p "parent" 1,.tie i h "member" 1]
  for i in w.heads do
    if (w.thing? i).any (0 < ·.level "turmoil") then
      out := out.push (.fill i "turmoil" (-w.tick))
      let side := named w i
      for h : j in [0:w.things.size] do if w.things[j].side == side && !w.things[j].gone then out := out.push (.mark {who := j,stat := "skill",times := c.weak,plus := 0})
  if !due w c.every then return (out,s)
  let part := c.every/c.year
  let mut dice := w.dice "houses"
  let mut dead : List Id := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    let some m := t.meter? "age" | continue
    out := out.push (.fill i "age" part)
    let (yes,d) := odds dice ((m.value - c.old)*c.dies*part)
    dice := d
    if yes then
      dead := i :: dead
      out := out ++ #[.event {kind := "died",who := some i,at_ := t.at_,what := t.name,amount := m.value},.remove i]
  for h in w.heads do
    let some t := w.thing? h | continue
    let some r := tied? t "ruler" | continue
    let live (i : Id) : Option Float := if dead.contains i then none else (w.thing? i).bind fun u => (u.meter? "age").map (·.value)
    let all := (members w h).toList.filterMap fun (i,_) => (live i).map (i,·)
    let children := all.filter fun (i,_) => (w.thing? i).any (0 < ·.tie r "parent")
    match live r with
    | some age =>
      let (yes,d) := if c.adult ≤ age && age ≤ c.late && children.length < c.most && !s.any (·.2.1 == r) then odds dice (c.born*part) else (false,dice)
      dice := d
      if yes then
        let x := c.next w r
        let x := {x with name := if (w.find? x.name).isSome then s!"{x.name} {w.steps}" else x.name,meters := ("age",⟨0,1000,0⟩) :: x.meters.filter (·.1 != "age")}
        s := (x.name,r,h) :: s
        out := out.push (.spawn x)
    | none =>
      let oldest (l : List (Id × Float)) := (l.foldl (init := (none : Option (Id × Float))) fun b x => if b.all (·.2 < x.2) then some x else b)
      let wish := (tied? t "heir").bind fun i => (live i).map (i,·)
      match (wish.orElse fun _ => oldest children).orElse fun _ => oldest all with
      | none => out := out ++ #[setTie w h r "ruler" 0,.event {kind := "extinct",who := some h}]
      | some (i,age) =>
        out := out ++ #[setTie w h r "ruler" 0,setTie w h i "ruler" 1,setTie w i h "member" 3,.event {kind := "crowned",who := some i,whom := some h,amount := age}]
        if wish.isSome then out := out.push (setTie w h i "heir" 0)
        let (yes,d) := odds dice (c.risk (children.any (·.1 == i)) wish.isSome age)
        dice := d
        if yes then
          out := out ++ #[.meter h "turmoil" (some ⟨c.lasts,c.lasts,0⟩),.event {kind := "crisis",who := some h}]
          for (j,k) in (lands w t.name).toList.zipIdx do
            let (off,d) := odds dice c.leaves
            dice := d
            if 0 < k && off then out := out ++ #[.side j "",.event {kind := "revolt",who := some j,whom := some h}]
  return (out,s)

/-! ## A computer ruler -/

/-- What one nation thinks of another one in the end, for a slow change of the tie `liking`: `border` for each pair of lands nearer than `near` meters, at most five, `foe` for a common enemy,
points for each tie, and `claim` for each own land that the other one claims by the fact `claim:NAME`. -/
def opinion (near : Float) (ties : List (String × Float) := [("trade",15),("league",25),("wed",20)]) (border : Float := -4) (foe : Float := 30)
    (claim : Float := -10) (w : World) (i j : Id) : Float := match w.thing? i,w.thing? j with
  | some a,some b =>
    let (x,y) := (lands w a.name,lands w b.name)
    let at_ (k : Id) : Vec := ((w.thing? k).map (·.at_)).getD {}
    let n := x.foldl (fun n k => y.foldl (fun n l => if (at_ k - at_ l).length ≤ near then n+1 else n) n) 0
    let common := w.heads.any fun k => a.tie k "peace" < 0 && b.tie k "peace" < 0
    let wanted := x.foldl (fun n k => if (b.fact? s!"claim:{named w k}") == some "yes" then n+1 else n) 0
    border*(min 5 n : Nat).real + (if common then foe else 0) + ties.foldl (fun s (t,p) => if 0 < a.tie j t then s + p else s) 0 + claim*(wanted : Nat).real
  | _,_ => 0

/-- The strength of a side as others tell it: the stat `might` of all its things, rounded up to a number that `round` divides. -/
def rumored (w : World) (side : String) (round : Float := 25) : Float :=
  let fit (t : Thing) : Float := match t.meter? "health" with | some m => m.value/max 1e-9 m.most | none => 1
  ((w.things.foldl (fun s t => if !t.gone && t.side == side then s + t.base "might"*fit t else s) 0)/round).ceil*round

/-- How a ruler weighs a war. `worth` is the value of a land, `blood` the cost of its own whole strength, and `fear` the part of its own lands that count as lost if a third nation is then stronger
than what is left. A point of `liking` costs `like`, and a point of `weary` costs `tire`. A war needs a value above `least`. -/
structure Aims where
  worth : World → Id → Float := fun w i => 1 + ((w.thing? i).map fun t => t.level "people"/10).getD 0
  blood : Float := 1.5
  fear : Float := 0.5
  like : Float := 0.01
  tire : Float := 0.02
  least : Float := 0

/-- The value of a war of nation `i` against `j`: the lands that it can win and lose by the chance of a victory, its losses, and the third nations. It uses only public lands, ties and rough numbers.
-/
def Aims.value (c : Aims) (w : World) (i j : Id) : Float := match w.thing? i,w.thing? j with
  | some t,some u =>
    let sum (side : String) : Float := (lands w side).foldl (fun s k => s + c.worth w k) 0
    let others := w.heads.toList.filter fun k => k != i && k != j && !(lands w (named w k)).isEmpty
    -- Who already fights the other one helps, and its friends help it.
    let foes := others.foldl (fun s k => if u.tie k "peace" < 0 then s + rumored w (named w k)/2 else s) 0
    let friends := others.foldl (fun s k => if 0 < u.tie k "league" || t.tie k "peace" < 0 then s + rumored w (named w k) else s) 0
    let (a,b) := (rumored w t.name + foes,rumored w u.name + friends)
    if a ≤ 0 then -1e9 else
    let chance := a.pow 4/max 1e-9 (a.pow 4 + b.pow 4)
    let left := (max 0 (1 - (b/a)*(b/a))).sqrt
    let third := others.any fun k => t.tie k "league" ≤ 0 && 1.3*left*rumored w t.name < rumored w (named w k)
    chance*sum u.name - (1 - chance)*sum t.name - c.blood*(1 - left) - (if third then c.fear*sum t.name else 0) - c.like*t.tie j "liking" - c.tire*t.level "weary"
  | _,_ => -1e9

/-- A computer ruler for each thing with the stat `statesman`. Each `every` seconds it does at most one thing for each other nation:
* It attacks an enemy by feeling, below `hate`, if its strength is `edge` times the other one. The strength of the friends of the other one counts too. It has at most one war by its own will.
* It asks for peace if it is more tired than `tired`, and offers `pays` of its coins if it is the weaker one.
* It asks for each agreement of `wishes` if it likes the other one at least as much as the number there.
It takes a proposal if the goods, the feelings and the need for peace are good for it together. The stat `bold` of its own makes it attack sooner. It begins no war
while it is more tired than a quarter of `tired`. `alarm` is fear of another one, for example of a nation close to a goal, and counts against the feeling. With `gift` above zero it gives so many coins
to a stronger nation that it does not like, by the order `give`.
With `aims` it weighs each war instead of `hate` and `edge`: it attacks only the nation with the best value, and it asks for peace and accepts it when the value of its war is below zero. -/
structure Ruler where
  every : Float := 10
  hate : Float := -20
  edge : Float := 1.3
  tired : Float := 40
  pays : Float := 0.25
  wishes : List (String × Float) := [("trade",0),("league",30)]
  money : String := "coin"
  worth : String → Float := fun g => if g.startsWith "deed:" then 100 else 1
  alarm : World → Id → Id → Float := fun _ _ _ => 0
  gift : Nat := 0
  aims : Option Aims := none

def Ruler.value (r : Ruler) (b : Bill) : Float := b.foldl (fun s (g,n) => s + r.worth g*n.real) 0

def rulers (r : Ruler := {}) : Rule Unit := .of "rulers" fun w => Id.run do
  let mut out := #[]
  let say (i j : Id) (verb what : String) : Change := .order {who := i,verb,target := some j,what}
  for e in w.events do
    if e.kind != "proposed" then continue
    let (some i,some j) := (e.who,e.whom) | continue
    let some t := w.thing? j | continue
    if t.base "statesman" ≤ 0 then continue
    let (name,rest) := match e.what.splitOn " with " with | [a,b] => (a,b) | _ => match e.what.splitOn " for " with | [a,b] => (a," for " ++ b) | _ => (e.what,"")
    let (give,want) := match rest.splitOn " for " with | [a,b] => ((bill? a).getD [],(bill? b).getD []) | _ => ((bill? rest).getD [],[])
    let like := t.tie i "liking"
    let feel := if let (some c,"peace") := (r.aims,name) then -50*c.value w j i
        else if name == "peace" then t.level "weary" - r.tired/2 + (if rumored w t.name < rumored w (named w i) then 30 else 0)
        else match r.wishes.find? (·.1 == name) with | some (_,x) => like - x | none => -1000
    out := out.push (say j i (if 0 ≤ feel + r.value give - r.value want then "consent" else "decline") name)
  if !due w r.every then return out
  for i in w.heads do
    let some t := w.thing? i | continue
    if t.base "statesman" ≤ 0 then continue
    let mine := rumored w t.name
    let mut fights := t.ties.any fun (_,a,x) => a == "peace" && x < 0
    let prey := r.aims.bind fun c => (w.heads.foldl (init := (none : Option (Float × Id))) fun b j =>
      if j == i || (lands w (named w j)).isEmpty || 0 < t.tie j "league" then b else let x := c.value w i j; if c.least < x && b.all (·.1 < x) then some (x,j) else b).map (·.2)
    for j in w.heads do
      if j == i then continue
      let some u := w.thing? j | continue
      if (lands w u.name).isEmpty then continue
      let like := t.tie j "liking"
      let war := t.tie j "peace" < 0
      let theirs := rumored w u.name
      if war then
        if r.tired ≤ t.level "weary" || r.aims.any fun c => c.value w i j < 0 then
          let n := if mine < theirs then ((t.count r.money).real*r.pays).floor.toUInt64.toNat else 0
          out := out.push (say i j "propose" (if n == 0 then "peace" else s!"peace with {n} {r.money}"))
        continue
      let helpers := u.ties.foldl (fun s (k,a,x) => if a == "league" && 0 < x && k != i then s + rumored w (named w k) else s) 0
      let wants := if r.aims.isSome then prey == some j else like - r.alarm w i j < r.hate + t.base "bold" && t.tie j "league" ≤ 0 && r.edge*(theirs + helpers) ≤ mine
      if !fights && wants && t.level "weary" ≤ r.tired/4 && 0 < mine then
        fights := true
        out := out.push (say i j "propose" "war")
      else if let some (n,_) := r.wishes.find? fun (n,x) => x ≤ like && t.tie j n ≤ 0 then out := out.push (say i j "propose" n)
      else if 0 < r.gift && like < 0 && mine < theirs && 4*r.gift ≤ t.count r.money then out := out.push (.order {who := i,verb := "give",target := some j,what := r.money,amount := r.gift.real})
  return out

end Gamelib.World.Rules.People
