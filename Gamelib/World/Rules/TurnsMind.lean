import Gamelib.World.Rules.TurnsBoard
import Gamelib.World.Rules.TurnsSkill
import Gamelib.World.Rules.TurnsTable
import Std.Data.HashMap

/-! Strong computer players for everything that happens in turns. A player copies the world as its seat knows it, plays on in the copies with the same rules as the real game, and takes the order
that did best. It needs no model of the game. It works for any number of seats and sides, for orders at the same time, and for closed games at a table.

What the player knows: `veil` deals all hidden cards of each owner again, gives new dice, forgets the facts `secret:...` of others, and with `fog` removes the enemies that no friend sees. So two
worlds that look the same to a seat give the same order. Nobody sees a secret order, because only the rule `turns` holds it and the player starts its copies without it.

The search grows a tree over the orders of all seats. Each seat takes the order that did best for itself, and new orders get a try. After a new place in the tree a quick player goes on. More
tries find better orders, but no number of tries proves an order to be the best. Bluffs need a mix that this search does not find, and the imagined cards do not weigh what others did before. The
price of a choice is `tries` times `depth` choices, each with a few ticks of the whole world. Use a long tick for a game that only has turns.

In a card duel with 22 cards for each side, units, spells and hidden hands, 60 tries won 153.5 of 200 games against the quick player, and 250 tries won 80.5 of 100. Each pair of games used the same
cards with changed seats, and 2.5 standard errors are 17.7 and 12.5 games. This says nothing about other games or about people, so measure your own game in the same way. -/

namespace Gamelib.World.Rules.Turns
open Text
open Lab (Dice)

/-- What the thing `i` sees when it looks at the thing `k`. The fact `guise` of a thing names another thing of the world. Everybody of another side sees its name, kind, stats, body and facts in place
of the true ones. The zone, the ties, the place and how much is left of each meter stay true. Without the fact everybody sees the truth again, so let a reaction take it away, for example at a hit. The
stat `keen` of the one who looks sees through each guise. -/
def seen (w : World) (i k : Id) : Option Thing := (w.thing? k).map fun t => match ((t.fact? "guise").filter (· != "")).bind fun n => (w.find? n).bind w.thing? with
  | none => t
  | some m => if i == k || ownerOf t == some i || 0 < w.stat i "keen" || (w.thing? i).any (fun u => u.side == t.side && t.side != "") then t else
    let keep (f : String × String) : Bool := ["zone","open","turns"].contains f.1
    let meters := t.meters.map fun (n,o) => match m.meter? n with
      | some x => if n == "place" || o.most ≤ o.least then (n,o) else (n,{x with value := x.least + (o.value-o.least)/(o.most-o.least)*(x.most-x.least)})
      | none => (n,o)
    let facts := t.facts.filter keep ++ m.facts.filter fun f => !keep f && f.1 != "guise"
    {t with name := m.name,kind := m.kind,stats := m.stats,meters,facts,parts := if t.parts.isEmpty || m.parts.isEmpty then t.parts else m.parts}

/-- The world as the thing `i` knows it, with everything else dealt by chance. Only the owner's side of a card matters: cards of one owner that `i` does not know change their places with each
other. A thing with a guise is what it seems to be, see `seen`. -/
def veil (w : World) (i : Id) (dice : Dice) (fog : Bool := false) : World := Id.run do
  let (seed,d) := dice.roll (2^53)
  let mut dice := d
  let mut things := w.things
  let mut owners : List (Id × Array Id) := []
  for (t,k) in w.things.zipIdx do
    if t.gone then continue
    if k != i && (t.fact? "guise").any (· != "") then if let some u := seen w i k then things := things.modify k fun _ => u
    if k != i && t.facts.any fun (a,_) => a.startsWith "secret:" then things := things.modify k fun t => {t with facts := t.facts.filter fun (a,_) => !a.startsWith "secret:"}
    if (t.fact? "game").isSome && (t.fact? "state") == some "play" then
      if let some seat := (seatsOf w k).idxOf? i then
        let (x,d) := dice.roll (2^53)
        dice := d
        let n := (((t.fact? "moves").getD "").splitOn ";").countP (· != "")
        things := things.modify k fun t => {t with facts := (t.facts.filter (·.1 != "luck")) ++ [("luck",s!"{n},{seat},{x}")]}
    if (t.fact? "zone").isSome && !knows w i k then
      let o := (ownerOf t).getD k
      owners := if owners.any (·.1 == o) then owners.map fun (p,l) => if p == o then (p,l.push k) else (p,l) else (o,#[k]) :: owners
  for (_,l) in owners do
    let (order,d) := (sample l l.size).with dice
    dice := d
    for a in l, b in order do
      if a == b then continue
      if let (some x,some y) := (w.things[a]?,w.things[b]?) then
        let keep (f : String × String) : Bool := f.1 != "zone" && f.1 != "open"
        things := things.modify a fun t => {t with facts := y.facts.filter (!keep ·) ++ x.facts.filter keep,meters := t.meters.filter (·.1 != "place") ++ y.meters.filter (·.1 == "place")}
  -- Nobody reads the orders of others.
  let w' : World := {w with things,seed,orders := w.orders.filter (·.who == i)}
  if !fog then return w' else
    let friends := (w.all.filter fun (j,t) => !t.parts.isEmpty && !w.hostile i j && (j == i || (w.thing? i).any (·.side == t.side))).map (·.1)
    return {w' with things := w'.things.mapIdx fun j t => if !t.gone && !t.parts.isEmpty && w.hostile i j && !friends.any (w.sees · j) then {t with gone := true} else t}

/-- Somebody must choose now: the mark `asked` is set, and no order or act of this thing is on its way. -/
def choosing (w : World) (i : Id) (t : Thing) : Bool :=
  0 < w.stat i "asked" && (t.fact? "casting").all (· == "") && (t.fact? "way").all (· == "") &&
  ((t.meter? "acts").all (0 < ·.value) || ((sceneOf w i).bind w.thing?).any fun s => s.fact? "turns" == some "answer" || s.fact? "turns" == some "choice") &&
  !w.orders.any (·.who == i) && !w.events.any fun e => e.who == some i && (e.kind == "used" || e.kind == "do" || e.kind == "swing" || e.kind == "asks" || e.kind == "cannot" || e.kind == "arrived")
private def choosers (w : World) : Array Id :=
  if !w.marks.any (·.stat == "asked") then #[] else ((w.marks.filter (·.stat == "asked")).map (·.who)).toList.eraseDups.toArray.filter fun i => (w.thing? i).any (choosing w i)

/-- From -1 to 1: the health and the number of the own side against all enemies, and no enemy left is 1. -/
def standing (w : World) (i : Id) : Float :=
  let (a,b) := w.all.foldl (init := ((0 : Float),(0 : Float))) fun (a,b) (j,t) =>
    if !inPlay t then (a,b) else match t.meter? "health" with
    | none => (a,b)
    | some m =>
      let x := m.value + 0.3*m.most
      if w.hostile i j || w.hostile j i then (a,b+x) else if j == i || (w.thing? i).any (·.side == t.side) then (a+x,b) else (a,b)
  if a + b ≤ 0 then 0 else (a-b)/(a+b)

/-- A computer player. `game` holds the rules of the real game without the players.
* `moves` lists the orders of a seat, the most promising ones first. `worth` rates a world for a seat, best from -1 to 1.
* `score` rates an order at a glance for the quick player. Without tries this quick player is the whole player.
* `tries` copies of the world, each with at most `depth` choices and `ticks` ticks between two of them. `curious` draws the player to orders with few tries.
* `first` above 0 looks only at so many orders at the beginning, and at so many more each time the tries of a place double.
* `slip` is the chance to take any order, for a weaker player. The quick player in the copies takes any order with the chance `loose`. -/
structure Mind (σ : Type) where
  game : Rule σ
  moves : World → Id → Array Order
  worth : World → Id → Float := standing
  score : World → Id → Order → Float := fun _ _ _ => 0
  over : World → Bool := fun _ => false
  tries : Nat := 100
  depth : Nat := 8
  ticks : Nat := 30
  curious : Float := 0.7
  first : Nat := 0
  slip : Float := 0
  loose : Float := 0.3
  fog : Bool := false

namespace Mind
variable {σ : Type} (m : Mind σ)

private structure Place where
  visits : Nat := 0
  rows : Std.HashMap UInt64 (Nat × Float) := {}
private abbrev Tree := Std.HashMap UInt64 Place

private def code (o : Order) : UInt64 :=
  let n (x : Float) : UInt64 := (x*1000).toInt64.toUInt64
  mixHash (mixHash o.verb.hash o.what.hash) (mixHash (mixHash (o.target.elim 7 (·.toUInt64 + 11)) (n o.amount)) (mixHash (n o.aim.x) (mixHash (n o.aim.y) (n o.aim.z))))

/-- The best order at a glance. -/
def quick (w : World) (i : Id) (l : Array Order) (loose : Float) (d : Dice) : Option Order × Dice :=
  let (r,d) := part d
  let (k,d) := d.roll l.size
  if r < loose then (l[k]?,d) else
    -- The dice decide between equal orders.
    let l := l.extract k l.size ++ l.extract 0 k
    (((l.foldl (init := (none : Option (Order × Float))) fun b o => let x := m.score w i o; if b.all (·.2 < x) then some (o,x) else b)).map (·.1),d)

private def choose (p : Place) (l : Array Order) : Option Order := Id.run do
  let open_ := if m.first = 0 then l.size else min l.size (m.first*(1 + (p.visits+1).log2))
  let mut best : Option (Order × Float) := none
  for o in l.extract 0 open_ do
    match p.rows[code o]? with
    | none => return some o
    | some (n,sum) =>
      let x := sum/n.real + m.curious*((p.visits+1).real.log/n.real).sqrt
      if best.all (·.2 < x) then best := some (o,x)
  return best.map (·.1)

/-- What the player learns with all its tries: each order with its tries and its mean worth. -/
def ponder (w : World) (i : Id) (state : σ) (dice : Dice) : Array (Order × Nat × Float) := Id.run do
  let mut tree : Tree := {}
  let mut dice := dice
  for _ in [0:m.tries] do
    let (a,d) := dice.roll (2^53)
    dice := d
    let mut w := veil w i (.ofSeed a) m.fog
    let mut s := state
    let mut h : UInt64 := 17
    let mut fresh := false
    let mut path : List (UInt64 × UInt64 × Id) := []
    for n in [0:m.depth] do
      let mut who := if n = 0 then #[i] ++ (choosers w).filter (· != i) else choosers w
      if 0 < n then for _ in [0:m.ticks] do
        if !who.isEmpty || m.over w then break
        (w,s) := World.step m.game w s
        who := choosers w
      if who.isEmpty || m.over w then break
      let mut orders := #[]
      for j in who do
        let l := m.moves w j
        if l.isEmpty then
          orders := orders.push {who := j,verb := "pass"}
          continue
        let key := mixHash h j.toUInt64
        let p := (tree[key]?).getD {}
        let (o,d) := if fresh && !(n = 0 && j = i) then m.quick w j l m.loose dice else (m.choose p l,dice)
        dice := d
        let some o := o | continue
        orders := orders.push o
        if !fresh || n = 0 && j = i then path := (key,code o,j) :: path
        if p.visits = 0 && n != 0 then fresh := true
      for o in orders do h := mixHash h (code o)
      w := {w with orders := w.orders ++ orders}
      (w,s) := World.step m.game w s
    -- Let the last orders work before the world is rated.
    for _ in [0:4] do (w,s) := World.step m.game w s
    for (key,o,j) in path do
      let x := m.worth w j
      tree := tree.alter key fun p => let p := p.getD {}; let (n,sum) := (p.rows[o]?).getD (0,0); some ⟨p.visits+1,p.rows.insert o (n+1,sum+x)⟩
  let p := (tree[mixHash 17 i.toUInt64]?).getD {}
  return (m.moves w i).filterMap fun o => (p.rows[code o]?).map fun (n,sum) => (o,n,sum/n.real)

/-- The order of the player. It cannot depend on anything that `veil` hides. -/
def decide (w : World) (i : Id) (state : σ) (dice : Dice) : Option Order × Dice :=
  let w' := veil w i dice m.fog
  let l := m.moves w' i
  let (r,d) := part dice
  if l.isEmpty then (none,d) else
  if m.tries = 0 || l.size = 1 || r < m.slip then m.quick w' i l (if r < m.slip then 1 else 0) d else
    let rows := m.ponder w' i state d
    ((rows.foldl (init := (none : Option (Order × Nat × Float))) fun b x => if b.all fun y => y.2.1 < x.2.1 || y.2.1 = x.2.1 && y.2.2 < x.2.2 then some x else b).map (·.1),(d.roll 2).2)

/-- Two worlds that look the same to a seat give the same order, so the player never uses what it cannot know. -/
theorem decide_eq_of_veil_eq {w v : World} {i : Id} {state : σ} {dice : Dice} (h : veil w i dice m.fog = veil v i dice m.fog) : m.decide w i state dice = m.decide v i state dice := by
  simp only [decide,h]

end Mind

/-- What an order does at a glance: harm for enemies and help for friends, each as a part of the full health. Harm for friends counts twice. -/
def Skill.worth (book : List Skill) (w : World) (i : Id) (o : Order) : Float :=
    let changes := if o.verb == "answer" then consequence book w o else ((book.find? (·.name == o.verb)).map (·.preview w o)).getD #[]
    let foe (j : Id) : Bool := w.hostile i j
    changes.foldl (init := 0) fun n (p,c) => match c with
      | .hit h => match w.thing? h.target with
        | some t => match t.meter? "health" with
          | some m =>
            let x := h.amount*w.stat h.target "take" 1*(if h.kind == "" then 1 else w.stat h.target s!"take:{h.kind}" 1)
            let x := min x m.value/max 1 m.most + if m.value ≤ x then 0.5 else 0
            n + p*(if foe h.target then x else -2*x)
          | none => n
        | none => n
      | .fill j "health" x => match (w.thing? j).bind (·.meter? "health") with
        | some m => n + p*(max (m.least - m.value) (min x (m.most - m.value)))/max 1 m.most*(if foe j then -1 else 1)
        | none => n
      | .meter j _ (some _) => n + p*(if j == i then 0.05 else 0.1)
      | .spawn t => if t.parts.isEmpty && t.meters.isEmpty then n else n + 0.2*p
      | .event e => if e.kind == "drawn" then n + 0.1*p else n
      | _ => n

/-- How good it is to go to a cell: near enough to hit the next enemy, and not nearer than necessary. `reach` is in meters. -/
def Cells.worth (b : Cells) (reach : Float) (w : World) (i : Id) (o : Order) : Float := match o.what.toNat?.bind (b.place w) with
  | none => 0
  | some p =>
    let foes := w.all.filter fun (j,t) => !t.parts.isEmpty && inPlay t && w.hostile i j
    let d := foes.foldl (fun m (_,t) => min m (t.at_ - p).length) 1e9
    if 1e8 < d then 0 else if d ≤ reach then 0.05 + 0.02*d/max 1 reach else -0.01*(d - reach)

/-- One step of a pattern: a skill, and the numbers of the steps that can follow. Repeat a number to make it more likely. An empty list goes to the next step, and the last one to the first. -/
structure Habit where
  skill : String
  next : List Nat := []
  deriving Repr, BEq, Inhabited

/-- Enemies with fixed patterns that they announce. A thing with the fact `pattern` follows the list with this name. Its fact `intent` names the skill of its next turn, so everybody can prepare for
it, and the meter `habit` is the number of the step. The best target at a glance gets the skill. If the skill is not possible, the thing passes and goes on with the pattern. -/
def patterns (book : List Skill) (l : List (String × List Habit)) : Rule Unit := .of "patterns" fun w => Id.run do
  let mut out := #[]
  let mut dice := w.dice "patterns"
  for (t,i) in w.things.zipIdx do
    let some name := t.fact? "pattern" | continue
    let some (_,list) := l.find? (·.1 == name) | continue
    if t.gone || list.isEmpty then continue
    let show_ (k : Nat) : Array Change := #[.meter i "habit" (some ⟨k.real,1e6,0⟩),.learn i "intent" ((list[k]?).elim "" (·.skill))]
    if (t.meter? "habit").isNone then out := out ++ show_ 0
    else if choosing w i t then
      let k := (t.level "habit").toUInt64.toNat
      let some h := list[k]? | continue
      let best := ((book.filter (·.name == h.skill)).toArray.flatMap (·.orders w i)).foldl (init := (none : Option (Order × Float))) fun b o =>
        let x := Skill.worth book w i o
        if b.all (·.2 < x) then some (o,x) else b
      let (n,d) := dice.roll (max 1 h.next.length)
      dice := d
      out := (out.push (.order ((best.map (·.1)).getD {who := i,verb := "pass"}))) ++ show_ (h.next.getD n ((k+1) % list.length))
  return out

/-- A computer player in the game. It drives each thing with the fact `mind` equal to `name`, and its orders are the same as those of a person. Put it beside `m.game`, not into it. -/
def minds (name : String) (m : Mind σ) : Rule σ := .keep s!"minds {name}" m.game.start fun w s => Id.run do
  let mut out := #[]
  let mut dice := w.dice s!"minds {name}"
  for i in choosers w do
    if ((w.thing? i).bind (·.fact? "mind")) != some name then continue
    let (o,d) := m.decide w i s dice
    dice := d
    out := out.push (.order (o.getD {who := i,verb := "pass"}))
  return (out,s)

end Gamelib.World.Rules.Turns
