import Gamelib.Simulation.CardDuel.Sources

/-! Rules with `lead`: one unit of each player stands in front and the others wait behind it. This file holds damage by strikes, ails, prizes, growth into another card and the end of the duel. -/

namespace Gamelib.CardDuel

def front? (d : CardDuel) (s : Side) : Option Body := (d.seat s).field.find? (·.id = (d.seat s).front)

/-- A unit gets an ail. Sleep, numbness and a daze take the place of each other. -/
def Body.sicken (b : Body) (x : Ail) : Body :=
  let turns : Ail → Bool := fun | .sleep | .numb | .daze => true | _ => false
  {b with ails := x :: b.ails.filter fun y => y != x && !(turns x && turns y)}

/-- The unit neither uses a strike nor retreats. -/
def Body.helpless (b : Body) : Bool := b.ails.contains .sleep || b.ails.contains .numb

/-- This unit comes to the front. The old one gets well and loses what effects lent it for a time. -/
def setFront (d : CardDuel) (s : Side) (id : Nat) : CardDuel := d.edit s fun p =>
  if p.front = id then p else {p with front := id,field := p.field.map fun b => if b.id = p.front then {b with ails := [],loans := b.loans.filter (·.1 == .stay),brief := ((b.loans.filter (·.1 == .stay)).foldl (fun n x => n.join x.2) {})} else b}

/-- Damage to a unit outside a fight of units, for cards that listen. -/
private def scar (r : Rules) (d : CardDuel) (id n : Nat) : CardDuel :=
  match d.body? id with
  | none => d
  | some (t,b) =>
    let e := d.touch id (wound r n false)
    match e.body? id with | some (_,c) => if c.health < b.health then e.note r .hurt t b.card id (b.health-c.health) else e | none => e

/-- The damage of a strike before a shield: the attack of the source adds to it, then `Card.weak` of a front unit changes it, and then the defense takes away from it. -/
def smiteOf (r : Rules) (d : CardDuel) (source id n : Nat) : Nat :=
  match d.body? id with
  | none => 0
  | some (t,b) =>
    let by_ := (d.body? source).map (·.2)
    let n := n + by_.elim 0 (·.force)
    let kind := by_.bind (·.fact? r r.typed)
    let weak := if (d.seat t).front != id then [] else ((r.cards[b.card]?).elim [] (·.weak)).filter fun x => kind == some x.1
    (((weak.foldl (fun (n : Int) (_,times,plus) => max 0 (n*times+plus)) n) - b.wall).toNat)

def smite (r : Rules) (d : CardDuel) (source id n : Nat) : CardDuel := if n = 0 then d else scar r d id (smiteOf r d source id n)

/-- A unit hurts itself in a daze. -/
def stumble (r : Rules) (d : CardDuel) (id : Nat) : CardDuel := scar r d id r.ails.2.2

/-- After each turn the front units suffer from their ails, and coins end some of them. In a dream no coin helps. -/
def checkup (r : Rules) (d : CardDuel) : CardDuel := (d.around d.active).foldl (init := d) fun d s =>
  match d.front? s with
  | none => d
  | some b =>
    let coin (d : CardDuel) (x : Ail) : CardDuel :=
      if !b.ails.contains x || d.dream.isSome then d else
      let (k,dice) := d.dice.roll 2
      let d := {d with dice,news := d.news+1}
      if k = 0 then d.touch b.id fun b => {b with ails := b.ails.erase x} else d
    let d := if b.ails.contains .poison then scar r d b.id r.ails.1 else d
    let d := if b.ails.contains .burn then scar r d b.id r.ails.2.1 else d
    let d := coin (coin d .burn) .sleep
    if d.acts s then d.touch b.id fun b => {b with ails := b.ails.erase .numb} else d

/-- A player takes so many prizes. -/
def claim (d : CardDuel) (s : Side) (k : Nat) : CardDuel := if k = 0 then d else {d with news := d.news+1}.edit s fun p => {p with hand := p.prizes.take k ++ p.hand,prizes := p.prizes.drop k}

/-- Units without health give prizes to the active player, or in the own turn of their player to the opponent whom that player faces. Call it before `tidy` takes them away. -/
def award (r : Rules) (d : CardDuel) : CardDuel :=
  if r.prizes = 0 then d else d.sides.foldl (init := d) fun d s =>
    let k := ((d.seat s).field.map fun b => if b.health = 0 then (r.cards[b.card]?).elim 1 (·.prize) else 0).sum
    d.claim (if (d.foes s).contains d.active then d.active else d.foe s) k

/-- A player who took all prizes wins, and so does a player whose opponent has no unit. If both players reach equally many of these ends, nobody wins. At a table of more than two, a player without a unit
is out, and the others go on. -/
def verdict (r : Rules) (d : CardDuel) : CardDuel :=
  if !r.lead || !d.opening.isEmpty || d.over then d else
  if !d.more.isEmpty then
    let lost := d.sides.filter fun s => (d.seat s).field.isEmpty
    match if r.prizes = 0 then [] else d.sides.filter fun s => (d.seat s).prizes.isEmpty with
    | [] => d.fallen r lost
    | l => match l.filter (!lost.contains ·) with
      | s :: rest => {d with result := some (if rest.all (d.allied s ·) then .won s else .tie)}
      | [] => {d with result := some .tie}
  else
  let points (s : Side) : Nat := (if 0 < r.prizes && (d.seat s).prizes.isEmpty then 1 else 0) + if (d.seat (d.foe s)).field.isEmpty then 1 else 0
  let (x,y) := (points 0,points 1)
  if x = 0 && y = 0 then d else {d with result := some (if x = y then .tie else .won (if x < y then 1 else 0))}

/-- Units onto which this card can grow now. In rules with `lead` nobody can do it in the first turn of a player. -/
def grounds (r : Rules) (d : CardDuel) (s : Side) (c : Card) : List Nat := c.base.elim [] fun k =>
  if r.lead && d.lap ≤ 1 then [] else ((d.seat s).field.filter fun b => b.up && b.since < d.turn && (b.card = k || (r.cards[b.card]?).any (·.also.contains k))).map (·.id)

/-- This card is somewhere below that one in the line of `Card.base`. A card with another card between both needs `Effect.raise`. -/
def grows (r : Rules) (old new : Nat) (depth : Nat := 6) : Bool := match depth with
  | 0 => false
  | depth+1 => ((r.cards[new]?).bind (·.base)).any fun k => k = old || (r.cards[old]?).any (·.also.contains k) || grows r old k depth

/-- `Effect.raise` can put this card onto this unit now. -/
def raises (r : Rules) (d : CardDuel) (id card : Nat) : Bool :=
  !(r.lead && d.lap ≤ 1) && (d.body? id).any fun (_,b) => b.up && b.since < d.turn && grows r b.card card

/-- A unit becomes this card. The old card goes below it. Lost health, marks and cards on the table that it wears stay. Its abilities for an arrival work. -/
def growInto (r : Rules) (d : CardDuel) (s : Side) (id card : Nat) : CardDuel :=
  match d.body? id,r.cards[card]? with
  | some (t,b),some c =>
    let new := c.body id card
    let d := d.touch id fun _ => {new with health := c.health-(b.most-b.health),place := b.place,pose := b.pose,stolen := d.hops t s,below := (d.owner t b,b.card) :: b.below,marks := b.marks,since := d.turn,ready := b.ready,rested := b.rested,struck := b.struck}
    (d.queue s card id (c.at .enter)).note r .built s card id
  | _,_ => d

/-- Cards of the hand with which a player can begin: units that come without a cost and without another unit. -/
def basics (r : Rules) (hand : List Nat) : List Nat := hand.eraseDups.filter fun n => (r.cards[n]?).any fun c => c.kind == .unit && c.plain && c.base.isNone && c.pays.isEmpty

/-- Lay one of the first units. The first one stands in front. -/
def layFirst (r : Rules) (d : CardDuel) (s : Side) (card : Nat) : CardDuel :=
  match r.cards[card]? with
  | none => d
  | some c => {d with fresh := d.fresh+1}.edit s fun p =>
      {p.release card with field := p.field ++ [c.body d.fresh card],front := if p.field.isEmpty then d.fresh else p.front}

end Gamelib.CardDuel
