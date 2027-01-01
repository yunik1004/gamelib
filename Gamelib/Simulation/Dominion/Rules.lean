import Gamelib.Simulation.Dominion.Land

/-! The parts of a turn of `Dominion`: sight, ways and supply, fights, towns, wars and treaties, and the ruling house. -/

namespace Gamelib.Dominion
open Lab (Dice)

namespace World
/-- A number from zero to `sides-1`. -/
def roll (w : World) (sides : Nat) : Nat × World := let (n,dice) := w.dice.roll sides; (n,{w with dice})
/-- True in `n` of `of` cases. -/
def odds (w : World) (n : Nat) (of : Nat := 100) : Bool × World := let (k,w) := w.roll of; (k < n,w)
@[inline] def onPower (w : World) (i : Nat) (f : Power → Power) : World := {w with powers := w.powers.modify i f}
@[inline] def onTown (w : World) (t : Nat) (f : Town → Town) : World := {w with towns := w.towns.modify t f}
@[inline] def onArmy (w : World) (a : Nat) (f : Army → Army) : World := {w with armies := w.armies.modify a f}
@[inline] def onBond (w : World) (a c : Nat) (f : Bond → Bond) : World := if a < w.powers.size && c < w.powers.size then {w with bonds := w.bonds.modify (a*w.powers.size+c) f} else w
/-- Change both directions. -/
@[inline] def onBonds (w : World) (a c : Nat) (f : Bond → Bond) : World := (w.onBond a c f).onBond c a f
@[inline] def note (w : World) (f : Log → Log) : World := {w with log := f w.log}
/-- The first power likes the second one more or less. -/
def like (w : World) (a c : Nat) (n : Int) : World := w.onBond a c fun x => {x with opinion := max (-100) (min 100 (x.opinion+n))}
/-- Change the weariness of a power. It stays between 0 and 100. -/
def tire (w : World) (i : Nat) (n : Int) : World := w.onPower i fun p => {p with weary := max 0 (min 100 (p.weary+n))}
/-- Points of a war for the first power, and the same loss for the second one. -/
def tally (w : World) (a c : Nat) (n : Int) : World := (w.onBond a c fun x => {x with points := x.points+n}).onBond c a fun x => {x with points := x.points-n}
end World

/-! ## Sight -/

/-- A power sees the cells within `r` steps. It keeps the ground and the towns on its map and meets their owners. -/
def look (b : Book) (w : World) (i c r : Nat) : World := Id.run do
  let mut p := w.power i
  let mut w := {w with powers := w.powers.setIfInBounds i default}
  let n := w.powers.size
  for e in b.disc r c do
    if !p.seen.getD e true && w.land.mouths.contains e then
      let g := b.r.sighting
      p := {p with coin := p.coin+g.coin,lore := p.lore+g.lore,fame := p.fame+g.fame}
    p := {p with seen := p.seen.setIfInBounds e true}
    let t := w.site.getD e 0
    if t ≠ 0 then
      let x := w.town (t-1)
      let old := {x with line := [],stock := 0,food := 0}
      p := {p with maps := (if p.maps.size < w.towns.size then p.maps ++ .replicate (w.towns.size-p.maps.size) (w.town 1000000) else p.maps).setIfInBounds (t-1) old}
      if x.owner < n && x.owner ≠ i then
        p := {p with met := p.met.setIfInBounds x.owner true}
        w := w.onPower x.owner fun q => {q with met := q.met.setIfInBounds i true}
    let a := w.at_.getD e 0
    if a ≠ 0 then
      let j := (w.army (a-1)).owner
      if j < n && j ≠ i then
        p := {p with met := p.met.setIfInBounds j true}
        w := w.onPower j fun q => {q with met := q.met.setIfInBounds i true}
  return {w with powers := w.powers.setIfInBounds i p}

/-- The cells that a power sees now. -/
def visible (b : Book) (w : World) (i : Nat) : Array Bool := Id.run do
  let mut out := Array.replicate b.grid.size false
  for t in w.towns do if !t.gone && t.owner = i then for e in b.disc b.r.war.outlook t.cell do out := out.setIfInBounds e true
  for a in w.armies do if !a.gone && a.owner = i then for e in b.disc (b.sight a.kind) a.cell do out := out.setIfInBounds e true
  return out

/-! ## Ways -/

/-- The ground lets the troop in: no wall, a known technology for the ground, and no closed border. -/
def enters (b : Book) (w : World) (i : Nat) (roams : Bool) (c : Nat) : Bool :=
  let t := w.land.terrain.getD c 0
  !(b.terrains.getD t default).shut && Book.knows (w.power i) (b.terrainTech.getD t 0) &&
  (roams || match w.lordOf c with | none => true | some j => w.hostile i j || w.friends i j)
/-- The price of the step from the cell `c` over its side `d` to the cell `e`. -/
def stepCost (b : Book) (w : World) (c d e : Nat) : Nat := (b.terrain w e).cost+(if w.river c d then b.r.war.ford else 0)

/-- The cheapest way for a troop from its cell to `goal`, at most `most` moves long. The way holds the cells after the first one. Unknown cells count as open ground with the price two, so the way
tells nothing about them.
The way leads around towns of others and around troops of others beside the troop. -/
def way (b : Book) (w : World) (a goal : Nat) (most : Nat := 60) : List Nat := Id.run do
  let n := b.grid.size
  let x := w.army a
  let i := x.owner
  let p := w.power i
  let roams := (b.troops.getD x.kind default).roams
  let shut := (b.near x.cell).filter fun e => let a := w.at_.getD e 0; a ≠ 0 && (w.army (a-1)).owner ≠ i
  if goal ≥ n || goal = x.cell then return []
  let mut dist := Array.replicate n (most+1)
  let mut back := Array.replicate n n
  let mut piles : Array (Array Nat) := Array.replicate (most+8) #[]
  dist := dist.setIfInBounds x.cell 0
  piles := piles.setIfInBounds 0 #[x.cell]
  for v in [0:most+1] do
    if dist.getD goal 0 ≤ v then break
    -- Steps cost at least one, so a pile gets no new cells while it is read.
    for c in piles.getD v #[] do
      if dist.getD c 0 ≠ v then continue
      let near := b.near c
      for d in [0:6] do
        let e := near.getD d n
        if e ≥ n then continue
        let known := p.seen.getD e false
        let ok := e = goal || (!(c = x.cell && shut.contains e) && (!known || enters b w i roams e && (let t := w.site.getD e 0; t = 0 || (w.town (t-1)).owner = i)))
        if !ok then continue
        let z := v+(if known then max 1 (stepCost b w c d e) else 2)
        if z ≤ most && z < dist.getD e 0 then
          dist := dist.setIfInBounds e z
          back := back.setIfInBounds e c
          piles := piles.modify z (·.push e)
  if most < dist.getD goal (most+1) then return []
  let mut out := []
  let mut c := goal
  for _ in [0:n] do
    if c = x.cell || c ≥ n then break
    out := c :: out
    c := back.getD c n
  return out

/-- An enemy fighter stands beside the cell, so a troop must stop there. -/
def watched (b : Book) (w : World) (i c : Nat) : Bool := (b.near c).any fun e =>
  let a := w.at_.getD e 0
  a ≠ 0 && (let y := w.army (a-1); w.hostile i y.owner && 0 < (b.troops.getD y.kind default).guard)

/-- The cells to which supply comes from the towns of a power and its friends. It does not pass cells with enemies and stops in cells beside them. -/
def supplied (b : Book) (w : World) (i : Nat) : Array Bool := Id.run do
  let n := b.grid.size
  let most := b.r.war.supply
  let mut dist := Array.replicate n (most+1)
  let mut piles : Array (Array Nat) := Array.replicate (most+8) #[]
  for t in w.towns do
    if !t.gone && t.owner < w.powers.size && w.friends i t.owner then
      dist := dist.setIfInBounds t.cell 0
      piles := piles.modify 0 (·.push t.cell)
  for v in [0:most+1] do
    for c in piles.getD v #[] do
      if dist.getD c 0 ≠ v || (v ≠ 0 && watched b w i c) then continue
      let near := b.near c
      for d in [0:6] do
        let e := near.getD d n
        if e ≥ n || (b.terrain w e).shut then continue
        let a := w.at_.getD e 0
        if a ≠ 0 && w.hostile i (w.army (a-1)).owner then continue
        let z := v+max 1 (stepCost b w c d e)
        if z ≤ most && z < dist.getD e 0 then
          dist := dist.setIfInBounds e z
          piles := piles.modify z (·.push e)
  return dist.map (· ≤ most)

/-- Move a troop to a free cell without a check. -/
def place (b : Book) (w : World) (a c : Nat) : World :=
  let x := w.army a
  let w := {w with at_ := (w.at_.setIfInBounds x.cell 0).setIfInBounds c (a+1)}
  look b (w.onArmy a fun x => {x with cell := c,dug := 0}) x.owner c (b.sight x.kind)

/-- Walk along the way as far as the moves reach. A full troop can always take one step. A troop stops beside an enemy. It changes places with a friend of the same power on its way. A way that is
blocked in another manner is
searched one more time, and then the troop gives up its goal. -/
def march (b : Book) (w : World) (a : Nat) : World := Id.run do
  let mut w := w
  let mut again := true
  for _ in [0:12] do
    let x := w.army a
    if x.gone || x.moves = 0 || x.way.isEmpty then break
    let c := x.way.headD 0
    let rest := x.way.drop 1
    let y := b.troops.getD x.kind default
    let i := x.owner
    let d := (b.near x.cell).findIdx? (· = c)
    let t := w.site.getD c 0
    let other := w.at_.getD c 0
    let own := other ≠ 0 && (w.army (other-1)).owner = i
    if own && rest.isEmpty then
      -- A friend already stands on the goal.
      w := w.onArmy a fun x => {x with way := [],goal := none}
      break
    if d.isNone || !enters b w i y.roams c || (t ≠ 0 && (w.town (t-1)).owner ≠ i && !w.friends i (w.town (t-1)).owner) || (other ≠ 0 && !own) then
      let l := if again then way b w a (x.goal.getD x.cell) else []
      w := w.onArmy a fun x => {x with way := l,goal := if l.isEmpty then none else x.goal}
      again := false
      continue
    let price := max 1 (stepCost b w x.cell (d.getD 0) c)
    if x.moves < price && x.moves < y.moves then break
    if own then w := place b w (other-1) x.cell
    let from_ := x.cell
    w := place b w a c
    if own then w := {w with at_ := w.at_.setIfInBounds from_ other}
    let left := if watched b w i c then 0 else x.moves-price
    w := w.onArmy a fun x => {x with moves := left,way := rest,goal := if rest.isEmpty then none else x.goal}
  return w

/-! ## Troops and fights -/

/-- Take a troop off the map. -/
def removeArmy (w : World) (a : Nat) : World :=
  let x := w.army a
  if x.gone then w else {w with at_ := w.at_.setIfInBounds x.cell 0,armies := w.armies.modify a fun x => {x with gone := true,way := [],goal := none}}
/-- Put a new troop on the cell or beside it. The answer is nothing if no place is free. -/
def raise? (b : Book) (w : World) (i kind c : Nat) : Option World :=
  let y := b.troops.getD kind default
  let free (e : Nat) : Bool := w.at_.getD e 1 = 0 && enters b w i y.roams e && (let t := w.site.getD e 0; t = 0 || (w.town (t-1)).owner = i)
  ((b.disc 1 c).find? free).map fun e =>
    -- Each power has its own numbers and uses them again, so a number tells nothing about the troops of others.
    let n := max 1 w.powers.size
    let k := ((List.range (w.armies.size/n+2)).find? fun k => (w.army (i+n*k)).gone).getD 0
    let a := i+n*k
    let x : Army := {owner := i,kind,cell := e}
    let w := {w with armies := (if a < w.armies.size then w.armies else w.armies ++ .replicate (a+1-w.armies.size) (w.army 1000000)).setIfInBounds a x,at_ := w.at_.setIfInBounds e (a+1)}
    look b w i e (b.sight kind)

/-- Percents of all troops of a power: technologies and the ruler. -/
def Book.might (b : Book) (w : World) (i : Nat) : Int := let p := w.power i; p.might+p.ruler.traits.foldl (fun s k => s+(b.traits.getD k default).might) 0
/-- A hurt troop fights with at least half of its strength. -/
def fit (health : Nat) : Nat := 50+health/2
/-- The strength of a troop that attacks a troop with the tag `tag`, or a town. In hundredths. -/
def Book.force (b : Book) (w : World) (a : Nat) (tag : Option String) (target : Nat) : Int :=
  let x := w.army a
  let y := b.troops.getD x.kind default
  let friends := (b.near target).foldl (fun n e => let z := w.at_.getD e 0; if z ≠ 0 && z ≠ a+1 && (w.army (z-1)).owner = x.owner &&
    0 < (b.troops.getD (w.army (z-1)).kind default).attack then n+1 else n) 0
  let extra := (match tag with | some s => (y.versus.lookup s).getD 0 | none => y.storm)+b.might w x.owner+b.r.war.flank*(friends : Nat)
  (y.attack : Int)*(100+extra)*(fit x.health : Nat)/100
/-- The strength of a troop on its cell against an attack from `from_`. -/
def Book.stand (b : Book) (w : World) (a : Nat) (by_ : Troop) (from_ : Nat) : Int :=
  let x := w.army a
  let y := b.troops.getD x.kind default
  let extra := (b.terrain w x.cell).guard+b.r.war.dig*(min x.dug b.r.war.digs : Nat)+b.might w x.owner+(if by_.reach ≤ 1 &&
    b.riverTo w x.cell from_ then b.r.war.river else 0)+(y.versus.lookup by_.tag).getD 0
  (y.guard : Int)*(100+extra)*(fit x.health : Nat)/100
/-- The strength of a town: its people, its walls and half of the troop inside. -/
def Book.hold (b : Book) (w : World) (t from_ : Nat) (melee : Bool := true) : Int :=
  let x := w.town t
  let walls := (List.range x.has.size).foldl (fun s k => if x.has.getD k false then s+(b.buildings.getD k default).guard else s) 0
  let a := w.at_.getD x.cell 0
  let inside := if a = 0 then 0 else let y := w.army (a-1); (b.troops.getD y.kind default).guard*fit y.health/200
  let extra := (b.terrain w x.cell).guard+(if x.owner < w.powers.size then b.might w x.owner else 0)+(if melee && b.riverTo w x.cell from_ then b.r.war.river else 0)
  ((b.r.war.wall x.people+walls+inside : Nat) : Int)*(100+extra)*(fit x.health : Nat)/100
/-- The damage of one strike without the dice. -/
def Book.blow (b : Book) (attack guard : Int) : Nat := if attack ≤ 0 then 0 else (max 1 (min 100 (b.r.war.hurt*attack/max 1 guard))).toNat
/-- What an attack does to the target and to the attacker in the mean, or nothing if the troop cannot attack this cell. The players and the engine use the same numbers. -/
def Book.attack? (b : Book) (w : World) (a c : Nat) : Option (Nat × Nat) :=
  let x := w.army a
  let y := b.troops.getD x.kind default
  if x.gone || x.moves = 0 || y.attack = 0 || c = x.cell || y.reach < b.far x.cell c then none else
  let melee := y.reach ≤ 1
  if melee && !enters b w x.owner y.roams c then none else
  let t := w.site.getD c 0
  if t ≠ 0 then
    if !w.hostile x.owner (w.town (t-1)).owner then none else
    let f := b.force w a none c
    let g := b.hold w (t-1) x.cell melee
    some (b.blow f g,if melee then b.blow g f else 0)
  else
    let z := w.at_.getD c 0
    if z = 0 || !w.hostile x.owner (w.army (z-1)).owner then none else
    let q := b.troops.getD (w.army (z-1)).kind default
    let f := b.force w a (some q.tag) c
    let g := b.stand w (z-1) y x.cell
    some (if q.guard = 0 then 100 else b.blow f g,if melee then b.blow g f else 0)

/-- A troop is beaten. -/
def fall (b : Book) (w : World) (a by_ : Nat) : World :=
  let i := (w.army a).owner
  let w := ((removeArmy w a).note fun l => {l with killed := l.killed+1}).tire i b.r.parley.loss
  if i < w.powers.size && by_ < w.powers.size then w.tally by_ i b.r.parley.kill else w

/-! ## Wars -/

/-- A war begins between two powers. All treaties between them end. -/
def clash (w : World) (a c : Nat) (claim : Bool) (called : Bool := false) : World :=
  if a = c || (w.bond a c).war || !w.alive a || !w.alive c then w else
  let shielded := (List.range w.powers.size).any fun k => (w.bond c k).league
  let w := (w.onBond a c fun x => {x with war := true,began := true,points := 0,trade := false,league := false}).onBond c a
    fun x => {x with war := true,began := false,points := 0,trade := false,league := false}
  w.note fun l => {l with wars := l.wars.push {attacker := a,target := c,start := w.turn,claim,shielded,called}}
/-- Vassals and partners in a league come to help. A power that has a league with both sides leaves both. -/
def call (w : World) (a c : Nat) : World := (List.range w.powers.size).foldl (init := w) fun w k =>
  if k = a || k = c || !w.alive k then w else
  let (forA,forC) := ((w.power k).lord = some a || (w.power a).lord = some k,(w.bond c k).league || (w.power k).lord = some c || (w.power c).lord = some k)
  let w := if forC && (w.bond a k).league then w.onBonds a k fun x => {x with league := false} else w
  if forA && forC then w else if forC then clash w a k false true else if forA then clash w k c false true else w
/-- One power attacks another one. Everybody who knows both thinks less of the attacker. -/
def declare (b : Book) (w : World) (a c : Nat) : World :=
  let y := w.bond a c
  let right := y.throne || !(y.claims.filter fun t => let x := w.town t; !x.gone && x.owner = c).isEmpty
  let cost := if right then b.r.parley.claimed else b.r.parley.attack
  let w := (List.range w.powers.size).foldl (init := w) fun w k => if k ≠ a && (k = c || ((w.power k).met.getD a false && (w.power k).met.getD c false)) then w.like k a cost else w
  let w := if (w.power a).lord = some c then w.onPower a fun p => {p with lord := none} else w
  call (clash w a c right) a c
/-- All fighting between two powers stops, with a truce. -/
def settleWar (b : Book) (w : World) (a c : Nat) : World :=
  let w := w.onBonds a c fun x => {x with war := false,points := 0,truce := w.turn+b.r.parley.truce}
  w.note fun l => {l with wars := l.wars.map fun x => if x.stop.isNone && ((x.attacker = a && x.target = c) || (x.attacker = c && x.target = a)) then {x with stop := some w.turn} else x}

/-! ## Towns that change hands -/

/-- A power without a town is out. Its troops leave the game, and its vassals are free. -/
def fade (b : Book) (w : World) (i : Nat) : World :=
  if !w.alive i || 0 < w.townCount i then w else
  let w := (w.armiesOf i).foldl removeArmy w
  let w := (List.range w.powers.size).foldl (init := w) fun w j =>
    let w := if (w.bond i j).war then settleWar b w i j else w
    let w := if (w.power j).lord = some i then w.onPower j fun p => {p with lord := none} else w
    w.onBonds i j fun x => {x with trade := false,league := false,wed := false}
  let turn := w.turn
  let w := {w with offers := w.offers.filter fun o => o.from_ ≠ i && o.to ≠ i}
  (w.onPower i fun p => {p with out := some turn,lord := none,study := none,turmoil := 0}).note fun l => {l with falls := l.falls.push (i,turn)}
/-- Give a town to a power, or to nobody if `i` is the number of seats. A power that was out comes back with its old town. -/
def hand (b : Book) (w : World) (t i : Nat) (restless : Nat) : World :=
  let old := (w.town t).owner
  let w := w.onTown t fun x => {x with owner := i,line := [],stock := 0,food := 0,restless}
  let w := if old < w.powers.size && old ≠ i then w.onBond old i fun x => {x with claims := if x.claims.contains t then x.claims else t :: x.claims} else w
  let w := if i < w.powers.size then
      let w := if (w.power i).out.isSome then
          let turn := w.turn
          let ruler (p : Power) : Person := {age := b.r.court.first,traits := p.ruler.traits}
          (w.onPower i fun p => {p with out := none,capital := t,coin := max p.coin 20,weary := 0,ruler := ruler p,heirs := #[],named := none}).note
            fun l => {l with returns := l.returns.push (i,turn)}
        else w
      look b w i (w.town t).cell b.r.war.outlook
    else w
  if old < w.powers.size then
    let w := if (w.power old).capital = t then
        match (w.townsOf old).foldl (init := (none : Option Nat))
          (fun best x => if best.all fun y => (w.town y).people < (w.town x).people then some x else best) with
        | some x => w.onPower old fun p => {p with capital := x}
        | none => w
      else w
    fade b w old
  else w
/-- A troop walks into a town without defense. A part of the people flees, and the troop inside is lost. -/
def capture (b : Book) (w : World) (a t : Nat) : World :=
  let i := (w.army a).owner
  let x := w.town t
  let inside := w.at_.getD x.cell 0
  let w := if inside ≠ 0 then fall b w (inside-1) i else w
  let w := if x.owner < w.powers.size && i < w.powers.size then (w.tally i x.owner (b.r.parley.town x.people)).tire x.owner b.r.parley.fall else w
  let won (z : WarNote) : WarNote :=
    if z.stop.isSome then z
    else if z.attacker = i && z.target = x.owner then {z with taken := z.taken+1}
    else if z.target = i && z.attacker = x.owner then {z with lost := z.lost+1} else z
  let w := w.note fun l => {l with taken := l.taken+1,wars := l.wars.map won}
  let w := place b w a x.cell
  let w := w.onTown t fun x => {x with people := max 1 (x.people-(x.people+2)/3),health := 40}
  hand b w t i b.r.town.restless

/-- One attack. The dice change the damage of both sides. The winner of a close fight walks into the cell. -/
def strike (b : Book) (w : World) (a c : Nat) : World := Id.run do
  let some (hit,back) := b.attack? w a c | return w
  let (low,high) := b.r.war.luck
  let (x,w') := w.roll (high+1-low)
  let (y,w') := w'.roll (high+1-low)
  let mut w := w'
  let hit := hit*(low+x)/100
  let back := back*(low+y)/100
  let me := w.army a
  let melee := (b.troops.getD me.kind default).reach ≤ 1
  w := w.note fun l => {l with battles := l.battles+1}
  w := w.onArmy a fun x => {x with moves := 0,dug := 0,health := x.health-back,way := [],goal := none}
  let t := w.site.getD c 0
  if t ≠ 0 then
    let town := w.town (t-1)
    let lives := back < me.health
    -- The last point of a town falls only to a troop that walks in.
    if town.health ≤ hit && melee && lives then return capture b w a (t-1)
    w := w.onTown (t-1) fun x => {x with health := max 1 (x.health-hit)}
    if !lives then w := fall b w a town.owner
  else
    let z := w.at_.getD c 0-1
    let foe := (w.army z).owner
    if (w.army z).health ≤ hit then
      w := fall b w z me.owner
      if back < me.health && melee then w := place b w a c
    else w := w.onArmy z fun x => {x with health := x.health-hit}
    if me.health ≤ back then w := fall b w a foe
  return w

/-! ## Towns -/

/-- The joy of a power. Below zero, output falls and nothing grows. -/
def Book.joy (b : Book) (w : World) (i : Nat) : Int := Id.run do
  let p := w.power i
  let r := b.r.town
  let mut s := r.joy+p.bliss-p.weary/10+p.ruler.traits.foldl (fun s k => s+(b.traits.getD k default).joy) 0
  let mut people := 0
  for t in w.towns do
    if !t.gone && t.owner = i then
      s := s-r.perTown
      people := people+t.people
      for h : k in [0:b.buildings.size] do if t.has.getD k false then s := s+b.buildings[k].joy
  s := s-(people/max 1 r.crowd : Nat)
  for h : k in [0:b.resources.size] do if b.resources[k].joy ≠ 0 && Book.knows p (b.findTech.getD k 0) && w.finds i (k+1) then s := s+b.resources[k].joy
  return s

/-- What a town gives in one turn before upkeep. Its people work the best free cells in its borders. A cell under an enemy gives nothing. -/
def Book.output (b : Book) (w : World) (t : Nat) : Gain := Id.run do
  let x := w.town t
  let i := x.owner
  let p := w.power i
  let r := b.r.town
  let want := b.focuses.getD x.focus {}
  let mut cells : Array (Int × Gain) := #[]
  for c in b.disc r.reach x.cell do
    if c ≠ x.cell && w.owner.getD c 0 = t+1 then
      let a := w.at_.getD c 0
      if a = 0 || !w.hostile i (w.army (a-1)).owner then
        let g := b.yield w p c
        cells := cells.push (g.dot want,g)
  let home := b.yield w p x.cell
  let mut sum : Gain := ⟨max r.center.food home.food,max r.center.work home.work,max r.center.coin home.coin,max r.center.lore home.lore,max r.center.fame home.fame⟩
  for _ in [0:x.people] do
    if cells.isEmpty then break
    let mut best := 0
    for h : k in [1:cells.size] do if (cells.getD best default).1 < cells[k].1 then best := k
    sum := sum+(cells.getD best default).2
    cells := (cells.swapIfInBounds best (cells.size-1)).pop
  let mut rate := p.rate
  for h : k in [0:b.buildings.size] do
    if x.has.getD k false then
      sum := sum+b.buildings[k].gain
      rate := rate+b.buildings[k].rate
  sum := sum+p.gain
  for k in p.ruler.traits do rate := rate+(b.traits.getD k default).rate
  let loss := (if p.turmoil = 0 then 0 else b.r.court.slump)+(if p.joy < 0 then min 60 (-p.joy*r.gloom) else 0)
  return sum.rated (rate+Gain.all (-loss))

/-- The border of a town grows by its best free cell. -/
def widen (b : Book) (w : World) (t : Nat) : World :=
  let x := w.town t
  let i := x.owner
  let p := w.power i
  let want := b.focuses.getD x.focus {}
  let own (c : Nat) : Bool := w.owner.getD c 0 = t+1
  let best := (b.disc b.r.town.reach x.cell).foldl (init := (none : Option (Nat × Int))) fun best c =>
    if w.owner.getD c 0 ≠ 0 || !((b.near c).any own) then best else
    let v := (b.yield w p c).dot want*10+(if w.land.find_.getD c 0 ≠ 0 then 40 else 0)+(if w.land.mouths.contains c then 40 else 0)-(3*b.far x.cell c : Nat)
    if best.all (·.2 < v) then some (c,v) else best
  match best with
  | none => w
  | some (c,_) => {w with owner := w.owner.setIfInBounds c (t+1),towns := w.towns.modify t fun x => {x with cells := x.cells+1}}

/-- A town can stand here: open ground, far enough from all towns, and no land of another power. -/
def Book.site? (b : Book) (w : World) (i c : Nat) : Bool :=
  let g := b.terrain w c
  g.home && !g.water && !g.shut && (match w.lordOf c with | none => true | some j => j = i) && w.towns.all fun t => t.gone || b.r.town.gap ≤ b.far t.cell c
/-- A new town takes its cell and the free neighbors. -/
def found (b : Book) (w : World) (i c : Nat) : World :=
  let t := b.slot c
  let w := {w with towns := w.towns.setIfInBounds t {owner := i,founder := i,cell := c,has := .replicate b.buildings.size false},site := w.site.setIfInBounds c (t+1)}
  let old := w.owner.getD c 0
  let w := if old = 0 then w else w.onTown (old-1) fun x => {x with cells := x.cells-1}
  let w := {w with owner := w.owner.setIfInBounds c (t+1)}
  let w := (b.near c).foldl (init := w) fun w e => if w.owner.getD e 1 = 0 then {w with owner := w.owner.setIfInBounds e (t+1),towns := w.towns.modify t fun x => {x with cells := x.cells+1}} else w
  look b (w.note fun l => {l with founded := l.founded+1}) i c b.r.war.outlook

/-- A finished item. A troop without a free place, or a settler of a town with one person, waits at the front of the line. -/
def finish (b : Book) (w : World) (t : Nat) (item : Item) : World :=
  let x := w.town t
  let i := x.owner
  match item with
  | .build k =>
    let y := b.buildings.getD k default
    -- Somebody else has finished the wonder first. Half of the work becomes coin.
    if y.wonder && w.wonders.getD k false then w.onPower i fun p => {p with coin := p.coin+(y.cost/2 : Nat)} else
    let w := (w.onTown t fun x => {x with has := x.has.setIfInBounds k true}).note fun l => {l with built := l.built.modify i (·.modify k (·+1))}
    if y.wonder then {w with wonders := w.wonders.setIfInBounds k true} else w
  | .raise k =>
    let wait := w.onTown t fun x => {x with line := (item,0) :: x.line}
    if (b.troops.getD k default).settles && x.people < 2 then wait else
    match raise? b w i k x.cell with
    | none => wait
    | some w => (if (b.troops.getD k default).settles then w.onTown t fun x => {x with people := x.people-1} else w).note fun l => {l with raised := l.raised.modify i (·.modify k (·+1))}

/-- One turn of a town. The answer holds the coin and the lore that go to the power. -/
def tend (b : Book) (w : World) (t : Nat) : World × Gain := Id.run do
  let r := b.r.town
  let x := w.town t
  let i := x.owner
  let mut w := w
  let near := (b.near x.cell).filter fun e => let a := w.at_.getD e 0; a ≠ 0 && w.hostile i (w.army (a-1)).owner
  if near.isEmpty then w := w.onTown t fun x => {x with health := min 100 (x.health+b.r.war.mend)}
  else
    -- The walls shoot at the weakest enemy beside them.
    let foe := near.foldl (init := near.getD 0 0) fun best e => if (w.army (w.at_.getD e 0-1)).health < (w.army (w.at_.getD best 0-1)).health then e else best
    let a := w.at_.getD foe 0-1
    let y := w.army a
    let hit := b.blow (b.hold w t foe*b.r.war.shot/100) (b.stand w a default x.cell)
    if y.health ≤ hit then w := fall b w a i else w := w.onArmy a fun y => {y with health := y.health-hit}
  if 0 < x.restless then
    w := w.onTown t fun x => {x with restless := x.restless-1}
    return (w,{})
  let g := b.output w t
  let food := x.food+g.food-(r.eats*x.people : Nat)
  let need : Int := r.grow x.people
  if food < 0 then w := w.onTown t fun x => {x with people := max 1 (x.people-1),food := 0}
  else if need ≤ food then
    if (w.power i).joy < 0 then w := w.onTown t fun x => {x with food := need} else w := w.onTown t fun x => {x with people := x.people+1,food := food-need}
  else w := w.onTown t fun x => {x with food}
  let (done,rest,left) := Supply.workOff (x.stock+g.work.toNat) x.line
  let keep := min r.carry left
  w := w.onTown t fun x => {x with line := rest,stock := keep}
  for item in done do w := finish b w t item
  let fame := x.fame+1+g.fame
  let price : Int := r.widen x.cells
  if price ≤ fame then w := widen b (w.onTown t fun x => {x with fame := fame-price}) t else w := w.onTown t fun x => {x with fame}
  let upkeep := (List.range b.buildings.size).foldl (fun s k => if x.has.getD k false then s+(b.buildings.getD k default).upkeep else s) 0
  return (w,{g with coin := g.coin+((left-keep)/2 : Nat)-(upkeep : Nat)})

/-! ## The ruling house -/

/-- A person of this age with one trait by chance. -/
def person (b : Book) (w : World) (age : Nat) : Person × World := if b.traits.isEmpty then ({age},w) else let (k,w) := w.roll b.traits.size; ({age,traits := [k]},w)

/-- The ruler dies, and an heir takes over: the named one, or the oldest one. A crisis can follow. Then output falls for some turns, towns and vassals can fall away, and houses with a marriage
get a claim to the throne. -/
def succeed (b : Book) (w : World) (i : Nat) : World := Id.run do
  let r := b.r.court
  let p := w.power i
  let mut w := w
  let old := (List.range p.heirs.size).foldl (init := (none : Option Nat)) fun best k => if best.all fun j => (p.heirs.getD j default).age < (p.heirs.getD k default).age then some k else best
  let pick := match p.named with | some k => if k < p.heirs.size then some k else old | none => old
  let mut next : Person := default
  match pick with
  | some k => next := p.heirs.getD k default
  | none =>
    let (x,w') := person b w r.first
    next := x
    w := w'
  let passed := p.heirs.foldl (fun n h => if r.adult ≤ h.age && next.age < h.age then n+1 else n) 0
  let calm := (next.traits ++ p.ruler.traits).foldl (fun s k => s+(b.traits.getD k default).calm) 0
  let chance := r.crisis {age := next.age,passed,named := p.named.isSome,cousin := pick.isNone,towns := w.townCount i,vassals := (w.vassals i).length,calm,weary := p.weary}
  -- The older brothers and sisters leave the line. The younger ones stay heirs until the new ruler has children.
  w := w.onPower i fun p => {p with ruler := next,named := none,reigns := p.reigns+1,heirs := match pick with | some k => (p.heirs.eraseIdxIfInBounds k).filter (·.age ≤ next.age) | none => #[]}
  w := w.note fun l => {l with successions := l.successions+1}
  if b.r.parley.lapses then for j in [0:w.powers.size] do w := w.onBonds i j fun x => {x with league := false,wed := x.wed}
  let (bad,w') := w.odds chance.toNat
  w := w'
  if bad then
    w := (w.onPower i fun p => {p with turmoil := r.turmoil}).note fun l => {l with crises := l.crises+1}
    for j in [0:w.powers.size] do
      if (w.bond j i).wed then w := w.onBond j i fun x => {x with throne := true}
      if (w.power j).lord = some i then
        let (free,w') := w.odds (2*r.revolt)
        w := w'
        if free then w := w.onPower j fun p => {p with lord := none}
    for t in w.townsOf i do
      if t ≠ (w.power i).capital then
        let (away,w') := w.odds r.revolt
        w := w'
        if away then
          -- A town goes home to its founder if that house is out. The others become free towns.
          let x := w.town t
          let home := if x.founder ≠ i && x.founder < w.powers.size && (w.power x.founder).out.isSome then x.founder else w.powers.size
          let inside := w.at_.getD x.cell 0
          if inside ≠ 0 then w := removeArmy w (inside-1)
          w := (hand b w t home 0).note fun l => {l with revolts := l.revolts+1}
  for j in [0:w.powers.size] do w := w.onBonds i j fun x => {x with wed := false}
  return w

/-- Everybody grows older. Heirs are born, and the ruler can die. -/
def age (b : Book) (w : World) (i : Nat) : World := Id.run do
  let r := b.r.court
  let mut w := w.onPower i fun p => {p with turmoil := p.turmoil-1,ruler := {p.ruler with age := p.ruler.age+r.years},heirs := p.heirs.map fun h => {h with age := h.age+r.years}}
  let p := w.power i
  if p.heirs.size < r.heirs then
    let (born,w') := w.odds (r.birth p.ruler.age) 1000
    w := w'
    if born then
      let (x,w') := person b w 0
      w := w'.onPower i fun p => {p with heirs := p.heirs.push x}
  let (dies,w') := w.odds (r.death p.ruler.age) 1000
  w := w'
  return if dies then succeed b w i else w

/-! ## Research -/

/-- The power knows a technology from now on. -/
def learn (b : Book) (w : World) (i k : Nat) : World :=
  let t := b.techs.getD k default
  w.onPower i fun p => {p with known := p.known.setIfInBounds k true,study := none,gain := p.gain+t.gain,rate := p.rate+t.rate,might := p.might+t.might,bliss := p.bliss+t.joy}

end Gamelib.Dominion
