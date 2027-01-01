import Gamelib.Simulation.Dominion.Rules
import Gamelib.Simulation.Turns

/-! Orders, turns, the end of a game and what a player sees in `Dominion`. -/

namespace Gamelib.Dominion
open Lab (Dice)

/-! ## Treaties -/

/-- The points of a war that these terms cost the winner. Claims make a town cheaper, and a claim to the throne makes the vow cheaper. -/
def Book.price (b : Book) (w : World) (winner : Nat) (x : Terms) : Int :=
  let y := w.bond winner x.loser
  let r := b.r.parley
  x.towns.foldl (fun s t => s+(if y.claims.contains t then 1 else 2)*r.town (w.town t).people/2) 0+(x.coin/max 1 r.coins : Nat)+(if x.kneel then (if y.throne then r.kneel/2 else r.kneel) else 0)
/-- The marriages of a power that still bind. -/
def weddings (w : World) (i : Nat) : Nat := (List.range w.powers.size).countP fun j => (w.bond i j).wed
/-- The leagues of a power. -/
def leagues (w : World) (i : Nat) : Nat := (List.range w.powers.size).countP fun j => (w.bond i j).league

/-- Two powers can make this deal now, if `i` offers it. Nobody can promise more coin than the own chest holds. A winner can ask for more, and then the loser pays what is there. -/
def Book.fits (b : Book) (w : World) (i j : Nat) (d : Deal) : Bool :=
  let x := w.bond i j
  i ≠ j && w.alive i && w.alive j && (w.power i).met.getD j false &&
  match d with
  | .trade => !x.war && !x.trade
  | .league => !x.war && !x.league && leagues w i < b.r.parley.partners && leagues w j < b.r.parley.partners && (w.power i).lord.isNone && (w.power j).lord.isNone
  | .wed => !x.war && !x.wed && weddings w i < b.r.parley.weddings && weddings w j < b.r.parley.weddings && !(w.power i).heirs.isEmpty && !(w.power j).heirs.isEmpty
  | .peace t =>
    let winner := if t.loser = i then j else i
    let bound (a c : Nat) : Bool := match (w.power a).lord with | some l => l ≠ c && (w.bond l c).war | none => false
    x.war && (t.loser = i || t.loser = j) && !bound i j && !bound j i &&
      (t.loser = j || (t.coin : Int) ≤ max 0 (w.power i).coin) && t.towns.all (fun k => let z := w.town k; !z.gone && z.owner = t.loser &&
      k ≠ (w.power t.loser).capital) &&
    (!t.kneel || ((w.power t.loser).lord.isNone && (w.power winner).lord.isNone))

/-- Both sides have agreed. -/
def agree (b : Book) (w : World) (i j : Nat) (d : Deal) : World :=
  match d with
  | .trade => (w.onBonds i j fun x => {x with trade := true}).note fun l => {l with trades := l.trades+1}
  | .league => (w.onBonds i j fun x => {x with league := true}).note fun l => {l with leagues := l.leagues+1}
  | .wed => (w.onBonds i j fun x => {x with wed := true}).note fun l => {l with weddings := l.weddings+1}
  | .peace t => Id.run do
    let winner := if t.loser = i then j else i
    let paid : Int := min t.coin (max 0 (w.power t.loser).coin)
    let got (z : WarNote) : WarNote :=
      if z.stop.isSome then z else
      if z.attacker = winner && z.target = t.loser then {z with taken := z.taken+t.towns.length,coin := z.coin+paid,vow := z.vow || t.kneel} else
      if z.target = winner && z.attacker = t.loser then {z with lost := z.lost+t.towns.length,coin := z.coin-paid,knelt := z.knelt || t.kneel} else z
    let mut w := w.note fun l => {l with wars := l.wars.map got}
    -- The vassals of both sides stop too.
    for a in i :: w.vassals i do for c in j :: w.vassals j do if (w.bond a c).war then w := settleWar b w a c
    for k in t.towns do w := hand b w k winner b.r.town.restless
    w := (w.onPower t.loser fun p => {p with coin := p.coin-paid}).onPower winner fun p => {p with coin := p.coin+paid}
    if t.kneel then
      for k in w.vassals t.loser do w := w.onPower k fun p => {p with lord := none}
      w := (w.onPower t.loser fun p => {p with lord := some winner}).note fun l => {l with vassals := l.vassals+1}
      w := w.onBond winner t.loser fun x => {x with throne := false}
    return w

/-! ## Orders -/

/-- Carry out one order of a power, or refuse it. A refused order changes nothing. -/
def obey (b : Book) (w : World) (i : Nat) (o : Order) : Option World :=
  let p := w.power i
  let mine (t : Nat) : Bool := let x := w.town t; !x.gone && x.owner = i
  let troop (a : Nat) : Bool := let x := w.army a; !x.gone && x.owner = i
  match o with
  | .study k => if b.open_ w i k && p.study ≠ some k then some (w.onPower i fun p => {p with study := some k}) else none
  | .make t item => if mine t && b.allowed w t item then some (w.onTown t fun x => {x with line := x.line ++ [(item,b.cost w t item)]}) else none
  | .clear t => if mine t && !(w.town t).line.isEmpty then some (w.onTown t fun x => {x with line := []}) else none
  | .buy t => match (w.town t).line with
    | (item,n) :: rest =>
      let price := n*b.r.town.rush
      if mine t && 0 < price && (price : Int) ≤ p.coin && (w.town t).restless = 0 then
        some ((w.onPower i fun p => {p with coin := p.coin-(price : Nat)}).onTown t fun x => {x with line := (item,0) :: rest})
      else none
    | [] => none
  | .focus t f => if mine t && f < b.focuses.size && (w.town t).focus ≠ f then some (w.onTown t fun x => {x with focus := f}) else none
  | .go a c => if !troop a || (w.army a).goal = some c then none else
    match way b w a c with
    | [] => none
    | l => some (march b (w.onArmy a fun x => {x with way := l,goal := some c}) a)
  | .stay a => if troop a && (w.army a).goal.isSome then some (w.onArmy a fun x => {x with way := [],goal := none}) else none
  | .strike a c => if troop a && (b.attack? w a c).isSome then some (strike b w a c) else none
  | .settle a => let x := w.army a; if troop a && (b.troops.getD x.kind default).settles && b.site? w i x.cell then some (found b (removeArmy w a) i x.cell) else none
  | .disband a => if troop a then some (removeArmy w a) else none
  | .war j => let x := w.bond i j; if i ≠ j && w.alive j && p.met.getD j false && !x.war && !x.league && x.truce ≤ w.turn && (p.lord.isNone || p.lord = some j) &&
    (w.power j).lord ≠ some i then some (declare b w i j) else none
  | .offer j d => let y : Offer := {from_ := i,to := j,deal := d}; if b.fits w i j d && !w.offers.contains y then some {w with offers := w.offers.push y} else none
  | .answer j d yes =>
    let y : Offer := {from_ := j,to := i,deal := d}
    if !w.offers.contains y then none else
    let w := {w with offers := w.offers.filter (· != y)}
    if yes then if b.fits w j i d then some (agree b w j i d) else none else
    let w := w.like j i b.r.parley.refused
    match d with
    | .peace t => some (if t.loser = i && b.price w j t ≤ (w.bond j i).points then w.tire i b.r.parley.stubborn else w)
    | _ => some w
  | .leave j =>
    let x := w.bond i j
    if p.lord = some j then
      if 0 < (w.power j).turmoil || (w.power j).rumor < p.rumor then some ((w.onPower i fun p => {p with lord := none}).like j i b.r.parley.broken) else none
    else if x.league || x.trade then some ((w.onBonds i j fun x => {x with league := false,trade := false}).like j i b.r.parley.broken) else none
  | .gift j n => if i ≠ j && w.alive j && p.met.getD j false && !(w.bond i j).war && 0 < n && (n : Int) ≤ p.coin then
      some (((w.onPower i fun p => {p with coin := p.coin-(n : Nat)}).onPower j fun p => {p with coin := p.coin+(n : Nat)}).like j i (min 20 (b.r.parley.gift*n/10))) else none
  | .claim t =>
    let x := w.town t
    if !x.gone && x.owner < w.powers.size && x.owner ≠ i && p.met.getD x.owner false && !(w.bond i x.owner).claims.contains t && (b.r.parley.claim : Int) ≤ p.coin then
      some ((w.onPower i fun p => {p with coin := p.coin-(b.r.parley.claim : Nat)}).onBond i x.owner fun x => {x with claims := t :: x.claims}) else none
  | .name k => if k < p.heirs.size && p.named ≠ some k then some (w.onPower i fun p => {p with named := some k}) else none
  | .tutor k t =>
    let h := p.heirs.getD k default
    if k < p.heirs.size && t < b.traits.size && !h.tutored && !h.traits.contains t && (b.r.court.tutor : Int) ≤ p.coin then
      some (w.onPower i fun p => {p with coin := p.coin-(b.r.court.tutor : Nat),heirs := p.heirs.setIfInBounds k {h with tutored := true,traits := h.traits ++ [t]}}) else none

/-! ## The turn of a power -/

/-- The strength of the army of a power: the mean of attack and guard of its troops. -/
def Book.strength (b : Book) (w : World) (i : Nat) : Nat :=
  w.armies.foldl (init := 0) fun n x => if x.gone || x.owner ≠ i then n else let y := b.troops.getD x.kind default; n+(y.attack+y.guard)*fit x.health/200

/-- The opinions of a power move toward their goals. -/
def judge (b : Book) (w : World) (i : Nat) : World := Id.run do
  let r := b.r.parley
  let n := w.powers.size
  let mut touch : Array Nat := .replicate n 0
  for c in [0:b.grid.size] do
    let t := w.owner.getD c 0
    if t ≠ 0 && (w.town (t-1)).owner = i then
      for e in b.near c do
        let u := w.owner.getD e 0
        if u ≠ 0 && u ≠ t then
          let j := (w.town (u-1)).owner
          if j ≠ i then touch := touch.modify j (·+1)
  let mean := w.scores.foldl (init := (0 : Int)) (·+·)/(max 1 n : Nat)
  let mut w := w
  for j in [0:n] do
    if j ≠ i && w.alive j && (w.power i).met.getD j false then
      let x := w.bond i j
      let foe := (List.range n).any fun k => (w.bond i k).war && (w.bond j k).war
      let lead := if mean ≤ 0 then 0 else max 0 ((100*w.scores.getD j 0/mean-125)/25)
      let charm := (w.power j).ruler.traits.foldl (fun s k => s+(b.traits.getD k default).charm) 0
      let goal := r.base+r.border*(min 5 (touch.getD j 0) : Nat)+(if foe then r.enemy else 0)+(if x.trade then r.trade else 0)+(if x.league then r.league else 0)+(if x.wed then r.wed else 0)+
        r.claims*((w.bond j i).claims.length : Nat)+r.envy*lead+charm
      let step := max (-(r.drift : Int)) (min r.drift (goal-x.opinion))
      w := w.like i j step
  return w

/-- The start of a turn: towns, money, research, the house, and rest for the troops. -/
def begin_ (b : Book) (w : World) (i : Nat) : World := Id.run do
  let mut w := w.onPower i fun p => {p with joy := b.joy w i}
  let mut sum : Gain := {}
  for t in w.townsOf i do
    -- A town can fall away while the turn goes on.
    if (w.town t).owner = i then
      let (w',g) := tend b w t
      w := w'
      sum := sum+g
  w := judge b w i
  -- Supply matters only in a war. In peace, a troop buys its bread.
  let war := w.atWar i
  let fed := if war then supplied b w i else #[]
  let mut pay := 0
  for a in w.armiesOf i do
    let x := w.army a
    let y := b.troops.getD x.kind default
    pay := pay+y.upkeep
    let ok := fed.getD x.cell true
    if ok then
      let home := w.lordOf x.cell = some i
      let more := if x.dug = 0 then 0 else if home then b.r.war.heal.1 else b.r.war.heal.2
      w := w.onArmy a fun x => {x with moves := y.moves,hungry := false,health := min 100 (x.health+more)}
    else if x.health ≤ b.r.war.hunger then w := ((removeArmy w a).tire i b.r.parley.loss).note fun l => {l with starved := l.starved+1}
    else w := w.onArmy a fun x => {x with moves := y.moves,hungry := true,health := x.health-b.r.war.hunger}
  for j in [0:w.powers.size] do if (w.bond i j).trade then sum := sum+b.r.parley.goods
  let income := sum.coin-(pay : Nat)
  let tax := match (w.power i).lord with | some _ => max 0 income*b.r.parley.tribute/100 | none => 0
  if let some l := (w.power i).lord then w := w.onPower l fun p => {p with coin := p.coin+tax}
  w := w.onPower i fun p => {p with coin := p.coin+income-tax,income,lore := p.lore+sum.lore,fame := p.fame+sum.fame}
  if (w.power i).coin < 0 then
    -- Nobody pays the troops. The last one goes home.
    if let some a := (w.armiesOf i).getLast? then w := removeArmy w a
    w := (w.onPower i fun p => {p with coin := 0}).tire i b.r.parley.loss
  if let some k := (w.power i).study then
    let price : Int := b.techCost w i k
    if price ≤ (w.power i).lore then w := learn b (w.onPower i fun p => {p with lore := p.lore-price}) i k
  let wars := (List.range w.powers.size).filter fun j => (w.bond i j).war
  w := if wars.isEmpty then w.tire i (-b.r.parley.rest) else w.tire i (if wars.any fun j => (w.bond i j).began then b.r.parley.attacker else b.r.parley.defender)
  w := age b w i
  let rumor := (b.strength w i+24)/25*25
  w := w.onPower i fun p => {p with rumor}
  for t in w.townsOf i do w := look b w i (w.town t).cell b.r.war.outlook
  for a in w.armiesOf i do w := look b w i (w.army a).cell (b.sight (w.army a).kind)
  return w

/-- The end of a turn: troops with a goal go on, the others dig in. Offers without an answer are gone. -/
def rest (b : Book) (w : World) (i : Nat) : World := Id.run do
  let mut w := w
  for a in w.armiesOf i do
    let x := w.army a
    if !x.way.isEmpty && 0 < x.moves then w := march b w a
    else if x.moves = (b.troops.getD x.kind default).moves then w := w.onArmy a fun x => {x with dug := x.dug+1}
  return {w with offers := w.offers.filter fun o => o.to ≠ i}

/-! ## The game -/

/-- The end of a round of all powers: the goals, the scores and the limit. -/
def Game.dusk (g : Game) (w : World) : World := Id.run do
  let n := w.powers.size
  let scores := (Array.range n).map fun i => if w.alive i then g.score g.book w i else 0
  let mut w := {w with scores,turn := w.turn+1}
  w := w.note fun l => {l with course := l.course.push scores}
  let ahead (a c : Verdict) : Bool := scores.getD a.winner 0 < scores.getD c.winner 0
  let mut won : Option Verdict := none
  for i in [0:n] do
    if w.alive i then
      for h : k in [0:g.goals.size] do
        let old := (w.power i).streaks.getD k 0
        let now := if 100 ≤ g.goals[k].progress g.book w i then old+1 else 0
        if now ≠ old then w := w.onPower i fun p => {p with streaks := p.streaks.setIfInBounds k now}
        if 0 < old && now = 0 then w := w.note fun l => {l with wars := l.wars.map fun z => if z.stop.isNone && z.target = i then {z with broke := true} else z}
        let x : Verdict := ⟨i,some k⟩
        if g.goals[k].holds ≤ now && won.all (ahead · x) then won := some x
  if won.isNone && (g.limit < w.turn || (List.range n).countP w.alive ≤ 1) then
    for i in [0:n] do if w.alive i && won.all (ahead · ⟨i,none⟩) then won := some ⟨i,none⟩
  return {w with won}

/-- The present seat ends its turn, and the next one begins. -/
def Game.pass (g : Game) (w : World) : World := Id.run do
  let n := w.powers.size
  let mut w := rest g.book w w.seat
  let mut seat := w.seat
  for _ in [0:n] do
    seat := seat+1
    if n ≤ seat then
      seat := 0
      w := g.dusk w
      if w.won.isSome then return w
    if w.alive seat then break
  return begin_ g.book {w with seat,round := 0} seat

/-- The present seat gives some orders. -/
def Game.step (g : Game) (w : World) (orders : List Order) : World :=
  if w.won.isSome then w else
  let i := w.seat
  let (w,count,bad) := orders.foldl (init := (w,0,(#[] : Array (Nat × Order)))) fun (w,count,bad) o =>
    if !w.alive i then (w,count,bad) else
    match obey g.book w i o with
    | some w => (w,count+1,bad)
    | none => (w,count,bad.push (i,o))
  let w := w.note fun l => {l with refused := l.refused ++ bad,decisions := l.decisions.modify i fun d => if w.round = 0 then d.push count else d.modify (d.size-1) (·+count)}
  if w.round+1 < g.rounds then {w with round := w.round+1} else g.pass w

/-- The world before the first turn. Each power has one town and the troops of the kit. -/
def Game.start (g : Game) (land : Land) (dice : Dice) : World := Id.run do
  let b := g.book
  let n := b.seats
  let cells := b.grid.size
  let power : Power := {coin := b.r.coin,known := .replicate b.techs.size false,seen := .replicate cells false,met := .replicate n false,streaks := .replicate g.goals.size 0}
  let mut w : World := {
    land
    towns := .replicate b.slots (World.town default 0)
    powers := .replicate n power
    bonds := .replicate (n*n) {opinion := b.r.parley.base}
    owner := .replicate cells 0
    at_ := .replicate cells 0
    site := .replicate cells 0
    wonders := .replicate b.buildings.size false
    dice
    scores := .replicate n 0
    log := {decisions := .replicate n #[],built := .replicate n (.replicate b.buildings.size 0),raised := .replicate n (.replicate b.troops.size 0)}}
  for i in [0:n] do
    let (x,w') := person b w b.r.court.first
    w := found b (w'.onPower i fun p => {p with ruler := x,capital := b.slot (land.starts.getD i 0)}) i (land.starts.getD i 0)
    for name in b.r.kit do
      if let some k := if b.barred i name then none else b.troops.findIdx? (·.name == name) then if let some w' := raise? b w i k (land.starts.getD i 0) then w := w'
  return begin_ b {w with log := {w.log with founded := 0}} 0

/-! ## What a player sees -/

/-- The world of one player: the own power, and of all others only what this player can know. It has the same type as the world, so a player can use all functions of the rules, but not the hidden
parts.
* Ground, finds, rivers and borders only where a troop or a town has seen the cell. `sees` holds the cells that are in sight now.
* Troops of others only in sight, and towns as they were at the last look.
* Of powers that the player has met: ruler, technologies, fame, score, lord, the rumor of the army, goals, wars and treaties. No coin, no research, no opinions about third powers, and
  only the number of the heirs.
* No dice and no log. -/
structure View where
  world : World
  seat : Nat
  sees : Array Bool
  deriving Inhabited

/-- What the power on seat `i` can know about the world, see `View`. -/
def Game.view (g : Game) (i : Nat) (w : World) : View :=
  let b := g.book
  let n := w.powers.size
  let p := w.power i
  let sees := visible b w i
  let seen (c : Nat) : Bool := p.seen.getD c false
  let met (j : Nat) : Bool := j = i || p.met.getD j false
  -- The owner of a border is known where the border was seen.
  let named := (Array.range b.grid.size).foldl (init := Array.replicate w.towns.size false) fun a c => let t := w.owner.getD c 0; if t ≠ 0 && seen c then a.setIfInBounds (t-1) true else a
  let towns := w.towns.mapIdx fun t x =>
    if x.owner = i then x else
    let y := p.maps.getD t (w.town 1000000)
    let y := if y.owner = i then {x with line := [],stock := 0,food := 0} else y
    if y.gone && named.getD t false then {y with owner := x.owner} else y
  let blank (a : Array Nat) (default : Nat) : Array Nat := a.mapIdx fun c x => if seen c then x else default
  let land : Land := {terrain := blank w.land.terrain b.terrains.size,find_ := blank w.land.find_ 0,river := blank w.land.river 0,mouths := w.land.mouths.filter seen,starts := #[]}
  -- Own troops keep their numbers. The troops of others that are in sight get new ones behind them, from the first cell to the last.
  let mine := w.armies.map fun x => if x.owner = i then x else w.army 1000000
  let mine := mine.extract 0 ((w.armiesOf i).foldl (fun m a => max m (a+1)) 0)
  let (armies,at_) := (List.range b.grid.size).foldl (init := (mine,Array.replicate b.grid.size 0)) fun (l,at_) c =>
    let a := w.at_.getD c 0
    if a = 0 || !sees.getD c false then (l,at_) else
    let x := w.army (a-1)
    if x.owner = i then (l,at_.setIfInBounds c a) else (l.push {x with goal := none,way := []},at_.setIfInBounds c (l.size+1))
  { seat := i,sees
    world := {
      turn := w.turn,seat := w.seat,round := w.round,land,towns,wonders := w.wonders,won := w.won
      armies,at_
      owner := blank w.owner 0
      site := w.site.mapIdx fun c x => if x ≠ 0 && !(towns.getD (x-1) (w.town 1000000)).gone && seen c then x else 0
      powers := w.powers.mapIdx fun j q => if j = i then q else if met j then
          {ruler := q.ruler,known := q.known,fame := q.fame,lord := q.lord,out := q.out,rumor := q.rumor,streaks := q.streaks,reigns := q.reigns,turmoil := q.turmoil
           capital := if (towns.getD q.capital (w.town 1000000)).gone then w.towns.size else q.capital,
            heirs := q.heirs.map fun _ => {age := 0}}
        else {out := q.out}
      bonds := w.bonds.mapIdx fun k x => let (a,c) := (k/n,k%n); if a = i || c = i then x else if met a && met c then {war := x.war,trade := x.trade,league := x.league,wed := x.wed} else {}
      offers := w.offers.filter fun o => o.from_ = i || o.to = i
      scores := w.scores.mapIdx fun j x => if met j then x else 0 } }

/-! ## Many games -/

/-- The game as a `Lab.Party`. Each step holds the orders of one power. -/
def Game.party (g : Game) : Lab.Party World (List Order) View := {
  seats := g.book.seats,asks := fun w i => w.won.isNone && w.seat = i,view := g.view
  step := fun w moves => g.step w ((moves[w.seat]?).join.getD [])
  over := fun w => w.won.map fun v => [v.winner] }

/-- One game with a player for each seat. The map and the dice come from the seed. `none` means that the shape gives no map. -/
def Game.play (g : Game) (players : Array (Lab.Player View (List Order))) (seed : Nat) : Option World :=
  (g.shape.first? g.book seed).map fun land =>
    let dice := Dice.ofSeed seed
    ((g.party.play players (g.start land dice) dice ((g.limit+1)*g.book.seats*g.rounds)).state)

end Gamelib.Dominion
