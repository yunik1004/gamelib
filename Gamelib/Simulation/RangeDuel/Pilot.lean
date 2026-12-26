import Gamelib.Simulation.RangeDuel.Basic
import Gamelib.Verification.Balance.Players

/-! The computer players of a `RangeDuel`. They follow simple rules and are no model of real people. -/

namespace Gamelib.RangeDuel

/-- * `thrift` is the worth of a card that stays in the hand, in thousandths of a point of damage.
* `slip` is the chance of a lay by chance, in percent.
* `skills` lets the player look for the cards of a skill. Without it a skill works only by accident.
* `space` lets the player choose a distance. Without it the character stays.
* `hide` is a player who always goes away and never attacks. Use it to test a stall. -/
structure Pilot where
  thrift : Nat := 300
  slip : Nat := 0
  skills : Bool := true
  space : Bool := true
  hide : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Numbers that all games of a design share. Build them once with `prepare` and pass them as an argument. `threat` holds the usual attack dice of each fighter at each distance. -/
structure Prep where
  rules : Rules
  table : Array (Array (Rat × Rat))
  /-- The mean damage in thousandths. -/
  means : Array (Array Nat)
  threat : List (Fighter × Array Nat)

/-- A usual attack has three more points on the cards and the dice of each skill times its chance with a hand of `deal` cards. -/
def threats (r : Rules) (f : Fighter) : Array Nat :=
  let rows := f.skills.filterMap fun k => if k.phase = .attack then
      let dice := (k.effects.map fun | .dice n => n | .diceBy _ => 3 | .wound n => 3*n | .splash n => n | .mark .. => 2 | _ => 0).sum
      some (k.ranges,dice*r.ready k r.deal)
    else none
  (Range.all.map fun d => f.attack + 3 + ((rows.map fun ((l,x) : List Range × Rat) => if l.contains d then x else 0).sum + 1/2).floor.toNat).toArray

def prepare (r : Rules) (fighters : List Fighter) : Prep :=
  let table := Pool.table r.die r.most r.most
  ⟨r,table,table.map (·.map fun x => (x.1*1000).floor.toNat),fighters.map fun f => (f,threats r f)⟩

namespace Prep
variable (p : Prep)

def mean (a d : Nat) : Nat := ((p.means[min p.rules.most a]?).bind (·[min p.rules.most d]?)).getD 0
def threatOf (f : Fighter) (d : Range) : Nat := (((p.threat.find? (·.1.name == f.name)).map (·.2)).bind (·[d.toNat]?)).getD (f.attack+3)

/-- The worth of the effects without dice, in thousandths of a point of damage. -/
def worth (pilot : Pilot) (mine theirs : Body) (full : Nat) (l : List Effect) : Nat := (l.map fun
  | .wound n => 1000*min n theirs.health
  | .splash n => 800*n
  | .heal n => 900*min n (full - mine.health)
  | .mark m n => if (if m.good then mine else theirs).has m then 200 else if m = .bleed then 900*(n+1) else 700*(n+1)
  | .draw n => pilot.thrift*n
  | .burn n => 350*n
  | _ => 0).sum

/-- Take the fewest good cards for the needs. The answer is `none` if the hand does not suffice. -/
def gather (hand : Array Nat) (needs : List (Suit × Nat)) : Option Lay := Id.run do
  let mut lay : Lay := []
  for (s,n) in needs do
    let mut left := n - points p.rules hand lay s
    while 0 < left do
      let mut best : Option (Nat × Bool × Nat) := none
      for i in [0:hand.size] do
        if lay.any (·.1 = i) then continue
        let some c := p.rules.cards[hand[i]!]? | continue
        for flip in [false,true] do
          let v := c.value flip s
          -- The nearest value to the need wins. A value above the need is a loss.
          let score := if v = 0 then 0 else if v ≤ left then 20+2*v else 20+2*left-v
          if 0 < score && best.all (·.2.2 < score) then best := some (i,flip,score)
      let some (i,flip,_) := best | return none
      let some c := p.rules.cards[hand[i]!]? | return none
      lay := (i,flip) :: lay
      left := left - c.value flip s
  return some lay

/-- Find a good lay: try each set of skills, add the cards of the main suit one by one, and take the greatest worth. -/
def search (pilot : Pilot) (hand : Array Nat) (skills : List Skill) (main : Suit) (value : Lay → Int) : Lay := Id.run do
  let sets := if pilot.skills then skills.foldr (fun k out => out ++ out.map (k :: ·)) [[]] else [[]]
  let order := ((List.range hand.size).flatMap fun i => [false,true].map fun flip => (i,flip,((p.rules.cards[hand[i]!]?).map (·.value flip main)).getD 0)).filter (0 < ·.2.2)
  let order := order.mergeSort fun a b => b.2.2 ≤ a.2.2
  let mut best : Lay := []
  let mut top := value []
  for set in sets do
    let some lay := p.gather hand (set.flatMap (·.needs)) | continue
    let mut lay := lay
    let v := value lay - lay.length*pilot.thrift
    if top < v then best := lay; top := v
    for (i,flip,_) in order do
      if lay.any (·.1 = i) then continue
      lay := (i,flip) :: lay
      let v := value lay - lay.length*pilot.thrift
      if top < v then best := lay; top := v
  return best

def chanceLay (hand : Array Nat) (d : Lab.Dice) : Lay × Lab.Dice :=
  (List.range hand.size).foldl (init := ([],d)) fun (l,d) i => let (n,d) := d.roll 4; (if n = 0 then (i,false) :: l else if n = 1 then (i,true) :: l else l,d)

def chooseAttack (pilot : Pilot) (mine theirs : Team) (v : View) (d : Lab.Dice) : Lay × Lab.Dice :=
  let f := mine.fighters.getD v.mine.active default
  let g := theirs.fighters.getD v.theirs.active default
  let b := v.mine.body
  let foe := v.theirs.bodies.getD v.theirs.active default
  let (slip,d) := d.roll 100
  if pilot.hide then ([],d) else
  if slip < pilot.slip then chanceLay v.mine.hand d else
  let skills := if b.has .silent then [] else f.skills.filter fun k => k.phase = .attack && k.ranges.contains v.range
  -- The other side usually has some cards for the defense.
  let guard_ := g.defense + min 3 v.theirs.cards + (if foe.has .firm then p.rules.shift else 0) - (if foe.has .open_ then p.rules.shift else 0)
  (p.search pilot v.mine.hand skills v.range.suit fun lay =>
    let on := fired p.rules f b .attack v.range v.mine.hand lay
    let hit := p.mean (attackDice p.rules f b v.range v.mine.hand lay on) guard_
    -- Damage above the health of the other one is worth nothing.
    (min hit (1000*foe.health) : Int) + worth pilot b foe f.health (on.flatMap (·.effects)),d)

def chooseDefense (pilot : Pilot) (mine theirs : Team) (v : View) (d : Lab.Dice) : Lay × Lab.Dice :=
  let f := mine.fighters.getD v.mine.active default
  let g := theirs.fighters.getD v.theirs.active default
  let b := v.mine.body
  let foe := v.theirs.bodies.getD v.theirs.active default
  let (slip,d) := d.roll 100
  if slip < pilot.slip then chanceLay v.mine.hand d else
  let skills := if b.has .silent then [] else f.skills.filter fun k => k.phase = .defend && k.ranges.contains v.range
  let threat := if v.theirs.cards = 0 then 0 else p.threatOf g v.range + (if foe.has .strong then p.rules.shift else 0) - (if foe.has .weak then p.rules.shift else 0)
  (p.search pilot v.mine.hand skills .shield fun lay =>
    let on := fired p.rules f b .defend v.range v.mine.hand lay
    let hit := p.mean threat (defenseDice p.rules f b v.mine.hand lay on)
    (worth pilot b foe f.health (on.flatMap (·.effects)) : Int) - hit,d)

/-- How good a distance is for a fighter against another one, in thousandths of a point of damage. The hand counts for the own attack. -/
def liking (f g : Fighter) (hand : Array Nat) (d : Range) : Int :=
  let own := (List.range hand.size).foldl (fun n i => n + ((p.rules.cards[hand[i]!]?).map fun c => max (c.value false d.suit) (c.value true d.suit)).getD 0) 0
  let ready := f.skills.filter fun k => k.phase = .attack && k.ranges.contains d && k.needs.all fun (s,n) =>
    n ≤ (List.range hand.size).foldl (fun n i => n + ((p.rules.cards[hand[i]!]?).map fun c => max (c.value false s) (c.value true s)).getD 0) 0
  let more := (ready.map fun k => (k.effects.map fun | .dice n => n | .diceBy _ => 3 | .wound n => 3*n | .splash n => n | .mark .. => 2 | _ => 0).sum).foldl max 0
  (p.mean (if own = 0 then 0 else f.attack + min own 6 + more) (g.defense+3) : Int) - p.mean (p.threatOf g d) (f.defense+2)

/-- The best fighter to stand in front, or `none` without a living one. -/
def leader (mine theirs : Team) (s : Side) (foe : Nat) (range : Range) : Option Nat :=
  let g := theirs.fighters.getD foe default
  let up := (Array.range s.bodies.size).filter fun i => 0 < (s.bodies.getD i default).health
  Lab.best? up fun i => p.liking (mine.fighters.getD i default) g s.hand range + 150*(s.bodies.getD i default).health

def chooseWay (pilot : Pilot) (mine theirs : Team) (v : View) (d : Lab.Dice) : Way × Lab.Dice :=
  let f := mine.fighters.getD v.mine.active default
  let g := theirs.fighters.getD v.theirs.active default
  let b := v.mine.body
  let foe := v.theirs.bodies.getD v.theirs.active default
  let (slip,d) := d.roll 100
  if slip < pilot.slip then
    let (lay,d) := chanceLay v.mine.hand d
    let (t,d) := d.roll 3
    ({lay,goal := .ofInt t},d)
  else if pilot.hide then ({lay := p.search {pilot with thrift := 0} v.mine.hand [] .step fun l => points p.rules v.mine.hand l .step,goal := .far},d) else
  let skills := if b.has .silent then [] else f.skills.filter fun k => k.phase = .move && k.ranges.contains v.range
  let here := p.liking f g v.mine.hand v.range
  let best := Range.all.foldl (init := (v.range,here)) fun (r,x) t => let y := p.liking f g v.mine.hand t; if x < y then (t,y) else (r,x)
  let far : Int := (best.1.toNat : Int) - v.range.toNat
  let gain : Int := if pilot.space then best.2 - here else 0
  -- Change a weak character that has a healthy friend, if the friend likes the fight more.
  let friend := if pilot.space && 4*b.health < f.health then p.leader mine theirs v.mine v.theirs.active v.range else none
  match friend.filter (· != v.mine.active) with
  | some i => ({switch := some i},d)
  | none =>
    -- A few steps also win the first attack.
    let lay := p.search pilot v.mine.hand skills .step fun lay =>
      let n := points p.rules v.mine.hand lay .step
      let on := fired p.rules f b .move v.range v.mine.hand lay
      (if far.natAbs = 0 || b.has .bind then 0 else gain*(min n far.natAbs)/far.natAbs) + (if 0 < n then 200 else 0) + worth pilot b foe f.health (on.flatMap (·.effects))
    ({lay,goal := if pilot.space then best.1 else v.range},d)
end Prep
end Gamelib.RangeDuel
