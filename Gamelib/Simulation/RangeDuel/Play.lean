import Gamelib.Simulation.RangeDuel.Pilot

/-! The rules of a `RangeDuel` in motion: single effects on the state, the parts of a round, and whole battles. -/

namespace Gamelib.RangeDuel

/-! ## The battle -/

/-- What happened in one attack. `front` and `target` are the numbers of the characters. -/
structure Blow where
  first : Bool
  round : Nat
  range : Range
  front : Nat
  target : Nat
  attack : Nat
  defense : Nat
  damage : Nat
  deriving Repr, DecidableEq, Inhabited

structure Record where
  won : Option Bool
  rounds : Nat
  /-- The battle ended by the limit of rounds. -/
  timed : Bool
  course : Lab.Course
  blows : List Blow
  forecasts : List Lab.Forecast
  /-- Each use of a skill: the first side, the number of the character and the name. -/
  uses : List (Bool × Nat × String)
  /-- The distance of each round. -/
  ranges : List Range
  /-- The first side attacked first in the first round. -/
  opened : Bool
  /-- The first hands, before the event cards. -/
  hands : List Nat × List Nat
  /-- The cards that both sides laid, with the end that was up. -/
  laid : List (Nat × Bool)
  health : List Nat × List Nat
  deriving Repr, Inhabited

namespace State

def side (s : State) (first : Bool) : Side := if first then s.one else s.two
def edit (s : State) (first : Bool) (f : Side → Side) : State := if first then {s with one := f s.one} else {s with two := f s.two}
def roll (s : State) (n : Nat) : Nat × State := let (k,dice) := s.dice.roll n; (k,{s with dice})

/-- Draw cards. The used cards become a new pile if the pile runs out. -/
def deal (s : State) (first : Bool) : Nat → State
  | 0 => s
  | n+1 =>
    let s := if s.pile.isEmpty then let (pile,dice) := s.dice.shuffle s.used; {s with pile,used := #[],dice} else s
    match s.pile.back? with
    | none => s
    | some c => deal (({s with pile := s.pile.pop} : State).edit first fun x => {x with hand := x.hand.push c}) first n

/-- Move the cards of a lay from the hand to the used cards. -/
def discard (s : State) (first : Bool) (lay : Lay) : State :=
  let hand := (s.side first).hand
  let gone := lay.map (·.1)
  let keep := (List.range hand.size).filter (!gone.contains ·)
  let used := (List.range hand.size).filter (gone.contains ·)
  {s with used := s.used ++ (used.map (hand[·]!)).toArray}.edit first fun x => {x with hand := (keep.map (hand[·]!)).toArray}

def burn (s : State) (first : Bool) : Nat → State
  | 0 => s
  | n+1 =>
    let (i,dice) := s.dice.roll (s.side first).hand.size
    burn (({s with dice} : State).discard first [(i,false)]) first n

def hurt (b : Body) (n : Nat) : Body := {b with health := b.health - n}

/-- Effects of `first` that are no dice. -/
def apply (teams : Bool → Team) (first : Bool) (s : State) : Effect → State
  | .dice _ | .diceBy _ => s
  | .wound n => s.edit (!first) (·.setBody (hurt · n))
  | .splash n =>
    let x := s.side (!first)
    match (List.range x.bodies.size).find? fun i => i != x.active && 0 < (x.bodies.getD i default).health with
    | some i => s.edit (!first) fun x => {x with bodies := x.bodies.modify i (hurt · n)}
    | none => s
  | .heal n =>
    let full := ((teams first).fighters.getD (s.side first).active default).health
    s.edit first (·.setBody fun b => if b.health = 0 then b else {b with health := min full (b.health+n)})
  | .mark m n => s.edit (if m.good then first else !first) (·.setBody fun b => {b with marks := b.marks.modify m.toNat (max · (n+1))})
  | .price m n => s.edit first (·.setBody fun b => {b with marks := b.marks.modify m.toNat (max · (n+1))})
  | .shove n => {s with range := .ofInt ((s.range.toNat : Int) + n)}
  | .draw n => s.deal first n
  | .burn n => s.burn (!first) n
end State

/-- Count the successes of `n` dice. -/
def throw_ (r : Rules) (n : Nat) (d : Lab.Dice) : Nat × Lab.Dice :=
  (List.range n).foldl (init := (0,d)) fun (k,d) _ => let (x,d) := d.roll (r.good+r.bad); (if x < r.good then k+1 else k,d)

private def shownCards (hand : Array Nat) (lay : Lay) : Array (Nat × Bool) := (lay.filterMap fun (i,flip) => (hand[i]?).map (·,flip)).toArray

/-- The share of health that a side has left, in thousandths of the full health of the team. -/
def Side.left (s : Side) (t : Team) : Nat := 1000*(s.bodies.map (·.health)).sum/max 1 (t.fighters.map (·.health)).sum

/-! ## One round. Each step gives the new state and writes its part of the record. -/

/-- The parts of a `Record` that grow during a battle. -/
structure Log where
  lead : Array Int := #[]
  blows : Array Blow := #[]
  forecasts : Array Lab.Forecast := #[]
  uses : Array (Bool × Nat × String) := #[]
  ranges : Array Range := #[]
  opened : Bool := true
  hands : List Nat × List Nat := ([],[])
  laid : Array (Nat × Bool) := #[]

namespace State
variable (p : Prep) (teams : Bool → Team) (pilots : Bool → Pilot)

/-- Carry out the skills of the character `i`. -/
def cast (s : State) (first : Bool) (i : Nat) (skills : List Skill) (log : Log) : State × Log :=
  (skills.foldl (fun s k => k.effects.foldl (·.apply teams first ·) s) s,{log with uses := log.uses ++ (skills.map fun k => (first,i,k.name)).toArray})

/-- Each side opens its next event card. -/
def gifts (s : State) : State := [true,false].foldl (init := s) fun s first => match (s.side first).gifts with
  | [] => s
  | g :: rest => (((teams first).gifts[g]?).elim [] Prod.snd).foldl (·.apply teams first ·) (s.edit first fun x => {x with gifts := rest})

/-- Both sides move: first the skills of the cards, then the changes of characters. The answer also says whether the first side attacks first. -/
def move (s : State) (log : Log) : Bool × State × Log := Id.run do
  let r := p.rules
  -- Both choices come from the views before any card is open.
  let (a,d) := p.chooseWay (pilots true) (teams true) (teams false) (s.view true) s.dice
  let (b,d) := p.chooseWay (pilots false) (teams false) (teams true) (s.view false) d
  let ways (first : Bool) := if first then a else b
  let steps (first : Bool) := let x := s.side first; if x.body.has .bind || (ways first).switch.isSome then 0 else points r x.hand (ways first).lay .step
  let (sa,sb) := (steps true,steps false)
  let before := s
  let (coin,s') := ({s with dice := d,range := walk s.range sa sb a.goal b.goal} : State).roll 2
  let mut s := s'
  let mut log := log
  for first in [true,false] do
    let x := before.side first
    let w := ways first
    let on := fired r ((teams first).fighters.getD x.active default) x.body .move before.range x.hand w.lay
    log := {log with laid := log.laid ++ shownCards x.hand w.lay}
    s := s.discard first w.lay
    if w.switch.isNone then (s,log) := s.cast teams first x.active on log
  -- The characters change after the skills of both sides, so each skill meets the character who stood in front before the move.
  for first in [true,false] do
    if let some i := (ways first).switch then
      if 0 < ((s.side first).bodies.getD i default).health then s := s.edit first fun x => {x with active := i}
  return (if sa = sb then coin = 0 else sb < sa,s,{log with ranges := log.ranges.push s.range})

/-- One attack: both sides lay their cards, the dice roll, and then the skills work. -/
def attack (s : State) (first : Bool) (log : Log) : State × Log := Id.run do
  let r := p.rules
  let (la,d) := p.chooseAttack (pilots first) (teams first) (teams !first) (s.view first) s.dice
  let (ld,d) := p.chooseDefense (pilots !first) (teams !first) (teams first) (s.view !first) d
  let x := s.side first
  let y := s.side !first
  let f := (teams first).fighters.getD x.active default
  let g := (teams !first).fighters.getD y.active default
  let onA := fired r f x.body .attack s.range x.hand la
  let onD := fired r g y.body .defend s.range y.hand ld
  let na := attackDice r f x.body s.range x.hand la onA
  let nd := defenseDice r g y.body y.hand ld onD
  let mut log := {log with laid := log.laid ++ shownCards x.hand la ++ shownCards y.hand ld}
  let mut s := (({s with dice := d} : State).discard first la).discard (!first) ld
  if 0 < na then
    let (ha,d) := throw_ r na s.dice
    let (hd,d) := throw_ r nd d
    let (m,v) := ((p.table[na]?).bind (·[nd]?)).getD (0,0)
    log := {log with forecasts := log.forecasts.push ⟨m,v,(ha-hd : Nat)⟩,blows := log.blows.push ⟨first,s.round,s.range,x.active,y.active,na,nd,ha-hd⟩}
    s := ({s with dice := d} : State).edit (!first) (·.setBody (hurt · (ha-hd)))
  (s,log) := s.cast teams first x.active onA log
  return s.cast teams (!first) y.active onD log

/-- States lose a round, the next character takes the place of a fallen one, and cards above the limit leave the hand. -/
def finish (s : State) : State :=
  let s := [true,false].foldl (init := s) fun s first =>
    (s.edit first (·.setBody fun b => if b.has .bleed then hurt b 1 else b)).edit first fun x => {x with bodies := x.bodies.map fun b => {b with marks := b.marks.map (· - 1)}}
  [true,false].foldl (init := s) fun s first =>
    let x := s.side first
    let next := if x.body.health = 0 then p.leader (teams first) (teams !first) x (s.side !first).active s.range else none
    let s := next.elim s fun i => s.edit first fun x => {x with active := i}
    s.burn first ((s.side first).hand.size - p.rules.keep)
end State

/-! ## The battle -/

/-- Shuffle the event cards of a team and set up its side. -/
def Team.start (t : Team) (d : Lab.Dice) : Side × Lab.Dice :=
  let (g,d) := d.shuffle (Array.range t.gifts.size)
  ({bodies := t.fighters.map fun f => {health := f.health},gifts := g.toList},d)

/-- Play one battle. The first side has no advantage by the rules: equal steps give the first attack by a coin. -/
def Prep.play (p : Prep) (one two : Team) (pilots : Pilot × Pilot) (seed : Lab.Dice) : Record := Id.run do
  let r := p.rules
  let teams (first : Bool) := if first then one else two
  let pilot (first : Bool) := if first then pilots.1 else pilots.2
  let (pile,d) := seed.shuffle (Array.range r.cards.size)
  let (x,d) := one.start d
  let (y,d) := two.start d
  let mut s : State := {one := x,two := y,range := r.start,pile,dice := d}
  let mut log : Log := {}
  for k in [0:r.rounds] do
    if !(s.one.alive && s.two.alive) then break
    s := (({s with round := k} : State).deal true r.deal).deal false r.deal
    if k = 0 then log := {log with hands := (s.one.hand.toList,s.two.hand.toList)}
    let (starts,t,l) := (s.gifts teams).move p teams pilot log
    s := t
    log := if k = 0 then {l with opened := starts} else l
    for first in [starts,!starts] do
      -- The round of attacks ends when a character falls.
      if s.one.body.health = 0 || s.two.body.health = 0 then break
      (s,log) := s.attack p teams pilot first log
    s := s.finish p teams
    log := {log with lead := log.lead.push ((s.one.left one : Int) - s.two.left two)}
  let over := !(s.one.alive && s.two.alive)
  let (x,y) := (s.one.left one,s.two.left two)
  let won := if x = y then none else some (decide (y < x))
  return ⟨won,log.lead.size,!over,⟨log.lead.toList,won⟩,log.blows.toList,log.forecasts.toList,log.uses.toList,log.ranges.toList,log.opened,log.hands,log.laid.toList,
    (s.one.bodies.toList.map (·.health),s.two.bodies.toList.map (·.health))⟩

end Gamelib.RangeDuel
