import Gamelib.Verification.Balance.Lab
import Gamelib.Verification.Balance.TurnPlay

/-! Play a fight with a deck of cards, energy and enemies that announce their next move. Cards, enemies and relics are data, so a design keeps
them in tables. A computer player searches the plays of each turn and does not see the order of the cards in the draw pile. -/

namespace Gamelib

/-- Marks on a fighter. Each is a whole number.
* `power` raises the damage of each hit and `guard` raises each gain of block.
* `open_` raises the damage that the fighter takes. `weak` lowers the damage that it deals and `frail` lowers its block. These three lose one each round.
* `rot` takes this much health at the end of the turn of the fighter and then loses one. Block does not help.
* `spikes` hurts an attacker for each hit.
* `rage` gives power and `shell` gives block in each round. -/
structure CardFight.Aura where
  power : Nat := 0
  guard : Nat := 0
  open_ : Nat := 0
  weak : Nat := 0
  frail : Nat := 0
  rot : Nat := 0
  spikes : Nat := 0
  rage : Nat := 0
  shell : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace CardFight

def Aura.add (a b : Aura) : Aura :=
  ⟨a.power+b.power,a.guard+b.guard,a.open_+b.open_,a.weak+b.weak,a.frail+b.frail,a.rot+b.rot,a.spikes+b.spikes,a.rage+b.rage,a.shell+b.shell⟩

/-- A number that grows during a fight. -/
inductive Count where
  /-- The block of the player. -/
  | block
  /-- The plays before this one in the turn. -/
  | played
  /-- The other cards in the hand. -/
  | hand
  /-- The rot of the target. -/
  | rot
  deriving Repr, DecidableEq, Inhabited

/-- One step of a card or a relic. A step with `all` meets every enemy. Another step meets the target, or the first enemy for a relic. -/
inductive Effect where
  | hit (damage : Nat) (times : Nat := 1) (all : Bool := false)
  /-- One hit with `damage` for each unit. -/
  | hitBy (count : Count) (damage : Nat)
  | block (n : Nat)
  | draw (n : Nat)
  | energy (n : Nat)
  | mine (a : Aura)
  | theirs (a : Aura) (all : Bool := false)
  | heal (n : Nat)
  /-- Lose health. Block does not help. -/
  | pay (n : Nat)
  /-- Put copies of a card into the discard pile. -/
  | add (card : Nat) (copies : Nat := 1)
  deriving Repr, DecidableEq, Inhabited

/-- `once` removes the card from the fight after its play. `rank` is a group for rewards, such as common or rare. `up` is the number of the improved
card. A card without `playable` only fills the hand. -/
structure Card where
  name : String
  cost : Nat
  effects : List Effect
  once : Bool := false
  rank : Nat := 0
  up : Option Nat := none
  playable : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- A move of an enemy. `mine` goes to the enemy and `theirs` to the player. `adds` puts cards into the discard pile of the player. -/
structure Move where
  damage : Nat := 0
  hits : Nat := 1
  block : Nat := 0
  mine : Aura := {}
  theirs : Aura := {}
  adds : List Nat := []
  /-- The numbers of the moves that can follow, each with the same chance. Repeat a number to make it more likely. An empty list repeats this move. -/
  next : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- `first` lists the possible first moves. Without an entry the first move of the list starts. -/
structure Kind where
  name : String
  low : Nat
  high : Nat
  moves : Array Move
  first : List Nat := []
  aura : Aura := {}
  deriving Repr, DecidableEq, Inhabited

structure Relic where
  name : String
  /-- At the start of each fight. -/
  start : List Effect := []
  /-- At the start of each turn. -/
  turn : List Effect := []
  /-- After this many plays in a fight, again and again. Zero turns it off. -/
  every : Nat := 0
  then_ : List Effect := []
  /-- Health after a won fight. -/
  mend : Nat := 0
  /-- Percent of additional gold. -/
  gold : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The tables and the common numbers of all fights. Rates are percent. -/
structure Rules where
  cards : Array Card
  kinds : Array Kind
  relics : Array Relic := #[]
  energy : Nat := 3
  hand : Nat := 5
  /-- The most cards in a hand. More cards stay in the draw pile. -/
  full : Nat := 10
  openRate : Nat := 150
  weakRate : Nat := 75
  frailRate : Nat := 75
  /-- From this turn on each enemy gains `anger` power after its move, so a player cannot only block for ever. Zero turns the rule off. -/
  hurry : Nat := 0
  anger : Nat := 1
  /-- The fight stops without a winner after this many turns. -/
  turns : Nat := 40
  /-- A turn stops after this many plays. -/
  plays : Nat := 50
  deriving Repr, DecidableEq, Inhabited

structure Foe where
  kind : Nat
  health : Nat
  move : Nat
  block : Nat := 0
  aura : Aura := {}
  deriving Repr, DecidableEq, Inhabited

end CardFight

open CardFight in
/-- The state of one fight. The piles hold numbers of cards. -/
structure CardFight where
  most : Nat
  health : Nat
  foes : Array CardFight.Foe
  block : Nat := 0
  energy : Nat := 0
  aura : Aura := {}
  relics : List Nat := []
  hand : List Nat := []
  draw : List Nat := []
  used : List Nat := []
  /-- Cards that the player must still draw. -/
  due : Nat := 0
  /-- Plays in this turn and in the fight, and the most plays of a turn. -/
  played : Nat := 0
  total : Nat := 0
  busiest : Nat := 0
  turn : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace CardFight
open Lab (Dice)

/-- All enemies are defeated. -/
def cleared (f : CardFight) : Bool := f.foes.all (·.health = 0)
def lost (f : CardFight) : Bool := f.health = 0
def over (f : CardFight) : Bool := f.lost || f.cleared

/-- The damage of one hit before block. -/
def force (r : Rules) (base : Nat) (by_ on : Aura) : Nat :=
  let n := base + by_.power
  let n := if 0 < by_.weak then n*r.weakRate/100 else n
  if 0 < on.open_ then n*r.openRate/100 else n

def shield (r : Rules) (n : Nat) (a : Aura) : Nat := let n := n + a.guard; if 0 < a.frail then n*r.frailRate/100 else n

/-- Hit one enemy. A defeated enemy takes no hit and hurts nobody. -/
def strike (r : Rules) (f : CardFight) (i damage : Nat) : CardFight :=
  match f.foes[i]? with
  | none => f
  | some e =>
    if e.health = 0 then f else
    let n := force r damage f.aura e.aura
    let hurt := e.aura.spikes
    {f with
      foes := f.foes.setIfInBounds i {e with health := e.health - (n - e.block),block := e.block - n}
      health := f.health - (hurt - f.block),block := f.block - hurt}

def Effect.run (r : Rules) (target : Nat) (f : CardFight) : Effect → CardFight
  | .hit n times all => Id.run do
    let mut f := f
    for _ in [0:times] do
      if all then for i in [0:f.foes.size] do f := strike r f i n
      else f := strike r f target n
    return f
  | .hitBy c n =>
    let units := match c with
      | .block => f.block | .played => f.played | .hand => f.hand.length | .rot => (f.foes[target]?).elim 0 (·.aura.rot)
    if units = 0 then f else strike r f target (n*units)
  | .block n => {f with block := f.block + shield r n f.aura}
  | .draw n => {f with due := f.due+n}
  | .energy n => {f with energy := f.energy+n}
  | .mine a => {f with aura := f.aura.add a}
  | .theirs a all =>
    if all then {f with foes := f.foes.map fun e => if e.health = 0 then e else {e with aura := e.aura.add a}}
    else {f with foes := f.foes.modify target fun e => if e.health = 0 then e else {e with aura := e.aura.add a}}
  | .heal n => {f with health := if f.health = 0 then 0 else min f.most (f.health+n)}
  | .pay n => {f with health := f.health-n}
  | .add c k => {f with used := List.replicate k c ++ f.used}

def runAll (r : Rules) (target : Nat) (effects : List Effect) (f : CardFight) : CardFight := effects.foldl (fun f e => if f.lost then f else e.run r target f) f

/-- The first living enemy, or zero. -/
def front (f : CardFight) : Nat := (f.foes.findIdx? (0 < ·.health)).getD 0

def canPlay (r : Rules) (f : CardFight) (card : Nat) : Bool :=
  !f.over && f.hand.contains card && (r.cards[card]?).any fun c => c.playable && c.cost ≤ f.energy

/-- Play a card from the hand. New cards arrive with `settle`. A card that the player cannot play changes nothing. -/
def play (r : Rules) (f : CardFight) (card target : Nat) : CardFight :=
  if !f.canPlay r card then f else
  match r.cards[card]? with
  | none => f
  | some c =>
    let f := {f with energy := f.energy - c.cost,hand := f.hand.erase card}
    let f := runAll r target c.effects f
    let f := {f with used := if c.once then f.used else card :: f.used,played := f.played+1,total := f.total+1,busiest := max f.busiest (f.played+1)}
    f.relics.foldl (init := f) fun f k => match r.relics[k]? with
      | some x => if 0 < x.every && f.total % x.every = 0 then runAll r f.front x.then_ f else f
      | none => f

/-- Take a random card from a list. -/
private def take (l : List Nat) (d : Dice) : Option (Nat × List Nat) × Dice :=
  if l.isEmpty then (none,d) else
  let (k,d) := d.roll l.length
  ((l[k]?).map (·,l.eraseIdx k),d)

/-- Draw the cards that are due. The draw pile has no order, and each draw takes one of its cards by chance. The discard pile
returns when the draw pile is empty. -/
def settle (r : Rules) (f : CardFight) (dice : Dice) : CardFight × Dice := Id.run do
  let mut f := f
  let mut d := dice
  for _ in [0:f.due] do
    if r.full ≤ f.hand.length then break
    if f.draw.isEmpty then f := {f with draw := f.used,used := []}
    let (one,d') := take f.draw d
    d := d'
    match one with
    | none => break
    | some (c,rest) => f := {f with hand := c :: f.hand,draw := rest}
  return ({f with due := 0},d)

/-- The damage that the living enemies announce for this round, before block. An enemy whose rot ends it still acts first. -/
def danger (r : Rules) (f : CardFight) : Nat :=
  f.foes.foldl (init := 0) fun sum e =>
    if e.health = 0 then sum else
    match (r.kinds[e.kind]?).bind (·.moves[e.move]?) with
    | some m => if m.damage = 0 then sum else sum + m.hits*force r m.damage e.aura f.aura
    | none => sum

/-- Start a turn of the player. -/
def begin_ (r : Rules) (f : CardFight) (dice : Dice) : CardFight × Dice :=
  let aura := {f.aura with power := f.aura.power + f.aura.rage}
  let f := {f with aura,block := aura.shell,energy := r.energy,played := 0,turn := f.turn+1,due := f.due + r.hand}
  let f := if f.turn = 1 then f.relics.foldl (fun f k => match r.relics[k]? with | some x => runAll r f.front x.start f | none => f) f else f
  let f := f.relics.foldl (fun f k => match r.relics[k]? with | some x => runAll r f.front x.turn f | none => f) f
  f.settle r dice

/-- The player ends the turn and all enemies act from the left to the right. -/
def answer (r : Rules) (f : CardFight) (dice : Dice) : CardFight × Dice := Id.run do
  let aura := {f.aura with weak := f.aura.weak-1,frail := f.aura.frail-1,rot := f.aura.rot-1}
  let mut f := {f with aura,used := f.hand ++ f.used,hand := [],health := f.health - f.aura.rot}
  let mut d := dice
  let exposed := 0 < f.aura.open_
  for i in [0:f.foes.size] do
    if f.lost then break
    let some e := f.foes[i]? | continue
    if e.health = 0 then continue
    let some k := r.kinds[e.kind]? | continue
    let some m := k.moves[e.move]? | continue
    let mut e := {e with block := m.block + e.aura.shell}
    for _ in [0:if m.damage = 0 then 0 else m.hits] do
      if e.health = 0 || f.lost then break
      let n := force r m.damage e.aura f.aura
      f := {f with health := f.health - (n - f.block),block := f.block - n}
      e := {e with health := e.health - (f.aura.spikes - e.block),block := e.block - f.aura.spikes}
    let a := e.aura
    let a := {a with weak := a.weak-1,open_ := a.open_-1,frail := a.frail-1,power := a.power + a.rage + (if 0 < r.hurry && r.hurry ≤ f.turn then r.anger else 0)}
    e := {e with health := e.health - a.rot,aura := ({a with rot := a.rot-1} : Aura).add m.mine}
    let (n,d') := d.roll m.next.length
    d := d'
    e := {e with move := m.next.getD n e.move}
    f := {f with foes := f.foes.setIfInBounds i e,aura := f.aura.add m.theirs,used := m.adds ++ f.used}
  if exposed then f := {f with aura := {f.aura with open_ := f.aura.open_-1}}
  return (f,d)

/-- Set up a fight against these kinds of enemies. -/
def start (r : Rules) (deck relics kinds : List Nat) (most health : Nat) (dice : Dice) : CardFight × Dice :=
  let (foes,d) := kinds.foldl (init := (#[],dice)) fun (out,d) k =>
    let kind := (r.kinds[k]?).getD default
    let (n,d) := d.roll (kind.high+1-kind.low)
    let (m,d) := d.roll kind.first.length
    (out.push {kind := k,health := kind.low+n,move := kind.first.getD m 0,aura := kind.aura},d)
  ({most,health := min health most,foes,relics,draw := deck},d)

/-! ## Computer players -/

/-- A player for one fight. -/
structure Pilot where
  /-- One point of lost health counts as much as 100/`price` points of damage. -/
  price : Nat := 50
  /-- What a new card is worth in percent of a point of damage while the player has energy for it. A high value makes the player draw without a need. -/
  fresh : Nat := 60
  /-- How many plans the search keeps after each play. -/
  beam : Nat := 8
  /-- This share of all plays is a random card. It stands for mistakes. -/
  slip : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A guess of the rounds that are left, from one to six. -/
def ahead (f : CardFight) : Nat := min 6 (1 + (f.foes.map (·.health)).sum/20)

/-- What a state at the end of a turn is worth for the pilot. It counts lost health, damage and marks over the `left` rounds. Compare states of
one turn with the same `left`. Otherwise damage makes lasting marks less valuable, and the pilot stops to attack. -/
def worth (r : Rules) (p : Pilot) (left : Nat) (f : CardFight) : Int := Id.run do
  if f.lost then return -1000000
  let hurt := f.danger r - f.block + f.aura.rot
  if f.cleared then return 100*f.health + 20000
  let mut value : Int := 0
  for e in f.foes do
    if e.health = 0 then continue
    let rot := e.aura.rot
    value := value + 100*min e.health (rot*(rot+1)/2) + 60*(e.aura.weak-1 : Nat) + 40*(e.aura.open_ : Nat)*4 - 200 - 100*(e.health : Int)
  let a := f.aura
  let long := (left*(a.power*300 + a.spikes*150) + a.rage*left*left*150 : Nat)
  let safe := (left*(a.guard*200 + a.shell*100) : Nat)
  -- Cards to come are worth more with energy for them.
  let cards := (f.due*(if f.energy = 0 then min 40 p.fresh else p.fresh) : Nat)
  return 100*(f.health : Int) - 100*(hurt : Int) + safe + (p.price : Int)*(value + long + cards)/100 - (if f.health ≤ hurt then 100000 else 0)

private def choices (r : Rules) (f : CardFight) : List (Nat × Nat) :=
  f.hand.eraseDups.flatMap fun c =>
    if !f.canPlay r c then [] else
    let aims := (r.cards[c]?).any fun card => card.effects.any fun
      | .hit _ _ all | .theirs _ all => !all | .hitBy .. => true | _ => false
    if aims then (List.range f.foes.size).filterMap fun i => if (f.foes[i]?).any (0 < ·.health) then some (c,i) else none else [(c,f.front)]

/-- The best plays that a beam search finds. A plan stops at a card that draws, because the player does not know the next cards. -/
def plan (r : Rules) (p : Pilot) (f : CardFight) : List (Nat × Nat) := Id.run do
  let left := f.ahead
  let mut best := (worth r p left f,([] : List (Nat × Nat)))
  let mut layer := [(f,([] : List (Nat × Nat)))]
  for _ in [0:12] do
    let mut next : List (Int × CardFight × List (Nat × Nat)) := []
    for (g,path) in layer do
      for (c,i) in choices r g do
        let h := g.play r c i
        let v := worth r p left h
        if best.1 < v then best := (v,(c,i) :: path)
        if h.due = 0 && !h.over && !next.any fun (w,x,_) => w = v && x.energy = h.energy && x.hand.length = h.hand.length then
          next := (v,h,(c,i) :: path) :: next
    if next.isEmpty then break
    layer := ((next.mergeSort fun a b => b.1 ≤ a.1).take p.beam).map (·.2)
  return best.2.reverse

/-- Play one turn up to its end. -/
def turn_ (r : Rules) (p : Pilot) (f : CardFight) (dice : Dice) : CardFight × Dice := Id.run do
  let mut f := f
  let mut d := dice
  let mut ready : List (Nat × Nat) := []
  for _ in [0:r.plays] do
    if f.over then break
    let (slip,d') := if p.slip = 0 then (false,d) else d.chance p.slip
    d := d'
    if slip then
      let can := choices r f
      if can.isEmpty then break
      let (k,d') := d.roll can.length
      let (c,i) := can.getD k (0,0)
      let (g,d') := (f.play r c i).settle r d'
      f := g
      d := d'
      ready := []
    else
      if ready.isEmpty then ready := plan r p f
      match ready with
      | [] => break
      | (c,i) :: rest =>
        let again := (f.play r c i).due != 0
        let (g,d') := (f.play r c i).settle r d
        f := g
        d := d'
        ready := if again then [] else rest
        if !again && rest.isEmpty then break
  return (f,d)

/-- Play until one side is defeated or the turns end. A fight without a winner counts as neither `lost` nor `cleared`. -/
def finish (r : Rules) (p : Pilot) (f : CardFight) (dice : Dice) : CardFight × Dice := Id.run do
  let mut f := f
  let mut d := dice
  for _ in [0:r.turns] do
    let (g,d') := f.begin_ r d
    let (g,d') := turn_ r p g d'
    if g.over then return (g,d')
    let (g,d') := g.answer r d'
    f := g
    d := d'
    if f.over then return (f,d)
  return (f,d)

/-- One fight from its start. -/
def fight (r : Rules) (p : Pilot) (deck relics kinds : List Nat) (most health : Nat) (dice : Dice) : CardFight :=
  let (f,d) := start r deck relics kinds most health dice
  (f.finish r p d).1

/-- Play `runs` fights in up to eight parallel parts. The order of the results follows the seeds from `first` on. -/
def many {A : Type} (runs : Nat) (play : Dice → A) (first : Nat := 0) : List A :=
  let size := runs/8+1
  (((List.range 8).map fun k => Task.spawn fun _ =>
    ((List.range size).filter fun i => k*size+i < runs).map fun i => play (.ofSeed (first+k*size+i))).map Task.get).flatten

/-! ## Turns without an end -/

/-- The effect of a card on the plays of its turn. A relic with `every` can act after each play, so its whole gain counts for each card. This makes
the bound of `TurnPlay` larger than necessary, but not too small. -/
def Card.turnPlay (c : Card) (every : List Effect := []) : TurnPlay :=
  let all := c.effects ++ every
  {cost := c.cost,once := c.once
   gain := (all.map fun | .energy n => n | _ => 0).sum
   draw := (all.map fun | .draw n => n | _ => 0).sum}

/-- The effects of all relics that act between two plays. -/
def Rules.between (r : Rules) (relics : List Nat) : List Effect :=
  relics.flatMap fun k => (r.relics[k]?).elim [] fun x => if 0 < x.every then x.then_ else []

/-- The `TurnPlay` of each playable card of a deck. -/
def Rules.turnPlays (r : Rules) (relics deck : List Nat) : List TurnPlay :=
  deck.filterMap fun k => (r.cards[k]?).bind fun c => if c.playable then some (c.turnPlay (r.between relics)) else none

/-- Loops of cards that pay for themselves. See `TurnPlay.loops`. -/
def Rules.loops (r : Rules) (relics : List Nat := []) (copies : Nat := 6) : List (List (Nat × Nat)) :=
  TurnPlay.loops ((r.cards.toList.zipIdx.filter (·.1.playable)).map fun (c,i) => (i,c.turnPlay (r.between relics))) copies

/-- Faults of the tables: a number that names no entry, a move or an enemy without a purpose, an enemy without a move and less health than one. -/
def Rules.issues (r : Rules) : List String := Id.run do
  let mut out := #[]
  let missing (l : List Effect) := l.any fun | .add c _ => r.cards.size ≤ c | _ => false
  for c in r.cards do
    if missing c.effects || c.up.any (r.cards.size ≤ ·) then out := out.push s!"card '{c.name}' names an unknown card"
    if c.playable && c.effects.isEmpty then out := out.push s!"card '{c.name}' does nothing"
  for k in r.kinds do
    if k.moves.isEmpty then out := out.push s!"enemy '{k.name}' has no move"
    if k.low = 0 || k.high < k.low then out := out.push s!"enemy '{k.name}' has a wrong health"
    if k.first.any (k.moves.size ≤ ·) || k.moves.any (·.next.any (k.moves.size ≤ ·)) then out := out.push s!"enemy '{k.name}' names an unknown move"
    if k.moves.any (·.adds.any (r.cards.size ≤ ·)) then out := out.push s!"enemy '{k.name}' adds an unknown card"
    if k.moves.all (·.damage = 0) then out := out.push s!"enemy '{k.name}' never attacks"
  for x in r.relics do
    if missing (x.start ++ x.turn ++ x.then_) then out := out.push s!"relic '{x.name}' names an unknown card"
  let names := r.cards.toList.map (·.name) ++ r.kinds.toList.map (·.name) ++ r.relics.toList.map (·.name)
  for n in names.eraseDups do if 1 < names.count n then out := out.push s!"the name '{n}' is repeated"
  return out.toList

end CardFight
end Gamelib
