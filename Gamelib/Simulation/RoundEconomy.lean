import Gamelib.Verification.Balance.Lab

/-! Money of two teams over the rounds of a match: rewards, bonuses for lost rounds, kits and the decision to save. -/

namespace Gamelib

/-- A set of equipment for one player. -/
structure RoundEconomy.Kit where
  name : String
  cost : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Money rules per player. All players of a team own the same amount, so the model has no gifts between players.
`kits` starts with the free kit and goes up in price. `loss` lists the reward after the first, second and later lost rounds in a row, and the
last entry repeats. A won round takes `ease` steps off this ladder. The winners keep their kits in `keep` of 100 rounds, and the losers keep nothing.
The teams change sides after `half` rounds and start again with the `start` money. A team wins the match with `goal` rounds. -/
structure RoundEconomy where
  kits : Array RoundEconomy.Kit
  start : Nat
  cap : Nat
  win : Nat
  loss : List Nat
  ease : Nat := 1
  keep : Nat := 50
  half : Nat := 12
  goal : Nat := 13
  deriving Repr, DecidableEq, Inhabited

namespace RoundEconomy

/-- The money of a team, its place on the ladder of lost rounds and the kit that it still has. -/
structure Purse where
  money : Nat
  losses : Nat := 0
  kept : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- One round. `first` and `second` are the kits of the two teams. `money` is their amount before the purchase. -/
structure Entry where
  /-- The first team attacks. -/
  firstAttacks : Bool
  firstWins : Bool
  first : Nat
  second : Nat
  money : Nat × Nat
  deriving Repr, DecidableEq, Inhabited

/-- A buying rule: the number of the wanted kit. A team that cannot pay for it gets the best kit that it can pay for. -/
abbrev Policy := RoundEconomy → Purse → Nat

variable (e : RoundEconomy)

def price (p : Purse) (kit : Nat) : Nat := if kit ≤ p.kept then 0 else (e.kits[kit]?).elim 0 (·.cost)

/-- The best kit up to number `most` that the team can pay for. The kept kit costs nothing. -/
def afford (p : Purse) (most : Nat) : Nat :=
  ((List.range (min (most+1) e.kits.size)).filter fun k => e.price p k ≤ p.money).foldl max (min p.kept (e.kits.size-1))

/-- Always buy the best possible kit. -/
def eager : Policy := fun e p => e.afford p (e.kits.size-1)
/-- Buy the best kit or save the money. -/
def patient : Policy := fun e p => if e.price p (e.kits.size-1) ≤ p.money then e.kits.size-1 else p.kept

/-- The reward for a lost round. `losses` counts the earlier steps on the ladder. -/
def consolation (losses : Nat) : Nat := e.loss.getD losses (e.loss.getLastD 0)

/-- The purse after a round. `kit` is the kit of this round. -/
def settle (p : Purse) (kit : Nat) (won keeps : Bool) : Purse :=
  let left := p.money - e.price p kit
  if won then {money := min e.cap (left + e.win),losses := p.losses - e.ease,kept := if keeps then kit else 0}
  else {money := min e.cap (left + e.consolation p.losses),losses := min (p.losses+1) (e.loss.length-1),kept := 0}

theorem settle_le (p : Purse) (kit : Nat) (won keeps : Bool) : (e.settle p kit won keeps).money ≤ e.cap := by
  unfold settle; split <;> exact Nat.min_le_left ..

/-- Play a match. `odds a d` is the chance that an attack with kit `a` wins against a defense with kit `d`. The first team attacks first.
A match without a winner after two halves is a draw. -/
def play (odds : Nat → Nat → Rat) (one two : Policy) (dice : Lab.Dice) : List Entry := Id.run do
  let fresh : Purse := {money := e.start}
  let mut (a,b) := (fresh,fresh)
  let mut dice := dice
  let mut out : List Entry := []
  let mut score := (0,0)
  for n in [0:2*e.half] do
    if e.goal ≤ score.1 || e.goal ≤ score.2 then break
    if n = e.half then
      a := fresh
      b := fresh
    let attacks : Bool := n < e.half
    let legal (p : Purse) (k : Nat) := if k < e.kits.size && e.price p k ≤ p.money then k else e.afford p k
    let (x,y) := (legal a (one e a),legal b (two e b))
    let p := if attacks then odds x y else 1 - odds y x
    let (roll,d) := dice.roll 1000000
    let won := decide ((roll : Rat) < p*1000000)
    let (keeps,d) := d.chance e.keep
    dice := d
    out := {firstAttacks := attacks,firstWins := won,first := x,second := y,money := (a.money,b.money)} :: out
    a := e.settle a x won keeps
    b := e.settle b y (!won) keeps
    score := if won then (score.1+1,score.2) else (score.1,score.2+1)
  return out.reverse

/-- Rounds of the first and of the second team. -/
def score (l : List Entry) : Nat × Nat := (l.countP (·.firstWins),l.countP (!·.firstWins))

/-- The share of `l` with `p`, or zero for an empty list. -/
private def share {A : Type} (l : List A) (p : A → Bool) : Rat := (l.countP p : Rat)/l.length

/-- What many matches show. A share without a case is zero.
`first`: the first team wins, and a draw counts as half. `opening`: the winner of the first round wins the match. `chained`: the winner of a round wins the next
round of the same half. `level`: both teams have the best kit. `poor`: the most rounds in a row that a team plays without the best kit. -/
structure Report where
  first : Rat
  opening : Rat
  chained : Rat
  level : Rat
  poor : Nat
  /-- The share of rounds that the attackers win. -/
  attack : Rat
  deriving Repr, DecidableEq, Inhabited

private def longest (l : List Bool) : Nat := (l.foldl (fun (now,best) b => if b then (now+1,max best (now+1)) else (0,best)) (0,0)).2

def report (odds : Nat → Nat → Rat) (one two : Policy) (runs : Nat) (seed : Nat := 0) : Report :=
  let games := (List.range runs).map fun k => e.play odds one two (.ofSeed (seed+k))
  let best := e.kits.size-1
  let worth (l : List Entry) : Rat := let (a,b) := score l; if b < a then 1 else if a = b then 1/2 else 0
  let rounds := games.flatten
  let next := games.flatMap fun l => (l.zip (l.drop 1)).filter fun (a,b) => a.firstAttacks = b.firstAttacks
  {first := (games.map worth).sum/games.length
   opening := (games.map fun l => if (l.head?).any (·.firstWins) then worth l else 1 - worth l).sum/games.length
   chained := share next fun (a,b) => a.firstWins = b.firstWins
   level := share rounds fun r => r.first = best && r.second = best
   poor := games.foldl (init := 0) fun m l => max m (max (longest (l.map (·.first < best))) (longest (l.map (·.second < best))))
   attack := share rounds fun r => r.firstAttacks = r.firstWins}

inductive Issue where
  /-- The first kit has a price, or a later kit is not more expensive than the one before it. -/
  | prices
  /-- A kit costs more than the cap. -/
  | unaffordable (kit : String)
  /-- The reward of a lost round falls along the ladder. -/
  | ladder
  | numbers
  deriving Repr, DecidableEq

def issues : List Issue :=
  let costs := e.kits.toList.map (·.cost)
  (if (costs.head?).any (· = 0) && (costs.zip (costs.drop 1)).all fun (a,b) => a < b then [] else [.prices]) ++
  (e.kits.toList.filterMap fun k => if e.cap < k.cost then some (.unaffordable k.name) else none) ++
  (if !e.loss.isEmpty && (e.loss.zip (e.loss.drop 1)).all fun (a,b) => a ≤ b then [] else [.ladder]) ++
  if e.start ≤ e.cap && e.keep ≤ 100 && 0 < e.half && 0 < e.goal && e.goal ≤ 2*e.half then [] else [.numbers]

/-- Steps of the ladder on which a defeat pays more than a won round. This can be a wanted help for a team that is behind. Compare
policies that lose on purpose if the list is not empty. -/
def tempting : List Nat := (List.range e.loss.length).filter fun n => e.win < e.consolation n

/-- The most lost rounds in a row until a team that saves all its money can pay for the best kit. It starts without money at the
foot of the ladder. `none` means more than `limit` rounds. -/
def recovery (limit : Nat := 20) : Option Nat :=
  let goal := (e.kits.back?).elim 0 (·.cost)
  (List.range (limit+1)).find? fun n => goal ≤ min e.cap ((List.range n).map e.consolation).sum

end RoundEconomy
end Gamelib
