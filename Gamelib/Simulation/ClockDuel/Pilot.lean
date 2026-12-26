import Gamelib.Simulation.ClockDuel.Basic
import Gamelib.Verification.Balance.Players

/-! The choices of the computer players in a `ClockDuel`. They follow simple rules and see only a `View`. -/

namespace Gamelib.ClockDuel

/-! ## Choices -/

section Choices
variable (r : Rules) (p : Pilot)

/-- A rough worth of a card in the hand at a level. -/
def worth (level : Nat) (c : Nat) : Int :=
  let x := r.card c
  let sum (l : List Act) : Nat := (l.map fun
    | .draw n => 12*n | .salvage n => 12*n | .search _ => 12 | .heal n => 14*n | .burn n => 8*n | .stock n => 5*n | .power n => n/200 | .soul n => 8*n | .recycle _ => 15).sum
  -- A combo needs its climax card at the right time, so it counts for less.
  let acts := sum (x.enter ++ x.strike) + sum ((x.combo.map (·.2)).getD [])/3
  let base : Int := match x.kind with
    | .climax => 25
    | .event => 20 + acts
    | .unit => (x.power/200 : Nat) + 5*x.soul + acts + x.assist/50
  if level + 1 < x.level then base - 40 else if level < x.level then base - 10 else base - 6*(level - x.level)

def colorOk (clock : Array Nat) (levels : List Nat) (c : Nat) : Bool :=
  let x := r.card c
  (x.level = 0 && x.kind != .climax) || clock.any (fun y => (r.card y).color = x.color) || levels.any (fun y => (r.card y).color = x.color)

/-- The reason why a card cannot be played now. -/
def blocked (o : Open) (c : Nat) : Block :=
  let x := r.card c
  if o.levels.length < x.level then .level else if !colorOk r o.clock o.levels c then .color else if o.stock < x.cost then .stock else .none

/-- The card for the clock. A player at the edge of defeat keeps the cards. -/
def chooseClock (v : View) : Option Nat :=
  let o := v.mine
  if !p.swap || v.hand.size = 0 || (o.levels.length + 1 = r.last && r.clock ≤ o.clock.size + 2) then none else
  (Lab.best? (Array.range v.hand.size) fun i =>
    -- A new color in the clock opens cards of the hand.
    let c := v.hand[i]!
    let opens := v.hand.countP fun x => !colorOk r o.clock o.levels x && (r.card x).color = (r.card c).color
    (if colorOk r o.clock o.levels c then 0 else 6*(opens : Int)) - worth r o.levels.length c).bind fun i =>
      if v.hand.size ≤ 6 || worth r o.levels.length v.hand[i]! < 10 then some i else none

inductive Play where
  | front (hand slot : Nat)
  | back (hand slot : Nat)
  | event (hand : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The place of the card in the hand. -/
def Play.card : Play → Nat | .front i _ | .back i _ | .event i => i

/-- All plays that the rules allow now. A unit can replace a weaker one. -/
def plays (v : View) : List Play :=
  let o := v.mine
  (List.range v.hand.size).flatMap fun i =>
    let c := v.hand[i]!
    if blocked r o c != .none then [] else
    match (r.card c).kind with
    | .climax => []
    | .event => [.event i]
    | .unit => ((List.range o.front.size).filterMap fun k => match o.front.getD k none with
        | none => some (.front i k)
        | some b => if (r.card b.card).power + 1500 ≤ (r.card c).power then some (.front i k) else none) ++
      if (r.card c).assist = 0 then [] else (List.range o.back.size).filterMap fun k => if (o.back.getD k none).isNone then some (.back i k) else none

/-- The rough worth of a play. A play below zero is worse than no play. -/
def playValue (v : View) (x : Play) : Int :=
  let o := v.mine
  match x with
    | .event i => let c := r.card v.hand[i]!; if c.enter.any fun | .heal _ => o.clock.isEmpty | .recycle _ => o.used.countP r.isClimax < 3 | _ => false then -1 else worth r o.levels.length v.hand[i]!
    | .back i _ => if (o.front.any (·.isSome)) then 30 + worth r o.levels.length v.hand[i]! else 1
    | .front i k =>
      let c := r.card v.hand[i]!
      -- An empty place needs a unit first. A unit that is stronger than the one on the other side stays longer.
      let foe := ((v.theirs.front.getD k none).map fun b => (r.card b.card).power).getD 0
      if (r.card v.hand[i]!).assist != 0 && (o.back.any (·.isNone)) then 0 else
      (if (o.front.getD k none).isNone then 40 else 0) + worth r o.levels.length v.hand[i]! + (if foe < c.power then 6 else 0) + (if (v.theirs.front.getD k none).isNone then 3 else 0)

def choosePlay (v : View) : Option Play := Lab.best? (plays r v).toArray (playValue r v) (some 0)

/-- A climax card needs enough attackers. A card with a combo on the table goes first. -/
def chooseClimax (v : View) : Option Nat :=
  let o := v.mine
  let bodies := o.front.toList.filterMap id
  let l := (List.range v.hand.size).filter fun i => r.isClimax v.hand[i]! && colorOk r o.clock o.levels v.hand[i]!
  let score (i : Nat) : Nat := bodies.countP fun b => (r.card b.card).combo.any (·.1 == (r.card v.hand[i]!).name)
  if p.patient ≤ bodies.length then Lab.best? l.toArray fun i => score i else none

/-- The guess of a player. The cards that the other side has drawn from its deck were an even sample, so the open cards alone change the chance. A player with `usual` odds believes in a full deck.
The answer is the chance that `n` points count, in thousandths. -/
def guess (total : Nat) (o : Open) (n : Nat) : Nat :=
  let (left,all) := if p.odds = .seen then o.dealt else (total,r.size)
  (List.range n).foldl (init := 1000) fun x k => if all ≤ k then x else x*(all - left - k)/(all - k)

/-- Attack from the side? Then the soul is lower by the level of the unit in front, and no battle follows. -/
def chooseSide (total : Nat) (v : View) (soul mine theirs level : Nat) : Bool :=
  let n := soul - level
  if n = 0 then false else
  if p.odds != .blind then
    -- One card on the table is worth about half a point of damage.
    let value (n : Nat) := n*guess r p total v.theirs n
    let front := value soul + (if mine ≤ theirs then 0 else 500)
    front < value n + (if theirs < mine then 0 else 500)
  else mine < theirs && 2 ≤ n

/-- The points of a steady attack. -/
def half (soul : Nat) : Nat := soul/2

/-- Attack with half the points that nobody can stop? A blind player wants the greatest number. -/
def chooseSteady (total : Nat) (v : View) (soul : Nat) : Bool :=
  r.steady && 1 < soul && p.steady.getD (p.odds != .blind && soul*guess r p total v.theirs soul < 1000*half soul)
end Choices

end Gamelib.ClockDuel
