import Gamelib.Verification.Balance.Players

/-! A minigame in which the player keeps a moving target inside a ring, with one button. Holding the button pushes the ring up, and it falls without it. Use it for a fight with a fish, for a
radio that must stay on a station, for a balance on a rope or for a lock that must stay in tune. The meter rises while the target is in the ring and falls otherwise. A full meter wins, and an empty one loses.

Positions are whole numbers on a line from 0 to `size`, and time counts in ticks. The computer player has a reaction delay and an unsteady aim. It is a rule and no person: use it to compare
settings, and set the final numbers with players. For other players, give any `Lab.Player` to `Tracking.arena`. -/

namespace Gamelib

/-- The ring and the meter. `ring` is half of the width of the ring. `rise` and `fall` change the speed in each tick with and without the button, and `top` limits the speed. The ring stops at both ends.
The meter starts at `start`. It gets `gain` in a tick with the target inside and loses `loss` in the others, and `goal` wins. After `most` ticks the player loses. -/
structure Tracking where
  size : Nat := 1000
  ring : Nat
  rise : Nat := 3
  fall : Nat := 3
  top : Nat := 24
  start : Nat := 90
  goal : Nat := 300
  gain : Nat := 2
  loss : Nat := 2
  most : Nat := 1800
  deriving Repr, DecidableEq, Inhabited

namespace Tracking

/-- The target goes to a point with at most `speed` for each tick. In one tick of `calm` on average it chooses a new point, at most `leap` away, or anywhere. A calm of zero counts as one. -/
structure Target where
  speed : Nat
  calm : Nat
  leap : Option Nat := none
  deriving Repr, DecidableEq, Inhabited
/-- The computer player sees the target as it was `late` ticks ago and misses its place by at most `slip`. `ahead` is the number of ticks for which it plans its own movement. -/
structure Hand where
  late : Nat
  slip : Nat
  ahead : Nat := 5
  deriving Repr, DecidableEq, Inhabited

/-- One moment of the game. -/
structure State where
  target : Int
  aim : Int
  at_ : Int
  speed : Int := 0
  meter : Nat
  tick : Nat := 0
  /-- Ticks with the target in the ring. -/
  inside : Nat := 0
  deriving Repr, DecidableEq, Inhabited

variable (g : Tracking)
def begin_ (place : Nat := 300) : State := let p : Int := min place g.size; {target := p,aim := p,at_ := p,meter := g.start}
/-- The result: `true` for a win and `none` while the game goes on. -/
def over (s : State) : Option Bool := if g.goal ≤ s.meter then some true else if s.meter = 0 || g.most ≤ s.tick then some false else none
/-- The target moves after the ring, and once before the first tick. -/
def swim (t : Target) (s : State) (dice : Lab.Dice) : State × Lab.Dice :=
  let (turn,dice) := dice.roll (max 1 t.calm)
  let (aim,dice) : Int × Lab.Dice := if turn != 0 then (s.aim,dice) else match t.leap with
    | none => let (n,dice) := dice.roll g.size; (n,dice)
    | some l => let (n,dice) := dice.roll (2*l+1); (max 0 (min g.size (s.target+n-l)),dice)
  ({s with aim,target := s.target + max (-(t.speed : Int)) (min t.speed (aim-s.target))},dice)
/-- The ring moves, and the meter counts. -/
def press (hold : Bool) (s : State) : State :=
  let v : Int := max (-(g.top : Int)) (min g.top (s.speed + if hold then (g.rise : Int) else -(g.fall : Int)))
  let p := max 0 (min (g.size : Int) (s.at_+v))
  let hit := (p-s.target).natAbs ≤ g.ring
  {s with at_ := p,speed := if p == 0 || p == g.size then 0 else v,meter := if hit then s.meter+g.gain else s.meter-g.loss,tick := s.tick+1,inside := if hit then s.inside+1 else s.inside}
/-- The ring never leaves the line. -/
theorem press_inside (hold : Bool) (s : State) : 0 ≤ (g.press hold s).at_ ∧ (g.press hold s).at_ ≤ g.size := by simp only [press]; omega

/-- The game for `Lab.Player`. The move is `true` for a held button, and no move lets go. A late player sees an old place of the target and the present place of the own ring. -/
def arena (t : Target) : Lab.Arena State Bool State where
  game := {
    view := fun _ s => s
    step := fun s hold _ dice => g.swim t (g.press (hold.getD false) s) dice
    over := fun s => (g.over s).map .won
    mix := fun old now => {now with target := old.target}}
  start dice := g.swim t g.begin_ dice
  limit := g.most
/-- Hold the button if the ring will be below the target. -/
def Hand.player (h : Hand) : Lab.Player State Bool :=
  ((Lab.Player.rule "hand" fun (s : State) => some (decide (s.at_ + h.ahead*s.speed < s.target))).blurs fun (s : State) dice =>
    let (e,dice) := dice.roll (2*h.slip+1); ({s with target := s.target+e-h.slip},dice)).reacts h.late
/-- Play one game to its end. -/
def play (t : Target) (h : Hand) (dice : Lab.Dice) : State := ((g.arena t).play h.player (.rule "nobody" fun _ => none) dice).state
def wins (t : Target) (h : Hand) (dice : Lab.Dice) : Bool := g.over (g.play t h dice) == some true
/-- The number of wins in some games. -/
def won (t : Target) (h : Hand) (runs : Nat := 200) (first : Nat := 0) : Nat := (Lab.trial runs (g.wins t h) first).won
/-- The mean length of a game in ticks. -/
def ticks (t : Target) (h : Hand) (runs : Nat := 100) (first : Nat := 0) : Nat := ((List.range runs).map fun i => (g.play t h (.ofSeed (first+i))).tick).sum/max 1 runs

end Tracking
end Gamelib
