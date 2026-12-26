import Gamelib.Verification.Balance.Audit

/-! Luck and skill in a battle of two sides: the worth of a series, the part of the result that skill explains, the course of a battle, and a test that a simulation follows the
exact chances of its rules. The win rates come from your simulation, so all answers hold for its players only. -/

namespace Gamelib.Lab

/-! ## A series -/

/-- The chance to win `a` games before the other side wins `b` games. `p` is the chance to win one game. All games are independent. The time grows quickly with `a + b`, so stay below about 25. -/
def race (p : Rat) : Nat → Nat → Rat
  | 0,_ => 1
  | _+1,0 => 0
  | a+1,b+1 => p*race p a (b+1) + (1-p)*race p (a+1) b
termination_by a b => a + b

/-- The chance to win a series up to `need` won games. With `need` 2 this is the best of three. -/
def series (p : Rat) (need : Nat) : Rat := race p need need

/-- Exactly one side wins the series. -/
theorem race_opposite (p : Rat) (a b : Nat) (h : 0 < a + b) : race p a b + race (1-p) b a = 1 := by
  induction a generalizing b with
  | zero => cases b with | zero => omega | succ b => simp [race,Rat.add_zero]
  | succ a iha =>
    induction b with
    | zero => simp [race,Rat.zero_add]
    | succ b ihb =>
      have x := iha (b+1) (by omega)
      have y := ihb (by omega)
      simp only [race]
      grind

/-- The shortest series in which the better side wins with at least the chance `target`, up to `most` won games. The answer is the number of won games that ends the series. -/
def seriesFor (p target : Rat) (most : Nat := 8) : Option Nat := ((List.range most).map (· + 1)).find? fun n => target ≤ series p n

/-- The part of the result that the difference of the players explains. Give each battle the value 1 for a win and -1 for a loss, and let the better player sit on either side with the
same chance. Then the mean square is one. `skillShare` is the part that remains if you replace each result by its mean, and `luckShare` is the rest. -/
def skillShare (p : Rat) : Rat := (2*p-1)*(2*p-1)
def luckShare (p : Rat) : Rat := 4*p*(1-p)

theorem shares_total (p : Rat) : skillShare p + luckShare p = 1 := by unfold skillShare luckShare; grind

/-! ## The course of a battle -/

/-- The course of one battle. `lead` holds a number for each round that is above zero if the first side is ahead, for example the difference of the health. `won` says if the first side
won at the end. A battle without a winner has the value `none`. -/
structure Course where
  lead : List Int
  won : Option Bool
  deriving Repr, DecidableEq, Inhabited

namespace Course
variable (c : Course)

/-- The lead of the winner in each round. -/
def ahead : List Int := match c.won with | some false => c.lead.map (- ·) | _ => c.lead

/-- The number of rounds after which the winner stays ahead until the end. Zero means that the winner led in every round. -/
def settled : Nat := c.lead.length - (c.ahead.reverse.takeWhile (0 < ·)).length

/-- The greatest distance by which the winner was behind. -/
def deepest : Nat := (c.ahead.map fun x => (-x).toNat).foldl max 0

/-- How often the lead goes to the other side. Rounds without a leader do not count. -/
def swings : Nat := let l := c.lead.filter (· != 0); (l.zip (l.drop 1)).countP fun (a,b) => decide (0 < a) != decide (0 < b)
end Course

/-- The share of finished battles in which the winner stays ahead from a round in the first `part` of the battle. With a great share the rest of a battle is without tension. -/
def early (l : List Course) (part : Rat) : Rat :=
  let l := l.filter (·.won.isSome); (l.countP fun c => (c.settled : Rat) ≤ part*c.lead.length : Nat)/(l.length : Rat)

/-- The share of finished battles in which the winner was behind by at least `least` at some time. -/
def comebacks (l : List Course) (least : Nat) : Rat :=
  let l := l.filter (·.won.isSome); (l.countP fun c => least ≤ c.deepest : Nat)/(l.length : Rat)

/-! ## Does the simulation follow its exact chances? -/

/-- A random step of a simulation. `mean` and `variance` are the exact numbers for the state before the step, and `seen` is the value that came. For an event use the chance, the chance times its
opposite, and one or zero. -/
structure Forecast where
  mean : Rat
  variance : Rat
  seen : Rat
  deriving Repr, DecidableEq, Inhabited

def Forecast.event (chance : Rat) (seen : Bool) : Forecast := ⟨chance,chance*(1-chance),if seen then 1 else 0⟩

/-- The sum of the seen values minus the sum of the exact means, and the sum of the variances. -/
def Forecast.gap (l : List Forecast) : Rat × Rat := l.foldl (fun (g,v) f => (g + (f.seen - f.mean),v + f.variance)) (0,0)

/-- The sum of the seen values lies within `z` standard deviations of the sum of the exact means. The chance of a step may depend on all earlier steps, so a whole battle can be one list.
Two standard deviations give a false alarm in about one of twenty tests. A list without variance passes only if each sum is exact. Look at the length of the list too: a short list passes easily. -/
def Forecast.fits (l : List Forecast) (z : Rat := 3) : Bool := let (g,v) := gap l; g*g ≤ z*z*v

end Gamelib.Lab
