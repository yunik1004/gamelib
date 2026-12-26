import Gamelib.Simulation.Equilibrium
import Gamelib.Verification.Balance.Lab

/-! The choice of a deck, a character or a list before a match. The input is a table of win rates between the choices. Find cycles, the share of each choice in an equilibrium and the choices
that nobody should bring. The table comes from a simulation or from records. Real players also follow taste, habit and price, so an equilibrium is not a forecast. -/

namespace Gamelib.Lab
variable {A : Type}

/-- Three choices of which each beats the next one by more than `margin` above one half. Each cycle appears once and starts with its first choice in the input. -/
def cycles (all : List A) (rate : A → A → Rat) (margin : Rat := 0) : List (A × A × A) :=
  let l := all.zipIdx
  let beats (a b : A) : Bool := 1/2 + margin < rate a b
  l.flatMap fun (a,i) => l.flatMap fun (b,j) => l.filterMap fun (c,k) =>
    if i < j && i < k && j != k && beats a b && beats b c && beats c a then some (a,b,c) else none

/-- The mean win rate of a choice against a field with these shares. The shares need not have the sum one. Without a share the answer is one half. -/
def fieldRate (rate : A → A → Rat) (field : List (A × Rat)) (a : A) : Rat :=
  let all := (field.map (·.2)).sum
  if all = 0 then 1/2 else (field.map fun (b,s) => s*rate a b).sum/all

/-- The game of the choice before the match. The payoff is the win rate minus one half, so both payoffs have the sum zero. -/
def choiceGame (all : List A) (rate : A → A → Rat) : Contest A A :=
  -- Both halves of the table count, so that small errors of a sample cancel each other.
  let u (a b : A) : Rat := (rate a b - rate b a)/2
  {rows := all,columns := all,payoff := fun a b => (u a b,u b a)}

/-- Shares of the choices from which no player gains by a change. A game without draws between choices of equal worth has one answer. In other cases more answers can exist, and this is one of them.
The work grows fast with the number of choices, so use at most seven. -/
def shares [DecidableEq A] (all : List A) (rate : A → A → Rat) : List (A × Rat) :=
  match (choiceGame all rate).equilibria with
  | [] => []
  | (x,_) :: _ => all.map fun a => (a,((x.entries.filter (·.1 = a)).map (fun (_,w) => (w : Rat))).sum/((x.entries.map (·.2)).sum : Nat))

/-- Choices that win more than `high` against the field with these shares. Then the field is not stable, and one more choice is too strong. -/
def rulers (all : List A) (rate : A → A → Rat) (field : List (A × Rat)) (high : Rat) : List A := all.filter fun a => high < fieldRate rate field a

theorem rulers_nil {all : List A} {rate : A → A → Rat} {field : List (A × Rat)} {high : Rat} (h : rulers all rate field high = []) {a : A} (ha : a ∈ all) :
    fieldRate rate field a ≤ high := Rat.not_lt.mp (by simpa using List.filter_eq_nil_iff.mp h a ha)

end Gamelib.Lab
