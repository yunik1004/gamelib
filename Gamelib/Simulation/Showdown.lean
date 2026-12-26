import Gamelib.Core.Probability.Chances
import Gamelib.Simulation.Equilibrium

/-! Two players choose at the same time and do not see the choice of the other one. The legal choices depend on the state, for example on the distance or on the cards that are left, and dice can
decide the result. The module gives the table of one choice, limits for its worth, and the worth of a game with several rounds. -/

namespace Gamelib.Contest
variable {A B O : Type}

/-- The game of one simultaneous choice. The row player gets the mean value of the outcome, and the column player loses it. -/
def zeroSum (rows : List A) (columns : List B) (outcome : A → B → Distribution O) (value : O → Rat) : Contest A B :=
  ⟨rows,columns,fun a b => let v := (outcome a b).expectation value; (v,-v)⟩

variable (g : Contest A B)

/-- The least mean value for the row player with the mix `x`. No choice of the other player gives less. The answer is `none` without a column. -/
def floor? (x : Distribution A) : Option Rat := (g.columns.map fun b => x.expectation fun a => (g.payoff a b).1).min?

/-- The greatest mean value for the row player against the mix `y`. No choice of the row player gives more. The answer is `none` without a row. -/
def ceiling? (y : Distribution B) : Option Rat := (g.rows.map fun a => y.expectation fun b => (g.payoff a b).1).max?

private theorem swap (x : Distribution A) (y : Distribution B) (f : A → B → Rat) :
    x.expectation (fun a => y.expectation (f a)) = y.expectation fun b => x.expectation fun a => f a b := by
  have move (l : List (A × Nat)) : (l.map fun r => y.expectation (f r.1) * (r.2 : Rat)).sum = y.expectation fun b => (l.map fun r => f r.1 b * (r.2 : Rat)).sum := by
    induction l with
    | nil => simp [Distribution.expectation_const]
    | cons r l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [Distribution.expectation_add,ih,Rat.mul_comm,← Distribution.expectation_mul_const]
      simp only [Rat.mul_comm]
  simp only [Distribution.expectation] at move ⊢
  rw [move]
  simp only [Rat.div_def]
  have := y.expectation_mul_const ((x.entries.map Prod.snd).sum : Rat)⁻¹ fun b => (x.entries.map fun r => f r.1 b * (r.2 : Rat)).sum
  simp only [Distribution.expectation,Rat.div_def] at this
  rw [Rat.mul_comm,← this]
  simp only [Rat.mul_comm]

/-- The worth of the choice lies between the floor of each row mix and the ceiling of each column mix. So one mix for each side proves limits, also if neither is the best one. -/
theorem floor_le_ceiling {x : Distribution A} {y : Distribution B} {low high : Rat} (hl : g.floor? x = some low) (hh : g.ceiling? y = some high)
    (hx : ∀ r ∈ x.entries, r.1 ∈ g.rows) (hy : ∀ r ∈ y.entries, r.1 ∈ g.columns) : low ≤ high := by
  have a : low ≤ y.expectation fun b => x.expectation fun a => (g.payoff a b).1 := by
    rw [← y.expectation_const low]
    apply Distribution.expectation_mono
    intro b hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    exact (List.min?_eq_some_iff.mp hl).2 _ (List.mem_map_of_mem (hy r hr))
  have b : (x.expectation fun a => y.expectation fun b => (g.payoff a b).1) ≤ high := by
    rw [← x.expectation_const high]
    apply Distribution.expectation_mono
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact (List.max?_eq_some_iff.mp hh).2 _ (List.mem_map_of_mem (hx r hr))
  rw [swap] at b
  exact Rat.le_trans a b

/-- Let both players answer the past choices of the other one again and again, for `rounds` rounds. The mixes come close to the best ones slowly. `floor?` and `ceiling?` show how close they are. -/
def learn? (rounds : Nat) : Option (Distribution A × Distribution B) := do
  let rows := g.rows.toArray
  let cols := g.columns.toArray
  let pay := rows.map fun a => cols.map fun b => (g.payoff a b).1
  let best (l : Array Rat) (more : Bool) : Nat := (l.zipIdx.foldl (init := ((none : Option Rat),0)) fun (x,i) (y,j) =>
    if x.all fun x => if more then x < y else y < x then (some y,j) else (x,i)).2
  let init := (Array.replicate rows.size (0 : Rat),Array.replicate cols.size (0 : Rat),Array.replicate rows.size 0,Array.replicate cols.size 0)
  let (_,_,m,n) := (List.range rounds).foldl (init := init) fun (forRow,forCol,m,n) _ =>
    let i := best forRow true
    let j := best forCol false
    (forRow.mapIdx fun k v => v + (pay.getD k #[]).getD j 0,forCol.mapIdx fun k v => v + (pay.getD i #[]).getD k 0,m.modify i (· + 1),n.modify j (· + 1))
  let keep {T : Type} (l : List T) (w : Array Nat) := Distribution.ofEntries? ((l.zip w.toList).filter (0 < ·.2))
  return (← keep g.rows m,← keep g.columns n)

end Gamelib.Contest

namespace Gamelib

/-- A game of several simultaneous choices. The legal choices depend on the state. `next` is the random result, and `score` is the worth of a final state for the row player. -/
structure Showdown (S A B : Type) where
  rows : S → List A
  columns : S → List B
  next : S → A → B → Distribution S
  score : S → Rat
  over : S → Bool := fun _ => false

/-- The answer for one state. The worth lies from `low` to `high`. Both numbers are equal if the search found an equilibrium in this state and in all later ones. The mixes are empty in a final state. -/
structure Showdown.Stage (A B : Type) where
  low : Rat
  high : Rat
  row : Option (Distribution A) := none
  column : Option (Distribution B) := none

namespace Showdown
variable {S A B : Type} [DecidableEq A] [DecidableEq B] (g : Showdown S A B)

/-- Solve one state. `later` gives the limits for the states after it. Tables with up to `small` choices for each side use `Contest.equilibria`. Larger tables use `Contest.learn?` with `rounds` rounds. -/
def stage (later : S → Rat × Rat) (s : S) (small : Nat := 4) (rounds : Nat := 200) : Stage A B :=
  let final : Stage A B := ⟨g.score s,g.score s,none,none⟩
  if g.over s then final else
  let table (value : S → Rat) := Contest.zeroSum (g.rows s) (g.columns s) (g.next s) value
  let mid := table fun t => let (a,b) := later t; (a+b)/2
  -- The payoffs are used many times, so compute them once.
  let store (c : Contest A B) : Contest A B :=
    let rows := c.rows.map fun a => (a,c.columns.map fun b => (b,c.payoff a b))
    ⟨c.rows,c.columns,fun a b => (((rows.lookup a).getD []).lookup b).getD (0,0)⟩
  let mid := store mid
  let exact_ := if (g.rows s).length ≤ small && (g.columns s).length ≤ small then mid.equilibria.head? else none
  match exact_.or (mid.learn? rounds) with
  | none => final
  | some (x,y) => ⟨((table fun t => (later t).1).floor? x).getD (g.score s),((table fun t => (later t).2).ceiling? y).getD (g.score s),some x,some y⟩

/-- Solve all states with `ticks` choices left. `states` must hold every state that the game can reach. A state outside of it counts with its score. -/
def solve [BEq S] [Hashable S] (states : List S) (small : Nat := 4) (rounds : Nat := 200) : Nat → Std.HashMap S (Stage A B)
  | 0 => .ofList (states.map fun s => (s,⟨g.score s,g.score s,none,none⟩))
  | n+1 =>
    let before := solve states small rounds n
    .ofList (states.map fun s => (s,g.stage (fun t => match before[t]? with | some x => (x.low,x.high) | none => (g.score t,g.score t)) s small rounds))

end Showdown
end Gamelib
