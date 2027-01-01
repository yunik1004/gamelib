import Gamelib.Core.Grouping.Memo

/-! Advance a simultaneous update using the previous round's ordered rows.
Each output sees the full input table without looking up individual keys. -/

namespace Gamelib.RoundTable

variable {K V : Type} (keys : List K) (update : List (K × V) → K → V)

/-- Materialize one opening value per row, preserving key order. -/
def rows (x : K → V) := keys.map fun k => (k,x k)

@[noinline] private def fill (xs : List (K × V)) := rows keys (update xs)

variable [DecidableEq K]

/-- Retain the last two tables for listed outputs and fallback queries.
An unlisted output reads the same opening table as a listed one. At round
zero, use the original input function for all queries. -/
@[noinline] def advance (start : K → V) : Nat → Memoized K V
  | 0 => ⟨start⟩
  | n+1 =>
    let before := Nat.repeat (fill keys update) n (rows keys start)
    memoList keys (update before)

/-- The table implementation agrees with repeated functional updates,
including queries outside the table. -/
theorem advance_eq (start : K → V) (rounds : Nat) :
    (advance keys update start rounds).run =
      Nat.repeat (fun x => update (rows keys x)) rounds start := by
  cases rounds with
  | zero => rfl
  | succ n =>
    rw [advance,memoList_eq,Nat.repeat.eq_2]
    congr 1
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.repeat.eq_2,Nat.repeat.eq_2,ih]; rfl

end Gamelib.RoundTable
