/-! Advance a game state between inputs, with optional mode changes or pauses. -/

namespace Gamelib.System
variable {S : Type}

/-- Silent state evolution between inputs. Splitting a delay preserves its result. -/
structure Clock (S : Type) where
  advance : S → Nat → S
  zero : ∀ s, advance s 0 = s
  add : ∀ s a b, advance (advance s a) b = advance s (a+b)

namespace Clock

def idle : Clock S := ⟨fun s _ => s,fun _ => rfl,fun _ _ _ => rfl⟩

/-- A mode remains fixed between inputs. Use it to select a rate, a pause
state or any other clock over the same state type. -/
def byMode {M : Type} (choose : M → Clock S) : Clock (M × S) where
  advance x d := (x.1,(choose x.1).advance x.2 d)
  zero x := by simp [(choose x.1).zero]
  add x a b := by simp [(choose x.1).add]

/-- True freezes the state until an input changes the flag. -/
def pausable (clock : Clock S) := byMode (fun paused : Bool => if paused then idle else clock)

/-- Derive a clock from one tick of state evolution. -/
def byTick (step : S → S) : Clock S where
  advance s n := Nat.repeat step n s
  zero _ := rfl
  add s a b := by
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg step ih

/-- A direct jump agrees with executing its one-tick rule repeatedly. -/
theorem advance_ticks (clock : Clock S) (s : S) (n : Nat) :
    clock.advance s n = Nat.repeat (fun x => clock.advance x 1) n s := by
  induction n with
  | zero => exact clock.zero s
  | succ n ih =>
    rw [← clock.add s n 1,ih]
    rfl

theorem byTick_eq (clock : Clock S) :
    byTick (fun x => clock.advance x 1) = clock := by
  have eq : (fun s n => Nat.repeat (fun x => clock.advance x 1) n s) = clock.advance :=
    funext fun s => funext fun n => (clock.advance_ticks s n).symm
  unfold byTick
  congr

/-- Subtract elapsed ticks, stopping at zero. -/
def countdown : Clock Nat :=
  ⟨Nat.sub,fun _ => rfl,fun _ _ _ => Nat.sub_sub ..⟩

/-- Process pairs of elapsed ticks and bonus ticks in order.
Start with one to `cap` ticks, even for an empty list. Subtract each delay
before adding the bonus. If the timer reaches zero, return `none` before
applying that bonus. Discard any time above the cap after each bonus.
Use a zero bonus to check a final delay. -/
def countdownWithRefills? (cap initial : Nat) : List (Nat × Nat) → Option Nat
  | [] => if 0 < initial ∧ initial ≤ cap then some initial else none
  | (elapsed, bonus) :: rest =>
    if elapsed < initial ∧ initial ≤ cap then
      countdownWithRefills? cap (min cap (countdown.advance initial elapsed + bonus)) rest
    else none

theorem countdownWithRefills?_bounds {cap initial left : Nat} {events : List (Nat × Nat)}
    (ok : countdownWithRefills? cap initial events = some left) :
    0 < left ∧ left ≤ cap := by
  induction events generalizing initial with
  | nil => simp [countdownWithRefills?] at ok; grind
  | cons event rest ih =>
    rw [countdownWithRefills?] at ok
    split at ok
    · exact ih ok
    · contradiction

theorem countdownWithRefills?_append (cap initial : Nat) (xs ys : List (Nat × Nat)) :
    countdownWithRefills? cap initial (xs ++ ys) =
      (countdownWithRefills? cap initial xs).bind fun left =>
        countdownWithRefills? cap left ys := by
  induction xs generalizing initial with
  | nil =>
    simp only [List.nil_append, countdownWithRefills?]
    split
    · rfl
    · cases ys <;> simp [countdownWithRefills?] <;> omega
  | cons event rest ih =>
    simp only [List.cons_append, countdownWithRefills?]
    split
    · exact ih _
    · rfl

/-- Advance both states by the same delay. -/
def pair {T : Type} (left : Clock S) (right : Clock T) : Clock (S × T) where
  advance s n := (left.advance s.1 n,right.advance s.2 n)
  zero s := by simp [left.zero,right.zero]
  add _ _ _ := by simp [left.add,right.add]

end Clock

end Gamelib.System
