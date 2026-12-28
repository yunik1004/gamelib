/-! The order of a game with turns: steps until the end, the next seat, the soonest clock, and rounds with phases.

`Table` answers one question after each step: who acts now? A phase asks its seats one after the other, all together, or around the table until nobody wants to go on. Use `Table.asks` and `Table.next` in a `Lab.Party`. `PartyBattle`, `Masquerade` and `Colony` use the other functions.
For an order by speed inside a round, use `Initiative.schedule`. -/

namespace Gamelib.Turns
variable {S : Type}

/-! ## Steps until the end -/

/-- At most `n` steps. A finished game does not change. -/
@[specialize] def run (over : S → Bool) (step : S → S) : Nat → S → S
  | 0,s => s
  | n+1,s => if over s then s else run over step n (step s)
theorem run_over {over : S → Bool} {step : S → S} {s : S} (h : over s = true) (n : Nat) : run over step n s = s := by cases n <;> simp [run,h]
/-- A game that stops after `m` steps and goes on later ends like a game without a break. -/
theorem run_add (over : S → Bool) (step : S → S) (m n : Nat) (s : S) : run over step (m+n) s = run over step n (run over step m s) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
    by_cases h : over s = true
    · rw [run_over h,run_over h,run_over h]
    · rw [Nat.succ_add]; simp only [run,h]; exact ih _
/-- The state before each step and at the end. -/
@[specialize] def trail (over : S → Bool) (step : S → S) : Nat → S → List S
  | 0,s => [s]
  | n+1,s => if over s then [s] else s :: trail over step n (step s)
/-- Different steps in their order. The steps after the end of the game do not happen. -/
@[specialize] def through (over : S → Bool) : List (S → S) → S → S
  | [],s => s
  | f :: l,s => if over s then s else through over l (f s)
theorem through_over {over : S → Bool} {s : S} (h : over s = true) (l : List (S → S)) : through over l s = s := by cases l <;> simp [through,h]

/-! ## Seats around a table -/

/-- All `n` seats, from the seat `i` on. -/
def around (n i : Nat) : List Nat := (List.range n).map fun k => (i+k)%n
/-- The next seat after `i` that is still `here`. The seat `i` itself comes last. -/
def after? (n : Nat) (here : Nat → Bool) (i : Nat) : Option Nat := (around n (i+1)).find? here
theorem around_lt {n i j : Nat} (h : j ∈ around n i) : j < n := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k) (List.mem_range.mp hk))
/-- The next seat exists and is still in the game. -/
theorem after?_sound {n i j : Nat} {here : Nat → Bool} (h : after? n here i = some j) : j < n ∧ here j = true :=
  ⟨around_lt (List.mem_of_find?_eq_some h),List.find?_some h⟩

/-- The entry with the least clock. The first one wins a tie. After its turn, add the time of its action to its clock. -/
@[specialize] def soonest? {A : Type} (clock : A → Nat) (l : List A) : Option A :=
  (l.foldl (init := (none : Option (A × Nat))) fun m a => let c := clock a; if m.all (c < ·.2) then some (a,c) else m).map (·.1)

/-! ## Rounds with phases -/

/-- How a phase asks its seats: each one time, all at once, or around the table until no seat is `here`. -/
inductive Mode where
  | each | together | around
  deriving Repr, DecidableEq, Inhabited
structure Phase where
  name : String
  mode : Mode := .each
  deriving Repr, DecidableEq, Inhabited
/-- The order of a game. With `rotates`, each round begins with the next seat. -/
structure Table where
  seats : Nat
  phases : Array Phase
  rotates : Bool := true
  deriving Repr, DecidableEq, Inhabited
/-- The present place in the order. `lead` is the first seat of the round. In a phase for all, `seat` has no meaning. -/
structure Moment where
  round : Nat := 1
  phase : Nat := 0
  seat : Nat := 0
  lead : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Table
variable (t : Table)
def phase (x : Moment) : Phase := t.phases.getD x.phase default
/-- The phase has this name now. -/
def on (x : Moment) (name : String) : Bool := (t.phase x).name == name
/-- The seat `i` acts now. `here` tells which seats take part in a phase: a seat that is out or that has passed does not. -/
def asks (here : Moment → Nat → Bool) (x : Moment) (i : Nat) : Bool := i < t.seats && here x i && ((t.phase x).mode == .together || x.seat = i)
private def enter (here : Moment → Nat → Bool) (x : Moment) : Moment := {x with seat := ((around t.seats x.lead).find? (here x)).getD x.lead}
/-- The start of the next phase, or of the next round. -/
def skip (here : Moment → Nat → Bool) (x : Moment) : Moment :=
  t.enter here (if x.phase+1 < t.phases.size then {x with phase := x.phase+1} else
    let y : Moment := {x with round := x.round+1, phase := 0}
    if t.rotates then {y with lead := (after? t.seats (here y) x.lead).getD x.lead} else y)
/-- The first turn. -/
def first (here : Moment → Nat → Bool) (lead : Nat := 0) : Moment := t.enter here {lead}
/-- The seat that goes on in the same phase. -/
def goesOn? (here : Moment → Nat → Bool) (x : Moment) : Option Nat := match (t.phase x).mode with
  | .together => none
  | .each => (((around t.seats x.lead).dropWhile (· != x.seat)).drop 1).find? (here x)
  | .around => after? t.seats (here x) x.seat
/-- The turn after the present one. Call it after the state has changed. A phase without a seat is skipped, for at most one round. -/
def next (here : Moment → Nat → Bool) (x : Moment) : Moment := match t.goesOn? here x with
  | some i => {x with seat := i}
  | none => t.phases.size.repeat (fun y => if (List.range t.seats).any (here y) then y else t.skip here y) (t.skip here x)
/-- A seat that goes on in the same phase takes part in it. -/
theorem goesOn?_here {here : Moment → Nat → Bool} {x : Moment} {i : Nat} (h : t.goesOn? here x = some i) : here x i = true := by
  unfold goesOn? at h
  split at h
  · cases h
  · exact List.find?_some h
  · exact (after?_sound h).2
end Table
end Gamelib.Turns
