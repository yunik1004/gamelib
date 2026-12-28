/-! Changes of a body for some ticks: a burn, a chill, a stun, a blessing. All numbers are data. `Horde` and `Warfront` use these conditions, and a game with a step function of its own can use them too.

The caller counts the ticks: call `Condition.next` once in each tick, and read `Condition.pulses` before it. In a game with turns, a tick is one turn of the body, and `every := 1` gives a pulse in each turn. `W` tells who gave the condition, so a report can count its damage. -/

namespace Gamelib

/-- A new one of the same name starts the time again and adds a stack, up to `most`. All percents and the pulse count for each stack. -/
structure Condition where
  name : String
  ticks : Nat := 0
  most : Nat := 1
  /-- Percents of the speed of walking, of the pace of attacks, of the damage that the body takes and of the damage that it does. -/
  speed : Nat := 100
  pace : Nat := 100
  takes : Nat := 100
  deals : Nat := 100
  /-- The body does nothing. -/
  holds : Bool := false
  /-- The health for each stack, each `every` ticks. A negative number hurts. No armor stops it. -/
  pulse : Int := 0
  every : Nat := 10
  deriving Repr, DecidableEq, Inhabited

/-- A condition on a body. `left` counts the ticks to its end, and `by_` is the giver of the last stack. -/
structure Condition.Active (W : Type) where
  status : Condition
  stacks : Nat := 1
  left : Nat
  /-- The ticks since the first stack came. A new stack does not change this clock, so a condition that comes again in each tick does not pulse faster. -/
  age : Nat := 0
  by_ : W
  deriving Repr, DecidableEq, Inhabited

namespace Condition
variable {W : Type}

def add (l : List (Active W)) (s : Condition) (by_ : W) : List (Active W) :=
  match l.find? (·.status.name == s.name) with
  | none => {status := s, left := s.ticks, by_} :: l
  | some a => {status := s, stacks := min (max 1 s.most) (a.stacks+1), left := s.ticks, age := a.age, by_} :: l.filter (·.status.name != s.name)
/-- `n` after the percents of all conditions, rounded down after each stack. -/
def over (l : List (Active W)) (f : Condition → Nat) (n : Nat) : Nat :=
  if l.isEmpty then n else l.foldl (fun n a => a.stacks.fold (fun _ _ n => let p := f a.status; if p = 100 then n else n*p/100) n) n
/-- The stacks of the condition with this name, or zero without it. -/
def stacks (l : List (Active W)) (name : String) : Nat := ((l.find? (·.status.name == name)).map (·.stacks)).getD 0
def has (l : List (Active W)) (name : String) : Bool := l.any (·.status.name == name)
/-- End the conditions that pass this test, for example all that hurt. Use it for a cure, for a condition that a hit ends, and for a body that spends its stacks. -/
def cure (l : List (Active W)) (p : Condition → Bool) : List (Active W) := l.filter fun a => !p a.status
def held (l : List (Active W)) : Bool := l.any (·.status.holds)
/-- The health that the conditions give or take in this tick, each with its giver. The first pulse comes after `every` ticks, so a condition of `n` ticks has `n/every` pulses. -/
def pulses (l : List (Active W)) : List (W × Int) := l.filterMap fun a =>
  if a.status.pulse != 0 && (a.age+1)%max 1 a.status.every = 0 then some (a.by_,a.stacks*a.status.pulse) else none
/-- One tick later. -/
def next (l : List (Active W)) : List (Active W) := l.filterMap fun a => if a.left ≤ 1 then none else some {a with left := a.left-1, age := a.age+1}

/-- No condition has more stacks than its limit. -/
theorem add_most {l : List (Active W)} {s : Condition} {by_ : W} (h : ∀ a ∈ l, a.stacks ≤ max 1 a.status.most) :
    ∀ a ∈ add l s by_, a.stacks ≤ max 1 a.status.most := by
  unfold add
  split <;> intro a mem <;> rcases List.mem_cons.mp mem with rfl | mem
  · exact Nat.le_max_left ..
  · exact h a mem
  · exact Nat.min_le_left ..
  · exact h a (List.mem_filter.mp mem).1
/-- A cure leaves nothing of its kind. -/
theorem cure_has {l : List (Active W)} (name : String) : has (cure l (·.name == name)) name = false := by
  simp [has,cure]
end Condition
end Gamelib
