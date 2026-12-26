import Gamelib.Space.AreaMap

/-! Add health to a map of places. Damage can close the way to the goal. -/

namespace Gamelib.AreaMap

/-- Health points for an area map. `cost` gives the damage of an action at a position, before
the action adds its facts. `cure` gives the points that it restores. Both apply each time the
player repeats the action. An action that would leave no health is not possible. For `Act.via` both
functions get the `Act.go` with the same destination, so all doors between two places cost the same. -/
structure Vital (P F : Type) where
  most : Nat
  cost : Spot P F → Act P F → Nat
  cure : Spot P F → Act P F → Nat := fun _ _ => 0

variable {P F : Type} [DecidableEq P] [DecidableEq F] (m : AreaMap P F) (v : Vital P F)

namespace Vital

/-- The action that `cost` and `cure` receive. -/
def plain : Act P F → Act P F
  | .via i => match m.doors[i]? with | some d => .go d.dst | none => .via i
  | a => a

/-- Damage applies first. A cure never exceeds the maximum. -/
def step (s : Spot P F × Nat) (a : Act P F) : Option (Spot P F × Nat) := do
  let t ← m.step s.1 a
  let b := plain m a
  guard (v.cost s.1 b < s.2)
  return (t,min v.most (s.2 - v.cost s.1 b + v.cure s.1 b))

/-- Use the fields of an area map system and a number of health points. Give a positive number.
A player without health cannot act, but a search still tests the goal at the start. -/
def system (start : P) (health : Nat) (held : List F := []) :
    System (Spot P F × Nat) (Act P F) Empty where
  initial := (⟨start,m.gain held []⟩,min v.most health)
  step s a := (v.step m s a).map fun t => ⟨t,[]⟩

/-- The same system with the sorted table of the map. The theorem below proves it, and compiled code uses it. -/
private def systemFast (start : P) (health : Nat) (held : List F := []) :
    System (Spot P F × Nat) (Act P F) Empty :=
  let t := Internal.table m
  { initial := (⟨start,m.gain held []⟩,min v.most health)
    step := fun s a => (do
      let u ← t.step m s.1 a
      let b := plain m a
      guard (v.cost s.1 b < s.2)
      return ((u,min v.most (s.2 - v.cost s.1 b + v.cure s.1 b)) : Spot P F × Nat)).map fun u => ⟨u,[]⟩ }

@[csimp] private theorem system_fast : @system = @systemFast := by
  funext P F _ _ m v start health held
  simp only [system,systemFast,step,Internal.table_step]

theorem step_iff {s t : Spot P F × Nat} {a : Act P F} :
    v.step m s a = some t ↔ m.step s.1 a = some t.1 ∧ v.cost s.1 (plain m a) < s.2 ∧
      t.2 = min v.most (s.2 - v.cost s.1 (plain m a) + v.cure s.1 (plain m a)) := by
  obtain ⟨t,n⟩ := t
  by_cases lt : v.cost s.1 (plain m a) < s.2
  · cases h : m.step s.1 a <;> simp [step,h,lt,guard,eq_comm]
  · cases h : m.step s.1 a <;> simp [step,h,lt,guard,failure]

/-- Health never rises above the maximum. -/
theorem step_le {s t : Spot P F × Nat} {a : Act P F} (h : v.step m s a = some t) :
    t.2 ≤ v.most := by
  rw [((v.step_iff m).mp h).2.2]; exact Nat.min_le_left ..

/-- A player with a positive maximum who acts stays alive. -/
theorem step_pos {s t : Spot P F × Nat} {a : Act P F} (pos : 0 < v.most)
    (h : v.step m s a = some t) : 0 < t.2 := by
  obtain ⟨_,lt,eq⟩ := (v.step_iff m).mp h
  omega

section Search
variable [Hashable P] [Hashable F]

/-- The shortest route that the player survives. The goal can read the remaining health. -/
def walkthrough (start : P) (health : Nat) (goal : Spot P F × Nat → Bool) (limit : Nat)
    (held : List F := []) : RouteResult (Act P F) :=
  (v.system m start health held).findRoute m.actions limit goal

/-- `unreachable` covers every sequence of moves, not only those within the limit. -/
theorem walkthrough_unreachable {start : P} {health : Nat} {goal : Spot P F × Nat → Bool}
    {limit : Nat} {held : List F}
    (h : v.walkthrough m start health goal limit held = .unreachable)
    {s : Spot P F × Nat} (reached : (v.system m start health held).Reachable s) :
    goal s = false := by
  apply System.findRoute_unreachable _ h _ reached
  intro s _ a c ok
  simp only [system,Option.map_eq_some_iff] at ok
  obtain ⟨t,ok,_⟩ := ok
  exact m.step_mem_actions ((v.step_iff m).mp ok).1

/-- Check that a surviving player can always reach the goal. `trapped` gives moves after which
every way to the goal costs too much health or is closed. -/
def softlock (start : P) (health : Nat) (goal : Spot P F × Nat → Bool) (limit : Nat)
    (held : List F := []) : RecoveryResult (Spot P F × Nat) (Act P F) :=
  (v.system m start health held).recovery m.actions limit goal

end Search
end Vital
end Gamelib.AreaMap
