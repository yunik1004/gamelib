import Gamelib.Core.Foundation.Types
import Gamelib.Physics.Flight

namespace Gamelib.Motion.Jump

/-- Translate a one-way span by a tick-dependent offset from its base position. -/
structure MovingPlatform (Id : Type) extends Platform Id where
  offset : Nat → Point

namespace MovingPlatform
variable {Id : Type} (p : MovingPlatform Id) (f : Flight)

def fixed (base : Platform Id) : MovingPlatform Id := ⟨base,fun _ => (0,0)⟩

/-- Offset of a platform that moves by `reach` in `duration` ticks and then back, again and again. It is at its base position when
the count `phase` + tick is zero. Give the age of this motion at takeoff as `phase`. Positions between whole units round down.
With zero `duration` the platform stands still. -/
def shuttle (reach : Point) (duration : Nat) (phase : Nat := 0) (n : Nat) : Point :=
  let k := (phase+n) % (2*duration)
  let m : Int := min k (2*duration-k)
  (reach.1*m/duration,reach.2*m/duration)

theorem shuttle_period (reach : Point) (duration phase n : Nat) :
    shuttle reach duration phase (n+2*duration) = shuttle reach duration phase n := by
  simp only [shuttle,← Nat.add_assoc,Nat.add_mod_right]

/-- Signed vertical separation. Positive means the feet are above the surface. -/
def gap (n : Nat) : Rat :=
  (f.jump.height n : Rat) - (p.offset n).2 - p.height

/-- Fraction of the step at which the vertical separation reaches zero.
Use when the gap starts positive and ends nonpositive. -/
def fraction (n : Nat) : Rat := p.gap f n / (p.gap f n - p.gap f (n+1))

theorem fraction_spec {n : Nat} (above : 0 < p.gap f n) (below : p.gap f (n+1) ≤ 0) :
    0 < p.fraction f n ∧ p.fraction f n ≤ 1 ∧
      p.gap f n + p.fraction f n * (p.gap f (n+1) - p.gap f n) = 0 := by
  have pos : 0 < p.gap f n - p.gap f (n+1) := by grind
  unfold fraction
  have eq := Rat.div_mul_cancel (a := p.gap f n) (Rat.ne_of_gt pos)
  rw [Rat.lt_div_iff pos,← Rat.not_lt (a := 1),Rat.lt_div_iff pos]
  grind

/-- Horizontal position in the platform's frame at step fraction u. -/
def localX (n : Nat) (u : Rat) : Rat :=
  let x := fun k => (f.x k : Rat) - (p.offset k).1
  x n + u * (x (n+1) - x n)

/-- Absolute time of contact during the step from n to n+1. -/
def contact? (n : Nat) : Option Rat := do
  if 0 < p.gap f n ∧ p.gap f (n+1) ≤ 0 then
    let u := p.fraction f n
    let x := p.localX f n u
    if (p.span.first : Rat) ≤ x ∧ x ≤ p.span.last then some (n + u) else none
  else none

theorem contact_iff (n : Nat) (time : Rat) :
    p.contact? f n = some time ↔
      0 < p.gap f n ∧ p.gap f (n+1) ≤ 0 ∧
      (p.span.first : Rat) ≤ p.localX f n (p.fraction f n) ∧
      p.localX f n (p.fraction f n) ≤ p.span.last ∧ (n : Rat) + p.fraction f n = time := by
  unfold contact?
  dsimp only
  split <;> simp <;> grind

theorem contact_bounds {n : Nat} {time : Rat} (hit : p.contact? f n = some time) :
    (n : Rat) < time ∧ time ≤ ((n+1 : Nat) : Rat) := by
  obtain ⟨above,below,_,_,rfl⟩ := (p.contact_iff ..).mp hit
  obtain ⟨pos,le,_⟩ := p.fraction_spec f above below
  rw [Rat.natCast_add]
  change _ ∧ _ ≤ (n : Rat) + 1
  grind

theorem fixed_contact_iff (base : Platform Id) (n : Nat) (time : Rat) :
    (fixed base).contact? f n = some time ↔
      f.jump.sweptContact? f.x (n+1) base = some (n+1) ∧
      f.jump.crossingTime base.height (n+1) = time := by
  have fractionEq : (fixed base).fraction f n = f.jump.fraction base.height (n+1) := by
    unfold fraction gap fixed Jump.fraction
    simp
    congr 1 <;> grind
  have xEq : (fixed base).localX f n ((fixed base).fraction f n) =
      f.jump.crossingX f.x base.height (n+1) := by
    rw [fractionEq]
    simp [localX,fixed,crossingX]
    grind
  rw [contact_iff,xEq,fractionEq,sweptContact_iff]
  simp [gap,fixed,crosses,crossingTime]
  have := Rat.intCast_lt_intCast (a := base.height) (b := f.jump.height n)
  have := Rat.intCast_le_intCast (a := f.jump.height (n+1)) (b := base.height)
  grind

end MovingPlatform

namespace Flight
variable {Id : Type} (f : Flight) (platforms : List (MovingPlatform Id))

private def contacts (n : Nat) :=
  platforms.filterMap fun p => (p.contact? f n).map (p, ·)

private theorem mem_contacts (n : Nat) (p : MovingPlatform Id) (time : Rat) :
    (p,time) ∈ f.contacts platforms n ↔ p ∈ platforms ∧ p.contact? f n = some time := by
  simp [contacts,List.mem_filterMap]

/-- First touchdown on translating one-way platforms, including ties. -/
def movingLandings (deadline : Nat) :=
  if platforms.isEmpty then [] else Trajectory.earliest (Trajectory.firstStep (f.contacts platforms) 0 deadline)

theorem mem_movingLandings (deadline : Nat) (p : MovingPlatform Id) (time : Rat) :
    (p,time) ∈ f.movingLandings platforms deadline ↔
      p ∈ platforms ∧ (∃ n < deadline, p.contact? f n = some time) ∧
      ∀ q ∈ platforms, ∀ k < deadline, ∀ t, q.contact? f k = some t → time ≤ t := by
  by_cases empty : platforms = []
  · simp [empty,movingLandings]
  have order {k n : Nat} {a b : MovingPlatform Id × Rat} (ha : a ∈ f.contacts platforms k)
      (hb : b ∈ f.contacts platforms n) (lt : k < n) : a.2 < b.2 := by
    have := (a.1.contact_bounds f ((f.mem_contacts ..).mp ha).2).2
    have := (b.1.contact_bounds f ((f.mem_contacts ..).mp hb).2).1
    have := Rat.natCast_le_natCast.mpr (show k+1 ≤ n by omega)
    grind
  rw [movingLandings,ite_eq_right (by simp [empty]),Trajectory.mem_earliest_firstStep _ order]
  simp only [Nat.zero_le,true_and,Nat.zero_add,mem_contacts,Prod.forall]
  grind

theorem movingLandings_empty_iff (deadline : Nat) :
    f.movingLandings platforms deadline = [] ↔
      ∀ p ∈ platforms, ∀ n < deadline, p.contact? f n = none := by
  by_cases empty : platforms = []
  · simp [empty,movingLandings]
  rw [movingLandings,ite_eq_right (by simp [empty]),Trajectory.earliest_firstStep_eq_nil]
  simp only [contacts,List.filterMap_eq_nil_iff,Option.map_eq_none_iff,Nat.zero_le,true_implies,Nat.zero_add]
  exact ⟨fun h p hp n lt => h n lt p hp,fun h n lt p hp => h p hp n lt⟩

/-- Discard touchdowns preceded by positive-area overlap with a solid.
Only scan the approach through the enclosing tick of the first contact. -/
def safeMovingLandings {K : Type} (paths : List (K × Trajectory)) (deadline : Nat) :=
  (f.movingLandings platforms deadline).filter fun hit =>
    !(f.path.blockers paths hit.2.ceil.toNat).any fun b => b.2 < hit.2

theorem mem_safeMovingLandings {K : Type} (paths : List (K × Trajectory)) (deadline : Nat)
    (p : MovingPlatform Id) (time : Rat) :
    (p,time) ∈ f.safeMovingLandings platforms paths deadline ↔
      (p,time) ∈ f.movingLandings platforms deadline ∧
      ¬ ∃ n < time.ceil.toNat, ∃ s ∈ paths, ∃ t : Rat, 0 < t ∧ t < 1 ∧
        (n : Rat) + t < time ∧ (f.body n).overlapAt (f.delta n) (s.2.body n) (s.2.delta n) t := by
  simp only [safeMovingLandings,List.mem_filter]
  simpa using and_congr_right (a := (p,time) ∈ f.movingLandings platforms deadline)
    (fun _ => not_congr (f.path.blockers_before paths time.ceil.toNat time))

end Flight
end Gamelib.Motion.Jump
