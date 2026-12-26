import Gamelib.Physics.Trajectory

namespace Gamelib.Motion

/-- Fraction of incoming normal speed retained after a frictionless impact. -/
structure Restitution where
  value : Rat
  valid : 0 ≤ value ∧ value ≤ 1

namespace Restitution

def slide : Restitution := ⟨0,by grind⟩
def elastic : Restitution := ⟨1,by grind⟩

def of? (value : Rat) : Option Restitution :=
  if h : 0 ≤ value ∧ value ≤ 1 then some ⟨value,h⟩ else none

theorem of_isSome (value : Rat) : (of? value).isSome ↔ 0 ≤ value ∧ value ≤ 1 := by
  unfold of?
  split <;> simp_all

end Restitution

/-- State at the entry boundary of a sweep. The obstacle keeps its velocity. -/
structure Impact where
  time : Rat
  separation : Rat × Rat
  extent : Nat × Nat
  relative : Rat × Rat
  obstacle : Rat × Rat
  deriving Repr, DecidableEq

namespace Impact

/-- Build the impact from the same relative path used for the overlap check. -/
def sweep (a b : Box) (d v obstacle : Rat × Rat) (first last : Rat) : Option Impact := do
  let (t,_) ← a.sweepRelative b d v first last
  return ⟨t,(d.1+t*v.1,d.2+t*v.2),(a.halfX+b.halfX,a.halfY+b.halfY),v,obstacle⟩

def inside (d : Rat) (extent : Nat) : Bool := -(extent : Rat) < d && d < extent

def penetrating (hit : Impact) : Bool :=
  inside hit.separation.1 hit.extent.1 && inside hit.separation.2 hit.extent.2

end Impact

/-- First impact within the next tick for two boxes with constant velocities. -/
def Body.impact? (a : Body) (da : Point) (b : Body) (db : Point) : Option Impact :=
  Impact.sweep a.box b.box
    (((a.center.1-b.center.1 : Int) : Rat), ((a.center.2-b.center.2 : Int) : Rat))
    (((da.1-db.1 : Int) : Rat), ((da.2-db.2 : Int) : Rat))
    ((db.1 : Rat),(db.2 : Rat)) 0 1

theorem Body.impact_time (a : Body) (da : Point) (b : Body) (db : Point) :
    (a.impact? da b db).map Impact.time = (a.sweep da b db).map Prod.fst := by
  unfold impact? Impact.sweep Body.sweep
  cases Box.sweepRelative .. <;> simp

/-- Impact between two paths during step n, with time measured from tick n. -/
def Trajectory.impact? (a b : Trajectory) (n : Nat) :=
  (a.body n).impact? (a.delta n) (b.body n) (b.delta n)

theorem Trajectory.blocker_impact {Id : Type} (a : Trajectory) (scene : List (Id × Trajectory))
    {ticks : Nat} {id : Id} {time : Rat} (h : (id,time) ∈ a.blockers scene ticks) :
    ∃ n < ticks, ∃ b, (id,b) ∈ scene ∧ ∃ hit, a.impact? b n = some hit ∧
      (n : Rat) + hit.time = time := by
  obtain ⟨n,lt,b,mem,bounds,sweep,eq⟩ := a.blocker_source scene h
  have same := (a.body n).impact_time (a.delta n) (b.body n) (b.delta n)
  rw [sweep] at same
  change (a.impact? b n).map Impact.time = _ at same
  cases e : a.impact? b n <;> simp [e] at same
  exact ⟨n,lt,b,mem,_,e,by rwa [same]⟩

end Gamelib.Motion
