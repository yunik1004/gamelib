import Gamelib.Core.NatRange
import Gamelib.Presentation.PoseBlend
import Gamelib.Core.Ramp

/-! Ordered animation transitions with independent source and destination clocks. -/

namespace Gamelib.Animation

/-- A transition starts when its predicate accepts the current input and
the source has reached the minimum local age. Duration zero switches immediately. -/
structure Transition (S I : Type) where
  target : S
  accepts : I → Bool
  minimumAge : Nat := 0
  duration : Nat := 0

/-- Sample a local pose per state. The sampler chooses whether to loop a clip. -/
structure BlendMachine (S I B : Type) where
  initial : S
  routes : S → List (Transition S I)
  pose : S → Nat → B → Rigid3

namespace BlendMachine

/-- During a crossfade the active state is the destination. -/
structure Cursor (S : Type) where
  active : S
  age : Nat := 0
  source : Option (S × Nat × Nat) := none
  deriving Repr, DecidableEq

variable {S I B : Type} (m : BlendMachine S I B)

def start : Cursor S := {active := m.initial}

private def route? (c : Cursor S) (input : I) :=
  (m.routes c.active).find? (fun r => c.age ≥ r.minimumAge && r.accepts input)

/-- Start the first matching transition. Ignore new triggers until the fade
ends. The source retains its local age and the destination starts at zero. -/
def trigger (c : Cursor S) (input : I) : Cursor S :=
  if c.source.isSome then c else
  match m.route? c input with
  | none => c
  | some r => { active := r.target
                source := if r.duration = 0 then none else some (c.active,c.age,r.duration) }

/-- Advance both clocks by the same tick count. Drop the source at the end. -/
def Cursor.advance (c : Cursor S) (ticks : Nat) : Cursor S :=
  { c with age := c.age + ticks, source := c.source.bind fun (s,age,duration) =>
      if c.age + ticks < duration then some (s,age+ticks,duration) else none }

theorem Cursor.advance_add (c : Cursor S) (a b : Nat) :
    (c.advance a).advance b = c.advance (a+b) := by
  cases h : c.source with
  | none => simp [advance,h,Nat.add_assoc]
  | some p =>
    obtain ⟨s,t,d⟩ := p
    simp [advance,h,Nat.add_assoc]
    split <;> simp_all <;> grind

/-- Sample the source at fade start and the destination at and after its end. -/
def sample (c : Cursor S) (bone : B) : Rigid3 :=
  match c.source with
  | none => m.pose c.active c.age bone
  | some (s,t,d) =>
    let tree : BlendTree B Unit := .mix (fun _ _ => Ramp.fraction d c.age)
      (.leaf fun _ => m.pose s t) (.leaf fun _ => m.pose c.active c.age)
    tree.sample () bone

theorem sample_start (s dst : S) (age duration : Nat) (bone : B) :
    m.sample ⟨dst,0,some (s,age,duration)⟩ bone = m.pose s age bone := by
  simp [sample,BlendTree.sample]

theorem sample_after (s dst : S) (age duration ticks : Nat) (bone : B) (done : duration ≤ ticks) :
    m.sample ((Cursor.mk dst 0 (some (s,age,duration))).advance ticks) bone =
      m.pose dst ticks bone := by
  simp [sample,Cursor.advance,Nat.not_lt.mpr done]

/-- Set the maximum displacement of one local point per tick. Use the
coordinate system of the bone's parent for the distance check. -/
structure Probe (B : Type) where
  bone : B
  point : Vector3
  limit : Rat
  nonnegative : 0 ≤ limit := by decide +kernel

/-- Tick zero compares the poses before and after the trigger. -/
structure Jump (B : Type) where
  tick : Nat
  probe : Probe B
  before : Vector3
  after : Vector3

/-- Compare the trigger seam and each tick through the supplied horizon.
Return the first violation in tick order, then in probe order. -/
def firstJump? (c : Cursor S) (input : I) (probes : List (Probe B)) (ticks : Nat) :
    Option (Jump B) :=
  let next := m.trigger c input
  NatRange.findSome? (fun t =>
    let fromPose := if t = 0 then c else next.advance (t-1)
    let toPose := if t = 0 then next else next.advance t
    probes.findSome? fun p =>
      let a := (m.sample fromPose p.bone).point p.point
      let b := (m.sample toPose p.bone).point p.point
      if p.limit*p.limit < (b-a).normSq then some ⟨t,p,a,b⟩ else none) 0 (ticks+1)

/-- Each reported jump exceeds the specified limit. -/
theorem firstJump?_exceeds {c : Cursor S} {input : I} {probes : List (Probe B)}
    {ticks : Nat} {jump : Jump B} (h : m.firstJump? c input probes ticks = some jump) :
    jump.probe ∈ probes ∧ jump.tick ≤ ticks ∧
    jump.probe.limit*jump.probe.limit < (jump.after-jump.before).normSq := by
  unfold firstJump? at h
  dsimp only at h
  rw [NatRange.findSome_eq,← List.range_eq_range'] at h
  obtain ⟨t,ht,hit⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨p,hp,found⟩ := List.exists_of_findSome?_eq_some hit
  split at found <;> split at found <;> try contradiction
  · cases found
    exact ⟨hp,Nat.le_of_lt_succ (List.mem_range.mp ht),by assumption⟩
  cases found
  exact ⟨hp,Nat.le_of_lt_succ (List.mem_range.mp ht),by assumption⟩

/-- A clear result covers each probe at each tick in the closed interval. -/
theorem firstJump?_eq_none (c : Cursor S) (input : I) (probes : List (Probe B)) (ticks : Nat) :
    m.firstJump? c input probes ticks = none ↔
      ∀ t ≤ ticks, ∀ p ∈ probes,
        let next := m.trigger c input
        let a := m.sample (if t = 0 then c else next.advance (t-1)) p.bone
        let b := m.sample (if t = 0 then next else next.advance t) p.bone
        (b.point p.point - a.point p.point).normSq ≤ p.limit*p.limit := by
  simp [firstJump?,NatRange.findSome_eq,← List.range_eq_range',Nat.lt_succ_iff,Rat.not_lt]

/-- Explain why the transition check cannot start. -/
inductive TransitionIssue (S B : Type) where
  | emptyProbes
  | fadeInProgress
  | noRoute
  | missingBone (state : S) (bone : B)
  deriving Repr, DecidableEq

/-- Check a single change of clip. Supply the bone inventory of each state.
Require a route and at least one probe. Check the trigger and the full fade.
Return the first jump, or none if all samples meet their limits. -/
def checkTransition (c : Cursor S) (input : I) (probes : List (Probe B))
    (hasBone : S → B → Bool) : Except (TransitionIssue S B) (Option (Jump B)) := do
  if probes.isEmpty then throw .emptyProbes
  if c.source.isSome then throw .fadeInProgress
  let some r := m.route? c input
    | throw .noRoute
  for state in [c.active,r.target] do
    for p in probes do
      unless hasBone state p.bone do throw (.missingBone state p.bone)
  return m.firstJump? c input probes r.duration

end BlendMachine
end Gamelib.Animation
