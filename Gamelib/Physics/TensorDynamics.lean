import Gamelib.Core.Precision
import Gamelib.Physics.BodyDynamics
import Gamelib.Core.Linear

/-! Advance angular momentum and solve coupled velocity constraints at local anchors. -/

namespace Gamelib.Precision

/-- Round each component to the same grid. -/
def roundVector (p : Precision) (v : Vector3) : Vector3 :=
  ⟨p.round v.x,p.round v.y,p.round v.z⟩

/-- Check the denominator and error separately on each coordinate. -/
def withinVector (n : Nat) (a b : Vector3) : Bool :=
  within n a.x b.x && within n a.y b.y && within n a.z b.z

theorem within_roundVector (p : Precision) (v : Vector3) :
    withinVector p.divisions v (p.roundVector v) := by
  simp [withinVector,roundVector,within_round]

end Gamelib.Precision

namespace Gamelib.Motion

/-- Symmetric inverse inertia in body coordinates. Sylvester's criterion
requires all three leading principal minors to be positive. -/
structure InverseTensor where
  xx : Rat := 1
  yy : Rat := 1
  zz : Rat := 1
  xy : Rat := 0
  xz : Rat := 0
  yz : Rat := 0
  positive : 0 < xx ∧ 0 < xx*yy-xy*xy ∧
    0 < xx*yy*zz+2*xy*xz*yz-xx*yz*yz-yy*xz*xz-zz*xy*xy := by decide +kernel
  deriving Repr, DecidableEq

def InverseTensor.apply (m : InverseTensor) (v : Vector3) : Vector3 :=
  ⟨m.xx*v.x + m.xy*v.y + m.xz*v.z,
   m.xy*v.x + m.yy*v.y + m.yz*v.z,
   m.xz*v.x + m.yz*v.y + m.zz*v.z⟩

/-- Store angular momentum in world space so that torque-free motion keeps
it fixed as the body rotates. Use none to lock rotation and zero inverse mass
to lock translation. -/
structure TensorBody where
  pose : Rigid3 := {}
  velocity : Vector3 := ⟨0,0,0⟩
  momentum : Vector3 := ⟨0,0,0⟩
  inverseMass : Rat := 1
  inertia : Option InverseTensor := some {}
  nonneg : 0 ≤ inverseMass := by decide +kernel
  deriving Repr, DecidableEq

private def mulV (v : Vector3) (s : Rat) : Vector3 := ⟨v.x*s,v.y*s,v.z*s⟩
private def crossV (a b : Vector3) : Vector3 :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

namespace TensorBody

/-- Apply the body tensor in its own frame, then rotate back to world space. -/
def spin (b : TensorBody) : Vector3 :=
  match b.inertia with
  | none => ⟨0,0,0⟩
  | some m =>
    let r := b.pose.rotation
    r.rotate (m.apply (r.inverse.rotate b.momentum))

/-- World velocity of a local anchor. -/
def speed (b : TensorBody) (anchor : Vector3) : Vector3 :=
  (if b.inverseMass = 0 then ⟨0,0,0⟩ else b.velocity) +
    crossV b.spin (b.pose.rotation.rotate anchor)

/-- Apply a pure world angular impulse, leaving the linear velocity fixed. -/
def twist (b : TensorBody) (torqueImpulse : Vector3) : TensorBody :=
  if b.inertia.isNone then b else {b with momentum := b.momentum + torqueImpulse}

/-- Apply a world impulse at a body-local anchor. -/
def kick (b : TensorBody) (anchor j : Vector3) : TensorBody :=
  {b with
   velocity := b.velocity + mulV j b.inverseMass
   momentum := if b.inertia.isNone then b.momentum
     else b.momentum + crossV (b.pose.rotation.rotate anchor) j}

/-- Kick then drift with a first-order quaternion update. Nonpositive time
leaves the body unchanged. The force uses world axes and a local anchor. -/
def advance (b : TensorBody) (dt : Rat) (anchor force : Vector3) : TensorBody :=
  if dt ≤ 0 then b else
  let c := b.kick anchor (mulV force dt)
  let w := mulV c.spin (dt/2)
  let r := (Rotation3.ofQuaternion ⟨1,w.x,w.y,w.z⟩).getD .identity
  {c with pose := {
    position := if b.inverseMass = 0 then b.pose.position
      else b.pose.position + mulV c.velocity dt
    rotation := if b.inertia.isNone then b.pose.rotation else r.compose b.pose.rotation }}

theorem free_momentum (b : TensorBody) (dt : Rat) (anchor : Vector3) :
    (b.advance dt anchor ⟨0,0,0⟩).momentum = b.momentum := by
  unfold advance
  split
  · rfl
  simp [kick,mulV,crossV,Vector3.add_eq,Rat.zero_mul,Rat.mul_zero,Rat.sub_self,Rat.add_zero]

private def peak (q : Quaternion) :=
  max (max q.w.abs q.x.abs) (max q.y.abs q.z.abs)

private def standard (r : Rotation3) := r.q.scale (peak r.q)⁻¹

open Precision

/-- Check each unlocked coordinate against one exact step. The denominator
is at most n and the error is at most 1/(2n). Compare quaternions after
scaling the exact representative to maximum absolute component one.
Locked degrees of freedom must remain unchanged. -/
def roundingOK (n : Nat) (exact out : TensorBody) : Bool :=
  let q := standard exact.pose.rotation
  let r := out.pose.rotation.q
  n > 0 && exact.inverseMass == out.inverseMass && exact.inertia == out.inertia &&
  (if exact.inverseMass == 0 then
    exact.pose.position == out.pose.position && exact.velocity == out.velocity
   else withinVector n exact.pose.position out.pose.position && withinVector n exact.velocity out.velocity) &&
  (if exact.inertia.isNone then
    exact.pose.rotation == out.pose.rotation && exact.momentum == out.momentum
   else peak r == 1 && within n q.w r.w && withinVector n q.vector r.vector &&
    withinVector n exact.momentum out.momentum)

private def rounded (b : TensorBody) (n : Nat) : Option TensorBody := do
  let p ← Precision.ofNat? n
  let c := if b.inverseMass == 0 then b else
    {b with pose.position := p.roundVector b.pose.position, velocity := p.roundVector b.velocity}
  if b.inertia.isNone then return c
  let q := standard b.pose.rotation
  let r ← Rotation3.ofQuaternion ⟨p.round q.w,p.round q.x,p.round q.y,p.round q.z⟩
  return {c with pose.rotation := r,momentum := p.roundVector b.momentum}

/-- Advance one positive time step and round unlocked coordinates to the
nearest multiple of 1/n. Halfway cases round toward positive infinity.
Reject zero precision or a failed rounding check. The error bound applies
to this step alone, before feeding the result into a later step. -/
def advanceRounded? (b : TensorBody) (n : Nat) (dt : Rat) (anchor force : Vector3) :=
  let exact := b.advance dt anchor force
  if dt ≤ 0 then none else (exact.rounded n).filter (roundingOK n exact)

theorem advanceRounded?_spec {b out : TensorBody} {n : Nat} {dt : Rat}
    {anchor force : Vector3} (hit : b.advanceRounded? n dt anchor force = some out) :
    roundingOK n (b.advance dt anchor force) out := by
  unfold advanceRounded? at hit
  dsimp only at hit
  split at hit
  · contradiction
  cases eq : (b.advance dt anchor force).rounded n with
  | none => simp [eq] at hit
  | some result =>
    simp [eq,Option.filter] at hit
    exact hit.2 ▸ hit.1

/-- At every successful unlocked step the quaternion has maximum component
magnitude one. Each component has bounded denominator and scaled error. -/
theorem advanceRounded?_rotation {b out : TensorBody} {n : Nat} {dt : Rat}
    {anchor force : Vector3} (hit : b.advanceRounded? n dt anchor force = some out)
    (unlocked : b.inertia.isSome) :
    let r := out.pose.rotation.q
    let raw := (b.advance dt anchor force).pose.rotation.q
    let q := raw.scale (max (max raw.w.abs raw.x.abs) (max raw.y.abs raw.z.abs))⁻¹
    max (max r.w.abs r.x.abs) (max r.y.abs r.z.abs) = 1 ∧
      ∀ pair ∈ [(q.w,r.w),(q.x,r.x),(q.y,r.y),(q.z,r.z)],
        pair.2.den ≤ n ∧ 2*n*(pair.1-pair.2).abs ≤ 1 := by
  have h := advanceRounded?_spec hit
  have lock : (b.advance dt anchor force).inertia.isNone = false := by
    unfold advance
    split <;> simp [kick,unlocked]
  simp only [roundingOK,lock,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at h
  obtain ⟨_,⟨⟨e,w⟩,v⟩,_⟩ := h
  simp only [withinVector,within,Bool.and_eq_true,decide_eq_true_eq] at w v
  simp only [standard,peak,Quaternion.vector] at w v e
  simp only [List.forall_mem_cons]
  exact ⟨beq_iff_eq.mp e,w,v.1.1,v.1.2,v.2,by simp⟩

/-- A positive time increment and a world force applied at a local anchor. -/
structure Step where
  dt : Rat
  anchor : Vector3
  force : Vector3
  positive : 0 < dt := by decide +kernel

/-- The translation evolves independently of angular momentum under prescribed world forces. -/
structure Translation where
  position : Vector3
  velocity : Vector3
  deriving Repr, DecidableEq

def translation (b : TensorBody) : Translation := ⟨b.pose.position,b.velocity⟩

def Translation.advance (t : Translation) (inverseMass : Rat) (s : Step) : Translation :=
  let v := t.velocity + mulV (mulV s.force s.dt) inverseMass
  ⟨if inverseMass = 0 then t.position else t.position + mulV v s.dt,v⟩

/-- Replay the exact linear coordinates without constructing the exact rotations. -/
theorem translation_fold (steps : List Step) (b : TensorBody) :
    steps.foldl (fun t s => t.advance b.inverseMass s) b.translation =
    (steps.foldl (fun c s => c.advance s.dt s.anchor s.force) b).translation := by
  induction steps generalizing b with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    simp only [advance,Rat.not_le.mpr s.positive,ite_false,translation,kick,Translation.advance]

/-- Keep separate peak squared errors for position and velocity over every prefix. -/
structure Audit where
  body : TensorBody
  reference : Translation
  positionSq : Rat := 0
  velocitySq : Rat := 0

private def Audit.update (a : Audit) (inverseMass : Rat) (p : Precision) (s : Step) :
    Option Audit := do
  let out ← a.body.advanceRounded? p.divisions s.dt s.anchor s.force
  let t := a.reference.advance inverseMass s
  return ⟨out,t,max a.positionSq (t.position-out.pose.position).normSq,
    max a.velocitySq (t.velocity-out.velocity).normSq⟩

/-- Compare each rounded update with an unrounded kick and drift under the same
force schedule. The peaks exclude angular error and discretization error. -/
def audit? (b : TensorBody) (p : Precision) (steps : List Step) : Option Audit :=
  steps.foldlM (fun a s => a.update b.inverseMass p s) ⟨b,b.translation,0,0⟩

private theorem reference_fold (steps : List Step) (a out : Audit) (inverseMass : Rat) (p : Precision)
    (hit : steps.foldlM (fun a s => a.update inverseMass p s) a = some out) :
    out.reference = steps.foldl (fun t s => t.advance inverseMass s) a.reference ∧
      a.positionSq ≤ out.positionSq ∧ a.velocitySq ≤ out.velocitySq := by
  induction steps generalizing a with
  | nil =>
    simp at hit
    subst out
    simp
  | cons s rest ih =>
    rw [List.foldlM_cons] at hit
    cases eq : a.body.advanceRounded? p.divisions s.dt s.anchor s.force with
    | none => simp [Audit.update,eq] at hit
    | some body =>
      simp only [Audit.update,eq,Option.pure_def,Option.bind_eq_bind,Option.bind] at hit
      obtain ⟨r,h,k⟩ := ih _ hit
      dsimp at h k
      exact ⟨r,by grind,by grind⟩

theorem audit?_reference {b : TensorBody} {p : Precision} {steps : List Step} {out : Audit}
    (hit : b.audit? p steps = some out) :
    out.reference = (steps.foldl (fun c s => c.advance s.dt s.anchor s.force) b).translation :=
  (reference_fold steps ⟨b,b.translation,0,0⟩ out b.inverseMass p hit).1.trans
    (translation_fold steps b)

/-- Extending a successful replay cannot hide an earlier peak. -/
theorem audit?_prefix {b : TensorBody} {p : Precision} {front rest : List Step} {a out : Audit}
    (prefixHit : b.audit? p front = some a) (hit : b.audit? p (front ++ rest) = some out) :
    a.positionSq ≤ out.positionSq ∧ a.velocitySq ≤ out.velocitySq := by
  unfold audit? at *
  rw [List.foldlM_append,prefixHit] at hit
  exact (reference_fold rest a out b.inverseMass p hit).2

/-- The recorded peaks cover both discrepancies at the end of any accepted prefix. -/
theorem audit?_bounds {b : TensorBody} {p : Precision} {front rest : List Step} {a out : Audit}
    (prefixHit : b.audit? p front = some a) (hit : b.audit? p (front ++ rest) = some out) :
    let t := (front.foldl (fun c s => c.advance s.dt s.anchor s.force) b).translation
    (t.position-a.body.pose.position).normSq ≤ out.positionSq ∧
      (t.velocity-a.body.velocity).normSq ≤ out.velocitySq := by
  dsimp only
  rw [← audit?_reference prefixHit]
  obtain ⟨x,y⟩ := audit?_prefix prefixHit hit
  generalize eg : front.reverse = rev
  have ef : front = rev.reverse := by simp [← eg]
  rw [ef] at prefixHit
  cases rev with
  | nil =>
    simp [audit?] at prefixHit
    subst a
    simp [translation,Vector3.sub_eq,Vector3.normSq,Rat.sub_self,Rat.zero_add] at *
    exact ⟨x,y⟩
  | cons s tail =>
    rw [List.reverse_cons] at prefixHit
    unfold audit? at prefixHit
    rw [List.foldlM_append] at prefixHit
    cases eq : b.audit? p tail.reverse with
    | none =>
      unfold audit? at eq
      rw [eq] at prefixHit
      contradiction
    | some prev =>
      unfold audit? at eq
      cases step : prev.body.advanceRounded? p.divisions s.dt s.anchor s.force <;>
        rw [eq] at prefixHit <;> simp [Audit.update,step] at prefixHit
      subst a
      dsimp at *
      grind

/-- Use the squared Frobenius distance between two rotation matrices.
Compare the images of the three unit axes. -/
def rotationErrorSq (a b : Rotation3) : Rat :=
  let gap (v : Vector3) := (a.rotate v - b.rotate v).normSq
  gap ⟨1,0,0⟩ + gap ⟨0,1,0⟩ + gap ⟨0,0,1⟩

theorem rotationErrorSq_opposite (a b : Rotation3) :
    rotationErrorSq a.opposite b = rotationErrorSq a b ∧
    rotationErrorSq a b.opposite = rotationErrorSq a b := by
  simp only [rotationErrorSq,Rotation3.opposite_rotate,and_self]

/-- Use this replay for short schedules. The exact quaternion denominators
can grow rapidly. Each step includes the reference rotation after the step. -/
def referenceRotations (b : TensorBody) (steps : List Step) : List (Step × Rotation3) :=
  match steps with
  | [] => []
  | s :: rest =>
    let next := b.advance s.dt s.anchor s.force
    (s,next.pose.rotation) :: next.referenceRotations rest

theorem referenceRotations_steps (b : TensorBody) (steps : List Step) :
    (b.referenceRotations steps).map Prod.fst = steps := by
  induction steps generalizing b with
  | nil => rfl
  | cons s rest ih => simp [referenceRotations,ih]

/-- Store the rounded state and the peak squared rotation error. -/
structure RotationAudit where
  body : TensorBody
  peakSq : Rat := 0

private def RotationAudit.update (p : Precision) (a : RotationAudit) (row : Step × Rotation3) :
    Option RotationAudit := do
  let s := row.1
  let out ← a.body.advanceRounded? p.divisions s.dt s.anchor s.force
  return ⟨out,max a.peakSq (rotationErrorSq out.pose.rotation row.2)⟩

/-- Pair each force step with the reference rotation at the end of that step.
Carry the rounded body into the next step. -/
def auditRotations? (b : TensorBody) (p : Precision) (rows : List (Step × Rotation3)) :
    Option RotationAudit :=
  rows.foldlM (RotationAudit.update p) ⟨b,0⟩

private theorem peak_le (p : Precision) (rows : List (Step × Rotation3)) (a out : RotationAudit)
    (hit : rows.foldlM (RotationAudit.update p) a = some out) :
    a.peakSq ≤ out.peakSq := by
  induction rows generalizing a with
  | nil =>
    simp at hit
    subst out
    exact Rat.le_refl
  | cons row rest ih =>
    rw [List.foldlM_cons] at hit
    cases eq : a.body.advanceRounded? p.divisions row.1.dt row.1.anchor row.1.force with
    | none => simp [RotationAudit.update,eq] at hit
    | some body =>
      simp only [RotationAudit.update,eq,Option.pure_def,Option.bind_eq_bind,Option.bind] at hit
      have h := ih _ hit
      dsimp at h
      grind

/-- The final peak covers the rotation error after each accepted step. -/
theorem auditRotations?_bounds {b : TensorBody} {p : Precision} {front rest : List (Step × Rotation3)}
    {s : Step} {r : Rotation3} {a out : RotationAudit}
    (prefixHit : b.auditRotations? p (front ++ [(s,r)]) = some a)
    (hit : b.auditRotations? p (front ++ (s,r) :: rest) = some out) :
    rotationErrorSq a.body.pose.rotation r ≤ out.peakSq := by
  have h : (front ++ (s,r) :: rest) = (front ++ [(s,r)]) ++ rest := by simp
  unfold auditRotations? at *
  rw [h,List.foldlM_append,prefixHit] at hit
  have peak := peak_le p rest a out hit
  rw [List.foldlM_append] at prefixHit
  cases eq : front.foldlM (RotationAudit.update p) ⟨b,0⟩ with
  | none => simp [eq] at prefixHit
  | some prev =>
    cases step : prev.body.advanceRounded? p.divisions s.dt s.anchor s.force <;>
      simp [eq,RotationAudit.update,step] at prefixHit
    subst a
    dsimp at peak ⊢
    grind

end TensorBody

/-- Constrain the projected relative velocity of two anchor points along
a world axis. Use three basis axes for a ball joint, or a nonzero target
for a motor or positional bias. Set angular to constrain relative spin
along the axis and ignore the anchors. A hinge uses three anchor rows
and two angular rows perpendicular to its free axis. -/
structure AxisJoint (K : Type) extends Pin K where
  axis : Vector3
  target : Rat := 0
  angular : Bool := false

namespace AxisJoint
variable {K : Type} [DecidableEq K]

def rate (j : AxisJoint K) (bs : K → TensorBody) :=
  let d := if j.angular then (bs j.a).spin - (bs j.b).spin
    else (bs j.a).speed j.u - (bs j.b).speed j.v
  j.axis.x*d.x + j.axis.y*d.y + j.axis.z*d.z

def push (j : AxisJoint K) (bs : K → TensorBody) (s : Rat) : Memoized K TensorBody :=
  let applyImpulse := fun (body : TensorBody) anchor impulse =>
    if j.angular then body.twist impulse else body.kick anchor impulse
  let a := applyImpulse (bs j.a) j.u (mulV j.axis s)
  let b := applyImpulse (bs j.b) j.v (mulV j.axis (-s))
  ⟨fun k => if k = j.a then a else if k = j.b then b else bs k⟩

/-- Build the full impulse response matrix. Solve for simultaneous impulses
and recheck every target. Singular systems, including redundant rows, fail. -/
def solve? (joints : List (AxisJoint K)) (bs : K → TensorBody) : Option (K → TensorBody) := do
  let probes := joints.map (fun j => j.push bs 1)
  let rows := joints.toArray.map fun j =>
    let start := j.rate bs
    (probes.toArray.map fun c => j.rate c.run - start).push (j.target-start)
  let weights ← Linear.solve rows
  let out := (joints.zip weights.toList).foldl (fun (c : Memoized K TensorBody) (j,w) =>
    j.push c.run (w[0]?.getD 0)) ⟨bs⟩
  if joints.all (fun j => j.rate out.run == j.target) then some out.run else none

theorem solve?_spec (joints : List (AxisJoint K)) (bs : K → TensorBody)
    {out : K → TensorBody} (h : solve? joints bs = some out) :
    ∀ j ∈ joints, j.rate out = j.target := by
  unfold solve? at h
  dsimp only at h
  simp only [bind,Option.bind] at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · cases h
    simp_all [List.all_eq_true]
  contradiction

end AxisJoint
end Gamelib.Motion
