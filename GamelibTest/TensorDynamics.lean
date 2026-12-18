import Gamelib.Physics.TensorDynamics

namespace GamelibTest.TensorDynamics
open Gamelib Gamelib.Motion

private def tensor : InverseTensor := {xx := 2,yy := 3,zz := 4,xy := 1}
private def body : TensorBody := {inertia := some tensor,momentum := ⟨1,0,0⟩}
#guard body.spin == ⟨2,1,0⟩
#guard {body with pose.rotation := {q := ⟨1,0,0,1⟩}}.spin == ⟨3,-1,0⟩
#guard (body.kick ⟨0,1,0⟩ ⟨2,0,0⟩).spin == ⟨2,1,-8⟩
#guard (body.advance 0 ⟨0,1,0⟩ ⟨2,0,0⟩) == body
#guard (body.advance (1/2) ⟨0,1,0⟩ ⟨2,0,0⟩).momentum == ⟨1,0,-1⟩
#guard {body with inertia := none}.spin == ⟨0,0,0⟩

private def start (n : Nat) : TensorBody :=
  if n = 0 then {velocity := ⟨3,0,0⟩} else {}
private def first : AxisJoint Nat :=
  {a := 0,b := 1,u := ⟨0,0,0⟩,v := ⟨0,0,0⟩,axis := ⟨1,0,0⟩}
private def second : AxisJoint Nat := {first with a := 1,b := 2,different := by decide}

#guard (AxisJoint.solve? [first,second] start).any fun out =>
  [0,1,2].all fun i => (out i).velocity == ⟨1,0,0⟩
#guard (AxisJoint.solve? [first,first] start).isNone
#guard (AxisJoint.solve? [first,{first with target := 3}] start).isNone
#guard (AxisJoint.solve? [{first with u := ⟨0,1,0⟩}] start).any fun out =>
  (out 0).spin == ⟨0,0,1⟩ && (out 1).velocity == ⟨1,0,0⟩

-- A hinge to a fixed base blocks x and y spin. The free z spin remains.
private def hinge : List (AxisJoint Nat) :=
  let y := {first with axis := ⟨0,1,0⟩}
  let z := {first with axis := ⟨0,0,1⟩}
  [first,y,z,{first with angular := true},{y with angular := true}]

private def rotor (k : Nat) : TensorBody :=
  if k = 0 then {body with velocity := ⟨1,2,3⟩,momentum := ⟨1,2,3⟩}
  else {inverseMass := 0,inertia := none}

#guard (AxisJoint.solve? hinge rotor).any fun out =>
  (out 0).velocity == ⟨0,0,0⟩ && (out 0).spin == ⟨0,0,12⟩ && out 1 == rotor 1
#guard (AxisJoint.solve? ({first with angular := true,axis := ⟨0,0,1⟩,target := 3} :: hinge)
  rotor).any fun out => (out 0).spin == ⟨0,0,3⟩

private def free : TensorBody :=
  {inertia := some {xx := 2,yy := 3,zz := 4},momentum := ⟨1,2,3⟩}
private def zero : Vector3 := ⟨0,0,0⟩
#guard (free.advanceRounded? 0 1 zero zero).isNone
#guard (free.advanceRounded? 16 0 zero zero).isNone
#guard (free.advanceRounded? 16 1 zero zero).any fun out =>
  out.pose.rotation.q.z == 1 && out.pose.rotation.q.w == 3/16
#guard ((rotor 1).advanceRounded? 64 1 zero ⟨1,2,3⟩) == some (rotor 1)
#guard (TensorBody.advanceRounded? {velocity := ⟨1/4,-1/4,1/3⟩} 2 1 zero zero).any
  fun out => out.velocity == ⟨1/2,0,1/2⟩ && out.pose.position == out.velocity

-- Repeated free rotation of a body with three different principal moments.
private def run (ticks : Nat) : Option TensorBody := do
  let mut b := free
  for _ in [:ticks] do
    b ← b.advanceRounded? 65536 (1/60) zero zero
  return b
#guard (run 1200).any fun b =>
  b.momentum == free.momentum && b.pose.rotation != .identity &&
    b.pose.rotation.q.w.den ≤ 65536

private def grid : Precision := {divisions := 6}
#guard grid.roundVector ⟨1/12,-1/12,-3/12⟩ == ⟨1/6,0,-1/6⟩
#guard !Precision.withinVector 6 ⟨1/12,-1/12,-3/12⟩ ⟨1/6,0,0⟩

end GamelibTest.TensorDynamics
