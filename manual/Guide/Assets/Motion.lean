import VersoManual
import Gamelib.Physics.BodyConstraints
import Gamelib.Physics.BodyDynamics
import Gamelib.Physics.RotationSearch
import Gamelib.Physics.TensorDynamics
import Gamelib.Presentation.BendBounds
import Gamelib.Presentation.BlendMachine
import Gamelib.Presentation.ChainIK
import Gamelib.Presentation.FluidGrid
import Gamelib.Presentation.FluidVolume
import Gamelib.Presentation.MotionChain
import Gamelib.Presentation.ParticleInteraction
import Gamelib.Presentation.Skinning
import Gamelib.Space.Space3

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Joints, contact and fluid motion" =>

# Keep an irrational joint position
%%%
tag := "assets-radical-joint"
%%%

Two links of length five reach a point two units from the shoulder. The elbow lies one unit along the target axis and √24 units above it. {name Gamelib.Animation.TwoBone.solveRadical?}`TwoBone.solveRadical?` keeps the center, direction and radicand separately.

Import `Gamelib.Presentation.BendBounds`.

```lean
namespace AssetsExamples.Elbow
open Gamelib

def arm : Animation.TwoBone := ⟨⟨0,0,0⟩,⟨5,0,0⟩,⟨10,0,0⟩⟩
def grip : Vector3 := ⟨2,0,0⟩
def up : Vector3 := ⟨0,1,0⟩

#guard arm.solveRadical? grip up == some ⟨⟨1,0,0⟩,up,24⟩
#guard Radical.sqrtBounds? 24 1000 == some (2449/500,4899/1000)
#guard (arm.solveApprox? grip up 100 (1/200)).isNone
#guard (arm.solveApprox? grip up 1000 (1/200)).map (·.joint) == some ⟨1,9797/2000,0⟩
#guard (arm.solveRadical? ⟨11,0,0⟩ up).isNone

def shoulder : Rigid3 := ⟨⟨10,0,2⟩,{q := ⟨1,0,0,1⟩}⟩
#guard (arm.solveRadical? grip up).any fun bend =>
  ((bend.world shoulder).bounds? 1000).any fun box =>
    box.x.first == 5101/1000 && box.x.last == 2551/500 &&
      box.y.first == 1 && box.y.last == 1 && box.z.first == 2 && box.z.last == 2

end AssetsExamples.Elbow
```

{name Gamelib.Radical.sqrtBounds?}`Radical.sqrtBounds?` encloses the root in an interval at most `1/1000` wide here. {name Gamelib.Animation.TwoBone.solveApprox?}`TwoBone.solveApprox?` uses the midpoint and checks both squared link lengths against 25. The first sample exceeds the allowed error of `1/200` squared units. Increasing the precision gives a pose within that limit.

Rotate the shoulder by a quarter turn and move it to (10, 0, 2).
{name Gamelib.Animation.TwoBone.Bend.world}`Bend.world` keeps the elbow at
(10 − √24, 1, 2) without rounding. The negative direction reverses the
root endpoints when {name Gamelib.Animation.TwoBone.Bend.bounds?}`Bend.bounds?`
computes the x interval. The y and z coordinates stay exact.
{name Gamelib.Animation.TwoBone.Bend.bounds?_width}`Bend.bounds?_width`
bounds each interval width by the absolute direction component divided by the precision.

# Deform a sleeve and check contact during a swing
%%%
tag := "assets-deform-and-collide"
%%%

Three unit links start along the positive x axis. Turn the second joint
by ninety degrees to put the tip at (1, 2, 0). The cuff follows that
joint with three quarters of its weight. The sleeve keeps the rest.

Import `Gamelib.Physics.BodyConstraints`, `Gamelib.Presentation.MotionChain`, `Gamelib.Presentation.ParticleInteraction`, `Gamelib.Presentation.Skinning`, `Gamelib.Space.Space3`.

```lean
namespace AssetsExamples.Sleeve
open Gamelib Gamelib.Animation.MotionChain

def links : List (Link Nat) := (List.range 3).map fun i =>
  {bone := i, offset := ⟨1,0,0⟩, maxSwingSq := 2}
def turn (candidate bone : Nat) : Rotation3 :=
  if bone == candidate then {q := ⟨1,0,0,1⟩} else .identity

#guard solve? links {} ⟨1,2,0⟩ 0 turn [0,1,2] == some 1

def seam : Skinning.Vertex Nat := ⟨⟨2,0,0⟩,[(0,1/4),(1,3/4)]⟩
def bindPose (bone : Nat) : Rigid3 := {position := ⟨bone,0,0⟩}
def raised (bone : Nat) := {bindPose bone with rotation := turn 1 bone}
#guard Skinning.deform? bindPose raised seam == some ⟨5/4,3/4,0⟩

def cloth : Visual String (Surface String Nat String) RGB :=
  ⟨"sleeve",⟨"fabric",[],[("weave",.scalar (1/2))]⟩,⟨40,60,80⟩⟩
#guard (Surface.Relation.parameter "weave").accepts cloth {cloth with geometry := "cuff"}

def swing : Motion.RigidSweep := ⟨{}, {rotation := {q := ⟨0,0,0,1⟩}}⟩
def blade : Motion.Sphere String := {id := "tip", center := ⟨2,0,0⟩, radius := 1/2}
def plate : Motion.Sphere String := {id := "shield", center := ⟨0,3,0⟩, radius := 1/2}
def contacts := Motion.contactsAt swing ⟨{},{}⟩ [blade] [plate]
#guard (contacts 0).isEmpty && (contacts 1).isEmpty
#guard contacts (1/2) == [("tip","shield")]

def spark : Particle.Body String :=
  ⟨"spark",{origin := (swing.atTime (1/2)).point blade.center, velocity := ⟨4,0,0⟩},2⟩
def wall : Box3 := ⟨⟨3,0,0⟩,⟨3,4,0⟩⟩
#guard wall.lo.distanceSq wall.hi == 16
example : wall.lo ≠ wall.hi := by
  rw [Ne, ← Vec3.distanceSq_eq_zero_iff]
  decide
#guard Particle.Body.step [spark] 0 [(0,wall)]
    (fun _ hit => [⟨"flash",{origin := hit.position},1⟩]) ==
  [⟨"flash",{origin := ⟨3,2,0⟩},1⟩]
end AssetsExamples.Sleeve
```

{name Gamelib.Animation.MotionChain.solve?}`MotionChain.solve?` checks candidates in order.
The unit probe moves a squared distance of two under a quarter turn.
{name Gamelib.Skinning.deform?}`Skinning.deform?` expects world transforms for the
influencing bones. Negative weights or a total other than one reject the vertex.
{name Gamelib.Surface.Relation.accepts}`Surface.Relation.accepts` checks that
the sleeve and cuff each declare one matching weave parameter.

{name Gamelib.Motion.contactsAt}`Motion.contactsAt` checks only the requested
instant. The blade touches the shield halfway through the arc and clears it
at both ends. {name Gamelib.Particle.Body.step}`Particle.Body.step` checks
the entire straight path after updating velocity.
The wall has zero thickness, but its endpoints are four units apart.
{name Gamelib.Vec3.distanceSq_eq_zero_iff}`Vec3.distanceSq_eq_zero_iff` tests
whether two integer points coincide. The spark reaches the wall
three quarters of the way through the tick. The new flash starts moving next tick.
A positive pull strength attracts live particles toward one another.
A negative strength pushes them apart.

# Solve a reach and blend into it
%%%
tag := "assets-solve-and-blend"
%%%

A three-link arm starts straight. Find a pose with its tip at (1, 1, 1)
and give the arm four ticks to reach it.

Import `Gamelib.Presentation.ChainIK`, `Gamelib.Presentation.BlendMachine`.

```lean
namespace AssetsExamples.SolveAndBlend
open Gamelib Gamelib.Animation Gamelib.Animation.MotionChain

def arm : List (Link Nat) :=
  (List.range 3).map fun i => {bone := i, offset := ⟨1,0,0⟩, maxSwingSq := 2}

def reach := autoSolve? arm {} ⟨1,1,1⟩ 0 1
#guard reach.isSome

def machine : BlendMachine Bool Bool Nat where
  initial := false
  routes raised := if raised then [] else [⟨true,id,0,4⟩]
  pose raised _ bone :=
    {rotation := if raised then (reach.getD fun _ => .identity) bone else .identity}

def fade := machine.trigger machine.start true
def wrist (ticks : Nat) :=
  (tip arm {} fun bone => (machine.sample (fade.advance ticks) bone).rotation).position

#guard wrist 0 == ⟨3,0,0⟩
#guard wrist 4 == ⟨1,1,1⟩
end AssetsExamples.SolveAndBlend
```

{name Gamelib.Animation.MotionChain.autoSolve?}`MotionChain.autoSolve?` tries
quarter turns about the local axes from tip to root. Each new pass halves
the tangent of the half-angle. A successful pose meets every joint limit
and the squared error tolerance. The search can stall at a local minimum.

{name Gamelib.Animation.BlendMachine.trigger}`BlendMachine.trigger` takes the
first eligible transition and ignores triggers during a fade. Both clips
advance while {name Gamelib.Animation.BlendMachine.sample}`BlendMachine.sample`
blends their local poses. Check any intermediate poses that also need
to meet a reach constraint.

# Find contact during a turn and apply a force
%%%
tag := "assets-moving-contact"
%%%

The blade tip turns through half a circle. It passes through a point
that the start, midpoint and end samples all miss.

Import `Gamelib.Physics.RotationSearch`, `Gamelib.Physics.BodyDynamics`.

```lean
namespace AssetsExamples.MovingContact
open Gamelib Gamelib.Motion

def swing : RigidSweep := ⟨{},{rotation := {q := ⟨0,0,0,1⟩}}⟩
def point (x y : Rat) : Sphere Unit := {id := (),center := ⟨x,y,0⟩,radius := 0}
def search (b : Sphere Unit) := RotationSearch.search swing ⟨{},{}⟩ (point 2 0) b

#guard search (point (8/5) (6/5)) 0 == .unresolved 0 1
#guard search (point (8/5) (6/5)) 1 == .hit (1/4)
#guard search (point 0 3) 4 == .clear

def shield : DynamicBody := {}
def moved := shield.advance 1 ⟨0,2,0⟩ ⟨1,0,0⟩
#guard moved.pose.position == ⟨0,2,0⟩
#guard moved.pose.rotation.rotate ⟨1,0,0⟩ == ⟨0,1,0⟩

def strap : Pin Bool := {a := false,b := true,u := ⟨0,0,0⟩,v := ⟨0,0,0⟩}
def bodies (held : Bool) := if held then moved else shield
#guard (Pin.solve? [strap] bodies 0).isNone
#guard (Pin.solve? [strap] bodies 1).isSome
end AssetsExamples.MovingContact
```

{name Gamelib.Motion.RotationSearch.search}`RotationSearch.search` reports
one exact contact time. An earlier contact may exist. A clear result rules
out contact at every rational fraction of the frame. An unresolved result
gives the first interval that the search could not exclude at this depth.

The example chooses the force and its point of application.
{name Gamelib.Motion.DynamicBody.advance}`DynamicBody.advance` uses a
first-order angular step with isotropic inertia.
{name Gamelib.Motion.Pin.solve?}`Pin.solve?` translates the bodies to align
their anchors and preserves velocities. It returns a pose only if every
pin holds after the requested passes.

# Constrain a hinged rotor
%%%
tag := "assets-coupled-hinge"
%%%

Fix the rotor center to its base and allow spin around the z axis. Three rows constrain the center velocity. Two more constrain spin around x and y. The rotor starts with angular momentum on all three axes.

Import `Gamelib.Physics.TensorDynamics`.

```lean
namespace AssetExamples.Rotor
open Gamelib Gamelib.Motion

def tensor : InverseTensor := {xx := 2,yy := 3,zz := 4,xy := 1}
def bodies (base : Bool) : TensorBody :=
  if base then {inverseMass := 0,inertia := none}
  else {inertia := some tensor,velocity := ⟨1,2,3⟩,momentum := ⟨1,2,3⟩}
def x : AxisJoint Bool :=
  {a := false,b := true,u := ⟨0,0,0⟩,v := ⟨0,0,0⟩,axis := ⟨1,0,0⟩}
def y := {x with axis := ⟨0,1,0⟩}
def z := {x with axis := ⟨0,0,1⟩}
def hinge := [x,y,z,{x with angular := true},{y with angular := true}]

#guard (bodies false).spin == ⟨4,7,12⟩
#guard (AxisJoint.solve? hinge bodies).any fun out =>
  (out false).velocity == ⟨0,0,0⟩ && (out false).spin == ⟨0,0,12⟩
#guard (AxisJoint.solve? ({z with angular := true,target := 3} :: hinge) bodies).any
  fun out => (out false).spin == ⟨0,0,3⟩
#guard (AxisJoint.solve? (x :: hinge) bodies).isNone

def release (ticks : Nat) : Option TensorBody := do
  let mut rotor := bodies false
  for _ in [:ticks] do
    rotor ← rotor.advanceRounded? 65536 (1/60) ⟨0,0,0⟩ ⟨0,0,0⟩
  return rotor
#guard (release 60).any fun out =>
  out.momentum == ⟨1,2,3⟩ && out.pose.rotation.q.w.den ≤ 65536
end AssetExamples.Rotor
```

{name Gamelib.Motion.TensorBody}`TensorBody` stores world angular momentum. The off-diagonal entry in {name Gamelib.Motion.InverseTensor}`InverseTensor` couples x and y. A motor row changes the free spin from 12 to 3. Duplicating a row makes the system singular, so {name Gamelib.Motion.AxisJoint.solve?}`AxisJoint.solve?` fails. {name Gamelib.Motion.AxisJoint.solve?_spec}`AxisJoint.solve?_spec` guarantees each requested velocity on success. The solver leaves positions unchanged.

The last check releases the rotor for one second without external forces. Exact rational rotations can develop large denominators. {name Gamelib.Motion.TensorBody.advanceRounded?}`TensorBody.advanceRounded?` rounds unlocked coordinates to multiples of 1/65536 in this example. It rejects zero precision and nonpositive time steps. {name Gamelib.Motion.TensorBody.advanceRounded?_rotation}`TensorBody.advanceRounded?_rotation` bounds each quaternion component error by 1/131072 after scaling the largest absolute component to one. This bound compares one step with its unrounded result. Errors can accumulate across steps.

# Advect dye through a periodic grid
%%%
tag := "assets-advect-dye"
%%%

Give one face of a two-cell grid a speed of one cell per second. Equalizing the flow leaves both faces at half that speed. One second of flow moves half the dye into the neighboring cell.

Import `Gamelib.Presentation.FluidGrid`.

```lean
namespace AssetExamples.Dye
open Gamelib.FluidGrid

def cells : Array Cell := #[{u := 1,dye := 1},{}]
#guard project? 2 1 cells == some #[{u := 1/2,dye := 1},{u := 1/2}]
#guard step? 2 1 1 cells == some #[{u := 1/2,dye := 1/2},{u := 1/2,dye := 1/2}]
#guard (step? 2 1 2 cells).any fun out => total out == 1 && out[1]!.dye == 1
#guard (step? 2 1 3 cells).isNone
#guard !valid 2 1 #[{dye := -1},{dye := 1}] #[{},{}]
end AssetExamples.Dye
```

{name Gamelib.FluidGrid.project?}`FluidGrid.project?` solves for pressure on a small periodic grid. {name Gamelib.FluidGrid.step?}`FluidGrid.step?` transports velocity and dye. {name Gamelib.FluidGrid.valid}`FluidGrid.valid` checks the shape and nonnegative dye of both grids. A three-second step would carry dye across more than one cell, so the step fails. {name Gamelib.FluidGrid.step?_spec}`FluidGrid.step?_spec` guarantees zero net flow in each cell, nonnegative dye and preservation of {name Gamelib.FluidGrid.total}`FluidGrid.total` on success.

# Move dye through a sealed volume
%%%
tag := "assets-voxel-flow"
%%%

A loop in the x-z plane carries dye from the first voxel into the second. Each voxel stores the speeds across its positive x, y and z faces. One cell per tick equals 65,536 speed units. The loop starts at one quarter of that speed. Viscosity reduces the first transfer from 14,336 dye quanta to 12,544.

Import `Gamelib.Presentation.FluidVolume`.

```lean
namespace AssetExamples.VoxelFlow
open Gamelib.FluidVolume

def room : Settings := {width := 2,height := 1,depth := 2}
def loop : Array Voxel :=
  #[{u := 16384,w := -16384,dye := scale},{w := 16384},{u := -16384},{}]
#guard project? room loop == some loop
#guard (step? room loop).any fun a => a[1]!.dye == 14336 && total a == scale
#guard (step? {room with viscosity := 1024} loop).any fun a =>
  a[1]!.dye == 12544 && closed room a
#guard (step? room #[{solid := true,dye := 1},{},{},{}]).isNone
def pulse : Array Voxel := #[{},{},{u := 1},{}]
#guard (project? room pulse).any fun out => closed room out && energy out ≤ energy pulse
end AssetExamples.VoxelFlow
```

{name Gamelib.FluidVolume.project?}`FluidVolume.project?` seals the outer walls and solid voxels. Each pressure sweep visits every voxel. A final pass routes residual flow along a tree in each connected region. If that pass would increase the sum of squared speeds, the solver fits flow around individual squares instead. This can damp larger loops. {name Gamelib.FluidVolume.project?_energy}`FluidVolume.project?_energy` proves that the sum never increases on a successful projection. Pressure is approximate. Increase the sweep count if the final correction exceeds the configured limit.

{name Gamelib.FluidVolume.step?}`FluidVolume.step?` rejects unstable transport and dye inside solids. {name Gamelib.FluidVolume.valid}`FluidVolume.valid` checks the input solid mask and dye before accepting a result. {name Gamelib.FluidVolume.step?_spec}`FluidVolume.step?_spec` guarantees unchanged walls, zero discrete divergence and preservation of {name Gamelib.FluidVolume.total}`FluidVolume.total` on success. A transfer smaller than one dye quantum stays in its source voxel.
