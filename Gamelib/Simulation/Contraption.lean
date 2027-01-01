import Gamelib.Simulation.Contraption.Players

/-! Games in which the player builds a machine from parts and starts it: carts, gliders, rockets, throwing arms. The machine works, breaks or flies away.

Write a `Shop` with kinds of parts, a `Mission` with a world and a goal, and a `Build`. `Mission.run` starts it and gives a `Report`.
* `Shop.issues`, `Mission.issues` and `Mission.faults` find mistakes before a start, for example an engine that gives more energy than its fuel holds, or two parts in one cell.
* `Bench.search` lets a computer builder change a draft until the mission is won. `Bench.spare` and `Bench.needs` tell which parts a machine needs, `worthless` names the parts that no machine
  needs, and
  `everywhere` shows a machine that wins all missions.
* `Bench.steady` compares two lengths of a tick, `Bench.neighbors` and `Bench.touchy` show how far a small change of a machine or of its plan changes the result, and `Report.gain` finds energy
  from nothing.

The world has two dimensions, seen from the side. The player builds from the side too, one start costs some milliseconds, so a search can try thousands of builds, and the known results for a
beam, a rocket
and an orbit all lie in one plane. A game about a machine that rolls to its side or turns out of the plane needs another solver. `Blockout.Rig` has bodies in space, but its joints do not break
and its
levels do not change. `Motion.TensorBody` is exact, but its numbers grow with each step.

How the engine works:
* All parts that hang together by fixed joints are one rigid body. The load in each fixed joint comes from the forces and the acceleration of all parts, so it does not depend on a stiffness or on
  the length
  of a tick. A joint breaks if its force divided by its limit, plus its bending moment divided by the limit times half of its length, is above one. In each tick one joint of a body can break, the
  one with the greatest load.
* A wheel turns by itself, and its axle is fixed. Hinges and slides connect two bodies, and their pins are solved exactly in each tick.
* The ground is a spring with damping and friction. If a wheel on it swings faster than some ticks, the loads change with the length of the tick. For machines of about 100 kilograms and a tick of
  1/120
  second, a stiffness of 10000 and a damping of 300 gave stable loads, and 40000 with 1000 did not.
* An engine or a motor takes fuel from all tanks that hang on it by joints that no command opens. So each stage of a rocket burns its own tanks.
* A mission ends early if the cargo lies still for `Mission.still` seconds.
* The force of the air acts on each part. It is the area times the drag number times half of the density times the square of the speed, for both directions of the part. A wing has a large number
  across and a
  small one along, and that gives lift. This force never adds energy.

Limits:
* Bodies of one machine do not touch each other. A falling stage passes through the machine, and an arm passes through its frame.
* No part shields another one from the wind, and a wing does not stall. Its force grows with the angle up to a wind from below.
* A part is rigid and breaks only at its joints. A `bears` limit is an acceleration of the whole part.
* Joints hold pull, push and shear alike, and they do not get tired.
* The ground is a list of edges that never move, or a round world without hills. Nothing on the ground can be pushed or taken.
* A contact changes with the length of the tick, so a hard landing near a limit can break in one version and hold in another. Use `Bench.steady` for each machine that counts.
* The builders change a draft by chance and by simple rules. If they find nothing, a solution can still exist. -/
