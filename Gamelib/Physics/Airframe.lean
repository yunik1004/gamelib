import Gamelib.Physics.Airframe.Basic
import Gamelib.Physics.Airframe.Air
import Gamelib.Physics.Airframe.Tick
import Gamelib.Physics.Airframe.Numbers
import Gamelib.Physics.Airframe.Panel
import Gamelib.Physics.Airframe.Pilot
import Gamelib.Physics.Airframe.Check

/-! An aircraft that flies as a rigid body in air, over a land, in weather.

* `Airframe` holds the surfaces, engines, wheels and weights of one aircraft. `Layout.build` makes a usual one from its span, area and mass.
* `Weather`, `Field` and `Land` hold the wind by height, gusts, clouds, ice, strips and hills.
* `Flight.step` moves a `State` by one tick. Each surface sees its own flow, so the stall, the spin, the damping and the slow wave of the path come from the forces, and no table holds them.
* `Airframe.stallSpeed`, `climb`, `range`, `startRoll` and others are closed formulas. Compare a flight with them.
* `Gauges.read` gives the needles with their errors, `signs` gives the warnings, and `Assist.apply` takes work from a player.
* `Pilot.fly` flies a whole `Mission` and gives a `Log`.
* `Airframe.refuses`, `orphans`, `grounded` and `Log.blind` look for orders that nobody can fly, aircraft without work and losses without a warning.

Example: `regular.fly {craft,land,weather,load := 80} {from_ := 0,out := 350,goal := 1,into := 100,fuel := 20} 1`.

All numbers are `Float`. The same input gives the same flight on one computer, but another compiler or processor can round in another way, so nothing here is a proof.

Limits: air does not get compressed, so stay below about 150 m/s. The wings do not bend. The wake of the wing reaches the tail as one angle and without a delay. A propeller has no blades, only a
disk with power.
Ice covers all wings equally. There is no cooling, no mixture, no radio and no other traffic. The earth is flat, and the ground is a function of the place. -/
