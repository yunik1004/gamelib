import Gamelib.Physics.Chassis.Tire
import Gamelib.Physics.Chassis.Car
import Gamelib.Physics.Chassis.Motion
import Gamelib.Physics.Chassis.Track
import Gamelib.Physics.Chassis.Driver
import Gamelib.Physics.Chassis.Race
import Gamelib.Physics.Chassis.Strategy

/-! Realistic driving and racing: cars on four tires that slip, heat and wear.

* `Compound` is a tire, `Car` a car and `Setup` the sheet of the player. `Car.stopping`, `Car.cornering`, `Car.top`, `Car.dive`, `Car.shift` and `Car.understeer` are closed formulas.
* `Rig.step` moves a car by one step: springs, dampers, roll bars, engine, clutch, gears, differential, brakes, air and the driver aids.
* `Track.of` puts real ground on a course of `Racing.Course`. `Track.pace` estimates a round, and `Track.laps` drives it with a `Driver`.
* `race` drives a whole race with slipstream, passes, contacts, stops, rain, flags and penalties.
* `Book` finds the best plan of tires, and `quick` plays many races from round times.

All numbers of the motion are `Float`, so a result depends on the rounding of the machine. On one machine the same input gives the same result. Steps of 0.01, 0.005 and 0.0025 seconds agree
within a small part of a percent for a full brake.

Limits: a tire has one temperature, no pressure and no camber. The body is stiff, and the road is a line with an offset. The computer drivers follow a plan and learn nothing. -/
