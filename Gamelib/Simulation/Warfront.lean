import Gamelib.Simulation.Warfront.Cards
import Gamelib.Simulation.Warfront.Economy
import Gamelib.Simulation.Warfront.Heroes
import Gamelib.Simulation.Warfront.Shop
import Gamelib.Simulation.Warfront.Site

/-! Real-time battles of armies with two or more sides, seen from above. `Warfront.Battle` is the common core. `Economy`, `Shop`, `Cards` and `Heroes` stand on it, and a design imports only the parts that it needs.

All rates belong to the computer players and predict no people. -/
