import Gamelib.Physics.Chassis
import Gamelib.Simulation.PointMatch
import Gamelib.Tactic.Brief.Topic
import Gamelib.Verification.Balance.Career

/-! Topics for the brief of a realistic racing game on real tires. `guardBriefTopics` reads them. Use `RacingTopic` for arcade races with slides, boosts and items.
Use `driving` for each such game. Add `racing` for races against others, `endurance` for stops, tires and weather, and `career` for a game of many races. -/

namespace Gamelib.DesignDoc.Brief.CircuitTopic

/-- The courses, the cars, the help for the driver and the picture. -/
def driving : List Topic := [
  ⟨"Courses and ground",[``Racing.Course,``Chassis.Land]⟩, ⟨"Cars",[``Chassis.Car]⟩, ⟨"Tires",[``Chassis.Compound]⟩, ⟨"Setup sheet",[``Chassis.Setup]⟩, ⟨"Driver aids",[``Chassis.Aids]⟩,
    ⟨"Controls and devices",[``Chassis.Pedals]⟩,
  ⟨"Cost of a mistake",[]⟩, ⟨"Damage",[]⟩, ⟨"Camera",[]⟩, ⟨"Screens",[]⟩, ⟨"Sound",[]⟩, ⟨"Comfort and access",[]⟩, ⟨"First session",[]⟩]

/-- Add these topics for races against computer drivers. -/
def racing : List Topic := [⟨"Computer drivers",[``Chassis.Driver]⟩, ⟨"Grid and start",[]⟩, ⟨"Passing",[]⟩, ⟨"Flags and penalties",[``Chassis.Rules]⟩, ⟨"Difficulty",[]⟩,
  ⟨"No car that nobody wants",[]⟩, ⟨"No setup that always wins",[]⟩]

/-- Add these topics if the race is long enough for stops. -/
def endurance : List Topic := [⟨"Tire plans",[``Chassis.Book]⟩, ⟨"Pit stops and fuel",[``Chassis.Stop]⟩, ⟨"Rain and drying line",[``Chassis.Rules]⟩]

/-- Add these topics for a season or a career. -/
def career : List Topic := [⟨"Points of a season",[``PointMatch]⟩, ⟨"Money and purchases",[``Career.Shop]⟩, ⟨"Classes and promotion",[]⟩, ⟨"Way back after a bad season",[]⟩]

end Gamelib.DesignDoc.Brief.CircuitTopic
