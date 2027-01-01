import Gamelib.Physics.Airframe
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a game in which the player flies an aircraft. `guardBriefTopics` reads them. `Airframe` flies the aircraft.
Use `flights` for all such games. Add `careers` for orders and money, and `cockpits` for the controls and the picture. -/

namespace Gamelib.DesignDoc.Brief.FlightTopic

/-- The aircraft, the air, the land and the skill of the player. -/
def flights : List Topic := [
  ⟨"Aircraft",[``Airframe]⟩, ⟨"Closed formulas",[``Airframe]⟩, ⟨"Stall and spin",[``Airframe.Flight]⟩, ⟨"Engines and fuel",[``Airframe.Motor]⟩, ⟨"Weather",[``Airframe.Weather]⟩,
  ⟨"Dangers",[``Airframe.Weather]⟩,
  ⟨"Land and strips",[``Airframe.Field]⟩, ⟨"Instruments and their errors",[``Airframe.Gauges]⟩, ⟨"Assistance",[``Airframe.Assist]⟩, ⟨"Assistance that flies alone",[]⟩,
  ⟨"Signs before a loss",[``Airframe.Sign]⟩,
  ⟨"Computer pilots",[``Airframe.Pilot]⟩, ⟨"Length of a flight",[]⟩, ⟨"First flight",[]⟩]

/-- Add these topics if the player flies orders and buys aircraft. -/
def careers : List Topic := [
  ⟨"Orders and pay",[]⟩, ⟨"Orders that nobody can fly",[``Airframe]⟩, ⟨"Work for each aircraft",[``Airframe]⟩, ⟨"Fuel reserve and short strips",[``Airframe.Demand]⟩, ⟨"Season and goal",[]⟩,
  ⟨"Things to buy",[]⟩,
  ⟨"Different plans",[]⟩, ⟨"Price of a loss",[]⟩, ⟨"Dead ends",[]⟩, ⟨"Difficulty",[``Airframe.Assist]⟩, ⟨"Parameters",[``Lab.Knob]⟩]

/-- The controls and the picture of a cockpit. -/
def cockpits : List Topic := [⟨"Controls",[]⟩, ⟨"Panel and view",[]⟩, ⟨"Sounds of signs",[]⟩, ⟨"Planning page",[]⟩]

end Gamelib.DesignDoc.Brief.FlightTopic
