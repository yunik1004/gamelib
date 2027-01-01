import Gamelib.Simulation.Dominion
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a turn-based strategy game with exploring, settling, research, diplomacy and war. `guardBriefTopics` reads them.
Use `empires` for all such games. Add `houses` if rulers age and inherit, and `parleys` if powers make treaties. -/

namespace Gamelib.DesignDoc.Brief.EmpireTopic

/-- The rules and the balance of a game with a map, towns, research and armies. -/
def empires : List Topic := [
  ⟨"Ground and finds",[``Dominion.Terrain,``Dominion.Resource]⟩, ⟨"Making of the map",[``Dominion.Shape]⟩, ⟨"Fair starts",[]⟩, ⟨"What the fog hides",[``Dominion.View]⟩,
    ⟨"Towns, growth and borders",[``Dominion.TownRules]⟩,
  ⟨"Buildings",[``Dominion.Building]⟩, ⟨"Technologies",[``Dominion.Tech]⟩, ⟨"Troops",[``Dominion.Troop]⟩, ⟨"Movement, supply and fights",[``Dominion.WarRules]⟩, ⟨"Order of a turn",[]⟩,
  ⟨"Ways to win",[``Dominion.Goal]⟩, ⟨"Computer players",[``Dominion.Plan]⟩, ⟨"Difficulty",[``Dominion.Skill]⟩, ⟨"No best plan",[]⟩, ⟨"No best opening",[]⟩, ⟨"Worth of each thing",[]⟩,
    ⟨"Early leader",[]⟩,
  ⟨"Powers that are out",[]⟩, ⟨"Length and decisions",[``Dominion.Tale]⟩]

/-- Add these topics if a family rules each power. -/
def houses : List Topic := [⟨"Rulers and traits",[``Dominion.Trait]⟩, ⟨"Heirs and succession",[``Dominion.CourtRules]⟩, ⟨"Vassals",[]⟩]

/-- Add these topics if powers talk to each other. -/
def parleys : List Topic := [⟨"Opinions and treaties",[``Dominion.ParleyRules]⟩, ⟨"Claims and terms of peace",[]⟩, ⟨"Weariness of war",[]⟩, ⟨"Alliances and wars",[]⟩]

/-- The screens of such a game. -/
def screens : List Topic := [⟨"Map and its layers",[]⟩, ⟨"What needs an order now",[]⟩, ⟨"Forecast of a fight",[]⟩, ⟨"Warning before a rival wins",[]⟩]

end Gamelib.DesignDoc.Brief.EmpireTopic
