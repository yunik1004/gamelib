import Gamelib.Simulation.Belts
import Gamelib.Simulation.Expansion
import Gamelib.Space.Deposits
import Gamelib.Tactic.Brief.Maps

/-! Topics for the brief of a factory game, an idle game or another game of growth. `guardBriefMap` reads them like the topics of a map. -/

namespace Gamelib.DesignDoc.Brief.MapTopic

/-- Topics for machines, recipes and belts. Add `growing` for the time from the first machine to the end. -/
def factories : List MapTopic := [
  ⟨"Recipes",[``Recipe]⟩, ⟨"Machines for a goal",[]⟩, ⟨"Loops and by-products",[]⟩, ⟨"Belts and splitters",[``Belts.Part]⟩, ⟨"Calculated and real rate",[]⟩, ⟨"Deadlock",[]⟩, ⟨"Bottleneck",[]⟩,
  ⟨"Placement",[``Placement.Rules]⟩, ⟨"More than one layout",[]⟩, ⟨"Reason of a halt",[``Belts.Halt]⟩, ⟨"Clicks for a layout",[]⟩]

/-- Add this topic to `factories` if machines need power. -/
def electricity : List MapTopic := [⟨"Power and shortage",[``Belts]⟩]

/-- Topics for a game that grows: a factory, a farm or an idle game. -/
def growing : List MapTopic := [
  ⟨"Offers and prices",[``Expansion]⟩, ⟨"Plans of players",[]⟩, ⟨"Longest wait",[]⟩, ⟨"Offers that nobody can reach",[]⟩, ⟨"Way back from nothing",[]⟩, ⟨"After the end",[]⟩]

/-- Add this topic to `factories` or `growing` if the map comes from a seed. -/
def randomLand : List MapTopic := [⟨"Fair random maps",[``Deposit.Land]⟩]

end Gamelib.DesignDoc.Brief.MapTopic
