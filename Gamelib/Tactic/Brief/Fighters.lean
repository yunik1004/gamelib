import Gamelib.Interaction.CommandInput
import Gamelib.Simulation.Bout.Combo
import Gamelib.Simulation.Bout.Pilot
import Gamelib.Simulation.Rating
import Gamelib.Simulation.Strategy
import Gamelib.Tactic.Brief.Maps

/-! Topics for the brief of a fighting game between two players. `guardBriefMap` reads them like the topics of a map.
For both sides alike, link `Bout.step_swap` and `Bout.step_mirror`: they prove it for all rules. -/

namespace Gamelib.DesignDoc.Brief.FighterTopic

/-- Topics for each game with two fighters, moves and a stage. -/
def versus : List MapTopic := [
  ⟨"Moves",[``Bout.Profile]⟩, ⟨"Rules",[``Bout.Rules]⟩, ⟨"Frame data",[``Bout.Frame]⟩, ⟨"Unsafe moves",[]⟩, ⟨"Reach",[``Bout.Rules]⟩, ⟨"Combos",[``Bout.Link]⟩,
  ⟨"Endless combos",[]⟩, ⟨"Time for inputs",[``Bout.Link]⟩, ⟨"Edge of the stage",[]⟩, ⟨"Both sides alike",[]⟩, ⟨"Balance of the fighters",[``Bout.Pilot]⟩,
  ⟨"One idea is not enough",[]⟩, ⟨"Length of a round",[]⟩, ⟨"Camera and screen",[]⟩, ⟨"Controls",[]⟩, ⟨"Pictures of the moves",[]⟩, ⟨"Feel of a hit",[]⟩, ⟨"New players",[]⟩]

/-- Add these topics to `versus` if fighters guard, throw and knock each other down. -/
def guards : List MapTopic := [⟨"Guard and throws",[]⟩, ⟨"Wake up",[``Contest]⟩, ⟨"Projectiles and jumps",[]⟩, ⟨"Meter",[]⟩]
/-- Add this topic to `versus` if moves need a row of directions. -/
def commands : List MapTopic := [⟨"Commands",[``CommandInput.Command]⟩]
/-- Add these topics to `versus` for play over a network with a ladder. -/
def ladder : List MapTopic := [⟨"Network",[]⟩, ⟨"Ladder and matches",[``Rating.Rule]⟩, ⟨"Computer rivals",[]⟩]

end Gamelib.DesignDoc.Brief.FighterTopic
