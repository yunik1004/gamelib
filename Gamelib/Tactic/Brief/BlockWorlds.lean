import Gamelib.Simulation.BlockWorld
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a game in a world of blocks. `guardBriefTopics` reads them.
Use `worlds` for all such games. Add `dangers` if creatures and hunger threaten the player, and `flows` for a game with fluids or falling ground. -/

namespace Gamelib.DesignDoc.Brief.BlockTopic

/-- The land, the blocks, the things to make and the goal. -/
def worlds : List Topic := [
  ⟨"Goal of the world",[``Gamelib.BlockWorld]⟩, ⟨"Land and layers",[``BlockWorld.Land]⟩, ⟨"Seeds that can be won",[]⟩, ⟨"Kinds of blocks",[``BlockWorld.Block]⟩, ⟨"Digging and tools",
    [``BlockWorld.Item]⟩,
  ⟨"Recipes and stations",[``BlockWorld.Craft]⟩, ⟨"Worth of each tool",[]⟩, ⟨"Goods for nothing",[]⟩, ⟨"Reach of the body",[``BlockWorld.Rules]⟩, ⟨"Books of goods and blocks",[``BlockWorld.Report]⟩,
  ⟨"Way to the goal",[``BlockWorld.Report]⟩, ⟨"Players and difficulty",[``BlockWorld.Skill]⟩, ⟨"Length of a world",[]⟩]

/-- Add these topics if the world can hurt the player. -/
def dangers : List Topic := [
  ⟨"Creatures",[``BlockWorld.Creature]⟩, ⟨"Light, day and night",[]⟩, ⟨"Food and health",[``BlockWorld.Rules]⟩, ⟨"Safe places",[]⟩, ⟨"Defeat and return",[``BlockWorld.Rules]⟩, ⟨"Causes of defeat",
    [``BlockWorld.Report]⟩]

/-- Add these topics if blocks fall or flow. -/
def flows : List Topic := [⟨"Falling ground",[``BlockWorld.Block]⟩, ⟨"Fluids",[``BlockWorld.Block]⟩]

/-- The screens and the hands of such a game. -/
def screens : List Topic := [⟨"Bag and recipes on the screen",[]⟩, ⟨"Choice of a block",[]⟩, ⟨"View under the ground",[]⟩]

end Gamelib.DesignDoc.Brief.BlockTopic
