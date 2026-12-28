import Gamelib.Simulation.Horde
import Gamelib.Tactic.Brief.Topic
import Gamelib.Verification.Balance.Audit

/-! Topics for the brief of an action game seen from above, in which a few heroes fight many enemies and many shots. `guardBriefTopics` reads them. Take `action` and add the lists that fit the game. -/

namespace Gamelib.DesignDoc.Brief.HordeTopic

/-- Topics for each of these games. -/
def action : List Topic := [
  ⟨"Hero and controls",[``Horde.Kit]⟩, ⟨"Weapons",[``Horde.Weapon,``Horde.Upgrade]⟩, ⟨"Enemies",[``Horde.Foe]⟩, ⟨"Schedule of the enemies",[``Horde.Stage,``Horde.Spawn]⟩, ⟨"Mistakes in the data",[``Horde]⟩,
  ⟨"Win rate of each skill",[``Horde.Report]⟩, ⟨"What hurts the player",[``Horde.Report]⟩, ⟨"Length",[]⟩, ⟨"Careless player",[]⟩, ⟨"Reading the screen",[]⟩, ⟨"Difficulty",[]⟩]

/-- Add these topics if the hero grows by upgrades in a run. -/
def runs : List Topic := [
  ⟨"Experience and offers",[``Horde.Rules,``Horde]⟩, ⟨"Upgrades",[``Horde.Upgrade]⟩, ⟨"Different winning builds",[``Horde.Plan]⟩, ⟨"Worth of each upgrade",[]⟩, ⟨"No choice that is always right",[]⟩, ⟨"Growth of the power",[]⟩]

/-- Add these topics if the player reads patterns of shots. -/
def patterns : List Topic := [
  ⟨"Patterns",[``Horde.Pattern]⟩, ⟨"A way through each pattern",[``Horde.Pattern]⟩, ⟨"Hit disk and slow steps",[``Horde.Kit]⟩, ⟨"Bombs and lives",[]⟩, ⟨"Phases of the bosses",[``Horde.Foe]⟩]

/-- Add these topics if the hero fights through rooms. -/
def rooms : List Topic := [⟨"Rooms",[``Horde.Stage]⟩, ⟨"Walls and cover",[]⟩, ⟨"Dash and safe time",[``Horde.Weapon,``Horde.Kit]⟩, ⟨"Rewards of a room",[]⟩]

/-- Add these topics if enemies drop gear. -/
def gear : List Topic := [⟨"Items and affixes",[``Horde.Affix,``Horde.Base]⟩, ⟨"Skills with a price",[``Horde.Weapon]⟩, ⟨"Chance of a good item",[]⟩, ⟨"Gear that changes the build",[]⟩]

/-- Add these topics if several players fight together. -/
def together : List Topic := [⟨"Enemies for more players",[]⟩, ⟨"Help for a player without health",[]⟩, ⟨"Shared rewards",[]⟩]

end Gamelib.DesignDoc.Brief.HordeTopic
