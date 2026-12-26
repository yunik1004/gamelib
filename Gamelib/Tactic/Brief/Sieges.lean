import Gamelib.Interaction.Menu
import Gamelib.Simulation.Siege.Site
import Gamelib.Tactic.Brief.Topic
import Gamelib.Verification.Balance.Audit
import Gamelib.Verification.Balance.Career

/-! Topics for the brief of a tower defense. `guardBriefTopics` reads them. -/

namespace Gamelib.DesignDoc.Brief.MapTopic

/-- Topics for towers against waves of enemies. Add `direction`. -/
def sieges : List Topic := [
  ⟨"Enemies and towers",[``Siege.Foe,``Siege.Tower]⟩, ⟨"Ways and places",[``Siege.Site]⟩, ⟨"Range over the ways",[]⟩, ⟨"Upgrades",[]⟩, ⟨"Waves",[``Siege.Field]⟩, ⟨"New enemies and their answers",[]⟩,
  ⟨"Money",[]⟩, ⟨"Win rate of a new player",[``Siege.Report]⟩, ⟨"Careless player",[]⟩, ⟨"One tower alone",[]⟩, ⟨"Different winning plans",[]⟩, ⟨"Skills and early calls",[``Siege.Skill]⟩, ⟨"Difficulty steps",[]⟩,
  ⟨"Pause and double speed",[``Siege.Run]⟩, ⟨"Building on the screen",[``Menu.Ring]⟩, ⟨"Reading enemies",[``Menu.Device]⟩, ⟨"Leaks that players notice",[]⟩, ⟨"Session length",[``Siege.Report]⟩,
  ⟨"Parameters",[``Lab.Knob]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

/-- Add this topic to `sieges` if walls change the way of the enemies. -/
def mazes : List Topic := [⟨"Walls and closed ways",[``Siege.Maze]⟩]

/-- Add this topic to `sieges` if stars or gifts connect several maps. -/
def campaigns : List Topic := [⟨"Stars and gifts",[``Career.Shop]⟩]

end Gamelib.DesignDoc.Brief.MapTopic
