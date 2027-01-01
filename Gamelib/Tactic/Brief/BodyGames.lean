import Gamelib.Interaction.BodyPlay
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a game that the player plays with the head, the hands and the body in a headset. `guardBriefTopics` reads them.
Use `bodies` for all such games. Add `charts` if calls come in time with music, `worlds` if the player goes through a world, and `tools` if hands hold different things. -/

namespace Gamelib.DesignDoc.Brief.BodyTopic
open BodyPlay

/-- The player, the headset and the room. -/
def bodies : List Topic := [
  ⟨"Bodies and measures",[``Body]⟩, ⟨"Reach and comfortable places",[``Place]⟩, ⟨"Tired arms and rest",[``BodyPlay.Run]⟩, ⟨"Head movements",[]⟩, ⟨"Seated players and players with one hand",
    [``Body]⟩,
  ⟨"Room, walls and other people",[``Room]⟩, ⟨"Lost hands, delay and frame rate",[]⟩, ⟨"Text and things for the eyes",[``Sign]⟩, ⟨"What only people can tell",[]⟩]

/-- Add these topics if the game asks for movements at given times. -/
def charts : List Topic := [
  ⟨"Calls and hits",[``Rules]⟩, ⟨"Charts",[``Chart]⟩, ⟨"Time between two calls",[]⟩, ⟨"Skills and difficulty",[``Skill]⟩, ⟨"Tricks that avoid the movement",[]⟩]

/-- Add these topics if the player moves through a world that is larger than the room. -/
def worlds : List Topic := [⟨"Ways to move and to turn",[``Way]⟩, ⟨"Estimate of discomfort",[``Unease]⟩]

/-- Add this topic if the player chooses what the hands hold. -/
def tools : List Topic := [⟨"Worth of each tool",[``Tool]⟩]

end Gamelib.DesignDoc.Brief.BodyTopic
