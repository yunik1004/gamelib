import Gamelib.Interaction.LaneChart
import Gamelib.Tactic.Brief.Topic
import Gamelib.Verification.Balance.Timed

/-! Topics for the brief of a music game. `guardBriefTopics` reads them. A music game needs no map, so these lists have a file of their own. -/

namespace Gamelib.DesignDoc.Brief.RhythmTopic

/-- Topics for songs with notes that come down in lanes. -/
def lanes : List Topic := [
  ⟨"Charts",[``LaneChart.Chart]⟩, ⟨"Notes and music",[``LaneChart.Song]⟩, ⟨"Song preview",[]⟩, ⟨"Fingers on the screen",[``LaneChart.Hands]⟩, ⟨"Hardest second",[]⟩, ⟨"Notes under a hand",[]⟩,
  ⟨"Levels",[``LaneChart.Scale]⟩, ⟨"Lessons in order",[]⟩, ⟨"Learning curve",[``LaneChart.Player]⟩, ⟨"Judgment and devices",[``LaneChart.Rig]⟩, ⟨"Life bar",[``LaneChart.Rules]⟩,
  ⟨"Note speed and other settings",[]⟩, ⟨"Flashes",[]⟩]

/-- Add these topics to `lanes` if cards or items change the score. -/
def cards : List Topic := [⟨"Teams and skills",[``LaneChart.Card]⟩, ⟨"Skill of the player against cards",[]⟩, ⟨"Score ranks",[]⟩, ⟨"Card draw",[``Lab.Banner]⟩, ⟨"Event rewards",[``Lab.Prize]⟩]

/-- Add this topic to `lanes` if several people play one show. -/
def groups : List Topic := [⟨"Shows with others",[``LaneChart.Absence]⟩]

end Gamelib.DesignDoc.Brief.RhythmTopic
