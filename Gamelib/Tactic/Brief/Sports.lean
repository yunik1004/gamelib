import Gamelib.Simulation.Pitch.League
import Gamelib.Tactic.Brief.Topic
import Gamelib.Verification.Balance.Dial

/-! Topics for the brief of a team sport. `guardBriefTopics` reads them. -/

namespace Gamelib.DesignDoc.Brief.SportTopic

/-- Topics for matches of two sides with one ball. Add `direction`. -/
def matches_ : List Topic := [
  ⟨"Field and goals",[``Pitch.Field,``Pitch.Goal]⟩, ⟨"Ball",[``Pitch.Motion,``Pitch.Kick]⟩, ⟨"Clock and scoring",[``Pitch.Timer]⟩, ⟨"Starts after a stop",[``Pitch.Restart]⟩,
  ⟨"Players and roles",[``Pitch.Pro]⟩, ⟨"Chances of the actions",[``Pitch.Odds]⟩, ⟨"Energy",[``Pitch.Stamina]⟩, ⟨"Tactics and their answers",[``Pitch.Tactic]⟩, ⟨"Skill of the computer",[``Pitch.Wits]⟩,
  ⟨"Scores of a match",[]⟩, ⟨"Causes of scores",[]⟩, ⟨"Weaker team",[]⟩, ⟨"First start",[]⟩, ⟨"Comebacks",[]⟩, ⟨"Length of a match",[``Pitch.Match.Report]⟩,
  ⟨"Reading the match",[]⟩, ⟨"Parameters",[``Lab.Knob]⟩]

/-- Add this topic to `matches_` if players have special actions. -/
def powers : List Topic := [⟨"Powers",[``Pitch.Power]⟩]

/-- Add this topic to `matches_` if bodies push each other. -/
def contact : List Topic := [⟨"Contact and hard hits",[``Pitch.Contact]⟩]

/-- Add this topic to `matches_` if players can stop a hard ball above a net. -/
def blocks : List Topic := [⟨"Blocks at the net",[``Pitch.Block]⟩]

/-- Add these topics to `matches_` if players run clubs. -/
def leagues : List Topic := [⟨"Season",[``Pitch.League]⟩, ⟨"Squads and rest",[]⟩, ⟨"Transfers",[``Pitch.Club]⟩]

end Gamelib.DesignDoc.Brief.SportTopic
