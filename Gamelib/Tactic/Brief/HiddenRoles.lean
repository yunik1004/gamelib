import Gamelib.Simulation.Masquerade
import Gamelib.Tactic.Brief.Topic
import Gamelib.Verification.Balance.Audit

/-! Topics for the brief of a game with secret roles and teams. `guardBriefTopics` reads them. The checks play with computer players and structured claims. A person must judge the talk, the tone and the fun. -/

namespace Gamelib.DesignDoc.Brief.HiddenRoleTopic

/-- Topics for all games with secret teams. -/
def tables : List Topic := [
  ⟨"Roles and teams",[``Masquerade.Cast]⟩, ⟨"Cards for each table size",[``Masquerade]⟩, ⟨"What each role knows",[]⟩, ⟨"Rounds and their time",[``Masquerade.Phase]⟩, ⟨"Votes and ties",[``Masquerade.VoteRule]⟩,
  ⟨"Ends of the game",[``Masquerade.Goal]⟩, ⟨"Win share of each team",[``Masquerade.Result]⟩, ⟨"Skill",[``Masquerade.Skill]⟩, ⟨"Each role matters",[]⟩, ⟨"Claims and lies",[]⟩, ⟨"First vote",[]⟩,
  ⟨"Time without a turn",[]⟩, ⟨"Tables without hope",[]⟩, ⟨"Length",[]⟩, ⟨"Rules at the table",[]⟩, ⟨"Parameters",[``Lab.Knob]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

/-- Add these topics to `tables` if roles act in secret at night. -/
def nights : List Topic := [⟨"Order of the night",[``Masquerade.NightRule]⟩]

/-- Add these topics to `tables` if teams go on missions or an elected pair decides. -/
def missions : List Topic := [⟨"Teams and secret cards",[``Masquerade.MissionRule]⟩]
def elections : List Topic := [⟨"Elected pair and decrees",[``Masquerade.DecreeRule]⟩]

/-- Add these topics to `tables` if players walk through rooms and work. -/
def crews : List Topic := [⟨"Rooms, work and cooldown",[``Masquerade.CrewRule]⟩,⟨"What a witness knows",[]⟩]

/-- Topics for a duel or a small table with hidden hands, claims and challenges. -/
def bluffs : List Topic := [
  ⟨"Cards and moves",[``Masquerade.Bluff]⟩, ⟨"Claims, stops and challenges",[``Masquerade.Move]⟩, ⟨"Worth of each move",[]⟩, ⟨"Honest play and lies",[``Masquerade.Skill]⟩, ⟨"First turn",[]⟩, ⟨"Length",[]⟩,
  ⟨"Parameters",[``Lab.Knob]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

end Gamelib.DesignDoc.Brief.HiddenRoleTopic
