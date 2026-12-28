import Gamelib.Simulation.PartyBattle
import Gamelib.Tactic.Brief.Topic
import Gamelib.Verification.Balance.Audit

/-! Topics for the brief of a turn-based role-playing game whose battles have a menu and no board. `guardBriefTopics` reads them. -/

namespace Gamelib.DesignDoc.Brief.PartyTopic

/-- One battle: the rules, the content and the numbers that a designer must know. -/
def battles : List Topic := [
  ⟨"Values and damage",[``PartyBattle.Rules]⟩, ⟨"Order of the turns",[``PartyBattle.Rules]⟩, ⟨"Elements and weaknesses",[]⟩, ⟨"Skills and costs",[``PartyBattle.Skill,``PartyBattle.Rules]⟩, ⟨"States",[``PartyBattle.State]⟩,
  ⟨"Enemies and their habits",[``PartyBattle.Kind]⟩, ⟨"What the player sees",[]⟩, ⟨"Difficulty",[``PartyBattle.Brain]⟩, ⟨"Worth of each skill",[]⟩, ⟨"No best button",[]⟩, ⟨"Length of a battle",[]⟩,
  ⟨"Parameters",[``Lab.Knob]⟩]
/-- Add these topics if one party goes through several battles. -/
def dungeons : List Topic := [⟨"Party",[``PartyBattle.Kind]⟩, ⟨"Series of battles",[``PartyBattle.Journey]⟩, ⟨"Resources between battles",[]⟩, ⟨"Growth",[]⟩, ⟨"Items",[]⟩, ⟨"Boss",[``PartyBattle.Phase,``PartyBattle.Kind]⟩, ⟨"Defeat",[``PartyBattle.Journey]⟩]
/-- Add these topics for duels of creatures with a bench. -/
def duels : List Topic := [⟨"Kinds of creatures",[``PartyBattle.Kind]⟩, ⟨"Change of places",[]⟩, ⟨"Orders at the same time",[]⟩, ⟨"Different winning teams",[]⟩]

end Gamelib.DesignDoc.Brief.PartyTopic
