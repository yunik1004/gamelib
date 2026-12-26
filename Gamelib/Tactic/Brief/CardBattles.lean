import Gamelib.Simulation.ClockDuel
import Gamelib.Simulation.RangeDuel
import Gamelib.Simulation.Showdown
import Gamelib.Tactic.Brief.Maps

/-! Topics for the brief of a card battle between two players in which luck with known chances matters. `guardBriefMap` reads them like the topics of a map. -/

namespace Gamelib.DesignDoc.Brief.MapTopic

/-- Topics for a battle of teams with action cards, a distance and dice. `RangeDuel` plays it, `Pool` and `Deck.Mix` give the exact chances, and `Showdown` solves small hidden choices. -/
def diceBattle : List MapTopic := [
  ⟨"Cards and characters",[``RangeDuel.Rules]⟩, ⟨"Dice",[``Distribution]⟩, ⟨"Skill chances",[``RangeDuel.Skill]⟩, ⟨"Exact numbers and simulation",[``Lab.Forecast]⟩,
  ⟨"Distances",[``RangeDuel.Range]⟩, ⟨"Hidden choices",[``Showdown,``Contest]⟩, ⟨"Matchups",[``RangeDuel.Fighter]⟩, ⟨"Teams",[``RangeDuel.Team]⟩, ⟨"Luck and skill",[``RangeDuel.Pilot]⟩,
  ⟨"Course of a battle",[``RangeDuel.Record]⟩, ⟨"Stalling",[``RangeDuel.Pilot]⟩, ⟨"Levels and rare versions",[``RangeDuel.Fighter]⟩, ⟨"Dead and forced cards",[]⟩, ⟨"First move",[]⟩,
  ⟨"Battle length",[]⟩, ⟨"Parameters",[``Lab.Knob]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

/-- Topics for a battle of two decks in which damage comes from the top of the deck and a climax card cancels it. `ClockDuel` plays it, and `Reveal` gives the exact chances. -/
def clockBattle : List MapTopic := [
  ⟨"Cards and decks",[``ClockDuel.Rules]⟩, ⟨"Chance to cancel",[``Reveal.Pile]⟩, ⟨"Exact numbers and simulation",[``Lab.Forecast]⟩, ⟨"Damage race",[]⟩, ⟨"Number of climax cards",[]⟩,
  ⟨"Stuck hands",[]⟩, ⟨"New deck",[]⟩, ⟨"Matchups",[``ClockDuel.Deck]⟩, ⟨"Combinations",[]⟩, ⟨"Dead and forced cards",[]⟩, ⟨"Luck and skill",[``ClockDuel.Pilot]⟩,
  ⟨"Course of a battle",[``ClockDuel.Record]⟩, ⟨"First move",[]⟩, ⟨"Battle length",[]⟩, ⟨"Parameters",[``Lab.Knob]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

end Gamelib.DesignDoc.Brief.MapTopic
