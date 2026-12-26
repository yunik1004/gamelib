import Gamelib.Interaction.Tracking
import Gamelib.Simulation.CaseFile
import Gamelib.Simulation.Chatter
import Gamelib.Simulation.DayLife
import Gamelib.Space.Placement
import Gamelib.Tactic.Brief.Maps

/-! Topics for the brief of a farm game, a village life game or another game that goes through days and seasons. `guardBriefMap` reads them like the topics of a map. `people` and `collection` name no farm,
so a school, an inn or a camp can use them too. -/

namespace Gamelib.DesignDoc.Brief.VillageTopic

/-- Topics for a calendar with work on each day. -/
def days : List MapTopic := [⟨"Calendar and weather",[``Almanac]⟩, ⟨"Length of a day",[]⟩, ⟨"Energy and work of a day",[``DayLife]⟩, ⟨"Crops and animals",[``Grower]⟩, ⟨"Last day for a seed",[]⟩, ⟨"No best choice",[]⟩,
  ⟨"Tools and payback",[]⟩, ⟨"Money through the year",[]⟩, ⟨"No way to get stuck",[]⟩]

/-- Topics for people with habits. -/
def people : List MapTopic := [⟨"Timetable of people",[``CaseFile]⟩, ⟨"Open hours",[``Almanac.When]⟩, ⟨"Friendship and gifts",[``Bond]⟩, ⟨"Lines of talk",[``Chatter]⟩, ⟨"Festivals",[]⟩]

/-- Topics for a long collection of dated things. -/
def collection : List MapTopic := [⟨"Sources and earliest days",[``Almanac.Source]⟩, ⟨"Missed things come back",[]⟩, ⟨"Pace of new things",[]⟩]

/-- Topics for a house or a yard that the player arranges. -/
def home : List MapTopic := [⟨"Furniture and buildings",[``Placement.Rules]⟩, ⟨"Free way to each piece",[]⟩]

/-- Add this topic for a fishing game or another game in which the player keeps a target in a ring. -/
def fishing : List MapTopic := [⟨"Fishing",[``Tracking]⟩, ⟨"Kinds of players",[``Tracking.Hand]⟩]

end Gamelib.DesignDoc.Brief.VillageTopic
