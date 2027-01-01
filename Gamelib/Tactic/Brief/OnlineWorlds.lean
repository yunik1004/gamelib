import Gamelib.Simulation.OnlineWorld
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a persistent online world. `guardBriefTopics` reads them. Use `populations` for each world with a market and thousands of players. Add `groups` for battles with roles,
`alone` for a world in which people also
play alone, and `services` for the rules of the server. -/

namespace Gamelib.DesignDoc.Brief.OnlineTopic

/-- The people, the money and the months. -/
def populations : List Topic := [
  ⟨"Kinds of players",[``OnlineWorld.Kind]⟩, ⟨"Goods and crafts",[``OnlineWorld.Good]⟩, ⟨"Ways to earn",[``OnlineWorld.Work]⟩, ⟨"Sources and sinks of money",
    [``Gamelib.OnlineWorld]⟩, ⟨"Market and its fees",[]⟩,
  ⟨"Inflation over months",[``OnlineWorld.State]⟩, ⟨"Goods that lose their worth",[]⟩, ⟨"Best way to earn",[]⟩, ⟨"Programs and sellers of money",[]⟩, ⟨"Late starters",
    []⟩, ⟨"Weeks until the content ends",[``OnlineWorld.Content]⟩,
  ⟨"Limits for a week",[``OnlineWorld.Content]⟩, ⟨"Order of a day",[]⟩]

/-- Add these topics for battles in groups. -/
def groups : List Topic := [
  ⟨"Classes and skills",[``OnlineWorld.Class]⟩, ⟨"Enemies and warnings",[``OnlineWorld.FoeKind]⟩, ⟨"Battles",[``OnlineWorld.Fight]⟩, ⟨"Need for each role",[]⟩,
  ⟨"Worth of each class", []⟩, ⟨"Skill and gear",[``OnlineWorld.Habits]⟩, ⟨"One person for the whole group",[]⟩, ⟨"Waiting time of each role",[]⟩, ⟨"First group battle",[]⟩,
  ⟨"Queues while people level",[]⟩, ⟨"Order of a tick", []⟩, ⟨"Numbers that both parts share",[``OnlineWorld.Odds]⟩]

/-- Add these topics if people also fight, walk and learn alone. -/
def alone : List Topic := [⟨"Hunts of each class alone",[]⟩, ⟨"Skills by level",[]⟩, ⟨"Places and ways",[]⟩]

/-- The service around the world. -/
def services : List Topic := [⟨"Server, delay and lost lines",[]⟩, ⟨"Market screen",[]⟩, ⟨"Group finder",[]⟩, ⟨"Talk and protection of people",[]⟩]

end Gamelib.DesignDoc.Brief.OnlineTopic
