import Gamelib.Simulation.Colony
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a management game with people and buildings. `guardBriefTopics` reads them.
Use `colonies` for all such games. Add `towns` for a city, `parks` for a game with guests and money, and `chains` for a game with carried goods. -/

namespace Gamelib.DesignDoc.Brief.ColonyTopic

/-- The rules and the balance of a game with people, needs and buildings. -/
def colonies : List Topic := [
  ⟨"People and traits",[``Colony.People]⟩, ⟨"Needs and moods",[``Colony.Need]⟩, ⟨"Goods and limits",[``Colony.Good]⟩, ⟨"Buildings",[``Colony.Kind]⟩, ⟨"Work and priorities",[]⟩, ⟨"Calendar",[]⟩,
  ⟨"Events",[``Colony.Event]⟩, ⟨"Technologies",[``Colony.Tech]⟩, ⟨"Ground and sites",[``Colony.Site]⟩, ⟨"Start and goal",[``Gamelib.Colony]⟩, ⟨"Difficulty",[``Colony.Report]⟩, ⟨"Different winning plans",[]⟩,
  ⟨"Worth of each building",[]⟩, ⟨"Causes of death",[``Colony.Report]⟩, ⟨"Repair of mistakes",[]⟩, ⟨"Danger until the end",[``Colony.Report]⟩, ⟨"Session length",[]⟩]

/-- Add these topics if households move in and out. -/
def towns : List Topic := [⟨"Homes and moving",[``Colony.Arrival]⟩, ⟨"Services and their reach",[``Colony.Service]⟩, ⟨"Jobs and ways",[]⟩, ⟨"Taxes",[``Colony.Lever]⟩]

/-- Add these topics if guests pay. -/
def parks : List Topic := [⟨"Guests and tastes",[``Colony.People]⟩, ⟨"Prices and queues",[``Colony.Service]⟩, ⟨"Staff and wages",[]⟩, ⟨"Fame",[]⟩, ⟨"Loans and bankruptcy",[]⟩]

/-- Add this topic if porters carry goods. -/
def chains : List Topic := [⟨"Carriers and stores",[``Colony.Good,``Colony.Kind]⟩]

/-- The screens of a management game. -/
def screens : List Topic := [⟨"Warnings",[]⟩, ⟨"Build menu",[]⟩, ⟨"List of people",[]⟩, ⟨"Speed and pause",[]⟩, ⟨"Reasons for a stop",[]⟩]

end Gamelib.DesignDoc.Brief.ColonyTopic
