import Gamelib.Simulation.Warfront
import Gamelib.Tactic.Brief.Topic
import Gamelib.Verification.Balance.Audit

/-! Topics for the brief of a real-time battle of armies. `guardBriefTopics` reads them. Take `armies` and add the list of the layer that the game uses. -/

namespace Gamelib.DesignDoc.Brief.WarTopic

/-- Topics for every game with armies in real time. -/
def armies : List Topic := [
  ⟨"Field",[``Warfront.Ground]⟩, ⟨"Units",[``Warfront.Kind]⟩, ⟨"Damage and hides",[``Warfront.Rules]⟩, ⟨"Counters for the same price",[``Warfront.Counters]⟩, ⟨"Powers and moods",[]⟩,
  ⟨"Fair seats",[]⟩, ⟨"Difficulty",[]⟩, ⟨"Length",[``Warfront.Report]⟩, ⟨"First attack",[]⟩, ⟨"Decision and comebacks",[]⟩, ⟨"Reading the battle",[]⟩]

/-- Add these topics if players dig, build and make units. -/
def economies : List Topic := [
  ⟨"Income and workers",[``Warfront.Economy]⟩, ⟨"Buildings, prices and needs",[``Warfront.Trade]⟩, ⟨"Openings",[``Warfront.Realm.Plan]⟩, ⟨"No best opening",[]⟩, ⟨"Factions",[]⟩, ⟨"Use of each unit",[]⟩, ⟨"Scouting",[]⟩, ⟨"New bases",[]⟩]

/-- Add these topics for a shop with rounds. -/
def shops : List Topic := [⟨"Shop, odds and stock",[``Warfront.Shop]⟩, ⟨"Traits",[``Warfront.Trait]⟩, ⟨"Interest and streaks",[]⟩, ⟨"Styles of play",[``Warfront.Shop.Style]⟩, ⟨"Places of pieces",[]⟩]

/-- Add these topics for lanes with a hand of cards. -/
def hands : List Topic := [⟨"Cards and prices",[``Warfront.Cards]⟩, ⟨"Decks against decks",[]⟩, ⟨"Points that nobody uses",[]⟩, ⟨"Use of each card",[]⟩, ⟨"Time limit and draws",[]⟩]

/-- Add these topics for lanes with waves and heroes. -/
def heroes : List Topic := [⟨"Heroes and levels",[``Warfront.Hero]⟩, ⟨"Waves, gold and experience",[``Warfront.Lanes]⟩, ⟨"Items",[]⟩, ⟨"Return after a fall",[]⟩, ⟨"Lead that grows",[]⟩]

end Gamelib.DesignDoc.Brief.WarTopic
