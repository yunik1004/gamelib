import Gamelib.Space.Sectors.Fight.Parts
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a shooter in which one hero fights through levels full of enemies. A brief can spread over several files.
Use `fights` for the rules, `tactics` for a game with cover, magazines and powers, `levels` for the maps and `screens` for everything that the player sees and hears.
Use `teams` for two crews who fight for a goal, and `lastSquad` for many squads of whom one stays. -/

namespace Gamelib.DesignDoc.Brief.ShooterTopic

/-- The rules of the fight. -/
def fights : List Topic := [
  ⟨"Movement",[]⟩, ⟨"Weapons",[]⟩, ⟨"Ammunition",[]⟩, ⟨"Enemies",[]⟩, ⟨"Behavior of the enemies",[]⟩, ⟨"Shots that miss",[]⟩,
  ⟨"Pickups",[]⟩, ⟨"Armor",[]⟩, ⟨"Dangerous floors",[]⟩, ⟨"Doors and lifts",[]⟩, ⟨"Difficulty",[]⟩, ⟨"Death",[]⟩]

/-- Add these topics if the hero reloads behind cover and has powers with a cooldown. -/
def tactics : List Topic := [
  ⟨"Cover",[``Sectors.Fight.Stage]⟩, ⟨"Magazines",[``Sectors.Fight.Gun]⟩, ⟨"Powers",[``Sectors.Fight.Power]⟩, ⟨"Layers",[``Sectors.Fight.Layer]⟩, ⟨"Effects",[``Sectors.Fight.Effect]⟩]

/-- The levels. Add `MapTopic.direction` for the flow of play. -/
def levels : List Topic := [
  ⟨"Rooms",[``Sectors]⟩, ⟨"Keys and dead ends",[``Sectors,``AreaMap]⟩, ⟨"Encounters",[]⟩, ⟨"Supplies",[]⟩, ⟨"Secrets",[]⟩, ⟨"Par time",[]⟩, ⟨"New things in order",[]⟩]

/-- The screens, the sound and the pictures. -/
def screens : List Topic := [
  ⟨"Status bar",[]⟩, ⟨"Automap",[]⟩, ⟨"Menus",[]⟩, ⟨"End of a level",[]⟩, ⟨"Controls",[]⟩, ⟨"Sound",[]⟩, ⟨"Music",[]⟩, ⟨"Animation",[]⟩, ⟨"Light and color",[]⟩, ⟨"List of assets",[]⟩]

/-- A match of two crews. -/
def teams : List Topic := [
  ⟨"Guns and distances",[``Sectors.Fight.Gun]⟩, ⟨"Heroes and roles",[``Sectors.Fight.Pack]⟩, ⟨"Powers",[``Sectors.Fight.Power]⟩, ⟨"Healing",[]⟩, ⟨"Upper floors and jumps",[``Sectors.Fight.Air]⟩, ⟨"Water, ladders and cables",[``Sectors.Rope,``Sectors.Fight.Swim]⟩, ⟨"Goals of a match",[``Sectors.Fight.Goal]⟩, ⟨"Maps",[``Sectors]⟩, ⟨"Return after a fall",[]⟩,
  ⟨"Fair sides",[]⟩, ⟨"Worth of each hero",[]⟩, ⟨"Worth of each power",[]⟩, ⟨"Different winning crews",[]⟩, ⟨"Skill",[``Sectors.Fight.Player]⟩, ⟨"Length of a match",[]⟩, ⟨"What the player sees",[]⟩, ⟨"Parameters",[]⟩]

/-- A match of many squads on a level that gets smaller. -/
def lastSquad : List Topic := [
  ⟨"Guns and distances",[``Sectors.Fight.Gun]⟩, ⟨"Heroes and powers",[``Sectors.Fight.Power]⟩, ⟨"Level",[``Sectors]⟩, ⟨"Upper floors and jumps",[``Sectors.Fight.Air]⟩, ⟨"Water, ladders and cables",[``Sectors.Rope,``Sectors.Fight.Swim]⟩, ⟨"Landing",[``Sectors.Fight.Flight]⟩, ⟨"Things to drive",[``Sectors.Fight.Ride]⟩, ⟨"Things on the ground",[``Sectors.Fight.Drop]⟩, ⟨"Bag",[]⟩, ⟨"Ring",[``Sectors.Fight.Ring]⟩,
  ⟨"Down and help",[``Sectors.Fight.Down]⟩, ⟨"Return of dead friends",[]⟩, ⟨"Survivors over time",[]⟩, ⟨"Fair landings",[]⟩, ⟨"Worth of each gun",[]⟩, ⟨"Worth of each hero",[]⟩, ⟨"Skill",[``Sectors.Fight.Player]⟩,
  ⟨"Length of a match",[]⟩, ⟨"What the player sees",[]⟩, ⟨"Parameters",[]⟩]

end Gamelib.DesignDoc.Brief.ShooterTopic
