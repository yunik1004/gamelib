import Gamelib.Space.Sectors
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a shooter in which one hero fights through levels full of enemies. A brief can spread over several files.
Use `fights` for the rules, `levels` for the maps and `screens` for everything that the player sees and hears. -/

namespace Gamelib.DesignDoc.Brief.ShooterTopic

/-- The rules of the fight. -/
def fights : List Topic := [
  ⟨"Movement",[]⟩, ⟨"Weapons",[]⟩, ⟨"Ammunition",[]⟩, ⟨"Enemies",[]⟩, ⟨"Behavior of the enemies",[]⟩, ⟨"Shots that miss",[]⟩,
  ⟨"Pickups",[]⟩, ⟨"Armor",[]⟩, ⟨"Dangerous floors",[]⟩, ⟨"Doors and lifts",[]⟩, ⟨"Difficulty",[]⟩, ⟨"Death",[]⟩]

/-- The levels. Add `MapTopic.direction` for the flow of play. -/
def levels : List Topic := [
  ⟨"Rooms",[``Sectors]⟩, ⟨"Keys and dead ends",[``Sectors,``AreaMap]⟩, ⟨"Encounters",[]⟩, ⟨"Supplies",[]⟩, ⟨"Secrets",[]⟩, ⟨"Par time",[]⟩, ⟨"New things in order",[]⟩]

/-- The screens, the sound and the pictures. -/
def screens : List Topic := [
  ⟨"Status bar",[]⟩, ⟨"Automap",[]⟩, ⟨"Menus",[]⟩, ⟨"End of a level",[]⟩, ⟨"Controls",[]⟩, ⟨"Sound",[]⟩, ⟨"Music",[]⟩, ⟨"Animation",[]⟩, ⟨"Light and color",[]⟩, ⟨"List of assets",[]⟩]

end Gamelib.DesignDoc.Brief.ShooterTopic
