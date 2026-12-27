import Gamelib.Space.AreaMap
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a game in which the player catches, raises and trades monsters on a journey. A brief can spread over several files or namespaces.
Use `rules` for the fights and the life of the monsters, `kinds` for the collection, `journey` for the region and the opponents, and `screens` for everything that the player sees and hears. -/

namespace Gamelib.DesignDoc.Brief.MonsterTopic

/-- The rules for one monster and for one fight. -/
def rules : List Topic := [
  ⟨"Elements",[]⟩, ⟨"Damage",[]⟩, ⟨"Turn order and accuracy",[]⟩, ⟨"Status",[]⟩, ⟨"Moves",[]⟩, ⟨"Growth",[]⟩, ⟨"Inborn values",[]⟩,
  ⟨"Catching",[]⟩, ⟨"Friendship",[]⟩, ⟨"Breeding",[]⟩, ⟨"Items",[]⟩]

/-- The monsters that the player can collect. -/
def kinds : List Topic := [
  ⟨"Collection",[]⟩, ⟨"Evolution",[]⟩, ⟨"First monsters",[]⟩, ⟨"Balance of the monsters",[]⟩, ⟨"Wild monsters",[]⟩, ⟨"Roaming monsters",[]⟩]

/-- The way through the region. Add `MapTopic.direction` for the flow of play. -/
def journey : List Topic := [
  ⟨"Region",[``AreaMap]⟩, ⟨"Obstacles and abilities",[``AreaMap]⟩, ⟨"Opponents",[]⟩, ⟨"Leaders",[]⟩, ⟨"Choices of the computer",[]⟩, ⟨"Level curve",[]⟩,
  ⟨"Money and shops",[]⟩, ⟨"Clock and week",[]⟩, ⟨"Story",[]⟩, ⟨"After the main goal",[]⟩]

/-- The screens, the sound, the pictures and the machine. -/
def screens : List Topic := [
  ⟨"Fight screen",[]⟩, ⟨"Menus",[]⟩, ⟨"Text",[]⟩, ⟨"Controls",[]⟩, ⟨"Sound",[]⟩, ⟨"Music",[]⟩, ⟨"Animation",[]⟩, ⟨"Color",[]⟩, ⟨"Save",[]⟩, ⟨"Link play",[]⟩, ⟨"List of assets",[]⟩]

end Gamelib.DesignDoc.Brief.MonsterTopic
