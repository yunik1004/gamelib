import Gamelib.Space.Continent
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a game in a large open world. `guardBriefTopics` reads them.
Use `worlds` for all such games. Add `growth` if the player gets stronger, `gear` if things open the land, and `memory` for a game that loads the land in parts. `MapTopic.openWorld` is for a small
world of linked places. -/

namespace Gamelib.DesignDoc.Brief.ContinentTopic

/-- The land, the places, the ways and the travellers. -/
def worlds : List Topic := [
  ⟨"Shape of the land",[``Continent.Land,``Continent.Form]⟩, ⟨"Ground and water",[``Continent.Cover]⟩, ⟨"Roads",[``Continent.Road]⟩, ⟨"Regions",[``Continent.Region]⟩, ⟨"Places",[``Continent.Place]⟩,
  ⟨"Rules for small finds",[``Continent.Rule]⟩, ⟨"Travel",[``Continent.Mover]⟩, ⟨"Main story",[``Continent.Quest]⟩, ⟨"Side quests",[``Continent.Quest]⟩, ⟨"Order of the regions",
    [``Continent.World.Round]⟩,
  ⟨"Places out of reach",[``Continent.World.Round]⟩, ⟨"Ways back",[]⟩, ⟨"Empty land and crowds",[]⟩, ⟨"Landmarks and the next goal",[]⟩, ⟨"Detours",[``Continent.Atlas]⟩, ⟨"Kinds of travellers",
    [``Continent.Traveller]⟩,
  ⟨"Length of the journey",[``Continent.Walker]⟩, ⟨"Detailed maps",[``Continent.Detail]⟩]

/-- Add these topics if the player grows. -/
def growth : List Topic := [⟨"Levels and danger",[]⟩, ⟨"Rewards for each hour",[]⟩, ⟨"Fights",[]⟩, ⟨"Prices",[]⟩, ⟨"Difficulty",[]⟩]

/-- Add these topics if some gear or fact opens land or places. -/
def gear : List Topic := [⟨"Gear and what it opens",[``Continent.Mover]⟩, ⟨"Closed zones",[``Continent.Zone]⟩]

/-- Add this topic if the game loads the land while the player travels. -/
def memory : List Topic := [⟨"Loading and memory",[``Continent.Stream]⟩]

end Gamelib.DesignDoc.Brief.ContinentTopic
