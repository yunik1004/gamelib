import Gamelib.Space.Continent.Audit
import Gamelib.Space.Continent.Land
import Gamelib.Space.Continent.Sight
import Gamelib.Space.Continent.Travel
import Gamelib.Space.Continent.Walk
import Gamelib.Space.Continent.World

/-! A large open world in meters: land from ridges, rivers and roads, travel with gear, places and quests, views, loading and simulated players.

`Continent.Land` builds a grid of heights from data. `Continent.Travel` finds the quickest ways on foot, by climb, glider, mount and boat. `Continent.World` holds regions, places and quests.
`Continent.Audit` finds places out of reach, places without a way back, empty land, crowds and detours. `Continent.Sight` has lines of sight, the loading of tiles and the link to a detailed
`Blockout`.
`Continent.Walk` sends different kinds of travellers through the whole world.

For one island with solid shapes and a real body, use `World.Map.Run`. For the order of keys and gates alone, use `AreaMap`. -/
