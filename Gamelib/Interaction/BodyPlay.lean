import Gamelib.Interaction.BodyPlay.Basic
import Gamelib.Interaction.BodyPlay.Comfort
import Gamelib.Interaction.BodyPlay.Travel

/-! The body of a player with a headset. `Body` holds the measures: height, seat, hands, reach and ranges. `journey` compares ways to move, and `Optics.issues` reads signs. `Comfort.session` follows
the discomfort of a person through a session with breaks. `Comfort.concerns` tells who must stop and when a break is due.
Use `Gamelib.World.Show.Hands` for hands that move in the world, and `Gamelib.World.Show.Chart` to play a chart with such a body.

**Limits.** The numbers do not show that people feel well or that a movement is healthy. All speeds, errors and points of discomfort are estimates. The headers of `Basic`, `Travel` and `Comfort` name
the few numbers that come from research. Test with people of many sizes, seated and standing, and let them stop at any moment. -/
