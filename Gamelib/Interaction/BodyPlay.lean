import Gamelib.Interaction.BodyPlay.Audit
import Gamelib.Interaction.BodyPlay.Travel

/-! Games in which the player moves the head, the hands and the body in a headset. `Body` holds the measures of a player: height, seat, hands, reach and ranges. A `Chart` says when a hand
strikes, throws or holds, and when the head
goes down or aside. `play` moves a simulated player tick by tick and gives hits, light, tired arms, and touches of a wall. `issues` finds calls that a body cannot do. `journey` compares ways to
move, and `Optics.issues` reads signs.

**What this cannot tell.** A simulation shows that hands can be in time. It does not show that people feel well, that they have fun, that a movement is healthy, or that they understand a call.
All speeds, errors, points of
tiredness and points of discomfort are estimates. The headers of `Basic` and `Travel` name the few numbers that come from research. Test with people of many sizes, seated and standing, and let
them stop at any moment. -/
