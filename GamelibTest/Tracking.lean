import Gamelib.Interaction.Tracking

namespace GamelibTest.Tracking
open Gamelib Gamelib.Tracking

/-! A radio dial that drifts slowly by small steps, on a line of 200. -/

def dial : Gamelib.Tracking := {size := 200,ring := 12,rise := 1,fall := 1,top := 6,start := 40,goal := 160,gain := 2,loss := 1,most := 600}
def drift : Target := {speed := 2,calm := 30,leap := some 40}
def calm : Hand := {late := 6,slip := 4}
#guard 150 ≤ dial.won drift calm 200
-- A slower and a less steady player wins less often, and a wider ring helps this player.
#guard dial.won drift ⟨40,80,5⟩ + 40 ≤ dial.won drift calm && dial.won drift ⟨40,80,5⟩ + 40 ≤ ({dial with ring := 40} : Gamelib.Tracking).won drift ⟨40,80,5⟩
-- The fastest win needs 60 ticks: (160-40)/2.
#guard (List.range 100).all fun s => let e := dial.play drift calm (.ofSeed s); dial.over e != some true || 60 ≤ e.tick && e.inside ≤ e.tick
#guard (dial.play ⟨0,1000000,some 0⟩ ⟨0,0,5⟩ (.ofSeed 0)).tick == 60

-- A ring of the whole line always wins. A target that jumps over the line beats a ring of one point.
#guard ({dial with ring := 200} : Gamelib.Tracking).won drift ⟨60,100,5⟩ 50 == 50
#guard ({dial with ring := 0} : Gamelib.Tracking).won ⟨200,2,none⟩ calm 50 == 0
-- The time limit loses, even with a meter above zero.
#guard dial.over {target := 0,aim := 0,at_ := 0,meter := 40,tick := 600} == some false && dial.over {target := 0,aim := 0,at_ := 0,meter := 160,tick := 600} == some true
#guard dial.over (dial.begin_ 900) == none && (dial.begin_ 900).target == 200
-- The ring stops at the lower end and loses its speed.
#guard (dial.press false {target := 0,aim := 0,at_ := 2,speed := -6,meter := 40}) == {target := 0,aim := 0,at_ := 0,speed := 0,meter := 42,tick := 1,inside := 1}
-- Any other player of `Lab.Player` plays the same game: one who never holds the button wins less than half as often.
#guard 2*(Lab.Tally.of ((dial.arena drift).solo (.rule "never" fun _ => some false) 200)).won < dial.won drift calm 200
end GamelibTest.Tracking
