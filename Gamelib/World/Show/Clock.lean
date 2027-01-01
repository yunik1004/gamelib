import Gamelib.World.Show.Watch

/-! Two clocks: the time of the players, which never stops, and the time of the game, which stops in a pause. The world runs on during a pause, so that pages, sounds and the input still work, and
only the bodies stand still.

Rules take their time from `World.pace`, so the mark of `pauses` stops them too. Changes that wait with `later` and rules that do not read the pace go on. -/

namespace Gamelib.World.Show

/-- The game stops while `when` holds for a body with the fact `player`, for example `.order "page" "menu"`. Each thing for which `frozen` holds gets the mark `pace` zero. -/
def pauses (when_ : State) (frozen : State := .no (.stat "timeless")) : Rule Unit := .of "pauses" fun w =>
  if (w.all.any fun (i,t) => (t.fact? "player").isSome && when_.holds w i t) then
    w.all.filterMap fun (i,t) => if frozen.holds w i t then some (.mark {who := i,stat := "pace",times := 0}) else none
  else #[]

/-- A meter `clock` runs by the stat `clock` of its thing in each second of the game: 1 counts up and -1 counts down. It stops with the pace. Cues and rules read it with `passes`, and the event
`empty` ends a countdown. `World.time` is the clock of the players. -/
def clocks : Rule Unit := .each "clocks" (fun t => t.stats.any (·.1 == "clock")) fun w i _ => #[.fill i "clock" (w.stat i "clock"*w.tick*w.pace i)]

end Gamelib.World.Show
