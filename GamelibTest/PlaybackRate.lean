import Gamelib.Time.PlaybackRate
import Gamelib.Time.PausePlan

namespace GamelibTest.PlaybackRate
open Gamelib

-- Count repeats without constructing the emitted list.
private def half : PlaybackRate := .mk 1 2
private def fast : PlaybackRate := .mk 3 2
private def switched := half.clock.change 1 fast

#guard switched.position 1 == 1/2
#guard switched.position 2 == 2
#guard (List.range 6).map switched.due == [0,2,2,3,4,4]
#guard (switched.change 0 half).position (10^12) == 5*10^11
#guard (switched.change 1 half).position 2 == 1
#guard (half.clock.change (10^12+1) fast).due (5*10^11+2) == 10^12+2

end GamelibTest.PlaybackRate
