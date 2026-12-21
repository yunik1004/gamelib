import Gamelib.Time.Pulse.Duration

namespace GamelibTest.PulseDuration
open Gamelib

private def night : Cycle.Pulse := ⟨{first := 22, period := 24}, 8⟩

-- The clock starts at midnight. The first night starts at 22 and ends at 30.
#guard night.activeTicks (Window.mk 0 22) == 0
#guard night.activeTicks (Window.mk 21 23) == 1
#guard night.activeTicks (Window.mk 22 30) == 8
#guard night.activeTicks (Window.mk 30 46) == 0
#guard night.activeTicks (Window.mk 29 47) == 2
#guard night.activeTicks (Window.mk 22 (22 + 24 * 10^15)) == 8 * 10^15

-- Adjacent and overlapping occurrences cover each tick at most once.
#guard {night with width := 0}.activeTicks (Window.mk 0 80) == 0
#guard {night with width := 24}.activeTicks (Window.mk 0 80) == 58
#guard {night with width := 80}.activeTicks (Window.mk 0 80) == 58
#guard ({cycle := {first := 0, period := 1}, width := 2} : Cycle.Pulse).activeTicks
  (Window.mk 0 1) == 1

example (p : Cycle.Pulse) (w : Window) : p.activeTicks w ≤ w.stop - w.start := by
  rw [p.activeTicks_eq_countP]
  simpa using List.countP_le_length (p := p.active) (l := List.range' w.start (w.stop - w.start))

end GamelibTest.PulseDuration
