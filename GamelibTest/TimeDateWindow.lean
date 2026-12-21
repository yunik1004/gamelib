import Gamelib.Time.Schedule.DateWindow

/-! Check minute windows across day, year and leap-day boundaries. -/

namespace GamelibTest.TimeDateWindow
open Gamelib

private def leap := Window.ofYmd? 20240228 1439 20240301 0
private def active (day minute : Nat) := leap.bind (·.activeYmd? day minute)

#guard active 20240228 1438 == some false
#guard active 20240228 1439 == some true
#guard active 20240229 0 == some true
#guard active 20240229 1439 == some true
#guard active 20240301 0 == some false
#guard active 20240301 1 == some false
#guard active 20230229 0 == none
#guard active 20240229 1440 == none
#guard leap.map (fun w => w.stop - w.start) == some 1441

#guard Window.ofYmd? 10101 0 10101 1 == some (Window.mk 1440 1441)
#guard Window.ofYmd? 101 0 10101 0 == none
#guard Window.ofYmd? 19000229 0 19000301 0 == none
#guard Window.ofYmd? 19000228 0 19000229 0 == none
#guard (Window.ofYmd? 20000229 0 20000301 0).isSome
#guard Window.ofYmd? 20250101 1440 20250103 0 == none
#guard Window.ofYmd? 20250101 0 20250103 1440 == none
#guard Window.ofYmd? 20250101 5 20250101 5 == none
#guard Window.ofYmd? 20250101 6 20250101 5 == none
#guard Window.ofYmd? 20250102 0 20250101 1439 == none

private def lastMinute := Window.ofYmd? 20251231 1439 20260101 0
private def firstMinute := Window.ofYmd? 20260101 0 20260101 1

#guard lastMinute.any fun a => firstMinute.any fun b =>
  a.stop == a.start + 1 && b.start == a.stop && !a.overlap b &&
    a.activeYmd? 20260101 0 == some false && b.activeYmd? 20260101 0 == some true

example {s m t n : Nat} {w : Window} (ok : Window.ofYmd? s m t n = some w) :
    w.activeYmd? s m = some true ∧ w.activeYmd? t n = some false :=
  Window.ofYmd?_endpoints ok

example {s m t n : Nat} {w : Window} (ok : Window.ofYmd? s m t n = some w) :
    DayGate.minuteYmd? s m = some w.start ∧ DayGate.minuteYmd? t n = some w.stop :=
  (Window.ofYmd?_eq_some _ _ _ _ _).mp ok

example (w : Window) (d m : Nat) (ok : w.activeYmd? d m = some true) :
    ∃ t, DayGate.minuteYmd? d m = some t ∧ w.start ≤ t ∧ t < w.stop :=
  (Window.activeYmd?_eq_some_true w d m).mp ok

end GamelibTest.TimeDateWindow
