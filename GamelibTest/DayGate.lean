import Gamelib.Time.DayGate

/-! Check a single pending delivery and calendar deadlines across session boundaries. -/

namespace GamelibTest.DayGate
open Gamelib

private def initial : DayGate Nat := {latest := 10}
private def locked : DayGate Nat := ⟨10,none,some (10,7)⟩
private def after : DayGate Nat := ⟨13,some 13,none⟩

#guard initial.valid
#guard initial.close? 9 (some 7) == some locked
#guard initial.close? 13 none == some {initial with latest := 13}
#guard locked.close? 11 (some 3) == none
#guard locked.openDay 9 == (locked,none)
#guard locked.openDay 10 == (locked,none)
#guard locked.openDay 13 == (after,some 7)
#guard after.openDay 99 == ({after with latest := 99},none)
#guard after.openDay 12 == (after,none)
#guard (after.close? 12 (some 9)).any fun g =>
  g.valid && (g.openDay 13).2 == none && (g.openDay 14).2 == some 9
#guard !locked.valid (· < 7)
#guard !({locked with last := some 11}).valid
#guard !({locked with latest := 9}).valid
#guard !({locked with latest := 12,last := some 11}).valid

#guard DayGate.ordinal? 1 1 1 == some 1
#guard DayGate.ordinal? 0 12 31 == none
#guard DayGate.ordinal? 1970 1 1 == some 719163
#guard DayGate.ordinal? 1900 2 29 == none
#guard DayGate.ordinal? 2000 2 29 == some 730179
#guard DayGate.ordinal? 2000 3 1 == some 730180
#guard DayGate.ordinal? 2024 2 30 == none
#guard DayGate.ordinal? 2024 4 31 == none
#guard DayGate.ordinal? 2024 1 0 == none
#guard DayGate.ordinal? 2024 13 1 == none

#guard DayGate.ordinalYmd? 10101 == some 1
#guard DayGate.ordinalYmd? 1231 == none
#guard DayGate.ordinalYmd? 19000229 == none
#guard DayGate.ordinalYmd? 20000229 == some 730179
#guard DayGate.ordinalYmd? 20240230 == none
#guard DayGate.ordinalYmd? 20241301 == none
#guard DayGate.ordinalYmd? 20240100 == none
#guard DayGate.ordinalYmd? 20250101 == (DayGate.ordinalYmd? 20241231).map (· + 1)
#guard DayGate.ordinalYmd? 20240301 == (DayGate.ordinalYmd? 20240228).map (· + 2)

#guard DayGate.minuteYmd? 10101 0 == some 1440
#guard DayGate.minuteYmd? 10101 1439 == some 2879
#guard DayGate.minuteYmd? 10101 1440 == none
#guard DayGate.minuteYmd? 19991231 (10^30) == none
#guard DayGate.minuteYmd? 1231 0 == none
#guard DayGate.minuteYmd? 19000229 1 == none
#guard DayGate.minuteYmd? 20000229 1439 == some (730179 * 1440 + 1439)
#guard DayGate.minuteYmd? 20000301 0 == (DayGate.minuteYmd? 20000229 1439).map (· + 1)
#guard DayGate.minuteYmd? 20000101 0 == (DayGate.minuteYmd? 19991231 1439).map (· + 1)

#guard DayGate.utcMinuteYmd? 10101 0 0 == some 1440
#guard DayGate.utcMinuteYmd? 10101 0 1500 == some (-60)
#guard DayGate.utcMinuteYmd? 20000101 0 60 == DayGate.utcMinuteYmd? 19991231 1380 0
#guard DayGate.utcMinuteYmd? 20000229 1439 (-1) == DayGate.utcMinuteYmd? 20000301 0 0
#guard DayGate.utcMinuteYmd? 19000229 0 (-60) == none
#guard DayGate.utcMinuteYmd? 20240908 1440 60 == none
#guard
  let cutoff := DayGate.utcMinuteYmd? 20240909 180 0
  cutoff.isSome && DayGate.utcMinuteYmd? 20240908 1140 (-480) == cutoff &&
    DayGate.utcMinuteYmd? 20240909 660 480 == cutoff &&
    DayGate.utcMinuteYmd? 20240909 525 345 == cutoff

example {stamp minute t : Nat} (offset : Int) (h : DayGate.minuteYmd? stamp minute = some t) :
    DayGate.utcMinuteYmd? stamp minute offset = some ((t : Int) - offset) :=
  DayGate.utcMinuteYmd?_eq_some_iff.mpr ⟨t, h, rfl⟩

private def beforeNoon (stamp minute : Nat) : Option Bool := do
  let t ← DayGate.minuteYmd? stamp minute
  let cutoff ← DayGate.minuteYmd? 20260716 720
  return decide (t < cutoff)

#guard beforeNoon 20260715 1439 == some true
#guard beforeNoon 20260716 719 == some true
#guard beforeNoon 20260716 720 == some false
#guard beforeNoon 20260717 0 == some false
#guard beforeNoon 20260631 719 == none
#guard beforeNoon 20260715 1440 == none

example {s t m n x y d e : Nat}
    (left : DayGate.minuteYmd? s m = some x) (right : DayGate.minuteYmd? t n = some y)
    (start : DayGate.ordinalYmd? s = some d) (stop : DayGate.ordinalYmd? t = some e)
    (prior : d < e) : x < y :=
  (DayGate.minuteYmd?_lt_iff left right start stop).mpr (.inl prior)

end GamelibTest.DayGate
