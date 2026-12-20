import Gamelib.Time.DayGate

/-! Check a single pending delivery across session boundaries. -/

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

end GamelibTest.DayGate
