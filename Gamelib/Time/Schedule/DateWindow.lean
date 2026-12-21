import Gamelib.Time.DayGate
import Gamelib.Time.Schedule.Window

/-! Build and query half-open windows in Gregorian minutes.
Use UTC or one fixed offset for all dates. -/

namespace Gamelib.Window

/-- Supply two dates in YYYYMMDD form and minutes since midnight.
Include the start minute and exclude the stop minute. Reject invalid dates,
minutes above 1439, and equal or reversed endpoints. -/
def ofYmd? (startDay startMinute stopDay stopMinute : Nat) : Option Window := do
  let first ← DayGate.minuteYmd? startDay startMinute
  let last ← DayGate.minuteYmd? stopDay stopMinute
  ofBounds? first last

theorem ofYmd?_eq_some (startDay startMinute stopDay stopMinute : Nat) (w : Window) :
    ofYmd? startDay startMinute stopDay stopMinute = some w ↔
      DayGate.minuteYmd? startDay startMinute = some w.start ∧
      DayGate.minuteYmd? stopDay stopMinute = some w.stop := by
  simp [ofYmd?,Option.bind_eq_some_iff,ofBounds?_eq_some]

/-- Query a window in the minute units of `DayGate.minuteYmd?`.
An invalid date or minute gives `none`. A valid time outside the window
gives `some false`. -/
def activeYmd? (w : Window) (day minute : Nat) : Option Bool :=
  (DayGate.minuteYmd? day minute).map w.active

theorem activeYmd?_eq_some_true (w : Window) (day minute : Nat) :
    w.activeYmd? day minute = some true ↔
      ∃ t, DayGate.minuteYmd? day minute = some t ∧ w.start ≤ t ∧ t < w.stop := by
  simp [activeYmd?,Option.map_eq_some_iff,active]

/-- The start minute belongs to the resulting window. The stop minute does not. -/
theorem ofYmd?_endpoints {startDay startMinute stopDay stopMinute : Nat} {w : Window}
    (made : ofYmd? startDay startMinute stopDay stopMinute = some w) :
    w.activeYmd? startDay startMinute = some true ∧
      w.activeYmd? stopDay stopMinute = some false := by
  obtain ⟨first,last⟩ := (ofYmd?_eq_some _ _ _ _ _).mp made
  simp [activeYmd?,first,last,active,w.ordered]

end Gamelib.Window
