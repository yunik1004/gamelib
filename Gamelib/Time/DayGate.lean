import Std.Time.Date.PlainDate

/-! Compare Gregorian dates and times. Store one result for a later calendar day.
Supply local day numbers for the gate.
The caller selects the calendar and saves each state with its effects. -/

namespace Gamelib

/-- A pending item contains its lock day and payload. A new campaign has
no previous delivery. Use the same day numbering across sessions. -/
structure DayGate (A : Type) where
  latest : Nat
  last : Option Nat := none
  pending : Option (Nat × A) := none
  deriving Repr, DecidableEq, Inhabited

namespace DayGate

/-- Convert a local Gregorian date to a day number. Day 1 is January 1 of
year 1. Reject year zero and invalid dates. Do not clamp the day or month. -/
def ordinal? (year month day : Nat) : Option Nat := do
  guard (year > 0)
  if hm : month ≥ 1 ∧ month ≤ 12 then
    if hd : day ≥ 1 ∧ day ≤ 31 then
      let date ← Std.Time.PlainDate.ofYearMonthDay? (.ofNat year) (.ofNat month hm) (.ofNat day hd)
      return (date.toEpochDay.toInt + 719163).toNat
    else none
  else none

/-- Read a local Gregorian date encoded as `year * 10000 + month * 100 + day`.
Use the last two digits for the day and the preceding two for the month.
Return the same day number as `ordinal?`, or `none` for an invalid date. -/
def ordinalYmd? (stamp : Nat) : Option Nat :=
  ordinal? (stamp / 10000) (stamp / 100 % 100) (stamp % 100)

theorem ordinalYmd?_encode (year month day : Nat) (hm : month < 100) (hd : day < 100) :
    ordinalYmd? (year * 10000 + month * 100 + day) = ordinal? year month day := by
  unfold ordinalYmd?
  congr 1 <;> omega

/-- Convert a numeric Gregorian date and minutes since midnight to a minute index.
Use UTC or one fixed offset. Each day has 1440 minutes. Midnight on day 1
has index 1440. Reject invalid dates and minutes outside 0 through 1439. -/
def minuteYmd? (stamp minute : Nat) : Option Nat :=
  if minute < 1440 then (ordinalYmd? stamp).map (fun d => d * 1440 + minute)
  else none

theorem minuteYmd?_eq_some_iff {stamp minute tick : Nat} :
    minuteYmd? stamp minute = some tick ↔
      minute < 1440 ∧ ∃ day, ordinalYmd? stamp = some day ∧ day * 1440 + minute = tick := by
  simp [minuteYmd?, Option.map_eq_some_iff]

/-- Compare two valid minute indices by day number first, then by time of day. -/
theorem minuteYmd?_lt_iff {s t m n x y d e : Nat}
    (left : minuteYmd? s m = some x) (right : minuteYmd? t n = some y)
    (start : ordinalYmd? s = some d) (stop : ordinalYmd? t = some e) :
    x < y ↔ d < e ∨ d = e ∧ m < n := by
  obtain ⟨_,a,ha,rfl⟩ := minuteYmd?_eq_some_iff.mp left
  obtain ⟨_,b,hb,rfl⟩ := minuteYmd?_eq_some_iff.mp right
  rw [start] at ha
  rw [stop] at hb
  cases ha
  cases hb
  omega

/-- Convert a local date and minute to a UTC minute index.
Supply the signed offset in minutes east of UTC at that instant.
Subtract the offset from the index returned by `minuteYmd?`.
Reject invalid dates and minutes. Accept any integer offset without a time zone lookup. -/
def utcMinuteYmd? (stamp minute : Nat) (offsetMinutes : Int) : Option Int :=
  (minuteYmd? stamp minute).map (fun (t : Nat) => (t : Int) - offsetMinutes)

theorem utcMinuteYmd?_eq_some_iff {stamp minute : Nat} {offsetMinutes tick : Int} :
    utcMinuteYmd? stamp minute offsetMinutes = some tick ↔
      ∃ localTick, minuteYmd? stamp minute = some localTick ∧
        (localTick : Int) - offsetMinutes = tick :=
  Option.map_eq_some_iff

variable {A : Type} (g : DayGate A)

/-- Check date order on import. Check the payload with the game's own rules. -/
def valid (check : A → Bool := fun _ => true) : Bool :=
  g.last.all (· ≤ g.latest) && g.pending.all fun (d,a) =>
    d ≤ g.latest && g.last.all (· ≤ d) && check a

/-- Close a session. Reject a second lock until the player collects the first.
A close without an item still records the highest day seen. -/
def close? (today : Nat) (item : Option A) : Option (DayGate A) :=
  if g.pending.isSome then none else
    let d := max today g.latest
    some ⟨d,g.last,item.map (d,·)⟩

/-- Open a session. A gap of any length can deliver at most one item.
Commit the new state with the result before you show it. -/
def openDay (today : Nat) : DayGate A × Option A :=
  let d := max today g.latest
  match g.pending with
  | some (locked,a) =>
    if locked < d && g.last.all (· < d) then (⟨d,some d,none⟩,some a)
    else ({g with latest := d},none)
  | none => ({g with latest := d},none)

theorem openDay_latest (today : Nat) :
    (g.openDay today).1.latest = max today g.latest := by
  simp only [openDay]
  split <;> grind

theorem delivered_iff (today : Nat) (a : A) :
    (g.openDay today).2 = some a ↔ ∃ locked, g.pending = some (locked,a) ∧
      locked < max today g.latest ∧ g.last.all (· < max today g.latest) := by
  cases h : g.pending with
  | none => simp [openDay,h]
  | some pair =>
    obtain ⟨d,b⟩ := pair
    simp only [openDay,h]
    split <;> simp_all <;> grind

/-- A retry on the same day cannot create a second result. -/
theorem openDay_repeat (today : Nat) :
    (g.openDay today).1.openDay today = ((g.openDay today).1,none) := by
  have mx : max today (max today g.latest) = max today g.latest := by omega
  cases h : g.pending with
  | none => simp [openDay,h,mx]
  | some pair =>
    obtain ⟨d,a⟩ := pair
    by_cases ok : d < max today g.latest ∧ g.last.all (· < max today g.latest)
    · simp [openDay,h,ok,mx]
    · simp [openDay,h,ok,mx]

theorem openDay_consumes {today : Nat} {a : A} (h : (g.openDay today).2 = some a)
    (later : Nat) : ((g.openDay today).1.openDay later).2 = none := by
  unfold openDay at h ⊢
  split at h <;> simp_all
  split at h <;> simp_all

/-- A valid lock needs a date past both the closing day and the previous
maximum. A clock rollback cannot shorten this wait. -/
theorem close_open_iff {today : Nat} {a : A} {next : DayGate A}
    (ok : g.valid) (closed : g.close? today (some a) = some next) (later : Nat) :
    (next.openDay later).2 = some a ↔ max today g.latest < later := by
  rw [delivered_iff]
  simp [close?] at closed
  obtain ⟨_,rfl⟩ := closed
  cases h : g.last with
  | none => simp; omega
  | some d =>
    simp [valid,h] at ok
    simp
    omega

theorem openDay_valid {check : A → Bool} (ok : g.valid check) (today : Nat) :
    (g.openDay today).1.valid check := by
  cases g with
  | mk latest last pending =>
    cases last <;> cases pending <;> simp [valid,openDay] at * <;> grind

end DayGate
end Gamelib
