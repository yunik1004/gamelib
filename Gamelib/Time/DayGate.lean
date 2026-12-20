import Std.Time.Date.PlainDate

/-! Store one result for a later calendar day. Supply local day numbers.
The caller selects the calendar and saves each state with its effects. -/

namespace Gamelib

/-- A pending item contains its lock day and payload. A new campaign has
no previous delivery. Use the same day numbering across sessions. -/
structure DayGate (A : Type) where
  latest : Nat
  last : Option Nat := none
  pending : Option (Nat × A) := none
  deriving Repr, DecidableEq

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
