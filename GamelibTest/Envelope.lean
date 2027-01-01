import Gamelib.Space.Envelope

namespace GamelibTest.Envelope
open Gamelib

/-- Ground below zero between `-10` and `10`, a gap and more ground from `10+gap` on. A tick crosses two units, and a jump starts
with six units per tick. Gravity takes one unit per tick from the speed. -/
def field (gap : Nat) (wall : Int := 0) : Envelope := {
  cell := 4, run := 2, side := 0, rise := 6, fall := 8, gravity := 1, slip := 0, jolt := 0
  free := fun (x,_,z) => -3 ≤ z && z ≤ 8 && -10 ≤ x && x ≤ 60 && !(z < 0 && (x < 10 || 10+gap ≤ x)) && !(x == 5 && z < wall)
  support := fun (x,_,z) => if z == 0 && (x < 10 || 10+gap ≤ x) then some 6 else none }
def far (gap : Nat) (c : Envelope.Cell) : Bool := (10+gap : Int) ≤ c.1 && c.2.2 == 0

-- A jump lasts about 13 ticks, so it crosses about 26 units or seven cells. Rounding adds some cells.
#guard (field 4).survey (0,0,0) (far 4) matches .found _
#guard (field 14).survey (0,0,0) (far 14) == .proved
-- The highest point is 21 units, or six cells.
#guard (field 0 3).survey (0,0,0) (5 < ·.1) matches .found _
#guard (field 0 8).survey (0,0,0) (5 < ·.1) == .proved
-- No movement begins in the air, so the answer cannot be `proved`.
#guard (field 14).survey (0,0,1) (far 14) == .unsupported
#guard (field 14).survey (0,0,1) (fun c => c.1 == 0 && c.2.2 == 0) == .unsupported
-- A small limit gives no answer. Neither does an envelope without gravity.
#guard (field 14).survey (0,0,0) (far 14) 20 == .cutoff
#guard {field 14 with gravity := 0}.survey (0,0,0) (far 14) 2000 != .proved
-- More distance after a landing opens the gap again.
#guard {field 14 with slip := 40,jolt := 4}.survey (0,0,0) (far 14) matches .found _

-- One hit adds to a jump, so it opens a higher wall. Later hits only slow the fall, so a still higher wall stays closed.
def thorns (wall : Int) (blow : Nat) : Envelope := {field 0 wall with danger := fun (x,_,_) => x == 4, blow, fade := 1}
#guard (thorns 8 0).survey (0,0,0) (5 < ·.1) == .proved
#guard {thorns 8 3 with free := fun (x,_,z) => 0 ≤ z && z ≤ 40 && -10 ≤ x && x ≤ 60 && !(x == 5 && z < 8)}.survey (0,0,0) (5 < ·.1) matches .found _
#guard {thorns 8 3 with free := fun (x,_,z) => 0 ≤ z && z ≤ 40 && -10 ≤ x && x ≤ 60 && !(x == 5 && z < 20)}.survey (0,0,0) (5 < ·.1) == .proved
-- `fade` must lie between one and the gravity.
#guard {thorns 8 0 with fade := 0}.survey (0,0,0) (5 < ·.1) != .proved
#guard {thorns 8 0 with fade := 2}.survey (0,0,0) (5 < ·.1) != .proved

/-! ## Steps. Nobody jumps here, and the ground rises by eight units at cell 5. -/
def steps (lift : Nat) : Envelope := {
  cell := 4, run := 2, side := 0, rise := 8, fall := 8, gravity := 1, slip := 0, jolt := 0
  free := fun (x,_,z) => (if x < 5 then 0 else 2) ≤ z && z ≤ 8 && -10 ≤ x && x ≤ 20
  support := fun (x,_,z) => if z == (if x < 5 then 0 else 2) then some 0 else none
  stand := fun (x,_,z) => z == (if x < 5 then 0 else 2), lift }
#guard (steps 8).survey (0,0,0) (5 < ·.1) matches .found _
-- A cell holds four units, so a lift below four units cannot reach two cells up.
#guard (steps 3).survey (0,0,0) (5 < ·.1) == .proved
#guard {steps 8 with stand := fun _ => false}.survey (0,0,0) (5 < ·.1) == .proved
-- The guard of a game lets the body step up, and sends it back from a higher step.
#guard let s := (steps 8).rest (4,0,0) 19 0 0; !s.isEmpty && !((steps 8).track s false 20 0 8).isEmpty && ((steps 8).track s false 20 0 9).isEmpty && ((steps 3).track s false 20 0 8).isEmpty

/-- The answer covers every movement within the limits. -/
theorem nobody_crosses {s : Envelope.State} (h : (field 14).survey (0,0,0) (far 14) = .proved)
    (m : (field 14).Motion (0,0,0) s) : far 14 (s.at_ (field 14)) = false := (field 14).survey_proved h m

/-! ## Height with stamina -/
def rules : Ascent := {ground := 45, wind := 50, climb := 20, hop := 2}
#guard rules.ceiling == 72
example : rules.Motion ⟨67,0,0⟩ := .up (.stand (z := 45) (by decide)) (climb := 20) (hop := 2) (by decide) (by decide)
example {s : Ascent.State} (m : rules.Motion s) : s.z ≤ 72 := rules.below_ceiling m
end GamelibTest.Envelope
