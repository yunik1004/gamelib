import Gamelib.Time.Schedule.Booking

/-! A set of bookings with the sum of their values. -/

namespace Gamelib.Booking

/-- The chosen bookings. Each one plays for its entire window. -/
structure Schedule (I T : Type) where
  entries : List (Booking I T) := []
  score : Int := 0

variable {I T : Type} (value : Booking I T → Int)

/-- The sum of the values. -/
def total (xs : List (Booking I T)) := (xs.map value).sum

theorem perm_score {xs ys : List (Booking I T)} (h : xs.Perm ys) :
    total value xs = total value ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total] at *; omega
  | swap => simp [total]; omega
  | trans _ _ ih jh => exact ih.trans jh

end Gamelib.Booking
