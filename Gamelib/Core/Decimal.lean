/-! Read numbers of type `Float` fast. The compiler can place a number such as `0.7` or `2` in a loop. The usual conversion of Lean then works with very large integers each time, also for `n.toFloat`.
The conversions here give the same bits. A decimal number is the quotient of two floats that hold their integers exactly, so the result is the nearest float. The limits are small, because compiled code
reads an integer of more than 32 bits from a text.

Numbers in the source use these conversions in each file of `Gamelib` that imports this module, and in other files after `open Gamelib`. Write `n.real` for `n.toFloat`. -/

namespace Gamelib

/-- The powers of ten below `2^64`. -/
private def ten : Nat → UInt64
  | 0 => 1 | 1 => 10 | 2 => 100 | 3 => 1000 | 4 => 10000 | 5 => 100000 | 6 => 1000000 | 7 => 10000000 | 8 => 100000000 | 9 => 1000000000 | 10 => 10000000000 | 11 => 100000000000 | 12 => 1000000000000
  | 13 => 10000000000000 | 14 => 100000000000000 | 15 => 1000000000000000 | 16 => 10000000000000000 | 17 => 100000000000000000 | _ => 1000000000000000000

/-- `digits` divided by ten to the power `places`, or multiplied by it if `small` is false. -/
@[noinline] def Decimal.read (digits : Nat) (small : Bool) (places : Nat) : Float :=
  if places ≤ 18 && digits < 4000000000 then
    if small then digits.toUInt64.toFloat/(ten places).toFloat
    else if digits = 1 then (ten places).toFloat else Float.ofScientific digits small places
  else Float.ofScientific digits small places

/-- The same value as `Nat.toFloat`. -/
@[noinline] def Decimal.whole (n : @& Nat) : Float := if n < 4000000000 then n.toUInt64.toFloat else Float.ofNat n

/-- The same value as `Nat.toFloat`, but fast. -/
@[inline] def _root_.Nat.real (n : Nat) : Float := Decimal.whole n
/-- The same value as `Float.ofInt`, but fast. -/
@[inline] def _root_.Int.real : Int → Float
  | .ofNat n => Decimal.whole n
  | .negSucc n => -Decimal.whole (n+1)

scoped instance (priority := high) (n : Nat) : OfNat Float n := ⟨Decimal.whole n⟩
scoped instance (priority := high) : OfScientific Float := ⟨Decimal.read⟩

end Gamelib
