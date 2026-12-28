import Gamelib.Core.Decimal

namespace GamelibTest.Decimal
open Gamelib

private def same (digits : Nat) (small : Bool) (places : Nat) : Bool :=
  (Decimal.read digits small places).toBits == (Float.ofScientific digits small places).toBits

-- The fast way gives the same bits as the usual one for each number with four digits and up to eight places.
#guard (List.range 9).all fun places => (List.range 10000).all fun digits => same digits true places
-- The last numbers of the fast way and the first ones of the usual way.
#guard [3999999999,4000000000,9007199254740993].all fun digits => (List.range 25).all fun places => same digits true places && same digits false places
#guard (List.range 30).all fun places => same 1 true places && same 1 false places && same 7 false places
-- Whole numbers, also negative ones and those above the limit.
#guard ((List.range 10000) ++ [3999999999,4000000000,2^53+1,10^30]).all fun n => n.real.toBits == n.toFloat.toBits && (-(n : Int)).real.toBits == (Float.ofInt (-n)).toBits
#guard (2 : Float).toBits == (Float.ofNat 2).toBits
-- A number in a file with `open Gamelib` uses the fast way.
#guard (0.7 : Float).toBits == (Float.ofScientific 7 true 1).toBits && (1e-6 : Float).toBits == (Float.ofScientific 1 true 6).toBits
end GamelibTest.Decimal
