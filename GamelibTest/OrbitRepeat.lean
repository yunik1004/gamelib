import Gamelib.Verification.Orbit

namespace GamelibTest.OrbitRepeat
open Gamelib

/-- A tail of some states and then a ring. -/
def ring (tail size n : Nat) : Except Unit Nat := .ok (if n+1 < tail+size then n+1 else tail)
def same (tail size limit : Nat) : Bool := match Orbit.scan (ring tail size) 0 limit with
  | .cycle i j s => Orbit.firstRepeat? (ring tail size) 0 (3*limit) == some (i,j,s)
  | _ => false
-- Both searches agree on each short shape, also on a state that stays.
#guard (List.range 14).all fun t => (List.range 14).all fun s => same t (s+1) 40
#guard Orbit.firstRepeat? (ring 5 3) 0 100 == some (5,8,5)
#guard Orbit.firstRepeat? (ring 5 3) 0 4 == none
#guard Orbit.firstRepeat? (fun (n : Nat) => if n < 3 then .ok (n+1) else .error ()) 0 50 == none
end GamelibTest.OrbitRepeat
