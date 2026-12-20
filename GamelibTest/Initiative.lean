import Gamelib.Simulation.Initiative

/-! Check phase order, changes to eligibility and terminal states. -/

namespace GamelibTest.Initiative
open Gamelib

private def key (a : Nat) : Initiative :=
  if a == 0 then ⟨0,-5⟩ else ⟨1,if a ≤ 3 then 2 else 1⟩

#guard Initiative.schedule key [4,3,5,2,0,1,4] == [0,3,2,1,4,5,4]

private def spend (committed : Bool) (opening current cost : Nat) :
    Except Nat (Change Nat Nat) :=
  if cost ≤ (if committed then opening else current) then .ok ⟨current-cost,[cost]⟩
  else .error cost

private def run (committed terminal : Bool) (xs : List Nat) :=
  Initiative.resolve (fun _ => key) (fun n => terminal && n == 0) (spend committed) 3 xs

#guard (run false false [2,3,1,1]).signals ==
  [(2,.applied [2]),(3,.canceled 3),(1,.applied [1]),(1,.canceled 1)]
#guard (run true false [2,3]).signals == [(2,.applied [2]),(3,.applied [3])]
#guard (run true true [3,2]).signals == [(3,.applied [3]),(2,.stopped)]
#guard (run true false []).state == 3
#guard (run false false [4,2]).state == 1
#guard (run true true (List.replicate 10000 1)).signals.length == 10000

end GamelibTest.Initiative
