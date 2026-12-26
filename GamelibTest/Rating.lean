import Gamelib.Simulation.Rating
import Gamelib.Verification.Balance.Stages

/-! Changes of a rating, the time until it settles, and the order after a season. -/

namespace GamelibTest.Rating
open Gamelib Gamelib.Rating Gamelib.Lab

#guard elo 0 == 500 && elo 400 == 909 && elo (-400) == 91 && [100,200,300,800].all fun d => elo d + elo (-d) == 1000
private def r : Rule := {}
#guard r.after 1500 1500 (some true) == (1516,1484) && r.after 1500 1500 none == (1500,1500) && r.after 1900 1500 (some true) == (1903,1497) && r.after 1500 1900 (some true) == (1529,1871)
-- A strong player loses points with a draw.
#guard (r.after 1900 1500 none).1 < 1900

private def quick : Rule := {factor := fun n => if n < 20 then 80 else 24}
private def slow : Rule := {factor := fun _ => 6}
private def time (r : Rule) (first : Nat) : Nat := (quantile 90 ((List.range 200).flatMap fun k => [1100,1900].map fun s => (reached s 100 (r.track 1500 s 300 (first+k))).getD 300)).getD 0
-- Large steps at the start find the place of a new player sooner. Three sets of seeds agree.
#guard [40000,50000,60000].all fun s => time quick s < time r s && time r s < time slow s
#guard settled 1500 50 [1400,1460,1600,1490,1510] == some 3 && settled 1500 50 [1500,1600] == none && settled 1500 50 [1500] == some 0 && reached 1500 50 [1400,1460,1600] == some 1

private def people : Array Int := #[1200,1300,1400,1500,1600,1700,1800,1900]
-- After a season the order fits the strengths, and before the first round it does not.
#guard [1,2,3].all fun s => 9/10 ≤ ordered people (r.season people 200 s) && (r.season people 200 s).foldl (·+·) 0 == 8*1500
#guard ordered people (r.season people 0 1) == 0 && ordered #[1500,1500] #[1,2] == 1

end GamelibTest.Rating
