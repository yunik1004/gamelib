import Gamelib.Verification.Branch
import Gamelib.Verification.Flow.Route
import Gamelib.Verification.Reachability.Breach

namespace GamelibTest.StepReports
open Gamelib
-- A rejected input ends the log even when later actions would be enabled.
private def pad : Gamelib.System Nat Bool Unit :=
  ⟨0,fun n ok => if ok then some ⟨n+1,[]⟩ else none⟩
private def absent (n : Nat) (_ : Bool) (_ : Change Nat Unit) :=
  if n == 1 then ["sound","sound"] else []

#guard (pad.stepReports (fun _ _ _ => [1,1,2]) [true,false,true]).map
  (Gamelib.System.StepReport.map Nat.succ) == [.issues 0 true [2,2,3],.rejected 1 false]
#guard pad.stepReports absent [false,true,true] == [.rejected 0 false]
#guard pad.stepReports absent [true,true,true,false,true] ==
  [.issues 1 true ["sound","sound"], .rejected 3 false]
#guard pad.stepReports absent (List.replicate 50000 true) ==
  [.issues 1 true ["sound","sound"]]

end GamelibTest.StepReports
