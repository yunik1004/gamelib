import Gamelib.Time.Cadence.Trace

namespace GamelibTest.CadenceTrace
open Gamelib Gamelib.Cadence

private def locks : Interval Nat := ⟨200,1000,by decide⟩
#guard !checkGaps locks [] && !checkGaps locks [500]
#guard (firstGapViolation locks [500]).isNone
#guard checkGaps locks [50,250,1250]
#guard firstGapViolation locks [0,200,399,2000] == some (200,399)
#guard firstGapViolation locks [0,200,1201] == some (200,1201)
#guard !checkGaps ⟨0,10,by decide⟩ [4,4]
#guard !checkGaps ⟨0,10,by decide⟩ [4,3]

private def returns : Interval Rat := ⟨1/3,1,by decide +kernel⟩
#guard checkGaps returns [0,1/3,4/3]
#guard firstGapViolation returns [0,2/5,7/5,10/3] == some (7/5,10/3)

end GamelibTest.CadenceTrace
