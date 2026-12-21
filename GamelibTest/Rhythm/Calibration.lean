import Gamelib.Interaction.Rhythm.Calibration

namespace GamelibTest.Rhythm.Calibration
open Gamelib

private def bounds : Interval Int := ⟨-5, 5, by decide⟩
private def lateHit : TimingSample := ⟨4, ⟨0, 2, by decide⟩⟩
private def earlyHit : TimingSample := ⟨0, ⟨1, 7, by decide⟩⟩
private def exactHit : TimingSample := ⟨8, ⟨6, 6, by decide⟩⟩

#guard !lateHit.accepts (-5)
#guard lateHit.accepts (-4) && lateHit.accepts (-2)
#guard !lateHit.accepts (-1)
#guard TimingSample.offsets? [] bounds == some bounds
#guard TimingSample.offsets? [earlyHit] bounds == some ⟨1, 5, by decide⟩
#guard TimingSample.offsets? [lateHit, earlyHit] bounds == none
#guard TimingSample.offsets? [exactHit, lateHit] bounds == some ⟨-2, -2, by decide⟩
#guard TimingSample.offsets? [lateHit] ⟨-1, 1, by decide⟩ == none
#guard TimingSample.offsets? (List.replicate 100000 lateHit) bounds == some ⟨-4, -2, by decide⟩

end GamelibTest.Rhythm.Calibration
