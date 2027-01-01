import Gamelib.Interaction.SRGB

namespace GamelibTest.SRGB
open Gamelib

private def gray (v : UInt8) : RGB := ⟨v,v,v⟩

-- Equality with the requested margin needs one more bisection.
-- A narrow margin does not turn an uncertain verdict into a pass.
#guard SRGB.inkContrast ⟨47,118,233⟩ (gray 0) (9/10) (9/2) 17 == .uncertain
#guard SRGB.inkContrast ⟨47,118,233⟩ (gray 0) (9/10) (9/2) 24 == .fail

-- Both endpoint checks pass, but the background crosses the ink luminance.
#guard SRGB.contrast (gray 118) (gray 0) 4 == .pass
#guard SRGB.contrast (gray 118) (gray 255) 4 == .pass
-- The short first pass cannot decide these borderline pairs.
#guard SRGB.contrast (gray 118) (gray 255) (9/2) 6 == .uncertain
#guard SRGB.contrast (gray 118) (gray 255) (9/2) 12 == .pass
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) (67/20) 11 == .uncertain
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) (67/20) 12 == .pass
-- Compare both ink orientations with direct linear-light blending.
#guard SRGB.inkContrast (gray 255) (gray 0) (1/2) 11 == .pass
#guard SRGB.inkContrast (gray 255) (gray 0) (1/2) (11001/1000) == .fail
#guard SRGB.inkContrast (gray 0) (gray 255) (1/2) (21/11) == .pass
#guard SRGB.inkContrast (gray 0) (gray 255) (1/2) 2 == .fail
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) 3 2 == .uncertain
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) 3 == .pass
#guard SRGB.inkContrast (gray 127) (gray 64) 0 (101/100) 0 == .fail
#guard SRGB.inkContrast (gray 127) (gray 64) 0 1 0 == .pass
#guard SRGB.inkContrast (gray 0) (gray 255) (-1/2) 1 == .invalid
#guard SRGB.inkContrast (gray 0) (gray 255) (3/2) 1 == .invalid
#guard SRGB.inkContrast (gray 0) (gray 255) 1 (1/2) == .invalid

#guard SRGB.contrast (gray 255) (gray 0) 21 == .pass
#guard SRGB.contrast (gray 255) (gray 0) (21001/1000) == .fail
#guard SRGB.contrast (gray 0) (gray 0) 1 == .pass
#guard SRGB.contrast (gray 255) (gray 255) 0 == .invalid
#guard SRGB.contrast (gray 255) (gray 118) (9/2) 2 == .uncertain
#guard SRGB.contrast (gray 255) (gray 118) (9/2) == .pass
#guard SRGB.contrast (gray 119) (gray 255) (9/2) == .fail
#guard SRGB.contrast ⟨255,0,0⟩ (gray 255) 4 == .fail
#guard SRGB.contrast ⟨0,255,0⟩ (gray 0) 15 == .pass
#guard SRGB.contrast ⟨0,0,255⟩ (gray 0) 3 == .fail

end GamelibTest.SRGB
