import Gamelib.Time.Voices.Stealing.Playback
import Gamelib.Time.Voices.Validation

namespace GamelibTest.VoiceTrace
open Gamelib VoicePool

example {I T : Type} [DecidableEq I] [DecidableEq T] (bus : I)
    (bookings : List (Booking I T)) (pool : VoicePool T) :
    traceIssue bus bookings (pool.frames bus bookings) = none :=
  (traceIssue_eq_none_iff ..).mpr (pool.follows_frames bus bookings)

example {I T : Type} [DecidableEq I] [DecidableEq T] (bus : I)
    (bookings : List (Booking I T)) (rule : Stealing T) :
    traceIssue bus bookings (rule.rule.frames (prepare bus bookings)) = none :=
  (traceIssue_eq_none_iff ..).mpr (rule.rule.follows_frames bus bookings)

end GamelibTest.VoiceTrace
