import Gamelib.Core.Decimal
import Gamelib.Tactic.Brief.Flow
import Gamelib.World.Check.Pace

/-! Measure the beats of a flow: from a plain list of attempts, or from the played runs of a world.

The numbers hold for the computer players that made the attempts. They do not predict people. -/

namespace Gamelib.DesignDoc.Flow

/-- One attempt of a player at a beat. `seconds` is the time of the finish, `none` if the player did not finish. `falls` counts the falls and hits. `out` says that the player was out before the time ended. -/
structure Attempt where
  seconds : Option Float := none
  falls : Nat := 0
  out : Bool := false
  deriving Repr, BEq, Inhabited

/-- The measure of one beat from the attempts of single players. `best` is the smaller one of the given time, for example from a search, and the fastest attempt. An attempt that is out counts as one
more fall and has no time. Another attempt without a finish counts with the whole `time`, and then `limit` holds this time. Set `time` above twice the seconds of the beat. -/
def measured (beat : String) (attempts : List Attempt) (time : Float) (best : Option Float := none) : Measure :=
  let done := attempts.filterMap (·.seconds)
  let best := done.foldl (fun m x => some ((m.map (min x)).getD x)) best
  if attempts.isEmpty then {beat,best} else
    -- A player who is out did not run out of time, so this attempt has a fall and no time.
    let gone := attempts.countP fun a => a.seconds.isNone && a.out
    let timed := attempts.length - gone
    let total := done.foldl (· + ·) 0 + (timed - done.length).real*time
    {beat,best,usual := if done.isEmpty then none else some (total/timed.real)
     trouble := some (((attempts.map (·.falls)).sum + gone).real/attempts.length.real),stuck := done.isEmpty
     limit := if done.length < timed then some time else none}

end Gamelib.DesignDoc.Flow

namespace Gamelib.World.Check
open DesignDoc

/-- The attempt that one run shows. The first event for which `done` holds is the finish. Later events do not count. `falls` picks the events that are trouble, and `out` those that take the player out. -/
def Tape.attempt (t : Tape) (done falls : Event → Bool) (out : Event → Bool := fun _ => false) : Flow.Attempt :=
  let seconds := (t.times done).head?
  let before (p : Event → Bool) : Nat := (t.times p).countP fun x => seconds.all (x ≤ ·)
  {seconds,falls := before falls,out := before out > 0}

/-- The measure of a beat from the runs of a game with one weak computer player in each world. Let the seed choose the skill of the player. `time` is the limit of the game. -/
def Seen.measure (x : Seen) (beat : String) (time : Float) (done falls : Event → Bool) (out : Event → Bool := fun _ => false) (best : Option Float := none) : Flow.Measure :=
  Flow.measured beat (x.tapes.map (·.attempt done falls out)) time best

end Gamelib.World.Check
