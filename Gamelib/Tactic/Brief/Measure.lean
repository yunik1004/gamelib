import Gamelib.Space.Blockout.Play
import Gamelib.Tactic.Brief.Flow

/-! Measure the beats of a flow on the solids of a course. -/

namespace Gamelib
open DesignDoc

/-- Measure one beat. One bot at a time plays the course, one for each number in `skills`. `best` is
the time of the search or of the fastest bot. The bots are patient, so they wait for a ferry and
return after a dead end. A bot that does not finish counts with the whole `time`. -/
def Blockout.Trail.measure (c : Blockout.Trail) (beat : String) (hunt : Blockout.Hunt := {})
    (skills : List Nat := [40,50,60,70,80,90]) (time : Float := 60) (carry : Bool := hunt.carry) : Flow.Measure :=
  let best := (c.run? hunt).script?.bind fun s => if c.confirms s 0 hunt.clean then some (Blockout.seconds c.level s) else none
  let races := skills.zipIdx.map fun (skill,k) =>
    c.race [{start := c.start,skill,aim := if hunt.angles.length ≤ 2 then 0 else 10,throws := carry,patient := true}] time (k+1)
  let count := (max 1 skills.length).toFloat
  let done := races.filterMap fun r => (r.finished.head?).map (·.2)
  let best := done.foldl (fun m x => some ((m.map (min x)).getD x)) best
  let total := races.foldl (fun s r => s + ((r.finished.head?).map (·.2)).getD time) 0
  let falls := races.foldl (fun n r => n + r.falls.length + r.hits.length) 0
  if skills.isEmpty then {beat,best} else
    {beat,best,usual := if done.isEmpty then none else some (total/count),trouble := some (falls.toFloat/count),stuck := done.isEmpty}

end Gamelib
