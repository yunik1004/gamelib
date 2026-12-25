import Gamelib.Physics.Shuttle
import Gamelib.Time.InputClock

namespace GamelibTest.Shuttle
open Gamelib Gamelib.Motion Gamelib.UnitClock

private def ferry : Shuttle :=
  {x := -3,y := 0,toX := 5,toY := 0,halfWidth := 1/4,duration := ⟨4⟩}
private def hop : Flight := ⟨0,0,1,1,2,1/4⟩

#guard (ferry.legs? ⟨3⟩ ⟨6⟩).map (·.map fun p => (p.x,p.vx,p.start,p.stop)) ==
  some [(3,2,0,1),(7,-2,1,5),(-13,2,5,6)]
#guard (ferry.legs? ⟨4⟩ ⟨0⟩).map (·.map fun p => (p.x,p.vx)) == some [(5,-2)]
#guard (ferry.legs? ⟨0⟩ ⟨-1⟩).isNone
#guard ({ferry with epoch := ⟨1⟩}.legs? ⟨0⟩ ⟨1⟩).isNone
#guard (ferry.landing? hop ⟨1⟩ ⟨1⟩).isSome
#guard (ferry.landing? hop ⟨5⟩ ⟨1⟩).isSome
#guard (ferry.landing? hop ⟨1⟩ ⟨9/10⟩).isNone
#guard (ferry.landing? hop ⟨5/4⟩ ⟨1⟩).isNone

-- The lift rises, turns and falls. A vertical leg keeps its height at the launch.
private def lift : Shuttle := {x := 0,y := 2,toX := 0,toY := 6,halfWidth := 1,duration := ⟨2⟩}
#guard (lift.legs? ⟨1⟩ ⟨3⟩).map (·.map fun p => (p.y,p.vy,p.start,p.stop,p.afterTurn)) ==
  some [(4,2,0,1,false),(8,-2,1,3,true),(-4,2,3,3,true)]
-- A foot that meets the platform from below at the turn does not land. One that comes from above does.
private def drop : Shuttle := {x := 0,y := 10,toX := 0,toY := 0,halfWidth := 1,duration := ⟨1⟩}
#guard (drop.landing? ⟨0,-4,0,9,10,1/4⟩ ⟨0⟩ ⟨2⟩).isNone
#guard (drop.landing? ⟨0,20,0,-15,10,1/4⟩ ⟨0⟩ ⟨2⟩).any fun t => t.bounds? 1000 == some (1,1)
-- The same rule holds if the legs of several platforms compete.
#guard ((drop.legs? ⟨0⟩ ⟨2⟩).bind fun legs => Flight.first? ⟨0,-4,0,9,10,1/4⟩ (legs.map ((),·))).isNone

inductive Button | down | up | ring
inductive Phase | ready | charging (sinceTime : Rat) | flying (due : Rat) | done

private def course : Gamelib.System Phase (Timed Seconds Button) String where
  initial := .ready
  step state e := do
    match state,e.event with
    | .ready,.down => return ⟨.charging e.atTime.value,["pose"]⟩
    | .charging t,.up =>
      guard (e.atTime.value - t ≥ 1)
      let time ← ferry.landing? hop e.atTime ⟨1⟩
      let (_,hi) ← time.bounds? 100
      return ⟨.flying (e.atTime.value+hi),["jump"]⟩
    | .flying due,.ring =>
      guard (due ≤ e.atTime.value)
      return ⟨.done,["land","bell"]⟩
    | _,_ => none

private def clock : UnitClock Tick := {rate := ⟨4⟩}
private def play (path : Timeline Nat (InputClock.Control Button)) :=
  ((InputClock.system course).replay (InputClock.controls clock
    (path.map fun e => ⟨⟨e.atTime⟩,e.event⟩))).map fun out =>
      (out.state.1.active.value,out.signals)

private def finish := some ((2 : Rat),["pose","jump","land","bell"])
#guard play [⟨0,.input .down⟩,⟨4,.input .up⟩,⟨8,.input .ring⟩] == finish
#guard play [⟨0,.input .down⟩,⟨2,.pause⟩,⟨7,.resume⟩,⟨9,.input .up⟩,⟨13,.input .ring⟩] == finish
#guard play [⟨0,.input .down⟩,⟨5,.input .up⟩,⟨9,.input .ring⟩] == none
#guard play [⟨0,.input .down⟩,⟨4,.input .up⟩,⟨7,.input .ring⟩] == none
#guard play [⟨0,.input .down⟩,⟨3,.input .up⟩] == none
#guard play [⟨0,.pause⟩,⟨0,.input .down⟩] == none
#guard play [⟨0,.resume⟩] == none
#guard play [⟨1,.pause⟩,⟨0,.resume⟩] == none
#guard play [⟨1,.pause⟩,⟨1,.resume⟩] == some (1/4,[])

end GamelibTest.Shuttle
