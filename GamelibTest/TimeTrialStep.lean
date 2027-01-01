import Gamelib.Time.TimeTrial.Step

namespace GamelibTest.TimeTrialStep
open Gamelib

private def track : TimeTrial Nat := { gates := [1,2], laps := 2 }
private def start := track.start
private def done : TimeTrial.State Nat := ⟨[],0,[4,6]⟩

private def log : Timeline Nat (TimeTrial.Mark Nat) :=
  [⟨0,.gate 2⟩,⟨2,.gate 1⟩,⟨4,.finish⟩,⟨6,.gate 2⟩,⟨6,.finish⟩,
   ⟨6,.gate 1⟩,⟨9,.gate 2⟩,⟨10,.finish⟩,⟨12,.finish⟩]

#guard start.advance 0 [] == some start
#guard start.advance 7 [] == some { start with current := 7 }
#guard start.advance 12 log == some done
#guard start.advance 8 (log.take 6) == some ⟨[.gate 2,.finish],2,[6]⟩
#guard start.advance 6 (log.take 5) == some ⟨[.gate 1,.gate 2,.finish],0,[6]⟩
#guard start.advance 0 [⟨0,.gate 1⟩,⟨0,.gate 2⟩,⟨0,.finish⟩] ==
  some ⟨[.gate 1,.gate 2,.finish],0,[0]⟩
#guard start.advance 0 [⟨0,.finish⟩,⟨0,.gate 1⟩,⟨0,.gate 2⟩] ==
  some ⟨[.finish,.gate 1,.gate 2,.finish],0,[]⟩
#guard done.advance 20 [⟨3,.gate 1⟩] == some done
#guard (start.advance 12 log).any fun s =>
  let score : TimeTrial.Result := ⟨⟨some 5,some 9⟩,s.lapTimes⟩
  s.elapsed == 10 && score.laps == [6,4] && score.updated == ⟨some 4,some 9⟩

-- Validate the entire input, even events after the final lap.
#guard (start.advance 5 [⟨4,.gate 1⟩,⟨3,.gate 2⟩]).isNone
#guard (start.advance 11 log).isNone
#guard (start.advance 12 (log ++ [⟨11,.finish⟩])).isNone
#guard (done.advance 0 [⟨1,.finish⟩]).isNone

-- Split at every tick, including between hits that share the split tick.
#guard (List.range 13).all fun tick =>
  (List.range (log.length+1)).all fun n =>
    let left := log.take n
    let right := log.drop n
    if left.all (·.atTime ≤ tick) && right.all (tick ≤ ·.atTime) then
      let shifted := right.map fun e => { e with atTime := e.atTime - tick }
      ((start.advance tick left).bind (·.advance (12-tick) shifted)) == some done
    else true

private def hits : List (Crossing.Trigger (TimeTrial.Mark Nat)) :=
  [⟨.finish,-3,1,1⟩,⟨.gate 2,-3,1,0⟩,⟨.gate 1,-1,3,2⟩]

private def tickOf (t : Rat) := (8*t).floor.toNat

#guard start.sweep 8 tickOf .reach hits == some ⟨[.gate 1,.gate 2,.finish],2,[6]⟩
#guard start.sweep 8 tickOf .reach hits (some (3/4)) ==
  some ⟨[.gate 2,.finish,.gate 1,.gate 2,.finish],8,[]⟩
#guard start.sweep 3 tickOf .reach hits (some (3/4)) ==
  some ⟨[.gate 2,.finish,.gate 1,.gate 2,.finish],3,[]⟩
#guard (start.sweep 3 tickOf .reach hits).isNone
#guard (start.sweep 8 (fun t => 8 - tickOf t) .reach hits).isNone
#guard start.sweep 0 (fun _ => 0) .reach hits ==
  some ⟨[.gate 1,.gate 2,.finish],0,[0]⟩

#guard start.sweep 8 tickOf .exceed [⟨.gate 1,0,1,0⟩,⟨.gate 2,-1,0,0⟩] ==
  some ⟨[.gate 2,.finish,.gate 1,.gate 2,.finish],8,[]⟩

-- Flooring the fractional tick can create ties but cannot reverse two hits.
example {G : Type} [DecidableEq G] (s : TimeTrial.State G) (n : Nat)
    (mode : Crossing) (triggers : List (Crossing.Trigger (TimeTrial.Mark G))) (cut : Option Rat) :
    (s.sweep n (fun t => (n*t).floor.toNat) mode triggers cut).isSome := by
  apply s.sweep_isSome
  · intro a b _ le _
    exact Int.toNat_le_toNat (Rat.floor_monotone (Rat.mul_le_mul_of_nonneg_left le Rat.natCast_nonneg))
  · simp [← Rat.intCast_natCast,Rat.floor_intCast]

-- A millisecond clock cannot separate these finishes inside a 20 ms frame.
private def lastLap : TimeTrial.State Nat := ⟨[.finish],0,[100]⟩
private def line (n : Rat) : List (Crossing.Trigger (TimeTrial.Mark Nat)) :=
  [⟨.finish,-n,100-n,0⟩]
private def ms (t : Rat) := (20*t).floor.toNat

#guard lastLap.sweep 20 ms .reach (line 51) == lastLap.sweep 20 ms .reach (line 52)
#guard lastLap.sweepFinish? .reach (line 51) == some (51/100)
#guard lastLap.sweepFinish? .reach (line 52) == some (13/25)
#guard lastLap.sweepFinish? .reach (line 51) (some (51/100)) == none
#guard lastLap.sweepFinish? .reach (line 100) == some 1
#guard done.sweepFinish? .reach (line 51) == none
#guard start.sweepFinish? .reach hits == none
#guard start.finishAt? log == some 10
#guard start.sweepFinish? .reach (hits ++ hits.map fun h =>
  {h with before := -9,after := 1,priority := 0}) == none
#guard lastLap.sweepFinish? .reach (line 52 ++ line 51) == some (51/100)

/-! ## Wall time with pauses -/

private def twice : TimeTrial Bool := {gates := [true], laps := 2}
private def pauses := PausePlan.prepare [⟨6,9,by decide⟩,⟨1,4,by decide⟩,⟨3,7,by decide⟩,⟨14,18,by decide⟩]
private def marks : Timeline Nat (TimeTrial.Mark Bool) :=
  [⟨1,.gate true⟩,⟨8,.finish⟩,⟨9,.gate true⟩,⟨10,.finish⟩,⟨10,.gate true⟩,⟨14,.finish⟩,⟨18,.finish⟩]
private def walls (start : Nat) (log : Timeline Nat (TimeTrial.Mark Bool)) := TimeTrial.crossings pauses.index start log

#guard (walls 0 marks).any fun l => l.map (·.ticks) == [1,1,0,4] && (twice.run l).lapTimes == [2,4] && (twice.run l).next.isNone
#guard (walls 8 (marks.drop 2)).any fun l => (twice.run l).lapTimes == [1,4]
-- Time may not go back, and a pause at the end adds nothing.
#guard (walls 3 marks).isNone && (walls 0 [⟨7,.finish⟩,⟨5,.gate true⟩]).isNone && (walls 0 (marks.take 2)).any (·.isEmpty)
#guard (TimeTrial.crossings (PausePlan.prepare [⟨12,1000000000012,by decide⟩]).index 10
  [⟨10,.gate true⟩,⟨11,.finish⟩,⟨1000000000012,.gate true⟩,⟨1000000000012,.finish⟩]).any fun l => (twice.run l).lapTimes == [1,1]

-- Count each tick outside of the pauses and find the first finish after a gate that counts.
private def agrees (mask gates : Nat) : Bool :=
  let held := fun i => mask.testBit i
  let ticks := List.range 7
  let windows : List Window := (ticks.filter held).map fun i => ⟨i,i+1,by omega⟩
  let events : Timeline Nat (TimeTrial.Mark Bool) := ticks.map fun i => ⟨i,if gates.testBit i then .gate true else .finish⟩
  let active := ticks.filter fun i => !held i
  let stop := active.find? fun i => !gates.testBit i && active.any fun j => j < i && gates.testBit j
  (TimeTrial.crossings (PausePlan.prepare windows).index 0 events).any fun l =>
    let s := ({gates := [true]} : TimeTrial Bool).run l
    s.next.isNone == stop.isSome && s.lapTimes == stop.toList.map fun t => (active.filter (· < t)).length

#guard (List.range 128).all fun mask => (List.range 128).all (agrees mask)

end GamelibTest.TimeTrialStep
