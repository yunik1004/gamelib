import Gamelib.Interaction.Rhythm.Cues
import Gamelib.Interaction.Rhythm.Tempo
import Gamelib.Interaction.Rhythm.Transition

namespace GamelibTest.Rhythm.Cues
open Gamelib

def song : Tempo := { bpm := 137, ticksPerMinute := 60000 }
private def observe : Interval Rat := ⟨3,5,by decide⟩
def hit : Interval Rat := ⟨15/4,17/4,by grind⟩
private def cue := song.prompt? true observe hit

#guard cue.map (fun p => (p.start,p.target.first,p.target.last,p.stop)) ==
  some (1314,1643,1861,2189)
#guard (song.prompt? true hit observe).isNone
#guard (song.prompt? true observe ⟨4,4,by decide⟩).isNone

private def score (t : Nat) :=
  (Prompt.judge cue.toList [⟨t,⟨true,true⟩⟩] 2200).results

#guard score 1313 == [(.missed,none)]
#guard score 1314 == [(.early,some 0)]
#guard score 1642 == [(.early,some 0)]
#guard score 1643 == [(.hit,some 0)]
#guard score 1861 == [(.hit,some 0)]
#guard score 1862 == [(.late,some 0)]
#guard score 2189 == [(.late,some 0)]
#guard score 2190 == [(.missed,none)]

def base : Tempo := { bpm := 120, ticksPerMinute := 60000 }
private def changes : Timeline Rat Rat := [⟨6,240⟩,⟨4,135⟩,⟨4,60⟩]
def chart := (base.toMap.change 4 60).change 6 240

#guard (chart.prompt? true observe hit).map (fun p =>
  (p.start,p.target.first,p.target.last,p.stop)) == some (1500,1875,2250,3000)

private def checkChart : Bool := Id.run do
  let .ok m := base.toMap.schedule changes | return false
  let some p := m.prompt? true observe hit | return false
  for t in List.range 5001 do
    let pos : Rat := if t ≤ 2000 then (t : Rat)/500
      else if t ≤ 4000 then 4 + ((t : Rat)-2000)/1000
      else 6 + ((t : Rat)-4000)/250
    if m.beatAt t != pos || m.timeAt pos != t then return false
    if decide (p.target.contains t) != decide (hit.contains pos) then return false
  return true

#guard checkChart

private def rows : List (BeatCue Bool) :=
  [.press true observe hit,.rest true (Tempo.around 5 (1/4)),.press false observe hit]

#guard match BeatCue.compile chart rows with
  | .error _ => false
  | .ok cs =>
    let events : Timeline Nat (KeyChange Bool) := [⟨2000,true,true⟩,⟨2250,true,false⟩]
    (InputCue.judge cs events 3500).results == [(.hit,some 0),(.hit,none),(.missed,none)]

#guard match BeatCue.compile song.toMap
    [.rest true (Tempo.around 1 0),.press true observe hit,.press false hit observe] with
  | .error indices => indices == [0,2]
  | .ok _ => false

private def tiny := Tempo.around (1/1000) (1/2000)
private def narrow := Tempo.around (1/1000) 0
private def invalid : List (BeatCue Bool) :=
  [.press true narrow tiny, .rest false (Tempo.around 0 0), .rest true tiny,
   .press true narrow tiny, .press false observe (Tempo.around 3 1),
   .press false observe (Tempo.around 5 1)]

#guard BeatCue.diagnostics chart invalid ==
  [(0,[.hitStartsEarly,.hitEndsLate,.noHitTick]),(2,[.noRestTick]),
   (3,[.hitStartsEarly,.hitEndsLate,.noHitTick]),(4,[.hitStartsEarly]),(5,[.hitEndsLate])]
#guard (BeatCue.diagnostics chart rows).isEmpty
#guard (BeatCue.diagnostics chart (K := Bool) []).isEmpty
#guard BeatCue.issues chart (.rest true (Tempo.around (-1) 0)) == [.noRestTick]
#guard BeatCue.issues chart (.press true tiny tiny) == [.noHitTick]
#guard BeatCue.issues chart (.press true observe observe) == []

-- Enumerate integer ticks independently on a clock with two ticks per beat.
private def slow : Tempo := {bpm := 60,ticksPerMinute := 120}
private def quarterSpan (n : Nat) :=
  Tempo.around ((((n%9 : Nat) : Rat)-2)/4) (((n/9 : Nat) : Rat)/4)

private def compareIssues (n : Nat) :=
  let obs := quarterSpan (n%36)
  let target := quarterSpan (n/36)
  let sampled := (List.range 6).any fun (t : Nat) => target.contains ((t : Rat)/2)
  let bad := BeatCue.issues slow.toMap (.press true obs target)
  let quiet := BeatCue.issues slow.toMap (.rest true target)
  (bad.contains .hitStartsEarly == decide (target.first < obs.first)) &&
    (bad.contains .hitEndsLate == decide (obs.last < target.last)) &&
    (bad.contains .noHitTick == !sampled) && (quiet.contains .noRestTick == !sampled)

#guard (List.range 1296).all compareIssues

end GamelibTest.Rhythm.Cues

namespace GamelibTest.Rhythm.Tempo
open GamelibTest.Rhythm.Cues (song hit base chart)
open Gamelib

#guard (Tempo.ofBpm? 0 60000).isNone
#guard (Tempo.ofBpm? (-60) 60000).isNone
#guard (Tempo.ofBpm? 120 0).isNone
#guard (Tempo.ofBpm? (241/2) 60000).isSome
#guard (song.window? (Tempo.around 4 (1/4))).map (·.first) == some 1643
#guard song.due 137 == 60000 && song.due 137000 == 60000000
#guard song.due 1 == 438 && song.due 2 == 876
#guard (song.window? ⟨1,1,by decide⟩).isNone
#guard (song.window? ⟨-2,-1,by decide⟩).isNone
#guard (song.window? ⟨-1,0,by decide⟩).map (fun w => (w.first,w.last)) == some (0,0)

private def fractional : Tempo := { bpm := 241/2, ticksPerMinute := 60000, origin := -3/2 }
#guard fractional.due 0 == 0
#guard fractional.due 241 == 119999
#guard fractional.beatAt 119998 < 241 && fractional.beatAt 119999 > 241

private def check (m : Tempo) : Bool := Id.run do
  for t in List.range 2400 do
    let pos := ((t : Rat) - m.origin) * m.bpm / m.ticksPerMinute
    if m.beatAt t != pos then return false
    if ((m.window? hit).any fun w => w.contains t) != decide (hit.contains pos) then
      return false
  return true

#guard check song && check fractional && check { song with origin := 101/3 }

#guard chart.timeAt 4 == 2000 && chart.timeAt 6 == 4000 && chart.timeAt 7 == 4250

#guard (chart.change 3 120).timeAt 7 == 3500
#guard (chart.change 6 120).timeAt 7 == 4500
#guard (base.toMap.schedule []).toOption.map (·.timeAt 4) == some 2000

#guard match base.toMap.schedule [⟨6,0⟩,⟨1,120⟩,⟨1,-1⟩] with
  | .error bad => bad == [⟨6,0⟩,⟨1,-1⟩]
  | .ok _ => false

-- An invalid row still rejects the chart if a later row replaces its BPM.
#guard match base.toMap.schedule [⟨1,0⟩,⟨1,120⟩,⟨-1,-1⟩,⟨1,0⟩] with
  | .error bad => bad == [⟨1,0⟩,⟨-1,-1⟩,⟨1,0⟩]
  | .ok _ => false

-- Three rows, each at one of three beats with one of three rates.
-- Integrate half-beat steps directly in input order without sorting.
private def compareSchedule (code : Nat) : Bool := Id.run do
  let rows : Timeline Rat Rat := (List.range 3).map fun i =>
    let k := code / 9^i % 9
    ⟨((k%3 : Nat) : Rat) - 1, if k < 3 then 60 else if k < 6 then 120 else 241/2⟩
  let .ok clock := fractional.toMap.schedule rows | return false
  if clock.ticksPerMinute != fractional.ticksPerMinute then return false
  let mut rate := fractional.bpm
  let mut tick := fractional.timeAt (-3/2)
  for i in List.range 9 do
    let beat := ((i : Rat)-3)/2
    if clock.timeAt beat != tick || clock.beatAtTime tick != beat then return false
    for row in rows do
      if row.atTime == beat then rate := row.event
    tick := tick + 30000/rate
  return true

#guard (List.range 729).all compareSchedule

-- Exercise early and late segments of a long chart in both directions.
private def longChart : Bool := Id.run do
  let rows : Timeline Rat Rat := (List.range 8192).reverse.map fun (i : Nat) =>
    ⟨i,if i%2 == 0 then 120 else 60⟩
  let .ok clock := base.toMap.schedule rows | return false
  for i in List.range 4096 do
    let beat := (i : Rat)*2 + 1/2
    let tick := (i : Rat)*1500 + 250
    if clock.timeAt beat != tick || clock.beatAtTime tick != beat then return false
  return true

#guard longChart

private def repeated : Timeline Rat Rat :=
  List.replicate 8192 ⟨1,60⟩ ++ [⟨1,240⟩]

#guard match base.toMap.schedule repeated with
  | .error _ => false
  | .ok m => m.timeAt 1 == 500 && m.timeAt 2 == 750 && m.beatAtTime 625 == 3/2

private def cross := song.toMap.change (1/2) 120
#guard cross.timeAt 1 == 30000/137 + 250
#guard cross.due 1 == 469
#guard cross.beatAt 219 == 1/2 + (219 - 30000/137)/500
#guard (cross.window? (Tempo.around (1/2) 0)).isNone
#guard (cross.window? (Tempo.around (1/2) (1/4))).map (fun w =>
  (w.first,w.last)) == some (110,343)

def bars : BeatGrid := {step := 4}
private def offbeats : BeatGrid := {first := 1/2,step := 1}
def triplets : BeatGrid := {step := 1/3}

#guard bars.waitTicks chart 2000 == 0
#guard bars.waitTicks chart 2001 == 2499
#guard bars.nextTick chart 2000 == 2000
#guard bars.nextTick chart 2001 == 4500
#guard offbeats.nextTick chart 2000 == 2500
#guard triplets.nextTick song.toMap 146 == 146
#guard triplets.nextTick song.toMap 147 == 292
#guard (triplets.events chart 2000 3001).map (fun x => (x.atTime,x.event)) ==
  [(2000,12),(2334,13),(2667,14),(3000,15)]
#guard (bars.indices chart 2001 4500).isEmpty
#guard (bars.indices chart 4500 2000).isEmpty
#guard (bars.indices chart 4500 4500).isEmpty
#guard bars.count base.toMap 0 (2000*10^30) == 10^30
#guard bars.indices base.toMap (2000*10^30) (2000*10^30+1) == [10^30]

def fast : Tempo := {bpm := 120,ticksPerMinute := 60,origin := -1}
#guard triplets.indices fast.toMap 0 1 == List.range 7
#guard triplets.indices fast.toMap 1 2 == List.range' 7 6
#guard (triplets.events fast.toMap 0 1 ++ triplets.events fast.toMap 1 2) ==
  triplets.events fast.toMap 0 2

-- Enumerate a bounded chart directly and compare every short buffer.
private def compareGrid (g : BeatGrid) (m : TempoMap) (limit n : Nat) :=
  let due := (List.range limit).map fun i => m.due (g.beat i)
  (List.range n).all fun t =>
    let expected := due.zipIdx.filter fun p => t ≤ p.1 && p.1 < t+37
    (g.events m t (t+37)).map (fun e => (e.atTime,e.event)) == expected &&
      (due.find? (· ≥ t)) == some (g.nextTick m t) &&
      (due.find? (· ≥ t)).map (· - t) == some (g.waitTicks m t)

#guard compareGrid triplets chart 28 4600
#guard compareGrid offbeats song.toMap 16 5000
#guard compareGrid triplets fast.toMap 400 28

end GamelibTest.Rhythm.Tempo

namespace GamelibTest.Rhythm.Transition
open GamelibTest.Rhythm.Cues (base chart)
open GamelibTest.Rhythm.Tempo (bars triplets fast)
open Gamelib

private def request := TransitionRule.during [Window.mk 3900 4101]
private def cut := TransitionRule.during [Window.mk 2001 4501]
private def duration : Interval Nat := ⟨300,400,by decide⟩

#guard cut.earliestOnGrid? bars chart 0 4500 == some 4500
#guard cut.earliestOnGrid? bars chart 0 4499 == none
#guard cut.earliestOnGrid? bars chart 4500 4499 == none
#guard request.bufferedOnGrid? cut duration bars chart 2000 4500 99 == none
#guard request.bufferedOnGrid? cut duration bars chart 2000 4500 100 == some ⟨4100,4500⟩
#guard request.bufferedOnGrid? cut duration bars chart 2000 4500 150 == some ⟨4050,4500⟩
#guard request.bufferedOnGrid? cut duration bars chart 2000 4499 150 == none
#guard (TransitionRule.all []).earliestOnGrid? bars base.toMap (10^30+1) (10^30+2000) ==
  some (10^30+2000)
#guard (TransitionRule.during [Window.mk 1 2]).earliestOnGrid? triplets fast.toMap 0 3 == some 1
#guard (TransitionRule.during [Window.mk 0 1]).earliestOnGrid? triplets fast.toMap 0 0 == some 0

private def shortSong : Tempo := {bpm := 120,ticksPerMinute := 240}
private def shortMap := shortSong.toMap.change 2 240
private def pulse : BeatGrid := {step := 1}
private def allowed (mask : Nat) := TransitionRule.during <|
  ((List.range 4).filter mask.testBit).map fun t => ⟨t,t+1,by omega⟩

-- Beats fall at 0, 2, 4, 5 and 6. Try every allowed request and every duration.
private def comparePlans (n : Nat) :=
  let starts := allowed (n%16)
  let beats : List Nat := [0,2,4,5,6]
  let enabled := (beats.zipIdx.filter fun p => (n/16%32).testBit p.2).map Prod.fst
  let cuts := TransitionRule.during <|
    (1 :: 3 :: enabled).map fun t => ⟨t,t+1,by omega⟩
  let expected := fun hold : Nat => beats.findSome? fun t =>
    ((List.range 4).find? fun r => starts.test r && cuts.test t &&
      [1,2,3].all fun d => r+d ≤ t && t ≤ r+d+hold).map fun r => TransitionRule.Plan.mk r t
  let times : Interval Nat := ⟨1,3,by decide⟩
  let waits := List.range 7
  (waits.all fun hold => starts.bufferedOnGrid? cuts times pulse shortMap 0 6 hold ==
    expected hold) &&
    starts.minimumHoldOnGrid? cuts times pulse shortMap 0 6 ==
      waits.findSome? fun hold => (expected hold).map (Prod.mk hold)

#guard (List.range 512).all comparePlans

private def twoStarts := TransitionRule.during [Window.mk 1000 1001,Window.mk 4100 4101]
private def anyCut := TransitionRule.all []

-- A later cut can require a smaller buffer.
#guard twoStarts.bufferedOnGrid? anyCut duration bars chart 2000 4500 700 == some ⟨1000,2000⟩
#guard twoStarts.minimumHoldOnGrid? anyCut duration bars chart 2000 4500 == some (100,⟨4100,4500⟩)
#guard twoStarts.minimumHoldOnGrid? anyCut duration bars chart 2000 4499 == some (700,⟨1000,2000⟩)
#guard request.minimumHoldOnGrid? cut duration bars chart 2000 4499 == none
#guard request.minimumHoldOnGrid? cut duration bars chart 4501 4500 == none
#guard anyCut.minimumHoldOnGrid? anyCut ⟨0,0,by decide⟩ triplets fast.toMap 0 0 ==
  some (0,⟨0,0⟩)
#guard anyCut.minimumHoldOnGrid? anyCut duration bars chart 2000 4500 ==
  some (100,⟨1600,2000⟩)
#guard (TransitionRule.during [Window.mk 0 1]).minimumHoldOnGrid? anyCut
  ⟨0,0,by decide⟩ bars base.toMap (10^30) (10^30) == some (10^30,⟨0,10^30⟩)

end GamelibTest.Rhythm.Transition
