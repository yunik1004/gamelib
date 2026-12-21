import Gamelib.Time.Segments

/-! Compare segment lookup with a timeline that stores one entry per tick. -/

namespace GamelibTest.SegmentAt

open Gamelib

private def clips : List (String × Nat) :=
  [("gap",0),("walk",2),("pause",0),("walk",2),("turn",1),("end",0)]

#guard segmentAt? Prod.snd clips 0 == some (1,("walk",2),0)
#guard segmentAt? Prod.snd clips 1 == some (1,("walk",2),1)
#guard segmentAt? Prod.snd clips 2 == some (3,("walk",2),0)
#guard segmentAt? Prod.snd clips 3 == some (3,("walk",2),1)
#guard segmentAt? Prod.snd clips 4 == some (4,("turn",1),0)
#guard segmentAt? Prod.snd clips 5 == none
#guard segmentAt? id ([] : List Nat) 0 == none
#guard segmentAt? id [0,0,0] 0 == none

private def expand (durations : List Nat) : List (Nat × Nat × Nat) :=
  durations.zipIdx.flatMap fun (duration,index) =>
    (List.range duration).map fun tick => (index,duration,tick)

private def samples : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (samples n).flatMap fun tail => (List.range 4).map (· :: tail)

-- All 1,365 lists of up to five durations from zero through three.
#guard (List.range 6).all fun length => (samples length).all fun durations =>
  let timeline := expand durations
  (List.range (timeline.length + 2)).all fun t => segmentAt? id durations t == timeline[t]?

#guard
  let n := 10^50
  let spans := [n,0,n]
  segmentAt? id spans (n-1) == some (0,n,n-1) &&
    segmentAt? id spans n == some (2,n,0) &&
    segmentAt? id spans (2*n-1) == some (2,n,n-1) &&
    segmentAt? id spans (2*n) == none

#guard segmentAt? id (List.replicate 100000 0 ++ [3]) 2 == some (100000,3,2)
#guard segmentAt? id (List.replicate 100000 1) 100000 == none

end GamelibTest.SegmentAt
