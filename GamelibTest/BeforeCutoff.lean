import Gamelib.Core.History

namespace GamelibTest.BeforeCutoff
open Gamelib

-- A single frame can contain both the finish and the timeout.
private structure Frame where
  finish : Bool
  timeout : Bool

private def idle : Frame := ⟨false,false⟩
private def goal : Frame := ⟨true,false⟩
private def limit : Frame := ⟨false,true⟩
private def tie : Frame := ⟨true,true⟩
private def result := beforeCutoff? Frame.finish Frame.timeout

#guard result [] == none
#guard result [idle,idle] == none
#guard result [goal] == some true
#guard result [limit] == some false
#guard result [idle,tie,goal] == some false
#guard result [goal,tie,limit] == some true
#guard result [limit,idle,goal] == some false

private def reference (xs : List Frame) : Option Bool :=
  let g := xs.findIdx Frame.finish
  let t := xs.findIdx Frame.timeout
  if g == xs.length && t == xs.length then none else some (decide (g < t))

private def traces : Nat → List (List Frame)
  | 0 => [[]]
  | n+1 => (traces n).flatMap fun xs => [idle,goal,limit,tie].map (· :: xs)

private def check (xs : List Frame) : Bool :=
  let expected := reference xs
  result xs == expected && (List.range (xs.length + 1)).all fun i =>
    (result (xs.take i) <|> result (xs.drop i)) == expected

#guard (List.range 7).all fun n => (traces n).all check

private def longRun := List.replicate 100000 idle
#guard result longRun == none
#guard result (longRun ++ [goal,limit]) == some true
#guard result (longRun ++ [tie]) == some false

end GamelibTest.BeforeCutoff
