import Gamelib.Tactic.Brief.Probe

/-! Samples that test nothing, numbers of the test itself and samples that cannot be read. -/
namespace GamelibTest.BriefProbe
open Gamelib.DesignDoc

private def jump : Nat := 4
private def gap : Nat := 3
private def boost (n : Nat) : Nat := jump + n
private def mass : Rat := 5/2
private def tempo : Float := 1.5
private def runs : Nat := 100
private def sizes : List Nat → Nat | [] => 0 | _ :: t => sizes t + 1

private def good : List (Brief Nat) := [
  ⟨1,"Jump",[``jump],[
    .sample "A jump crosses the gap" (gap < boost 0),
    .sample "The body is light" (mass < 3),
    .sample "The tempo is slow" (tempo < 2),
    .review "Test the jump."]⟩]
run_cmd guardBriefSamples good ``good

private def empty : List (Brief Nat) := [
  ⟨1,"Jump",[``jump],[
    .sample "Good" true,
    .sample "Same" (gap == gap),
    .sample "Enough runs" (gap < boost 0 || runs == 0),
    .sample "One size" (sizes [jump] == 1)]⟩]
/--
error: sample 'Good' reads nothing from the design
sample 'Same' passed after 2 changes of the design
sample 'One size' is not decided: it passed after 2 changes, but it also reads parts that the check cannot change. Give a broken version
-/
#guard_msgs in run_cmd guardBriefSamples empty ``empty

-- A sample may state a fact that no number can change. Then the call must name it.
run_cmd guardBriefSamples empty ``empty (fixed := ["Good","Same","One size"])
/--
error: unknown fixed sample 'Other'
sample 'A jump crosses the gap' is not fixed. It fails after GamelibTest.BriefProbe.gap: 3 → 10
-/
#guard_msgs in run_cmd guardBriefSamples good ``good (fixed := ["Other","A jump crosses the gap"])

private def counted : List (Brief Nat) := [⟨1,"Runs",[``runs],[.sample "The test ran" (0 < runs)]⟩]
run_cmd guardBriefSamples counted ``counted
-- The number of runs belongs to the test. A change of it proves nothing about the design.
/-- error: sample 'The test ran' passed after 0 changes of the design -/
#guard_msgs in run_cmd guardBriefSamples counted ``counted (tools := [``runs])
/-- error: unknown tool 'missing' -/
#guard_msgs in run_cmd guardBriefSamples good ``good (tools := [`missing])

-- A broken version of the design replaces the changes for one sample.
run_cmd guardBriefSamples counted ``counted (tools := [``runs]) (broken := [("The test ran",0 < 0)])
/--
error: sample 'The test ran' also passes for the broken version
unknown broken sample 'Other'
-/
#guard_msgs in run_cmd guardBriefSamples counted ``counted (broken := [("The test ran",0 < 1),("Other",false)])
-- The check also takes entries out of a list and turns truth values around.
private def doors : List String := ["hall","cellar"]
private def locked : Bool := true
private def built : List (Brief Nat) := [⟨1,"Doors",[``doors],[
  .sample "Two doors" (doors.length == 2),.sample "The cellar is closed" (doors.contains "cellar" && locked),
  .sample "There is a cellar" (doors.contains "cellar")]⟩]
run_cmd guardBriefSamples built ``built
run_cmd do
  let found ← Lean.Elab.Command.liftTermElabM (Brief.Probe.survey ``built)
  unless found.toList.map (·.2) == [.alive "GamelibTest.BriefProbe.doors: without entry 1",
    .alive "GamelibTest.BriefProbe.locked: true → false",
    .alive "GamelibTest.BriefProbe.doors: without entry 2"] do throwError "{repr found}"

-- A change without an answer in time leaves the sample undecided. The check does not call it empty.
private def steps : Nat := 4
private def spin : Nat → Bool | 0 => true | n+1 => spin n
private def long : List (Brief Nat) := [⟨1,"Steps",[``steps],[.sample "Slow" (steps == 4 || spin 200000000)]⟩]
/-- error: sample 'Slow' is not decided: 2 of 2 changes gave no answer in 0 seconds. Raise `patience` or give a broken version -/
#guard_msgs in run_cmd guardBriefSamples long ``long (patience := 0)

-- All samples must stand in the named definition.
private def split : List (Brief Nat) := good ++ counted
/--
error: sample 'A jump crosses the gap' is not written in 'GamelibTest.BriefProbe.split'
sample 'The body is light' is not written in 'GamelibTest.BriefProbe.split'
sample 'The tempo is slow' is not written in 'GamelibTest.BriefProbe.split'
sample 'The test ran' is not written in 'GamelibTest.BriefProbe.split'
-/
#guard_msgs in run_cmd guardBriefSamples split ``split
private def none_ : List (Brief Nat) := [⟨1,"Jump",[``jump],[.review "Test it."]⟩]
/-- error: the brief has no sample -/
#guard_msgs in run_cmd guardBriefSamples none_ ``none_

-- A change replaces the digits of a decimal and keeps its places.
private def drag : Rat := 0.1
private def light : List (Brief Nat) := [⟨1,"Drag",[``drag],[.sample "Little drag" (drag < 0.2)]⟩]
run_cmd do
  let found ← Lean.Elab.Command.liftTermElabM (Brief.Probe.survey ``light)
  unless found.toList == [("Little drag",.alive "GamelibTest.BriefProbe.drag: 0.1 → 0.4")] do throwError "{repr found}"

-- The check cannot build a changed copy of a recursive definition. It says so and does not call the sample empty.
private def climb : Nat → Nat | 0 => 0 | n+1 => climb n + jump
private partial def fall (n : Nat) : Nat := if n = 0 then 0 else fall (n-1) + jump
private def recursive : List (Brief Nat) := [⟨1,"Climb",[``climb],[
  .sample "Three jumps" (climb 3 == 12),.sample "Three falls" (fall 3 == 12)]⟩]
/--
error: sample 'Three jumps' is not decided: it passed after 0 changes, but it also reads parts that the check cannot change. Give a broken version
sample 'Three falls' is not decided: it passed after 0 changes, but it also reads parts that the check cannot change. Give a broken version
-/
#guard_msgs in run_cmd guardBriefSamples recursive ``recursive
run_cmd guardBriefSamples recursive ``recursive (broken := [("Three jumps",3*13 == 12),("Three falls",3*13 == 12)])

-- With a repeated label, a list such as `fixed` would not tell which sample it means.
private def twice : List (Brief Nat) := [
  ⟨1,"Jump",[``jump],[.sample "Fits" (jump == 4)]⟩,⟨2,"Again",[``jump],[.sample "Fits" (jump == jump)]⟩]
/-- error: sample label 'Fits' is repeated -/
#guard_msgs in run_cmd guardBriefSamples twice ``twice (broken := [("Fits",false)])

-- With one try, only the larger number is tested.
private def slow : List (Brief Nat) := [⟨1,"Jump",[``jump],[.sample "Not zero" (jump != 0)]⟩]
run_cmd guardBriefSamples slow ``slow
/-- error: sample 'Not zero' passed after 1 changes of the design -/
#guard_msgs in run_cmd guardBriefSamples slow ``slow (tries := 1)
-- The check stops when the changes need more memory than it allows.
-- The first test makes the array before the long part.
private def heap (n : Nat) : Bool := let a := Array.replicate n 0; a.back? == some 0 && spin 2000000000 && a.size == n
private def large : List (Brief Nat) := [⟨1,"Steps",[``steps],[.sample "Large" (steps == 4 || heap 30000000)]⟩]
run_cmd do
  let found ← Lean.Elab.Command.liftTermElabM (Brief.Probe.survey ``large (room := 0))
  let linux ← (System.FilePath.pathExists "/proc/self/status" : IO Bool)
  unless !linux || found.toList.map (·.2) == [.heavy] do throwError "{repr found}"

end GamelibTest.BriefProbe
