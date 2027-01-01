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
private def long : List (Brief Nat) := [⟨1,"Steps",[``steps],[.sample "Slow" (steps == 4 || spin 50000000)]⟩]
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

-- A comparison holds its values twice, and the check changes both places. The second sample compares long lists: with one changed place only, the check of the types would not end.
private def few (n : Nat) : Bool := n ≤ 5
private def crowd (b : Bool) : Nat := (List.replicate 3000000 b).countP id
private def quiet : Bool := crowd false ≤ 10
private def compared : List (Brief Nat) := [⟨1,"Few",[``few,``quiet],[.sample "Five" (few 5 && !few 6),.sample "Quiet" (quiet && if crowd false ≤ 9 then true else false)]⟩]
run_cmd do
  let found ← Lean.Elab.Command.liftTermElabM (Brief.Probe.survey ``compared (tools := [``crowd]))
  unless found.toList.map (·.2) == [.alive "GamelibTest.BriefProbe.few: 5 → 16",.alive "GamelibTest.BriefProbe.quiet: false → true"] do throwError "{repr found}"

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
/--
error: sample 'Fits' compares a value with itself
sample label 'Fits' is repeated
-/
#guard_msgs in run_cmd guardBriefSamples twice ``twice (broken := [("Fits",false)])

-- A false statement in `broken` cannot save a sample that tests nothing.
/--
error: sample 'Good' reads nothing from the design
sample 'Same' compares a value with itself
-/
#guard_msgs in run_cmd guardBriefSamples empty ``empty (broken := [("Good",false),("Same",false),("Enough…",false),("One size",false)])

-- The same sample runs with another definition in its place.
private def low : Nat := 2
private def paper : Rat := 2
run_cmd guardBriefSamples good ``good (swaps := [("A jump…",``jump,``low)])
/--
error: sample 'The body is light' also passes with 'GamelibTest.BriefProbe.paper' in place of 'GamelibTest.BriefProbe.mass'
'GamelibTest.BriefProbe.low' and 'GamelibTest.BriefProbe.mass' have different types
sample 'The body is light' does not read 'GamelibTest.BriefProbe.jump'
unknown swapped sample 'The bod y…'
-/
#guard_msgs in run_cmd guardBriefSamples good ``good (swaps := [("The body is…",``mass,``paper),("The body is…",``mass,``low),("The body is…",``jump,``low),("The bod y…",``mass,``paper)])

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

-- The message names all samples that the check cannot read alone.
def local_ : List (Brief Nat) := let n := gap; [⟨1,"Local",[``gap],[.sample "First" (n == 3),.sample "Free" (gap == 3),.sample "Second" (n < 4)]⟩]
/--
error: sample 'First' depends on a local variable of 'GamelibTest.BriefProbe.local_'
sample 'Second' depends on a local variable of 'GamelibTest.BriefProbe.local_'
-/
#guard_msgs in run_cmd guardBriefSamples local_ ``local_

-- Lean splits a list of 33 or more entries. `Brief.fails` keeps each statement a `Bool`.
private def rules : List (Brief Nat) := [
  ⟨1,"Low",[``jump],[
    .sample "Rule 0" (jump ≤ 0+4), .sample "Rule 1" (jump ≤ 1+4), .sample "Rule 2" (jump ≤ 2+4),
    .sample "Rule 3" (jump ≤ 3+4), .sample "Rule 4" (jump ≤ 4+4), .sample "Rule 5" (jump ≤ 5+4),
    .sample "Rule 6" (jump ≤ 6+4), .sample "Rule 7" (jump ≤ 7+4), .sample "Rule 8" (jump ≤ 8+4),
    .sample "Rule 9" (jump ≤ 9+4), .sample "Rule 10" (jump ≤ 10+4), .sample "Rule 11" (jump ≤ 11+4),
    .sample "Rule 12" (jump ≤ 12+4), .sample "Rule 13" (jump ≤ 13+4), .sample "Rule 14" (jump ≤ 14+4),
    .sample "Rule 15" (jump ≤ 15+4), .sample "Rule 16" (jump ≤ 16+4), .sample "Rule 17" (jump ≤ 17+4)]⟩,
  ⟨2,"High",[``jump],[
    .sample "Rule 18" (jump ≤ 18+4), .sample "Rule 19" (jump ≤ 19+4), .sample "Rule 20" (jump ≤ 20+4),
    .sample "Rule 21" (jump ≤ 21+4), .sample "Rule 22" (jump ≤ 22+4), .sample "Rule 23" (jump ≤ 23+4),
    .sample "Rule 24" (jump ≤ 24+4), .sample "Rule 25" (jump ≤ 25+4), .sample "Rule 26" (jump ≤ 26+4),
    .sample "Rule 27" (jump ≤ 27+4), .sample "Rule 28" (jump ≤ 28+4), .sample "Rule 29" (jump ≤ 29+4),
    .sample "Rule 30" (jump ≤ 30+4), .sample "Rule 31" (jump ≤ 31+4), .sample "Rule 32" (jump ≤ 32+4),
    .sample "Rule 33" (jump ≤ 33+4), .sample "Rule 34" (jump ≤ 34+4), .sample "Rule 35" (jump ≤ 35+4)]⟩]
run_cmd guardBriefSamples rules ``rules (broken := [
  Brief.fails "Rule 0" (0+4 < jump), Brief.fails "Rule 1" (1+4 < jump), Brief.fails "Rule 2" (2+4 < jump),
  Brief.fails "Rule 3" (3+4 < jump), Brief.fails "Rule 4" (4+4 < jump), Brief.fails "Rule 5" (5+4 < jump),
  Brief.fails "Rule 6" (6+4 < jump), Brief.fails "Rule 7" (7+4 < jump), Brief.fails "Rule 8" (8+4 < jump),
  Brief.fails "Rule 9" (9+4 < jump), Brief.fails "Rule 10" (10+4 < jump), Brief.fails "Rule 11" (11+4 < jump),
  Brief.fails "Rule 12" (12+4 < jump), Brief.fails "Rule 13" (13+4 < jump), Brief.fails "Rule 14" (14+4 < jump),
  Brief.fails "Rule 15" (15+4 < jump), Brief.fails "Rule 16" (16+4 < jump), Brief.fails "Rule 17" (17+4 < jump),
  Brief.fails "Rule 18" (18+4 < jump), Brief.fails "Rule 19" (19+4 < jump), Brief.fails "Rule 20" (20+4 < jump),
  Brief.fails "Rule 21" (21+4 < jump), Brief.fails "Rule 22" (22+4 < jump), Brief.fails "Rule 23" (23+4 < jump),
  Brief.fails "Rule 24" (24+4 < jump), Brief.fails "Rule 25" (25+4 < jump), Brief.fails "Rule 26" (26+4 < jump),
  Brief.fails "Rule 27" (27+4 < jump), Brief.fails "Rule 28" (28+4 < jump), Brief.fails "Rule 29" (29+4 < jump),
  Brief.fails "Rule 30" (30+4 < jump), Brief.fails "Rule 31" (31+4 < jump), Brief.fails "Rule 32" (32+4 < jump),
  Brief.fails "Rule 33" (33+4 < jump), Brief.fails "Rule 34" (34+4 < jump), Brief.fails "Rule 35" (35+4 < jump)])

/-! Texts and names. No two actions may need the same finger. -/

private inductive Finger where | thumb | index | ring deriving BEq
private def pads : List (String × Finger) := [("jump",.thumb),("fire",.index),("block",.ring)]
private def grip : List (Brief Nat) := [⟨1,"Pads",[``pads],[
  .sample "One finger each" (pads.all fun a => pads.all fun b => a.1 == b.1 || a.2 != b.2),
  .sample "One action each" ((pads.map (·.1)).eraseDups.length == pads.length)]⟩]
run_cmd do
  let found ← Lean.Elab.Command.liftTermElabM (Brief.Probe.survey ``grip)
  unless found.toList.map (·.2) == [.alive "GamelibTest.BriefProbe.pads: thumb → index",.alive "GamelibTest.BriefProbe.pads: 'jump' → 'fire'"] do throwError "{repr found}"
-- A label that nobody reads makes no sample alive.
private def titled : String × String × Nat := ("low","high",4)
private def title : List (Brief Nat) := [⟨1,"Title",[``titled],[.sample "Same" (titled.1 == titled.1)]⟩]
/-- error: sample 'Same' passed after 4 changes of the design -/
#guard_msgs in run_cmd guardBriefSamples title ``title

/-! A changed list can be too short for a read. The message of the read stays quiet, in the tasks of the sample too, and such a failure alone proves nothing. -/

private def lanes : Array Nat := #[5,6,7]
private def lane : Nat := 2
private def reads : List (Brief Nat) := [⟨1,"Lanes",[``lanes],[
  .sample "Third lane" (lanes[lane]! == 7),
  .sample "Read in tasks" ((((List.range 3).map fun i => Task.spawn fun _ => lanes[i]!).map Task.get).sum == 18),
  .sample "Only the read" (lanes.contains lanes[lane]!)]⟩]
run_cmd do
  let quiet ← IO.mkRef ""
  let note (s : String) : BaseIO Unit := quiet.modify (· ++ s)
  let stream : IO.FS.Stream := {flush := pure (), read := fun _ => pure .empty, write := fun b => note (String.fromUTF8! b), getLine := pure "", putStr := fun s => note s, isTty := pure false}
  let old ← IO.setStderr stream
  let found ← Lean.Elab.Command.liftTermElabM (Brief.Probe.survey ``reads)
  let _ ← IO.setStderr old
  unless (← quiet.get) == "" do throwError "{← quiet.get}"
  unless found.toList.map (·.2) == [.alive "GamelibTest.BriefProbe.lane: 2 → 0",
    .alive "GamelibTest.BriefProbe.lanes: 5 → 16",.shaken "GamelibTest.BriefProbe.lanes: without entry 1"] do throwError "{repr found}"

-- This sample reads outside of its list from the start, so a message says nothing about a change.
private def early : List (Brief Nat) := [⟨1,"Lanes",[``lanes],[.sample "Always outside" (lanes[9]! + lanes.size == 3)]⟩]
run_cmd do
  let quiet : IO.FS.Stream := {flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (), getLine := pure "", putStr := fun _ => pure (), isTty := pure false}
  let old ← IO.setStderr quiet
  let found ← Lean.Elab.Command.liftTermElabM (Brief.Probe.survey ``early)
  let _ ← IO.setStderr old
  unless found.toList.map (·.2) == [.alive "GamelibTest.BriefProbe.lanes: without entry 1"] do throwError "{repr found}"

/-! A busy computer must not change a result. Many threads work during this check. -/

/-- Run `act` while `count` threads do nothing useful. -/
private def crowded {A : Type} (count : Nat) (act : Lean.MetaM A) : Lean.MetaM A := do
  let stop ← IO.mkRef false
  for _ in [0:count] do
    let _ ← (IO.asTask (do while !(← stop.get) do pure () : IO Unit) .dedicated : BaseIO _)
  try act finally stop.set true
/-- Each change needs about a quarter of a second on a quiet computer and still passes. -/
private def work (n : Nat) : Bool := (List.range n).foldl (fun h x => mixHash h (hash x)) 7 != 3
private def busy : List (Brief Nat) := [⟨1,"Steps",[``steps],[.sample "Work" (steps == 4 || work 1500000)]⟩]
private def endless : List (Brief Nat) := [⟨1,"Steps",[``steps],[.sample "Endless" (steps == 4 || spin 1000000000000)]⟩]
run_cmd do
  let found ← Lean.Elab.Command.liftTermElabM (crowded 4 (Brief.Probe.survey ``busy (tools := [``work]) (patience := 1)))
  unless found.toList.map (·.2) == [.idle 2] do throwError "{repr found}"
-- A change without an end is still late after the longer wait.
run_cmd do
  let found ← Lean.Elab.Command.liftTermElabM (Brief.Probe.survey ``endless (patience := 1))
  unless found.toList.map (·.2) == [.late 2 2] do throwError "{repr found}"

/-! No number alone gives two actions the same key. A copy of a list entry does. -/
private def keys : List (Nat × Nat) := [(1,5),(2,9),(3,11),(4,20)]
private def bound : List (Brief Nat) := [⟨1,"Keys",[``keys],[.sample "Each action has its own key" ((keys.map (·.2)).eraseDups.length == keys.length)]⟩]
run_cmd do
  let found ← Lean.Elab.Command.liftTermElabM (Brief.Probe.survey ``bound)
  let [(_,.alive text)] := found.toList | throwError "{repr found}"
  unless text.endsWith "entry 2 → a copy of entry 1" do throwError text

/-! A large design has several files in one folder. The check changes the definitions of all of them, and never the ones of other folders. -/
run_cmd do
  let env ← Lean.getEnv
  let near := env.setMainModule `Gamelib.Tactic.Brief.Probe.File
  let alone := env.setMainModule `File
  unless Brief.Probe.owned env ``jump && !Brief.Probe.owned env ``Brief.Probe.owned do throwError "the file does not own its definitions"
  unless Brief.Probe.owned near ``Brief.Probe.owned && !Brief.Probe.owned near ``Nat.add do throwError "the folder does not own its modules"
  if Brief.Probe.owned alone ``Brief.Probe.owned then throwError "a file without a folder owns a library"

end GamelibTest.BriefProbe
