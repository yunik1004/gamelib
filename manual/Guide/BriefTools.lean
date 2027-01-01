import VersoManual
import Gamelib.Tactic.Brief
import Gamelib.Tactic.Brief.Aims
import Gamelib.Tactic.Brief.Draft
import Gamelib.Tactic.Brief.Flow
import Gamelib.Tactic.Brief.Hooks
import Gamelib.Tactic.Brief.Measure
import Gamelib.Tactic.Brief.Probe
import Gamelib.Tactic.Brief.Trace
import Gamelib.Tactic.Brief.Whole
import Gamelib.Tactic.Brief.World.Guard
import Gamelib.Verification.Balance.Choice
import Gamelib.Verification.Balance.Lab
import Gamelib.Verification.Evaluation.Brief
import Gamelib.World.Rules.Walk

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Work on a brief" =>
%%%
tag := "brief-tools"
%%%

{ref "briefs"}[Write a brief for a game] first. These commands help you while the brief grows, and after people played the game.

* Each day: {ref "brief-draft"}[run a few rows], {ref "brief-samples"}[find samples that test nothing] and {ref "brief-fast"}[keep the trials fast].
* Each new version: {ref "brief-sample-rows"}[compare the rows with the last version] and {ref "brief-aims"}[record play tests].
* The plan of play: {ref "brief-flow"}[gaps in the flow], {ref "brief-measure"}[times of trial games] and {ref "brief-hooks"}[common mistakes].
* A design without a world: {ref "brief-whole"}[questions, controls and units].
* Other documents: {ref "brief-sources"}[sources and their conflicts].

# Run only the rows that you change
%%%
tag := "brief-draft"
%%%

A brief with many trial games can need minutes. {name Gamelib.DesignDoc.Brief.draft}`Brief.draft` runs the samples of a few rows and shows the time of each one.
A failed sample also shows the values that it compared.

Import `Gamelib.Tactic.Brief.Draft`.

```lean
namespace BriefExamples.Draft
open Gamelib.DesignDoc

def wins : List Nat := [48,75]
def rows : List (Brief Nat) := [
  ⟨1,"Two maps",[``wins],[.sample "There are two maps" (wins.length == 2)]⟩,
  ⟨2,"Fair maps",[``wins],[.sample "The best map gives at most 60 wins" (wins.foldl max 0 ≤ 60)]⟩]
#guard_msgs (drop all) in run_cmd Brief.draft ``rows ["2"]
end BriefExamples.Draft
```

The message of the last line is "row 2, FAILED in 0.0 s: The best map gives at most 60 wins", and below it "75 ≤ 60 is false".

1. Write the command below the definition of the brief and above the guards. Write `#exit` in the next line, so that Lean stops there.
2. Give the keys of the rows as texts. An empty list runs all rows and shows which samples are slow.
3. Remove both lines at the end. The command always gives a warning, so a build with `warningAsError` reminds you.

A row that you do not run can fail because of your change. Run the whole brief before you save it.

# Check the rows and their changes
%%%
tag := "brief-sample-rows"
%%%

The brief specifies a delay and a sound. Check the delay in milliseconds.
Keep the listening test open after the timing check passes.

Import `Gamelib.Tactic.Brief`, `Gamelib.Verification.Evaluation.Brief`.

```lean
open Gamelib.DesignDoc
namespace BriefExamples.Rows
def cueDelay := 80
def chime := "bell"
def rows : List (Brief Nat) :=
  [⟨1,"Cue delay",[``cueDelay],[.sample "100 ms limit" (cueDelay ≤ 100)]⟩,
   ⟨2,"Sound",[``chime,``cueDelay],[.sample "ID" (chime == "bell"),
     .review "Listen for the bell during speech"]⟩]
run_cmd guardBrief [1,2] rows
#guard Brief.unsampled rows == []
def previous : List (Brief.Baseline Nat) :=
  [⟨1,"Cue delay",["100 ms limit"]⟩, ⟨2,"Sound",[]⟩]
run_cmd guardBriefRevision previous rows
def expanded := rows ++ [⟨3,"Caption",[``chime],[.sample "Text present" (!chime.isEmpty)]⟩]
run_cmd guardBriefRevision previous expanded [1,2,3]
def corrected : List (Brief Nat) :=
  [⟨1,"Cue delay",[``cueDelay],[.sample "At most 100 ms" (cueDelay ≤ 100)]⟩] ++ expanded.tail
def edits : List (Brief.Correction Nat) :=
  [⟨1,"100 ms limit","At most 100 ms","Include the upper endpoint."⟩]
run_cmd guardBriefRevision previous corrected [1,2,3] edits
#guard Brief.outstanding rows == [(2,.review "Listen for the bell during speech")]
def questions := Brief.designReviews rows fun row index => s!"{row}-{index}"
#guard questions.map (·.key) == ["2-0"]
#guard (Lean.toJson rows).getArr?.toOption.any (·.size == 2)
end BriefExamples.Rows
```

Give {name Gamelib.DesignDoc.guardBrief}`guardBrief` the keys from the source in order.
Use each key once. Its printed form must not be blank.
Give each sample a distinct label within its row.
Use double backticks to link a declaration. A link checks the name only.
Use {name Gamelib.DesignDoc.Brief.outstanding}`Brief.outstanding` to list failed samples and other findings.
Use {name Gamelib.DesignDoc.Brief.unsampled}`Brief.unsampled` to find keys without a sample.
A failed sample still counts as a test.

Keep alternatives under `.option` and incompatible conditions under `.conflict`.
Use {name Lean.toJson}`Lean.toJson` to export the rows for review. Keep the Lean file to rerun the checks.
Set `requireSamplesOnly` to true if each finding must be a passing sample.

## Change a checked brief
%%%
tag := "brief-revision"
%%%

Save each {name Gamelib.DesignDoc.Brief.baseline}`Brief.baseline` after review. Keep that copy separate.
In this example, the previous sound row had no sample.
{name Gamelib.DesignDoc.guardBriefRevision}`guardBriefRevision` accepts the new sound check.
It rejects a missing delay check, a changed title or a repeated label in one row.
To add a caption row, also give the full new list of expected keys.
The old rows must stay in the same relative order. The new row can go anywhere in the list.
Keep the expected keys separate from the rows so a missing row fails the check.
To change a sample label, give a list of {name Gamelib.DesignDoc.Brief.Correction}`Brief.Correction` after the keys.
Each entry has the key, both labels and the reason. Each old label needs a separate replacement.
The check rejects a blank reason. It cannot verify the reason.
Compare the Lean expressions separately. Two tests can have the same label and different limits.

## Ask an evaluator about a brief
%%%
tag := "brief-questions"
%%%

{name Gamelib.DesignDoc.Brief.designReviews}`Brief.designReviews` makes one question for each review.
{name Gamelib.DesignDoc.Brief.limitQuestions}`Brief.limitQuestions` asks whether an assumed, an advised or a fitted limit fits its aim. It sends a few lines in place of the brief.
{name Gamelib.DesignDoc.Brief.opinions}`Brief.opinions` turns the answers into opinions for the brief.
It refuses an evaluator that accepted a decoy. Call it once and store the result.
{name Gamelib.DesignDoc.Brief.hear}`Brief.hear` adds the stored opinions to the aims.
Use the row key and the review index to make a unique key. Each row starts at index zero.
A prediction leaves the original review open.

# Reject samples that test nothing
%%%
tag := "brief-samples"
%%%

A sample such as `gap == gap` passes whatever the design says. {name Gamelib.DesignDoc.guardBriefSamples}`guardBriefSamples`
changes the design in many small ways and runs each sample again. It reports a sample that never fails.
A change makes a number larger or zero, removes a list entry, turns a truth value around, repeats a text or a
constant, or replaces a list entry by a copy of the entry before it. If a sample fails only because a changed list is too short for a read such as `a[i]!`, the check reports it as
not decided.

A large design can have several files in one folder, such as `Game.Rules` and `Game.Levels`. A brief in one of them also tests
the definitions of the others that it imports.

Two files also make a design with many trial games much faster. Lean interprets the functions of the file that it checks.
It runs the functions of imported files as compiled code if the library in your `lakefile.toml` has the line
`precompileModules = true`. Put the rules, the players and the function that plays one game into the first file.
Put the results and the brief into the second one. Compiled code computes each definition without arguments as soon as
another file imports it. So keep a definition that plays many games out of the files that others import.

Import `Gamelib.Tactic.Brief.Probe`.

```lean
namespace BriefExamples.Probe
open Gamelib.DesignDoc

def jump : Nat := 4
def gap : Nat := 3
def doors : List String := ["hall","cellar"]
def good : List (Brief Nat) := [⟨1,"Gap",[``gap],[
  .sample "A jump crosses the gap" (gap < jump),
  .sample "The cellar has a door" (doors.contains "cellar")]⟩]
run_cmd guardBriefSamples good ``good

def empty : List (Brief Nat) := [⟨1,"Gap",[``gap],[.sample "The gap is right" (gap == gap)]⟩]
/-- error: sample 'The gap is right' passed after 2 changes of the design -/
#guard_msgs in run_cmd guardBriefSamples empty ``empty
end BriefExamples.Probe
```

1. Write all samples in the definition of the brief.
2. List definitions with settings of the test, such as the number of runs, in `tools`. A test with zero runs fails for no
   useful reason.
3. If a sample needs a special change, such as a lock that disappears, or if it plays many games, write a faulty version of
   one definition. Name both in `swaps`, for example ("The cellar…",\`\`doors,\`\`oneDoor). The check runs the same sample with the faulty version, and it must fail.
   A label can be short if it ends with `…`.
4. If `swaps` is too slow, write the statement about a broken version in `broken`. The check fails if the broken version passes too.
   It cannot compare your statement with the sample, so copy the statement with care.
5. If nothing can break a sample, remove it. Name it in `fixed` only for a good reason.

A sample that fails once can still be weak. The check does not judge whether a limit is the right one.

# State the aim behind each row
%%%
tag := "brief-aims"
%%%

A sample shows that the design meets a limit. It does not show why the limit is right or what the player gains.
Add a {name Gamelib.DesignDoc.Brief.Aim}`Brief.Aim` to each row. Give each sample a
{name Gamelib.DesignDoc.Brief.Basis}`Brief.Basis`, and give each review a list of play tests.

Import `Gamelib.Tactic.Brief.Aims`.

```lean
namespace BriefExamples.Aims
open Gamelib.DesignDoc

def climb : Nat := 20
def cliff : Nat := 24
def rows : List (Brief Nat) := [⟨1,"Cliff",[``cliff],[
  .sample "One climb is too short" (climb < cliff), .review "Watch a new player at the cliff."]⟩]
def version : String := Brief.version (climb,cliff)
def aims (results : List Brief.Play) : List (Brief.Aim Nat) := [⟨1,"The player learns to rest.",[
  .limit "One climb is too short" (.derived [``climb,``cliff] "The cliff is higher than one climb."),
  .play "Watch a new player at the cliff." results],[]⟩]

/-- error: row '1' is not confirmed -/
#guard_msgs in run_cmd guardBriefAims rows (aims []) version
run_cmd guardBriefAims rows (aims []) version (admitted := [1])

def test : Brief.Play := ⟨version,"2026-12-23","tester 1",true,"The player rested on the ledge."⟩
run_cmd guardBriefAims rows (aims [test]) version
#guard Brief.unconfirmed rows (aims [{ test with version := "old" }]) version ==
  [(1,[.outdated "Watch a new player at the cliff."])]

-- An AI evaluator found the limit good. The row is still not confirmed.
def answer : Brief.Opinion := ⟨"evaluator 1","2026-12-24","text 1","fits","The player sees why to rest."⟩
def heard : List (Brief.Aim Nat) := (aims []).map fun a =>
  { a with evidence := a.evidence ++ [Brief.Evidence.opinion "One climb is too short" [answer]] }
run_cmd guardBriefAims rows heard version (admitted := [1])
run_cmd do
  let now := Brief.standing (← Lean.getEnv) rows heard version [(1,"One climb is too short","text 1")]
  unless now.all fun s => s.calculated == ["One climb is too short"] && s.opinions.length == 1 &&
    s.played == [] && s.unsupported == ["Watch a new player at the cliff."] do throwError "wrong kinds"
end BriefExamples.Aims
```

Admit each row that nobody has confirmed. The check fails if the list hides a row. Mark a limit as `fitted` if you
set it after you saw the result, and as {name Gamelib.DesignDoc.Brief.Basis.unrecorded}`Basis.unrecorded` if
nobody knows. {name Gamelib.DesignDoc.Brief.version}`Brief.version` changes with the design, so
old play tests become outdated. The check cannot tell whether an aim is good or a reason is true.

Store the answers of AI evaluators as {name Gamelib.DesignDoc.Brief.Opinion}`Brief.Opinion`. They confirm nothing.
{name Gamelib.DesignDoc.Brief.standing}`Brief.standing` lists proofs, passed samples, play tests and opinions
separately. An opinion about an older text goes into `outdated`. If you change a limit because of an opinion, give it
the basis `advised`.

# Find gaps in the flow of play
%%%
tag := "brief-flow"
%%%

Write what most players do, in order. Give each {name Gamelib.DesignDoc.Flow.Beat}`Beat` a time, a role, a strain
from zero to ten, a reward, a piece of story and a list of pictures and sounds.
{name Gamelib.DesignDoc.Flow.issues}`Flow.issues` finds what is missing.

Import `Gamelib.Tactic.Brief.Flow`.

```lean
namespace BriefExamples.Play
open Gamelib.DesignDoc

def flow : Flow := {beats := [
  {name := "Meadow", seconds := 30, role := .teach, skill := "climb", strain := 1, art := ["grass"]},
  {name := "Cliff", seconds := 45, role := .test, skill := "climb", strain := 6, art := ["cliff"]}]}
#guard flow.issues == [.steep "Cliff" 1 6,.unrewarded "Cliff" 75,.noStory]

def aims (gaps : List String) : List (Brief.Aim Nat) := [⟨1,"Feels the height.",[],gaps⟩]
run_cmd guardBriefFlow (aims flow.gaps) 1 flow
/--
error: row '1' hides a gap: The strain jumps from 1 to 6 at 'Cliff'.
row '1' hides a gap: The player gets no reward for 75 seconds up to 'Cliff'.
row '1' hides a gap: No beat tells the player about the world.
-/
#guard_msgs in run_cmd guardBriefFlow (aims []) 1 flow
end BriefExamples.Play
```

{name Gamelib.DesignDoc.guardBriefFlow}`guardBriefFlow` accepts a flow with issues only if the aim of its row
lists them. Change the limits `quiet`, `push` and `rise` for your game. The times and the strain are
estimates until a person plays. The check cannot tell whether a reward is worth its effort.

# Compare the flow with trial games
%%%
tag := "brief-measure"
%%%

Measure each part of the game with {name Gamelib.DesignDoc.Flow.measured}`Flow.measured`. Give it one attempt for each player.
{name Gamelib.DesignDoc.Flow.clashes}`Flow.clashes` finds times that nobody can reach and an easy beat that causes more trouble than a hard one.

Import `Gamelib.Tactic.Brief.Measure`.

```lean
namespace BriefExamples.Measure
open Gamelib.DesignDoc Flow

/-- Two players try each beat. Each one has 30 seconds. -/
def measures : List Measure := [
  measured "Meadow" [{seconds := some 5},{seconds := some 7}] 30,
  measured "Gap" [{seconds := some 6,falls := 1},{falls := 3}] 30]
def flow (seconds : Nat) : Flow := {beats := [
  {name := "Meadow", seconds, role := .teach, skill := "run", strain := 1},
  {name := "Gap", seconds := 10, role := .test, skill := "run", strain := 3}]}
#guard (flow 8).clashes measures == []
#guard (flow 4).clashes measures == [.short "Meadow"]
end BriefExamples.Measure
```

For a {name}`Gamelib.World`, {name Gamelib.World.Check.Seen.measure}`Seen.measure` reads the attempts from the events of the played games.
Give the measures to {name Gamelib.DesignDoc.guardBriefFlow}`guardBriefFlow` too. Computer players do not read, explore or
learn. A flow without a clash still needs a test with people.

# Look for common design mistakes
%%%
tag := "brief-hooks"
%%%

This check is optional. Name a few reasons to go on playing your game. Each kind of reason has a common mistake, and a trial can measure most of these mistakes.

Code cannot tell whether a game is fun. You decide what counts as a mistake: a game can break one of these rules on purpose. Then leave out that reason or the whole check.

Import `Gamelib.Tactic.Brief.Hooks`, `Gamelib.Verification.Balance.Choice`.

```lean
namespace BriefExamples.Hooks
open Gamelib Gamelib.DesignDoc

/-- Mean coins of a new, a usual and an expert player on each road. -/
def roads : List Lab.Way := [⟨"wall",[30,34,35]⟩,⟨"roofs",[12,33,61]⟩]
#guard Lab.unused roads == [] && Lab.obvious? roads == none
/-- With this prize, nobody takes the wall. -/
def draft : List Lab.Way := [⟨"wall",[30,34,35]⟩,⟨"roofs",[31,70,120]⟩]
#guard Lab.unused draft == ["wall"] && Lab.obvious? draft == some "roofs"

def rows : List (Brief Nat) := [⟨1,"Two roads",[``roads],[
  .sample "Each road is the best one for somebody" (Lab.unused roads == []),
  .review "Ask after the run: why did you take this road?"]⟩]
run_cmd guardBriefHooks rows [(.risk,["Each road is…"],[1])]
end BriefExamples.Hooks
```

1. Choose two to five hooks from {name Gamelib.DesignDoc.Brief.Hook.known}`Brief.Hook.known`, or write your own {name Gamelib.DesignDoc.Brief.Hook}`Brief.Hook`. Do not take one that you must force on the game.
2. Read the `trap` of each hook. It asks for the usual mistake.
3. Measure the mistake with the trials of your design. The table below names a function for most of them.
4. If you find the mistake, repair the game, or write why you want it.
5. Name the row in which people judge the fun. Only a play test can show it.

:::table +header
*
  * Question
  * Function
*
  * Is an option always or never the best one?
  * {name Gamelib.Lab.obvious?}`Lab.obvious?`, {name Gamelib.Lab.unused}`Lab.unused`, {name Gamelib.Lab.dullOffers}`Lab.dullOffers`
*
  * Is there a moment to stop, or does everybody go to the end?
  * {name Gamelib.Lab.Pot.issues}`Lab.Pot.issues`
*
  * Does it pay to fail on purpose?
  * {name Gamelib.Lab.feigned}`Lab.feigned`
*
  * Is the end the hardest part?
  * {name Gamelib.Lab.endsHighest}`Lab.endsHighest` for trials, {name Gamelib.DesignDoc.Flow.climax}`Flow.climax` for the plan
*
  * How near to the goal do players lose, and how long is the way back?
  * {name Gamelib.Lab.Defeat.close}`Lab.Defeat.close`, {name Gamelib.Lab.Defeat.slowest}`Lab.Defeat.slowest`
*
  * Is the game decided too early, or is nothing left to wish for?
  * {name Gamelib.Lab.undecided}`Lab.undecided`, {name Gamelib.Lab.wishless}`Lab.wishless`
*
  * Do both uses of one supply matter?
  * {name Gamelib.Lab.neglected}`Lab.neglected`
*
  * Does each thing act on others?
  * {name Gamelib.Lab.loners}`Lab.loners`
:::

{name Gamelib.DesignDoc.guardBriefHooks}`guardBriefHooks` compares names only. It cannot see whether a sample measures the mistake. If a mistake stays, write it with its numbers into the `gaps` of the aim. Do not build tricks against the player, such as a false near miss or chance for real money.

# Answer the questions of a programmer
%%%
tag := "brief-whole"
%%%

A brief can pass all checks above and still leave a programmer with guesses: Where is the camera? Is `late` a number of ticks or of
seconds? What does the key F do?

{name Gamelib.DesignDoc.guardWorldBrief}`guardWorldBrief` asks these questions for a {name}`Gamelib.World`. For another design, use these checks.

* {name Gamelib.DesignDoc.guardBriefWhole}`guardBriefWhole` asks for an answer to each question of a list. Join
  {name Gamelib.DesignDoc.Brief.Question.every}`Question.every` with {name Gamelib.DesignDoc.Brief.Question.screen}`Question.screen`,
  {name Gamelib.DesignDoc.Brief.Question.network}`Question.network` or {name Gamelib.DesignDoc.Brief.Question.table}`Question.table`, and add your own questions.
* {name Gamelib.DesignDoc.guardBriefWires}`guardBriefWires` compares a list of the design with a type of the rules: controls with moves, a screen with
  what the player sees, sounds with events. It finds a key without a rule and a rule that no key reaches.
* {name Gamelib.DesignDoc.guardBriefUnits}`guardBriefUnits` asks for a unit and a meaning of each number in the structures that you name.
* {name Gamelib.DesignDoc.guardBriefBorrowed}`guardBriefBorrowed` lists the modules of gamelib that give rules to the design, and asks for a sentence about each one.
  A reader who builds the game in another program does not have these modules.

Import `Gamelib.Tactic.Brief.Whole`, `Gamelib.World.Rules.Walk`.

```lean
namespace BriefExamples.Whole
open Gamelib Gamelib.DesignDoc

structure Rules where
  walk : Nat := 80
  late : Nat := 2
structure Move where
  go : Option (Int × Int)
  hit : Bool
def speed (r : Rules) (soot : Bool) : Nat := if soot then r.walk/2 else r.walk
def rules := [World.Rules.walk]
def camera : String := "Behind the body, 2.2 m away and 1.7 m high. It slides nearer at a wall."
def rows : List (Brief Nat) := [
  ⟨1,"Walk",[``speed],[.sample "Soot halves the speed" (speed {} true == 40)]⟩,
  ⟨2,"Camera",[``camera],[.review "Look around a corner. The wall must not hide the body."]⟩]

def questions : List Brief.Question := [⟨"Camera","Where is the camera, and what does it do at a wall?"⟩]
run_cmd guardBriefWhole rows questions [("Camera",.rows [2])]
/-- error: question 'Camera' has no answer. Where is the camera, and what does it do at a wall? -/
#guard_msgs in run_cmd guardBriefWhole rows questions []

run_cmd
  guardBriefWires "keys" ["stick","F","escape"] ``Move [("stick",[`go]),("F",[`hit])]
    (loose := [("escape","It opens the menu.")])
  guardBriefUnits [``Rules] [⟨``Rules.walk,"cm in a tick","speed of a body"⟩,
    ⟨``Rules.late,"ticks of 0.2 s","time from the view to the answer of a computer player"⟩]
  guardBriefBorrowed [``rules] [(`Gamelib.World.Rules.Walk,
    "Legs push a body against the ground, and the ground pushes back.")]
end BriefExamples.Whole
```

If a decision is still open, answer with `.undecided` and name the question in `admitted`. The brief then shows the hole to each reader.
The checks compare names and count entries. They cannot tell whether a row answers its question or whether a unit is right, so let somebody who did not write the
brief build a small part of the game from it. This test found more holes than all checks before it.

# Keep a brief with many trials fast
%%%
tag := "brief-fast"
%%%

Several rows often need the same trial games. Play them once and share the result.

Import `Gamelib.Verification.Balance.Lab`.

```lean
namespace BriefExamples.Fast
open Gamelib Lab

/-- The result of 2000 throws. Nothing runs before somebody reads it. -/
def throws : Thunk Trial := .mk fun _ => trial 2000 fun dice => (dice.chance 70).1
#guard 65/100 < throws.get.rate && throws.get.rate < 75/100
#guard throws.get.wins.size == 2000
end BriefExamples.Fast
```

1. Put the rules, the players and the shared results into `Game.lean`, and the rows into `Brief.lean`. Lean runs an imported file as compiled code if the library has `precompileModules = true`.
2. Write each shared result as a `Thunk`, as in the example. A plain constant runs at each load of the file, also for a reader who needs only one number.
3. Read the `Thunk` with `.get` before you start tasks of your own that need it. Tasks that wait for each other's result can stop for ever.
4. Give slow samples a faulty design in `swaps` or a broken version in `broken`, so that {name Gamelib.DesignDoc.guardBriefSamples}`guardBriefSamples` plays them once more and not 48 times.
5. Run the guards in one command with {name Gamelib.DesignDoc.Brief.together}`Brief.together`. Then the rows are evaluated once, and you see all failures at the same time.

If you meet one of these messages, look here first:

* `undefined symbol` when a design loads: the main file of your library does not import a module that the design uses.
* `unknown identifier 'guardBriefSamples'`: import `Gamelib.Tactic.Brief.Probe`. The guards for the whole brief are in `Gamelib.Tactic.Brief.Whole`, and the draft command is in `Gamelib.Tactic.Brief.Draft`.
* `List (String × Prop)` in a long `broken` list: write each entry with {name Gamelib.DesignDoc.Brief.fails}`Brief.fails`.
* `unexpected identifier; expected '}'`: a new line inside `{a := 1, b := 2}` must start in the column of the first field.

# Record what each source says
%%%
tag := "brief-sources"
%%%

A brief can follow several sources, such as a cue sheet and a sketch. Record what each one says, and which rows use it.

Import `Gamelib.Tactic.Brief.Trace`.

```lean
namespace BriefExamples.Sources
open Gamelib.DesignDoc
def delay := 80
def display := "Bell"
def rows : List (Brief Nat) :=
  [⟨1,"Cue",[``display],[.sample "timing" (delay ≤ 100)]⟩]
#guard (Brief.auditCitations rows [20,35,42] [(1,[20,42])]).toOption == some [35]
def sources := [(20,"Cue sheet"), (35,"Sketch"), (42,"Audio brief")]
def notes : List (Nat × List (Brief.Note Nat)) := [(1,[
  .reported 20 "Opening" "Start at 80 ms",
  .reported 42 "Bell" "Start at 90 ms",
  .dispute 20 42 "Start time" (some "Use the cue sheet for this test"),
  .assumed "One clock drives both cues", .unknown "Which clock does the mixer use?"])]
#guard (Brief.auditNotes rows sources notes).toOption == some [35]
#guard Brief.rowsCitingOnly notes (fun id _ => id == 20) == []
#guard Brief.rowsCitingOnly notes (fun id _ => [20,42].contains id) == [1]
#guard Brief.rowsByLocation notes [(20,"Opening"), (20,"Ending"), (42,"Bell")] ==
  [((20,"Opening"),[1]), ((20,"Ending"),[]), ((42,"Bell"),[1])]
#guard Brief.rowsByReportGroup notes (fun id loc => some (id,loc))
  [[(20,"Opening"),(42,"Bell")],[(20,"Ending"),(42,"Bell")]] == [[1],[]]
#guard Brief.missingReports notes [(1,20,"Opening"), (1,20,"Ending")] == [(1,20,"Ending")]
#guard Brief.unexpectedReports notes 20 [(1,"Opening")] == []
#guard Brief.unexpectedReports notes 20 [(1,"Ending")] == [(1,"Opening")]
def ending := ((20,"Ending"),(42,"Bell"))
def fade := ((20,"Opening"),(42,"Fade"))
#guard Brief.missingCitationPairs notes [ending,fade] == [(none,ending),(some 1,fade)]
run_cmd guardBriefNotes rows (sources.filter fun s => s.1 != 35) notes
#guard Brief.openNotes notes == [(1,.unknown "Which clock does the mixer use?")]
def inconsistent : List (Brief.Note Nat) := [
  .reported 20 "Opening" "Start at 80 ms", .reported 20 "Opening" "Start at 90 ms",
  .disputeWithin 20 "Start time" none]
#guard (Brief.auditNotes rows sources [(1,inconsistent)]).toOption == some [35,42]
#guard Brief.conflictKeys rows notes == []
#guard Brief.conflictKeys rows [(1,inconsistent)] == [1]
run_cmd do
  let scopes := [`BriefExamples.Sources]
  let .ok saved := Brief.snapshot (← Lean.getEnv) scopes ``rows |
    throwError "Cannot capture the cue checks"
  unless saved.any (·.key == "BriefExamples.Sources.delay") do
    throwError "Missing delay"
end BriefExamples.Sources
```

Give {name Gamelib.DesignDoc.Brief.auditCitations}`Brief.auditCitations` an independent list of source IDs.
The cue cites sections 20 and 42. Section 35 still needs review.
The check reports an unknown ID or a missing citation list. It cannot verify the meaning of the text.

Use {name Gamelib.DesignDoc.Brief.Note}`Brief.Note` to record what each source says.
Here, the sources disagree. The test uses the cue sheet.
{name Gamelib.DesignDoc.Brief.auditNotes}`Brief.auditNotes` requires a statement from each disputed source in that row.
A local decision, assumption or question cannot replace a source statement.

Use {name Gamelib.DesignDoc.Brief.Note.disputeWithin}`disputeWithin` when both statements come from one source.
Keep the two statements in the same row. The check rejects a repeated statement with a new locator.

Use {name Gamelib.DesignDoc.guardBriefNotes}`guardBriefNotes` when every source must have a citation.
The example limits the catalog to the two sources for the cue.
With the full catalog, Lean reports the unused source 35. Note indices start at zero.

Use {name Gamelib.DesignDoc.Brief.openNotes}`Brief.openNotes` to list open questions and disputes that have no decision.
Use {name Gamelib.DesignDoc.Brief.conflictKeys}`Brief.conflictKeys` to count affected rows.
The cue has a decision in the first example. The question about the clock stays open.
The second example has two start times and no decision, so row 1 needs review.
A separate conflict finding keeps the row in the result even after a local decision.

## Find the rows that use a section
%%%
tag := "brief-citations"
%%%

These queries read the notes of the example above.

Use {name Gamelib.DesignDoc.Brief.rowsCitingOnly}`Brief.rowsCitingOnly` to find rows
that rely on one source or a group of locations. The cue row cites two sources.
The first filter rejects it. The second accepts both sources. The assumption
and the question do not affect either result.

Use {name Gamelib.DesignDoc.Brief.rowsByLocation}`Brief.rowsByLocation` to check individual sections.
Row 1 cites the opening of the cue sheet. The empty list for the ending shows that
no row reports a statement from that section. Source IDs and section names must match exactly.

Use {name Gamelib.DesignDoc.Brief.rowsByReportGroup}`Brief.rowsByReportGroup` to find rows that cite several sections together.
The example uses the source ID and section name as the key. Row 1 cites both the opening and the bell.
No row cites both the ending and the bell. Check the sample separately to see which cues it compares.

Use {name Gamelib.DesignDoc.Brief.missingReports}`Brief.missingReports` to check each required row.
The example returns the missing citation for row 1. A citation in another row cannot satisfy it.
You can change the wording of a statement without changing this result.

Use {name Gamelib.DesignDoc.Brief.unexpectedReports}`Brief.unexpectedReports` to find extra citations from one source.
If the cue sheet permits only the ending in row 1, the check returns the opening.
It ignores the bell because that citation uses source 42.

Use {name Gamelib.DesignDoc.Brief.missingCitationPairs}`Brief.missingCitationPairs` when one citation requires another.
Each row that cites the opening must cite the fade too. The key is `some 1` because row 1 omits the fade.
The key is `none` when no row cites the first location, as for the ending.
Skip the results without a key if the first location can be absent.

## Find changed checks in a brief
%%%
tag := "brief-snapshot"
%%%

Keep a record of the brief definition and local helpers. Include the display label
even when the check uses only the delay.

Pass a quoted definition name to {name Gamelib.DesignDoc.Brief.snapshot}`Brief.snapshot`.
Give the definition an explicit type of `List (Brief K)` and no parameters.
Lean reads the links from that definition.
Save the result with {name Lean.toJson}`Lean.toJson`. Compare it after each edit.
Use the same namespaces and Lean version. A changed hash tells you where to review the code.
It cannot tell you which inputs changed. The snapshot excludes helpers outside the selected namespaces.
