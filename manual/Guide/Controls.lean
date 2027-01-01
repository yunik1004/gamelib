import VersoManual
import Gamelib.Interaction.Menu
import Gamelib.Logic.Bands.Conflict
import Gamelib.Logic.Bands.Priority
import Gamelib.Logic.Bands.Repair
import Gamelib.Logic.Bands.WeightedFit
import Gamelib.Space.Clearance.Region
import Gamelib.Space.Rect
import Gamelib.Time.Cadence
import Gamelib.Time.Cadence.Trace
import Gamelib.Verification.Response
import Gamelib.World.Basic

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Keys, screens and input areas" =>
%%%
tag := "controls"
%%%

These checks read key bindings, screen layouts and input areas as data. To let a player control a {name}`Gamelib.World`, see {ref "show-input"}[buttons and gestures].

* Keys: {ref "controls-explain-why-live-controls-fail"}[find an input that has no key].
* Timing: {ref "controls-event-gaps"}[gaps between events] and {ref "controls-constrain-a-repeating-event-by-its-deadlines"}[deadlines of a repeating event].
* Screens: {ref "modeling-map-pointer"}[map a pointer to a panel] and {ref "modeling-find-the-first-failing-pixel"}[the first pixel that fails].

For menus with a controller, see {ref "controls-focus-and-dialogs"}[settings, focus and dialogs].

# Check the time between events
%%%
tag := "controls-event-gaps"
%%%

Check a series of returns in milliseconds. Each return must follow the previous one
by 200 to 1000 ms. Both limits are valid.

Import `Gamelib.Time.Cadence.Trace`.

```lean
open Gamelib
#guard Cadence.checkGaps ⟨200,1000,by decide⟩ [0,200,1200]
#guard Cadence.firstGapViolation ⟨200,1000,by decide⟩ [0,200,399] == some (200,399)
#guard !Cadence.checkGaps ⟨0,1000,by decide⟩ [200,200]
#guard !Cadence.checkGaps ⟨0,1000,by decide⟩ [200]
```

{name Gamelib.Cadence.checkGaps}`Cadence.checkGaps` needs at least two times in strictly increasing order.
{name Gamelib.Cadence.firstGapViolation}`Cadence.firstGapViolation` returns the first invalid pair in input order.
It returns `none` if no pair exists or all pairs pass.

# Constrain a repeating event by its deadlines
%%%
tag := "controls-constrain-a-repeating-event-by-its-deadlines"
%%%

Use `Cadence.Schedule` for any sequence with a positive initial delay and a fixed positive period. Event zero occurs at the delay. Event `i` occurs at `delay + i * period`. Each bound specifies an ID, an event index and a tick. Here the first pulse must occur after tick 2 and by tick 4. The third must occur by tick 10.

Import `Gamelib.Time.Cadence`.

```lean
namespace ControlsExamples.ConstrainARepeatingEventByItsDeadlines
open Gamelib

def pulses : Cadence.Schedule String where
  after := [⟨"intro",0,2⟩]
  byTick := [⟨"start",0,4⟩,⟨"finish",2,10⟩]

#guard pulses.fit 4 5 == some (4,3)
#guard !pulses.periods.accepts 4
#guard (pulses.delays 3).accepts 3
end ControlsExamples.ConstrainARepeatingEventByItsDeadlines
```

`Schedule.periods_iff` proves that a period belongs to the computed range exactly when some delay satisfies every bound. `Schedule.delays_iff` gives the corresponding guarantee for a fixed period. The calculation pairs each lower bound, including the positive delay requirement, with each upper bound. It needs no search horizon.

If no pair of settings works, use `Band.conflict pulses.periodLimits` to identify incompatible ranges. Each row carries a lower and an upper bound ID. A missing lower ID denotes the positive delay requirement. The two rows can involve up to four bounds.

# Fit settings to several recordings
%%%
tag := "controls-resolve-conflicts-between-buffer-recordings"
%%%

Each recording allows a range for a setting, such as the ticks for which the game keeps an early jump. Find values that fit all recordings, or find the recordings that disagree.

`Band.fit` takes a list of key and range pairs and a function giving the current value for each key.

`Band.fit` needs hashable keys. It groups the restrictions, computes one range per key and stores the fitted values. A query for an absent key calls your target function directly. Keys follow their first occurrence in the input.

Import `Gamelib.Logic.Bands.Repair`.

```lean
namespace ControlsExamples.FitLifetimes
open Gamelib

def limits : List (String × Band Unit) :=
  [("jump",⟨"base",2,some 4,()⟩),("dash",⟨"dash",2,none,()⟩)]
def current (key : String) := if key == "jump" then 8 else 0

private def fitted : Bool :=
  match Band.fit limits current with
  | .ok values => values "jump" == 3 && values "dash" == 2 && values "other" == 0
  | .error _ => false
#guard fitted

def shortDash := limits ++ [("dash",⟨"expire",0,some 2,()⟩)]
def longDash := shortDash ++ [("dash",⟨"extend",5,none,()⟩)]
def combined := longDash ++ [("jump",⟨"late",4,none,()⟩)]

#guard Band.singleRemovals limits == []
#guard Band.singleRemovals shortDash == [1,2]
#guard Band.singleRemovals longDash == [2]
#guard Band.singleRemovals combined == []

private def jumpConflict : Bool :=
  match Band.fit combined current with
  | .error (key,a,b) => key == "jump" && a.label == "late" && b.label == "base"
  | .ok _ => false

#guard jumpConflict

#guard (Band.firstConflict? limits).isNone
private def dashConflict : Bool :=
  (Band.firstConflict? combined).any fun (i,key,a,b) =>
    i == 2 && key == "dash" && a.label == "dash" && a.first == 2 &&
      b.label == "expire" && b.stop == some 2

#guard dashConflict

example {i : Nat} {key : String} {a b : Band Unit}
    (hit : Band.firstConflict? combined = some (i,key,a,b)) (ticks : Nat) :
    ¬ (a.accepts ticks ∧ b.accepts ticks) :=
  (Band.firstConflict?_witness combined hit).2 ticks

example (i : Nat) (hit : i ∈ Band.singleRemovals longDash) :
    Band.Feasible (longDash.eraseIdx i) :=
  ((Band.mem_singleRemovals_iff longDash i).mp hit).2
end ControlsExamples.FitLifetimes
```

`Band.fit` reports jump because it appears first and has incompatible limits. To find the first row that makes a setting impossible, use `Band.firstConflict?`. Row 2 (counting from zero) requires a dash lifetime below 2 ticks. Row 1 already requires at least 2. The reported pair excludes the later five-tick minimum. {name Gamelib.Band.firstConflict?_spec}`Band.firstConflict?_spec` proves that the earlier rows admit a solution and adding this row rules out every solution. {name Gamelib.Band.firstConflict?_witness}`Band.firstConflict?_witness` shows that the pair contains this row and that no value satisfies both limits.

Use {name Gamelib.Band.singleRemovals}`Band.singleRemovals` to find each row whose removal would restore a solution for all keys. The indices start at zero and appear in ascending order. In `shortDash`, removing either row 1 or row 2 works. After the five-tick minimum, only removing row 2 works. Once jump also conflicts, no single removal suffices.

You also get an empty list when the original constraints already admit a solution, as in `limits`. Check `Band.firstConflict?` to tell the two cases apart. {name Gamelib.Band.mem_singleRemovals_iff}`Band.mem_singleRemovals_iff` gives the exact conditions for an index to appear.

When no single deletion works, choose which rows to keep. Start by counting each row once, then mark deadlines that must hold.

Import `Gamelib.Logic.Bands.Priority`.

```lean
namespace ControlsExamples.RequiredLifetimes
open Gamelib

def combined : List (String × Band Unit) :=
  [("jump",⟨"base",2,some 4,()⟩), ("dash",⟨"dash",2,none,()⟩),
   ("dash",⟨"expire",0,some 2,()⟩), ("dash",⟨"extend",5,none,()⟩),
   ("jump",⟨"late",4,none,()⟩)]

#guard (Band.bestSettings combined).runMany ["jump","dash","other","jump"] == [2,5,0,2]
#guard Band.minimumRemovals combined == [2,4]
#guard Band.rejectedIndices combined (fun _ => 5) == [0,2]

example (values : String → Nat) :
    (Band.minimumRemovals combined).length ≤ (Band.rejectedIndices combined values).length :=
  Band.minimumRemovals_le combined values

#guard (Band.maximumFeasible combined).map (·.2.label) == ["base","dash","extend"]

example : Band.maximumFeasible combined = eraseIndices combined (Band.minimumRemovals combined) :=
  Band.maximumFeasible_eq combined

example : Band.Feasible (Band.maximumFeasible combined) :=
  Band.maximumFeasible_feasible combined

example {kept : List (String × Band Unit)} (sub : kept.Sublist combined) (ok : Band.Feasible kept) :
    kept.length ≤ (Band.maximumFeasible combined).length :=
  Band.maximumFeasible_longest combined sub ok

def required := eraseIndices combined [0,1,3]
def preferences := Band.maximumFeasible combined ++ [("dash",⟨"grace",1,none,()⟩)]

private def preserveDeadlines : Bool :=
  match Band.fitRequired required preferences with
  | .ok values => values.runMany ["jump","dash"] == [4,1] &&
      Band.rejectedIndices preferences values.run == [0,1,2]
  | .error _ => false

#guard preserveDeadlines

private def conflictLabels {A : Type} (result : Except (String × Band Unit × Band Unit) A) :=
  match result with
  | .error (key,a,b) => some (key,a.label,b.label)
  | .ok _ => none

#guard conflictLabels (Band.fitRequired combined preferences) == some ("jump","late","base")
#guard conflictLabels (Band.fitRequired combined preferences) ==
  conflictLabels (Band.fit combined (fun _ => 0))
end ControlsExamples.RequiredLifetimes
```

{name Gamelib.Band.bestSettings}`Band.bestSettings` caches the smallest value per key that satisfies the most rows. A five-tick dash meets both minimums. Jump can satisfy either recording, so the tie goes to two ticks. {name Gamelib.Memoized.runMany}`Memoized.runMany` preserves the order and duplicates in a batch of queries. The unlisted key `other` gets zero.

{name Gamelib.Band.minimumRemovals}`Band.minimumRemovals` rejects rows 2 and 4. Setting both lifetimes to five ticks rejects rows 0 and 2 instead. {name Gamelib.Band.minimumRemovals_le}`Band.minimumRemovals_le` proves that no settings reject fewer rows. Each restriction costs one, even when several come from the same recording.

{name Gamelib.Band.maximumFeasible}`Band.maximumFeasible` keeps `base`, `dash` and `extend` in order. Apply {name Gamelib.eraseIndices}`eraseIndices` once to the original positions for the same result. Removing row 2 first would shift row 4 to position 3. The last two proofs show that these rows can hold together and no longer feasible sublist exists.

To protect `expire` and `late`, pass them to {name Gamelib.Band.fitRequired}`Band.fitRequired` as requirements. Jump must last at least four ticks. Dash must expire before two ticks. A one-tick dash meets `grace` and rejects rows 0, 1 and 2 of `preferences`. {name Gamelib.Band.fitRequired_spec}`Band.fitRequired_spec` guarantees the fewest optional rejections among legal settings.

If some preferences matter more than others, give each one a point value.

Import `Gamelib.Logic.Bands.WeightedFit`.

```lean
namespace ControlsExamples.WeightedLifetimes
open Gamelib

def required : List (String × Band Unit) :=
  [("jump",⟨"late",4,none,()⟩), ("dash",⟨"expire",0,some 2,()⟩)]
def dashTrials : List (String × Band Nat) :=
  [("dash",⟨"turn",0,some 1,1⟩), ("dash",⟨"stop",0,some 1,1⟩),
   ("dash",⟨"dodge",1,some 2,3⟩), ("dash",⟨"extend",2,none,10⟩)]

def tiedTrials := dashTrials ++ [("dash",⟨"brake",0,some 1,1⟩), ("jump",⟨"extra",7,none,0⟩)]

#guard (Band.fitWeighted (fun _ => 1) required dashTrials).toOption.any fun result =>
  result.runMany ["jump","dash"] == [4,0] && Band.satisfiedWeight id dashTrials result.run == 2

private def scores : Bool := Id.run do
  let .ok prepared := Band.prepareWeighted (id : Nat → Nat) required | return false
  let [first,tied] := prepared.runMany [dashTrials,tiedTrials] | return false
  return first.runMany ["jump","dash"] == [4,1] && tied.runMany ["jump","dash"] == [4,0] &&
    Band.satisfiedWeight id dashTrials first.run == 3 && Band.satisfiedWeight id tiedTrials tied.run == 3

#guard scores
#guard Band.satisfiedWeight id tiedTrials (fun key => if key == "jump" then 7 else 1) == 3

example (result : Memoized String Nat) :
    Band.fitWeighted id required.reverse tiedTrials.reverse = .ok result ↔
      Band.fitWeighted id required tiedTrials = .ok result :=
  Band.fitWeighted_perm id (List.reverse_perm required) (List.reverse_perm tiedTrials) result

def incompatible := required ++ [("dash",⟨"extend",5,none,()⟩), ("jump",⟨"base",2,some 4,()⟩)]

private def conflict (rows : List (String × Band Unit)) :=
  match Band.fitWeighted id rows dashTrials with
  | .error (key,a,b) => some (key,a.label,b.label)
  | .ok _ => none

#guard conflict incompatible == some ("jump","late","base")
#guard conflict (incompatible.drop 1 ++ incompatible.take 1) == some ("dash","extend","expire")

example {O : Type} (weight : O → Nat) (rows : List (String × Band O))
    (bad : String × Band Unit × Band Unit) :
    Band.fitWeighted weight incompatible rows = .error bad ↔
      Band.feasibleRanges incompatible = .error bad :=
  Band.fitWeighted_error_iff weight incompatible rows bad
end ControlsExamples.WeightedLifetimes
```

For `dashTrials`, each row stores its point value in `output`. With unit weights, a zero-tick dash wins by satisfying `turn` and `stop`. Using the point values instead gives a one-tick dash that satisfies `dodge` for three points. The ten-point `extend` trial needs at least two ticks, which `expire` forbids.

Use {name Gamelib.Band.prepareWeighted}`Band.prepareWeighted` to check the required rows once. Here `id` reads each optional row’s point value. The call to `prepared.runMany` fits `dashTrials` and `tiedTrials` in that order. {name Gamelib.Band.prepareWeighted_ok}`Band.prepareWeighted_ok` proves that each result agrees with a separate call to {name Gamelib.Band.fitWeighted}`Band.fitWeighted`.

{name Gamelib.Band.satisfiedWeight}`Band.satisfiedWeight` sums the points for satisfied optional rows. {name Gamelib.Band.fitWeighted_spec}`Band.fitWeighted_spec` proves that a successful fit meets every requirement and achieves the highest possible score under those requirements.

Adding `brake` brings a zero-tick dash up to three points, tying a one-tick dash. The seven-tick jump preference has zero weight. {name Gamelib.Band.fitWeighted_le_of_eq}`Band.fitWeighted_le_of_eq` shows that the fitter picks the smallest value for each key among all legal settings with the best score. Here it picks four ticks for jump and zero for dash.

{name Gamelib.Band.fitWeighted_perm}`Band.fitWeighted_perm` preserves the entire successful result when you reorder either list or both.

Adding `extend` and `base` makes both keys infeasible. The fitter checks keys in order of first appearance, so it reports the jump conflict even though dash becomes infeasible sooner. {name Gamelib.Band.fitWeighted_error_iff}`Band.fitWeighted_error_iff` proves that the error matches the required range check for any optional rows and weights. The compiled fitter skips optional scoring when this check fails. Moving the first row of `incompatible` to the end puts dash first, so the fitter reports `extend` and `expire` instead.

# Show legal settings before the player chooses a value
%%%
tag := "controls-show-legal-settings"
%%%

A jump buffer must last at least two ticks and expire before tick five. A dash buffer needs at least one tick. Read the ranges before choosing a default or setting the endpoints of a slider.

Import `Gamelib.Logic.Bands.Conflict`.

```lean
namespace ControlsExamples.BufferRanges
open Gamelib

def rules : List (String × Band Unit) :=
  [("jump",⟨"early press",2,none,()⟩),
   ("dash",⟨"minimum",1,none,()⟩),
   ("jump",⟨"expired press",0,some 5,()⟩)]

def choices := Band.feasibleRanges rules
def endpoints := choices.toOption.map fun ranges =>
  ranges.map fun (entry : String × Band Unit) =>
    (entry.1,entry.2.first,entry.2.stop)

#guard endpoints == some [("jump",2,some 5),("dash",1,none)]

def conflict := Band.feasibleRanges (rules ++ [("jump",⟨"late press",5,none,()⟩)])
private def reportsConflict : Bool :=
  match conflict with
  | .error (key,a,b) => key == "jump" && a.label == "late press" && b.label == "expired press"
  | .ok _ => false
#guard reportsConflict
end ControlsExamples.BufferRanges
```

The jump slider can offer 2, 3 and 4. The dash rules supply no upper bound. Choose a display limit if the control needs one. The output lists each constrained key once, in order of first appearance. An empty input gives an empty list.

`Band.feasibleRanges` groups the rows once by hashable key. It returns the ranges or the first conflicting key with a pair of rules. By `Band.feasibleRanges_spec`, each range contains its lower endpoint and accepts exactly the values that satisfy all rules for that key. Use `Band.closest?` on a returned range to preview several candidate values. By `Band.fit_ranges_eq`, looking up the range and choosing its closest value gives the same result as `Band.fit`. Keep the target value for a key with no range.

# Explain why live controls fail
%%%
tag := "controls-explain-why-live-controls-fail"
%%%

A player must choose the left or right branch before seeing the next prompt. Each choice prepares only one follow-up. A fixed recording tells the player which branch to prepare. A live controller must handle either prompt.

Import `Gamelib.Verification.Response`.

```lean
namespace ControlsExamples.ExplainWhyLiveControlsFail
open Gamelib

inductive Screen where
  | start | left | right
  deriving DecidableEq, Hashable

def prompts : ResponseGame Screen String Bool where
  inputs := ["prepare","left","right"]
  keys := [false,true]
  enabled s i := if s == .start then i == "prepare" else i != "prepare"
  step s i k :=
    match s, i with
    | .start, "prepare" => some (if k then .right else .left)
    | .left, "left" | .right, "right" => some .start
    | _, _ => none

#guard prompts.synthesize .start 0 == .cutoff
#guard prompts.synthesize .start 1 == .impossible

def table := prompts.challenges (prompts.explored .start 1)
def challenge (s : Screen) :=
  (table.find? (·.state == s)).map fun c => (c.input,c.rounds)

#guard challenge .start == some ("prepare",2)
#guard challenge .left == some ("right",1)
#guard challenge .right == some ("left",1)
end ControlsExamples.ExplainWhyLiveControlsFail
```

Read the row for the initial state and supply its input. After a legal response, look up the row for the successor state. Preparing left leaves the controller unable to answer right. Preparing right leaves it unable to answer left. The failing input sequence depends on the response.

`challenges_spec` proves that every row names an enabled input and every legal response leads to a row with a strictly smaller positive round count. A row with count one has no legal response. The count bounds the rounds through the unanswered input. It can exceed the exploration depth, which counts successful transitions.

Use the same initial state and depth for `synthesize` and `explored`. By `impossible_iff`, the initial state appears in this table exactly when synthesis reports `.impossible`. An unexamined successor never counts as a failure. For a game built with `Binding.live`, use the game and policy state pair as the lookup key.

# Check a bold menu with slanted plates
%%%
tag := "layout-bold-menu"
%%%

A shop lists two goods on slanted plates. The style names each color and each type size once. The check walks from the text to the plates below it and tests each color on this way.

Import `Gamelib.Interaction.Menu`.

```lean
namespace LayoutExamples.Bold
open Gamelib Menu

def style : Style where
  colors := [⟨"ink",⟨14,14,26⟩,"a plate with text"⟩,⟨"paper",⟨250,244,226⟩,"text"⟩,
    ⟨"coral",⟨255,120,92⟩,"the choice"⟩,⟨"tide",⟨16,74,92⟩,"the ground"⟩]
  faces := [⟨"body",{size := 40},"names of goods"⟩]
def label (i : Nat) (text : String) (chosen : Bool) : Label where
  text
  face := "body"
  ink := if chosen then "ink" else "paper"
  at_ := ⟨if chosen then 276 else 240,312+90*i⟩
  width := 500
def good (i : Nat) (name : String) (chosen : Bool) : Element where
  name
  shape := .slant (if chosen then 236 else 200) (300+90*i) 600 72 24
  fill := .flat (if chosen then "coral" else "ink")
  opens := some name
  order := i+1
  labels := [label i name chosen]
def shop (row : Nat) (second : String := "Rope") : Screen where
  name := "shop"
  width := 1920
  back := .flat "tide"
  elements := [good 0 "Lamp" (row == 0),good 1 second (row == 1)]

#guard style.issues == []
#guard (shop 0).issues style.look == []
#guard (shop 0 "A very long rope from the harbor").issues style.look ==
  [.cut "A very long rope from the harbor" "A very long rope from the harbor"]
#guard (shop 0).marks (shop 1) "Lamp" == [.shape,.paint]
end LayoutExamples.Bold
```

{name Gamelib.Menu.Screen.issues}`Screen.issues` sees only the screens that you build. Give it each language, width and text size with the longest names. {name Gamelib.Menu.Screen.marks}`Screen.marks` shows that the chosen plate also moves, so a player does not need its color.

Write the pages of the menu apart from their pictures. Then count the presses for a task, and test input that comes during the motion.

Continue in the same file.

```lean
namespace LayoutExamples.BoldFlow
open Gamelib Menu

def sell (first : List Entry) : Page :=
  {name := "sure", entries := first, asks := true, remembers := false}
def keep : Entry := {name := "keep", does := .act "keep" 1}
def gone : Entry := {name := "sell", does := .act "sell" 1, harm := true}
def nav (question : List Entry) : Nav where
  roots := ["town"]
  pages := [{name := "town", entries := [{name := "shop", does := .go "shop"}], closes := false},
    {name := "shop", entries := [{name := "buy", does := .act "buy"},{name := "sell", does := .go "sure"}]},
    sell question]
def menu : Nav := nav [keep,gone]

#guard menu.issues == []
#guard (nav [gone,keep]).issues == [.habit "sure" "sell",.eager "sure"]
#guard menu.quickest (menu.start "town") ["buy"] == some [.ok,.ok]

def fast (policy : Policy) : Desk At Cmd :=
  .run (fun s c => (menu.press s c).2) (fun _ _ => 15) policy {state := menu.start "town"}
    [(0,.ok),(5,.down),(10,.ok)]
#guard (fast .drop).lost == 2
#guard (fast .cut).state.stack.map Prod.fst == ["sure","shop","town"]
end LayoutExamples.BoldFlow
```

If the question starts on the loss, a second fast press sells the thing. {name Gamelib.Menu.Nav.issues}`Nav.issues` finds this habit. The policy `drop` ignores presses for 15 ticks after each press, so two presses are lost. {name Gamelib.Menu.Desk.cut_keeps}`Desk.cut_keeps` and {name Gamelib.Menu.Desk.same_end}`Desk.same_end` prove that `cut` loses none at any speed. {name Gamelib.Menu.Player.seconds}`Player.seconds` turns presses into seconds with a simple model. Its numbers come from desktop keyboards, so measure real players too.

# Map a pointer between viewports
%%%
tag := "modeling-map-pointer"
%%%

A player clicks a scaled preview. Remove the surrounding margins from the
source rectangle before you map the click to the game screen.

Import `Gamelib.Space.Rect`.

```lean
namespace ModelingExamples.MapPointer
open Gamelib

def preview : Rect := ⟨20,10,1920,1080⟩
def screen : Rect := ⟨0,0,3840,2160⟩
#guard preview.mapPoint? screen (980,550) == some (1920,1080)
#guard preview.mapPoint? screen (1940,550) == none
#guard screen.mapPoint? preview (1,1) == some (20,10)
#guard screen.mapPoint? preview (3839,2159) == some (1939,1089)
end ModelingExamples.MapPointer
```

{name Gamelib.Rect.mapPoint?}`Rect.mapPoint?` uses the top left corner
of the source pixel. It scales each axis separately and rounds down before
adding the target offset. An empty rectangle or a point outside the source
gives `none`. {name Gamelib.Rect.mapPoint?_contains}`Rect.mapPoint?_contains`
proves that the result lies inside the target. When you reduce the image,
several pixels can map to the same point.

# Find the first failing pixel
%%%
tag := "modeling-find-the-first-failing-pixel"
%%%

A banner covers part of the playfield. Report the first covered pixel and its horizontal offset within the banner. The playfield clips the left edge of the banner.

Import `Gamelib.Space.Clearance.Region`.

```lean
namespace ModelingExamples.FindTheFirstFailingPixel
open Gamelib

def view : Rect := ⟨100,20,800,600⟩
def banner : Rect := ⟨80,50,160,40⟩
def check (p : Point2) : Option Nat :=
  if banner.contains p then some (p.1 - banner.x) else none

#guard view.sampleCount [banner] == 6
#guard view.samplePoints [banner] ==
  [(100,20),(240,20),(100,50),(240,50),(100,90),(240,90)]
def axes := view.sampleAxes [banner]
#guard axes.foldl (fun total p => if banner.contains p then total + 1 else total) 0 == 1
#guard view.firstRegionIssue [banner] check == some ((100,50),20)

example : Rect.RegionTest [banner] (fun p => (check p).isNone) := by
  intro p q same
  cases h : banner.contains q <;> simp [check,same banner (by simp),h]
end ModelingExamples.FindTheFirstFailingPixel
```

`Rect.sampleCount` counts the samples without constructing the grid. Here two column coordinates and three row coordinates give six samples. The fold counts one sample inside the banner. This counts cells, so it gives no measure of the covered pixel area. Reuse `sampleAxes` when running several checks on the same boundaries. `foldl_sampleAxes` proves that the fold visits the samples in list order without building the point list.

The search stops at the third sample. Compiled code for `firstRegionIssue` stores the row and column coordinates and visits their intersections on demand.

`Rect.firstRegionIssue` checks the top-left point of each cell formed by the listed boundaries. `firstRegionIssue_spec` guarantees the first failure in increasing y order, then increasing x within a row. A result of `none` means every point passes, including the case of an empty view.

The guarantee requires `RegionTest`. Points with the same membership in the listed rectangles must agree on whether they fail. The reported offset can vary within a failing cell. Include any additional boundaries that change the pass condition.
