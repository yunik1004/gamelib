import VersoManual
import Gamelib.Logic.Bands.Diff
import Gamelib.Presentation.CueCompletion.Curve
import Gamelib.Presentation.CueCompletion.Timing
import Gamelib.Presentation.CueConflict
import Gamelib.Presentation.CuePool.Choice
import Gamelib.Presentation.CuePool.Diagnosis
import Gamelib.Presentation.CuePool.Sizing
import Gamelib.Presentation.CuePricing
import Gamelib.Presentation.Feedback.Plan
import Gamelib.Presentation.Feedback.Rules
import Gamelib.Presentation.Lifecycle
import Gamelib.Time.Schedule.Quota
import Gamelib.Verification.Branch.Issues
import Gamelib.Verification.FlowRoute.Search

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Feedback and playback" =>
%%%
tag := "systems-feedback-and-playback"
%%%

# Check response delays and repeated flashes
%%%
tag := "systems-check-response-delays-and-repeated-flashes"
%%%

A pickup at tick 10 needs one flash within two ticks. The HUD also allows at most one flash in any three consecutive frames.

Import `Gamelib.Presentation.Feedback.Rules`, `Gamelib.Time.Schedule.Quota`.

```lean
namespace SystemsExamples.PickupFlash
open Gamelib

def rule : CueRule Nat String String :=
  ⟨⟨10, 7⟩, "hud", ["flash"], ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩⟩
def flash (tick : Nat) : Timed Nat (Cue Nat String String) :=
  ⟨tick, ⟨7, "hud", "flash"⟩⟩

#guard rule.satisfied [flash 12]
#guard !rule.satisfied [flash 13]
#guard !rule.satisfied [flash 10, flash 12]
#guard rule.satisfied [flash 12, flash 13]

def cap : Quota := ⟨3, ⟨0, 1, by decide⟩, by decide⟩
def frames := [false, false, true, true, false]
#guard cap.violations id frames == [1, 2]
#guard cap.blocks id frames == []
#guard cap.blocks id [false, false, false, true, true, false] == [3]
#guard cap.violations id [true, false, false, true] == []
#guard cap.violations id [true, true] == []
def counts := [0, 0, 1, 2, 0]
#guard cap.sumViolations id counts == [1, 2]
#guard cap.sumBlocks id counts == []
end SystemsExamples.PickupFlash
```

{name Gamelib.CueRule.satisfied}`CueRule.satisfied` counts the flash at tick 12 and ignores the late flash at tick 13. The five samples in `frames` cover ticks 10 through 14. The allowed count is the closed interval from zero to one, so either count passes.

Both checks report zero-based start positions. {name Gamelib.Quota.violations}`Quota.violations` checks every complete three-frame window. The windows starting at positions 1 and 2 each contain both flashes. {name Gamelib.Quota.blocks}`Quota.blocks` checks disjoint blocks starting at positions 0, 3 and so on. The first block has one flash, and the last two frames form an incomplete block that the check skips. With six frames, a second complete block can fail at position 3.

A frame can contain more than one flash. Use {name Gamelib.Quota.sumViolations}`Quota.sumViolations` to add the counts in each complete window.
In `counts`, frame 3 contains two flashes. Both windows that include this frame exceed the limit.
{name Gamelib.Quota.sumBlocks}`Quota.sumBlocks` checks only the first three frames here. They contain one flash.

# Find the first missing feedback channel
%%%
tag := "systems-find-missing-feedback-channel"
%%%

Opening a chest should flash the HUD, play a chime and emit sparks. The design lists all three cues. The playback log starts a persistent sound instead of playing the chime once.

Import `Gamelib.Presentation.Lifecycle`, `Gamelib.Verification.Branch.Issues`.

```lean
namespace SystemsExamples.ChestFeedback
open Gamelib

def design : Presentation Bool String String String where
  catalog := ⟨[("flash", ["hud"]), ("chime", ["sound"]), ("sparks", ["fx"])]⟩
  active := fun _ => []
  cues := fun _ action _ =>
    if action == "open" then [⟨"hud","flash"⟩, ⟨"sound","chime"⟩, ⟨"fx","sparks"⟩] else []

def required (e : Edge Bool String) :=
  if e.action == "open" then ["hud", "sound", "fx"] else []

def game : Gamelib.System Bool String (Playback String String) where
  initial := false
  step s a :=
    if a == "unlock" then some ⟨true, []⟩
    else if s && a == "open" then
      some ⟨true, [.once ⟨"hud","flash"⟩, .start ⟨"sound","chime"⟩, .once ⟨"fx","sparks"⟩]⟩
    else none

def inputs := ["unlock", "open"]
#guard game.findStepIssues (design.plannedGaps required) inputs 2 == .unreachable
#guard game.findStepIssues (design.playbackGaps required) inputs 1 == .cutoff
#guard game.findStepIssues (design.playbackGaps required) inputs 2 == .found ["unlock", "open"]
#guard game.inspectLast [] (design.playbackGaps required) inputs == some ["sound"]
#guard game.inspectLast [] (design.playbackGaps required) ["open"] == none

def logInputs := ["unlock", "open", "open", "close", "open"]
#guard game.stepReports (design.playbackGaps required) logInputs ==
  [.issues 1 "open" ["sound"], .issues 2 "open" ["sound"], .rejected 3 "close"]
#guard (game.stepReports (design.playbackGaps required) logInputs).map
    (Gamelib.System.StepReport.map String.length) ==
  [.issues 1 "open" [5], .issues 2 "open" [5], .rejected 3 "close"]
#guard game.stepReports (design.plannedGaps required) logInputs ==
  [.rejected 3 "close"]

example {path : List String} (listed : ∀ a ∈ path, a ∈ inputs)
    {out : Change Bool (Playback String String)} (run : game.replay path = some out) :
    game.stepReports (design.plannedGaps required) path = [] := by
  apply game.findStepIssues_reports (design.plannedGaps required) (limit := 2) _ listed run
  rw [show game.findStepIssues (design.plannedGaps required) inputs 2 =
    .unreachable by native_decide]
  trivial
end SystemsExamples.ChestFeedback
```

{name Gamelib.System.findStepIssues}`System.findStepIssues` finds a shortest accepted trace ending in a nonempty report. The limit includes the final action. An unreachable result rules out failures using the supplied inputs. A cutoff covers only the given depth. An invalid certificate gives no guarantee.

Use {name Gamelib.System.stepReports}`System.stepReports` to check a recorded session. Both opens lack the chime. The game rejects closing the chest at index three, so the final open never runs. Indices start at zero and include clean steps. The report keeps earlier failures and preserves the order and duplicates in each step’s list.

{name Gamelib.System.findStepIssues_reports}`System.findStepIssues_reports` proves that an accepted replay within the search bound has an empty report when it uses only the searched inputs. The design check above covers all lengths. It still reports the rejected close on the recorded session. {name Gamelib.System.stepReports_rejected_iff}`System.stepReports_rejected_iff` relates rejection to replay failure independently of the search.

{name Gamelib.Presentation.plannedGaps}`Presentation.plannedGaps` checks the design for the executed transition. {name Gamelib.Presentation.playbackGaps}`Presentation.playbackGaps` counts only one-shot commands from that step. A channel needs at least one asset with a unique catalog entry that supports the channel. The report lists each missing channel once, in request order. These checks do not enforce exact cue counts or timing.

For a transition table, pass {name Gamelib.Transitions.system}`Transitions.system` to the search and supply all table actions. Use {name Gamelib.Presentation.missingCues}`Presentation.missingCues` to inspect every declared row, including unreachable rows and rows hidden by earlier matches.

# Locate the first incorrect playback command
%%%
tag := "systems-playback-command-difference"
%%%

A pickup should flash the HUD and play a chime. The game plays the error tone instead. Both sounds have valid catalog entries for the sound channel, so checking channel coverage alone passes.

Import `Gamelib.Presentation.Lifecycle`, `Gamelib.Verification.Branch.Issues`.

```lean
namespace SystemsExamples.PickupTone
open Gamelib

def design : Presentation Unit Unit String String where
  catalog := ⟨[("flash", ["hud"]), ("chime", ["sound"]), ("error", ["sound"])]⟩
  active := fun _ => []
  cues := fun _ _ _ => [⟨"hud","flash"⟩, ⟨"sound","chime"⟩]

def output : Change Unit (Playback String String) :=
  ⟨(), [.once ⟨"hud","flash"⟩, .once ⟨"sound","error"⟩]⟩
def game : Gamelib.System Unit Unit (Playback String String) :=
  ⟨(), fun _ _ => some output⟩

#guard design.playbackGaps (fun _ => ["hud","sound"]) () () output == []
#guard game.findStepIssues design.issues [()] 1 == .found [()]
#guard game.inspectLast [] design.issues [()] ==
  some [.command ⟨1, some (.once ⟨"sound","chime"⟩), some (.once ⟨"sound","error"⟩)⟩]
#guard design.issues () () ⟨(), design.expected () () ()⟩ == []
end SystemsExamples.PickupTone
```

The command index starts at zero within the final step. A missing actual value means the game stopped emitting commands early. A missing expected value marks an extra command. {name Gamelib.Presentation.command_spec}`Presentation.command_spec` proves that all earlier commands on that step agree.

{name Gamelib.Presentation.issues}`Presentation.issues` also checks duplicate persistent tracks and invalid catalog bindings, even if the game follows the design exactly. {name Gamelib.Presentation.issues_eq_nil_iff}`Presentation.issues_eq_nil_iff` proves that the report is empty exactly when the presentation contract passes. To check channel coverage without requiring the same asset or order, use the {ref "systems-find-missing-feedback-channel"}[channel checks].

# Reuse one catalog across transitions
%%%
tag := "systems-prepare-presentation"
%%%

A menu uses the same catalog for every button. Build the index once before searching for a missing sound. Two rows claim asset 9, so selecting the second button fails the binding check.

Import `Gamelib.Presentation.Lifecycle`, `Gamelib.Verification.Branch.Issues`.

```lean
namespace SystemsExamples.MenuCatalog
open Gamelib

def menu : Presentation Unit Nat String Nat where
  catalog := ⟨[(8, ["sound"]), (9, ["sound"]), (9, ["hud"])]⟩
  active := fun _ => []
  cues := fun _ button _ => [⟨"sound", button⟩]

def checks := menu.prepare
def game : Gamelib.System Unit Nat (Playback String Nat) :=
  ⟨(), fun _ button => some ⟨(), [.once ⟨"sound", button⟩]⟩⟩

#guard checks.ready () 8 ()
#guard !checks.ready () 9 ()
#guard game.findStepIssues checks.issues [8,9] 1 == .found [9]
#guard game.inspectLast [] checks.issues [9] ==
  some [.binding .cue ⟨"sound", 9⟩ .ambiguous]

example : checks.issues = menu.issues := by
  rw [checks, Presentation.prepare_eq]
  rfl
end SystemsExamples.MenuCatalog
```

{name Gamelib.Presentation.prepare}`Presentation.prepare` groups catalog rows by asset ID. Reuse the result for readiness, channel checks, contracts and issue reports. Rebuild it after changing the catalog, active tracks or cue rules. Direct checks scan the catalog and require only equality on IDs.

{name Gamelib.Presentation.prepare_eq}`Presentation.prepare_eq` proves that the prepared and direct checks agree when the ID order is transitive and its equality agrees with Lean equality. The index keeps all rows for each ID. It does not cache the result of a transition.

# Check a complete feedback recording
%%%
tag := "systems-check-a-complete-feedback-recording"
%%%

Import `Gamelib.Presentation.Feedback.Plan`.

```lean
namespace SystemsExamples.CheckACompleteFeedbackRecording
open Gamelib

def bell : CueRule Nat Unit Nat :=
  ⟨⟨100,7⟩,(),[1],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩
def plan : CuePlan Nat Unit Nat := ⟨⟨[(1,[()])]⟩,[bell]⟩
def sounds : Timeline Nat (Cue Nat Unit Nat) := [⟨101,7,(),1⟩,⟨106,7,(),1⟩]
#guard bell.satisfied sounds
#guard plan.issues 106 sounds == [.unexpected 1]
end SystemsExamples.CheckACompleteFeedbackRecording
```

The first bell meets the count. The second falls outside the allowed window. A closed plan requires each output to match at least one rule and every declared variant to resolve in the catalog. Multiple rules may count the same output. Use distinct trigger IDs to separate occurrences. Record through the last inclusive deadline, including for rules that forbid a cue. Error indices start at zero and refer to the original lists.

`CuePlan.issues_iff` connects the detailed report to `accepts`. For accepted recordings, `CuePlan.bound` proves that every emitted asset resolves on its channel.

# Find a shortest feedback recording
%%%
tag := "systems-find-a-shortest-feedback-recording"
%%%

A reward should play once during ticks 10 through 12 and once during ticks 11 through 13. Both rules refer to the same reward. A single bell at tick 11 or 12 satisfies both. If tick 10 already contains a bell, the second bell must wait until tick 13 to avoid exceeding the first rule's cap.

Import `Gamelib.Presentation.CueCompletion.Timing`.

```lean
namespace SystemsExamples.FindAShortestFeedbackRecording
open Gamelib

def bell (tick : Nat) : CueRule String String String :=
  ⟨⟨tick,"reward"⟩,"audio",["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩
def reward : CuePlan String String String :=
  ⟨⟨[("bell",["audio"])]⟩,[bell 10,bell 11]⟩
def sound (t : Nat) : Timed Nat (Cue String String String) :=
  ⟨t,"reward","audio","bell"⟩

#guard reward.lastDeadline == 13
#guard (bell 10).sharesAfter (bell 11) 12
#guard !(bell 10).sharesAfter (bell 11) 13
#guard reward.completionLowerBound 12 [] == 1
#guard reward.completionLowerBound 12 [sound 11] == 0
#guard reward.synthesize? == some [sound 11]
#guard reward.completion? 12 13 [] == some [sound 12]
#guard reward.completion? 11 13 [sound 10] == some [sound 13]
#guard reward.completion? 12 13 [sound 11] == some []
#guard reward.completion? 13 13 [] == none
#guard reward.latestCompletion 10 13 [] == .latest 12 [sound 12]
#guard reward.latestCompletion 11 13 [sound 10] == .latest 13 [sound 13]
#guard reward.latestCompletion 14 13 [sound 11] == .complete
#guard reward.latestCompletion 13 13 [] == .impossible
end SystemsExamples.FindAShortestFeedbackRecording
```

`latestCompletion start through fixed` finds the last tick when the first new output can play. With no bell recorded, the first window forces playback by tick 12. With a bell at tick 10, the remaining window allows tick 13. A complete recording stays complete after the deadline. An unfinished one returns `.impossible` if no additions can satisfy the rules from `start` onward.

`latestCompletion_spec` proves that the additions start at the reported tick and use the fewest outputs among completions starting then. Waiting can increase the count if two rules lose their shared variant.

The search considers the horizon, each deadline and the tick before each window opens. For N rules this gives at most 2N + 1 candidates. Shifting a new output to the end of its interval preserves every rule count. The search uses {ref "controls-measure-the-largest-usable-button"}[`Threshold.greatestAmong?`] to test a logarithmic number of candidates. Each test still has to solve the count constraints.

`synthesize?` returns a shortest recording accepted at the last inclusive deadline. `synthesize_spec` proves that `none` rules out an accepted recording at any horizon. `synthesize_shortest` compares the output count with every accepted recording. The plan uses {ref "systems-check-a-complete-feedback-recording"}[shared counts]. For recordings with exclusive ownership, use {ref "systems-assign-each-cue-to-one-trigger"}[cue assignment].

`completion? start through fixed` preserves all fixed entries and returns only the additions, in time order. Both endpoints are inclusive. Pass the first unobserved tick as `start` to preserve a live recording. The horizon must cover every deadline, even when no additional outputs are needed. `some []` means the fixed entries suffice. `none` means no additions can make the plan accept them. `completion_shortest` proves the returned additions have minimum length.

## Limit the number of new sounds
%%%
tag := "systems-limit-the-number-of-new-sounds"
%%%

A reward needs a coin sound and a rank sound by tick 3. A combined jingle counts for both. A voice line starts at tick 1 and rules out the jingle until the deadline. With one playback left, the jingle must start at tick 0. With two, both short sounds can wait until tick 3.

Import `Gamelib.Presentation.CueCompletion.Curve`.

```lean
namespace SystemsExamples.LimitTheNumberOfNewSounds
open Gamelib

def need (ids : List String) : CueRule String String String :=
  ⟨⟨0,"reward"⟩,"audio",ids,⟨0,3,by decide⟩,⟨1,1,by decide⟩⟩
def quiet : CueRule String String String :=
  ⟨⟨0,"reward"⟩,"audio",["jingle"],⟨1,3,by decide⟩,⟨0,0,by decide⟩⟩
def reward : CuePlan String String String :=
  ⟨⟨[("coin",["audio"]),("rank",["audio"]),("jingle",["audio"])]⟩,
    [need ["coin","jingle"],need ["rank","jingle"],quiet]⟩
def jingle : Timed Nat (Cue String String String) := ⟨0,"reward","audio","jingle"⟩

#guard reward.unmetCount [] == 2
#guard reward.completionLowerBound 0 [] == 1
#guard reward.completionLowerBound 1 [] == 1
#guard reward.completionWithin? 0 3 1 [] == some [jingle]
#guard reward.completionWithin? 1 3 1 [] == none
#guard reward.completionWithin? 1 3 0 [jingle] == some []
#guard reward.latestCompletionWithin 0 3 1 [] == .latest 0 [jingle]
#guard !(reward.canCompleteWithin 1 3 1 [])
#guard reward.canCompleteWithin 1 3 2 []
#guard reward.latestCompletionWithin 1 3 0 [jingle] == .complete
private def checkResult1 : Bool :=
  match reward.completionCurve 0 3 [] with
    | [(0,.impossible),(1,.latest 0 [x]),(2,.latest 3 xs)] =>
      x == jingle && xs.length == 2 && reward.accepts 3 xs
    | _ => false
#guard checkResult1
end SystemsExamples.LimitTheNumberOfNewSounds
```

`unmetCount` sums the missing outputs across rules. Here it returns two because the coin and rank rules each need one sound. A single jingle satisfies both at tick 0. The lower bound stays at one at tick 1 because the two rules still share a variant. The separate silence rule forbids that variant, so the search needs two sounds.

`completionWithin? start through budget fixed` returns the same shortest additions as `completion?` if they fit, and `none` otherwise. An accepted recording needs zero additions, so it yields `some []` even at budget zero.

`canCompleteWithin start through budget fixed` counts each new output once, even when several rules accept it. Fixed entries cost nothing. The budget covers the whole extension. It does not limit simultaneous voices.

`latestCompletionWithin_spec` proves that the first addition plays as late as the budget permits and that the schedule uses the fewest additions at that tick. `completionCurve` includes budget zero and each increase that changes the result. `completionCurve_spec` proves the entries are in increasing budget order and include every change up to the sum of unmet minimum counts. At or above that sum, the budget no longer changes feasibility, the shortest additions or the latest schedule. The proofs are `canCompleteWithin_saturated`, `completionWithin?_saturated` and `latestCompletionWithin_saturated`.

## Choose sounds under a simultaneous voice limit
%%%
tag := "systems-choose-sounds-under-a-simultaneous-voice-limit"
%%%

A pickup needs a chime and a spoken line by tick 2. Both clips last two ticks. A single voice can play the chime at tick 0 and start the line at tick 2. Starting the line at tick 1 would interrupt the chime.

Import `Gamelib.Presentation.CuePool.Choice`.

```lean
namespace SystemsExamples.ChooseSoundsUnderASimultaneousVoiceLimit
open Gamelib

def requiredSound (id : String) : CueRule String String String :=
  ⟨⟨0,"pickup"⟩,"audio",[id],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩
def pickup : CuePlan String String String :=
  ⟨⟨[("chime",["audio"]),("line",["audio"])]⟩,
    [requiredSound "chime",requiredSound "line"]⟩
def play (t : Nat) (id : String) : Timed Nat (Cue String String String) :=
  ⟨t,"pickup","audio",id⟩
def voices : CuePool String String String := ⟨{limit := 1},fun _ => 2⟩
def chime := play 0 "chime"
def early := play 1 "line"
def late := play 2 "line"

#guard pickup.allowed 2 [chime]
#guard !pickup.accepts 2 [chime]
#guard !pickup.allowed 2 [chime,chime]
#guard pickup.accepts 2 [chime,early]
#guard voices.firstOverload? [chime,early] == some 1
#guard voices.loadAt [chime,late] 3 == 1
#guard voices.fits [chime,late]
#guard pickup.chooseCues? 2 [voices] [] [chime,early,late] == some [chime,late]
#guard pickup.chooseCues? 2 [voices] [chime] [early] == none
#guard pickup.chooseCues? 2 [voices] [chime] [early,late] == some [late]
end SystemsExamples.ChooseSoundsUnderASimultaneousVoiceLimit
```

`pickup.allowed 2 [chime]` checks whether the fixed recording already breaks a rule that adding cues cannot repair. The horizon must cover all deadlines, every declared variant must resolve, each fixed cue must match a rule and no count may exceed its maximum. A single chime passes even though the line is missing. A second chime exceeds the maximum. `allowed_of_accepts` proves that every subsequence of an accepted recording passes this check. Passing alone does not guarantee a completion.

`CuePool` uses {ref "audio-limit-overlapping-sounds-and-effects"}[capacity reservations]. A cue occupies its pool from its start up to the exclusive end, even after the last cue deadline. Give unrelated cues duration zero. Each occurrence costs one unit by default. Set `capacity.cost` for weighted demand. Use several pools to check a shared voice limit and individual bus limits together.

`firstOverload_spec` identifies the first tick over the limit. To inspect the overlapping cues, pass `()` and `voices.bookings trace` to `voices.capacity.overloadWindows`.

`chooseCues? through pools fixed options` keeps the fixed recording and returns only additions, in candidate order. Each candidate can be used once. Supply repeated entries for repeated plays. `chooseCues_spec` proves that no shorter subsequence satisfies the plan and all pools. A result of `none` rules out the supplied choices only. The search can still take exponential time.

The search discards offers that serve no unmet minimum. A cue that also serves a fulfilled rule stays eligible if another rule still needs it. The search stops a branch when the fixed recording fails `allowed`, a pool overloads, or even taking all remaining offers would leave a rule short.

## Identify conflicting pool limits
%%%
tag := "systems-identify-conflicting-pool-limits"
%%%

A reward needs one sound. The chime uses two effects voices and the announcement uses two dialogue voices. Each bus has only one voice available. Both choices fit the master bus, so the conflict involves only effects and dialogue.

Import `Gamelib.Presentation.CuePool.Diagnosis`.

```lean
namespace SystemsExamples.IdentifyConflictingPoolLimits
open Gamelib

inductive Bus where
  | master | effects | dialogue
  deriving DecidableEq, Repr

def bus : Bus → CuePool String String String
  | .master => ⟨{limit := 2, cost := fun _ => 2},fun _ => 2⟩
  | .effects => ⟨{limit := 1, cost := fun _ => 2},fun c => if c.asset == "chime" then 2 else 0⟩
  | .dialogue => ⟨{limit := 1, cost := fun _ => 2},fun c => if c.asset == "line" then 2 else 0⟩

def reward : CuePlan String String String :=
  ⟨⟨[("chime",["audio"]),("line",["audio"])]⟩,
    [⟨⟨0,"reward"⟩,"audio",["chime","line"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩]⟩
def chime : Timed Nat (Cue String String String) := ⟨0,"reward","audio","chime"⟩
def line : Timed Nat (Cue String String String) := ⟨2,"reward","audio","line"⟩
def limits : List Bus := [.master,.effects,.dialogue]
def offers := [chime,line]

#guard !reward.canChooseCuesWithPools 2 bus limits [] offers
#guard reward.canChooseCuesWithPools 2 bus [.master,.effects] [] offers
#guard reward.diagnosePools 2 bus limits [] [] == .unavailable
#guard reward.diagnosePools 2 bus [.master,.effects] [] offers == .chosen [line]
#guard reward.diagnosePools 2 bus limits [] offers == .conflict [.effects,.dialogue]
#guard reward.poolWitness? 2 bus [.effects,.dialogue] [] offers .dialogue == some ([line],2)
end SystemsExamples.IdentifyConflictingPoolLimits
```

Use `canChooseCuesWithPools` for a yes-or-no answer. Here the effects and dialogue limits together exclude both offers. Dropping the dialogue limit lets the line play. With no labels the cue rules still apply.

`diagnosePools` keeps the fixed recording, offers and cue rules unchanged. It returns a shortest choice on success. The result `.unavailable` means even removing all pool limits leaves no valid choice among the offers. A conflict lists one group of labels that prevents every choice. `diagnosePools_spec` proves that every proper sublist of that group allows a choice. Label order can affect which group appears.

Pass the reported group to `poolWitness?`. A label outside the group returns `none`. Dropping the dialogue limit lets the announcement play. Restoring that limit first overloads dialogue at tick 2. `poolWitness_spec` guarantees a shortest choice under the remaining group and the earliest overload for that choice. Limits outside the group may still block playback.

## Size one pool while keeping the other limits
%%%
tag := "systems-size-one-pool-while-keeping-the-other-limits"
%%%

A reward needs a coin sound and a rank sound. Each takes one voice for two ticks. A layered jingle meets both requirements at once but takes three voices. The individual sounds can share a single voice if the rank sound starts when the coin sound ends.

Import `Gamelib.Presentation.CuePool.Sizing`.

```lean
namespace SystemsExamples.SizeOnePoolWhileKeepingTheOtherLimits
open Gamelib

def need (asset : String) : CueRule String String String :=
  ⟨⟨0,"reward"⟩,"audio",[asset,"jingle"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩
def reward : CuePlan String String String :=
  ⟨⟨[("coin",["audio"]),("rank",["audio"]),("jingle",["audio"])]⟩,
    [need "coin",need "rank"]⟩
def sound (t : Nat) (asset : String) : Timed Nat (Cue String String String) :=
  ⟨t,"reward","audio",asset⟩
def coin := sound 0 "coin"
def rank := sound 2 "rank"
def jingle := sound 0 "jingle"
def offers := [jingle,coin,rank]
def voices : CuePool String String String :=
  ⟨⟨3,fun c => if c.asset == "jingle" then 3 else 1⟩,fun _ => 2⟩

#guard voices.peak [coin,rank] == 1
#guard reward.minimumPool? 2 voices [] [] offers == some (1,[coin,rank])
#guard reward.poolIncrease? 2 voices [] [] offers == some (0,[jingle])

-- Another resource holds one slot for three ticks after each start.
def slot : CuePool String String String := ⟨{limit := 1},fun _ => 3⟩
#guard reward.poolIncrease? 2 (voices.withLimit 1) [slot] [] offers == some (2,[jingle])
#guard reward.minimumPool? 2 voices [slot] [] [coin,rank] == none

-- Start with one voice and one slot. Both limits can now change.
def single := voices.withLimit 1
def increases := reward.poolFrontier 2 single slot [] [] offers
#guard increases == [(0,1),(2,0)]
#guard reward.poolChoice? 2 single slot [] [] offers (0,1) == some [coin,rank]
#guard reward.poolChoice? 2 single slot [] [] offers (2,0) == some [jingle]
#guard reward.poolChoice? 2 single slot [] [] offers (1,0) == none

def affordable (extraVoices extraSlots : Nat) :=
  increases.any fun p => p.1 ≤ extraVoices && p.2 ≤ extraSlots
#guard !affordable 1 0
#guard affordable 1 1
end SystemsExamples.SizeOnePoolWhileKeepingTheOtherLimits
```

`minimumPool? through target others fixed offers` returns the smallest total capacity the target needs. `poolIncrease?` returns the smallest increase above its configured limit. Both minimize the number of additions after minimizing their respective costs. With three voices available, playing the jingle once needs no increase. Reducing the pool to one voice requires two plays.

Each result includes only new cues. Fixed cues still contribute to peak demand. Put the pools whose limits must hold in `others`. The extra slot in the example stays busy through tick 2, so only the jingle works. Without that offer, no voice limit can resolve the slot conflict.

`minimumPool_spec` and `poolIncrease_spec` compare the returned choice with every valid subsequence of the offers. A result of `none` rules out all such choices even with unlimited target capacity. The search uses the peak of the fixed recording as a lower bound and the peak with every offer included as an upper bound. `CuePool.peak_le_iff` relates the peak to the load at every tick.

## Compare two pool upgrades
%%%
tag := "systems-compare-two-pool-upgrades"
%%%

With one voice and one slot in the {ref "systems-size-one-pool-while-keeping-the-other-limits"}[reward example], adding a slot lets the two sounds play in sequence. Adding two voices lets the jingle play instead.

:::table +header
*
  * Extra voices
  * Extra slots
  * Playback
*
  * 0
  * 1
  * Coin at tick 0, rank at tick 2
*
  * 2
  * 0
  * Jingle at tick 0
:::

`poolFrontier through left right others fixed offers` returns the minimal pairs of increases above the two configured limits. To compare total capacities, set both limits to zero with `withLimit 0`. The pools in `others` keep their limits. An empty list means no increase to the two selected pools suffices. A single row `(0,0)` means the current limits suffice.

`poolFrontier_spec` proves that every row is attainable and neither increase can shrink without raising the other. `poolFrontier_covers` proves that every feasible schedule can afford at least one row. For repeated budget checks, keep the rows and use `affordable` as above. `poolChoice_iff` proves that this test agrees with running the search again.

`poolChoice?` returns a shortest choice under the two supplied increases. For a pair from the frontier, `poolChoice_spec` proves that the choice needs exactly those increases. If the budget exceeds a frontier row, pass the full budget to find the shortest choice the extra capacity allows.

## Price pool upgrades
%%%
tag := "systems-price-pool-upgrades"
%%%

A reward can play two sounds in sequence or one layered jingle. The sequence needs one voice and the jingle needs three. If a block of three voices costs seven credits, both choices cost seven. The jingle wins because it needs only one play. With blocks of two, the jingle costs fourteen and the sequence wins.

Import `Gamelib.Presentation.CuePricing`, `Gamelib.Logic.Bands.Diff`.

```lean
namespace SystemsExamples.PricePoolUpgrades
open Gamelib

def rule (asset : String) : CueRule Unit Unit String :=
  ⟨⟨0,()⟩,(),[asset,"jingle"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩
def reward : CuePlan Unit Unit String :=
  ⟨⟨[("coin",[()]),("rank",[()]),("jingle",[()])]⟩,[rule "coin",rule "rank"]⟩
def play (t : Nat) (asset : String) : Timed Nat (Cue Unit Unit String) :=
  ⟨t,(),(),asset⟩
def coin := play 0 "coin"
def rank := play 1 "rank"
def jingle := play 2 "jingle"
def offers := [coin,rank,jingle]
def voices : CuePool Unit Unit String :=
  ⟨⟨0,fun c => if c.asset == "jingle" then 3 else 1⟩,fun _ => 1⟩
def slots : CuePool Unit Unit String := ⟨{limit := 1},fun _ => 3⟩

#guard reward.cheapestUpgrades? 2 [(voices,.blocks 3 7)] [] [] offers == some (7,[jingle])
#guard reward.cheapestUpgrades? 2 [(voices,.blocks 2 7)] [] [] offers == some (7,[coin,rank])

-- Add a setup fee for increasing the slot limit.
def rates := [(voices,Charge.blocks 2 7),(slots,Charge.fixed 4)]
#guard CuePool.upgradeCost rates [coin,rank] == 11
#guard reward.cheapestUpgrades? 2 rates [] [] offers == some (11,[coin,rank])
#guard reward.chooseCuesWhere? 2 (.priced rates [] 10) [] offers == none
#guard reward.chooseCuesWhere? 2 (.priced rates [] 14) [] offers == some [jingle]
#guard reward.cheapestUpgrades? 2 rates [slots] [] offers == some (14,[jingle])

#guard reward.cheapestUpgradesWithin? 2 rates [] 1 [] offers == some (14,[jingle])
#guard !reward.canChooseCuesWithin 2 (.priced rates [] 13) 1 [] offers
#guard reward.upgradeCurve 2 rates [] [] offers == [(11,[coin,rank]),(14,[jingle])]
def menu := reward.upgradeIndex 2 rates [] [] offers
#guard menu.lookup 10 == none
#guard menu.lookup 13 == some (11,[coin,rank])
#guard menu.lookup 14 == some (14,[jingle])

-- Compare schedules when the voice block grows from two voices to three.
def plays (fee : Charge) :=
  (reward.upgradeBands 2 [(voices,fee)] [] [] offers).map
    (Band.mapOutput (fun result => result.map Prod.snd))
#guard (Band.diff (plays (.blocks 2 7)) (plays (.blocks 3 7))).map
    (fun row => (row.first,row.stop)) == [(7,some 14)]

-- Render the verified choices as a Markdown table.
def budgetRow (b : Band (Option (Nat × Timeline Nat (Cue Unit Unit String)))) : String :=
  let span := match b.stop with
    | none => s!"{b.first} or more"
    | some stop => if stop == b.first + 1 then toString b.first else s!"{b.first}–{stop-1}"
  match b.output with
  | none => s!"| {span} | No feasible schedule | |"
  | some (price,xs) =>
    let plays := xs.map fun x => s!"{x.event.asset} at tick {x.atTime}"
    let text := if plays.isEmpty then "No additions" else String.intercalate ", " plays
    s!"| {span} | {price} | {text} |"

def budgetTable := String.intercalate "\n"
  (["| Available credits | Actual cost | New plays |","|---|---|---|"] ++
    (reward.upgradeBands 2 rates [] [] offers).map budgetRow)

#eval IO.println budgetTable
end SystemsExamples.PricePoolUpgrades
```

`cheapestUpgrades? through rates hard fixed offers` charges each row for the increase above the configured limit. Use {ref "assets-charge-for-blocks-and-tiers"}[`Charge`] for unit prices, setup fees, blocks or tiers. Repeated rows add their charges. Fixed cues contribute to peak demand, including any increase they already require. Pools in `hard` must stay within their limits.

`cheapestUpgrades_spec` proves that the returned cost is minimal and that no equally affordable choice uses fewer additions. A result of `none` means the offers cannot satisfy the rules and hard limits at any price. The search checks all eligible offers because a larger upgrade can tie a smaller one on price.

Use `chooseCuesWhere?` with `CueConstraint.priced` to minimize plays within a known budget. In the example, fourteen credits allow one play while the cheapest choice needs two. `canChooseCuesWhere` checks feasibility without minimizing plays.

A custom `CueConstraint` supplies a Boolean test and a proof that removing any occurrences preserves a passing result. This lets the search stop after a failure. Put minimum playback counts in the cue rules because removing an occurrence can break a minimum.

## Compare budgets and playback counts
%%%
tag := "systems-compare-budgets-and-playback-counts"
%%%

The {ref "systems-price-pool-upgrades"}[reward example] prints this Markdown table. Raising the budget from eleven to thirteen credits changes nothing. Fourteen credits buy a single play.

:::table +header
*
  * Available credits
  * Actual cost
  * New plays
*
  * 0–10
  * No feasible schedule
  * None
*
  * 11–13
  * 11
  * coin at tick 0, rank at tick 1
*
  * 14 or more
  * 14
  * jingle at tick 2
:::

`upgradeBands` returns one row per budget range. Each row includes its first budget and excludes its stop. A missing stop leaves the range open. An output of `none` means no schedule fits. A result of `some (price,[])` means the fixed recording needs no additions.

`upgradeBands_partitioned` proves that every natural-number budget matches exactly one row. `upgradeBands_resolve` proves that each row returns the same price and schedule as `upgradeIndex`. The example uses simple asset names. Escape Markdown metacharacters and line breaks in external labels before inserting them into table cells.

Use {ref "verification-compare-two-versions-of-a-range-table"}[`Band.diff`] to compare two price lists. The example isolates the voice fee and projects each output to its schedule. Increasing the block size changes playback only for budgets 7 through 13. At 14 credits and above the jingle costs less but playback stays the same.

To build a table from your own thresholds, pass a key function and a list in nondecreasing key order to `Band.fromThresholds`. The last choice at each repeated threshold wins. The table includes a row with no choice before the first positive threshold if no choice starts at zero. An empty list yields one unbounded row with no choice.

Use `cheapestUpgradesWithin? through rates hard cap fixed offers` when the number of new plays has an upper bound. Fixed entries contribute to the price and stay outside the count. `canChooseCuesWithin` checks whether a choice meets both a count cap and a recording constraint.

`upgradeCurve` finds the cheapest schedule, then asks for the cheapest way to use at least one fewer play. It stops when no shorter schedule exists. `upgradeCurve_spec` proves that prices strictly increase, counts strictly decrease and every feasible choice has a row costing no more and using no more plays.

Build `upgradeIndex` once when comparing several budgets for the same inputs. `lookup` returns the actual charge and the new plays. `upgradeIndex_spec` proves that the result uses the fewest affordable plays and breaks ties by lower cost. A result of `none` means the budget cannot cover any valid choice.

## Estimate the number of missing outputs
%%%
tag := "systems-estimate-the-number-of-missing-outputs"
%%%

`r.sharesAfter s start` checks whether a single output at or after `start` can count for both rules. Their cause, channel, permitted assets and absolute time windows must allow a common choice. The test includes both endpoints. In the reward example, tick 12 is the last shared tick. This check ignores count limits and catalog bindings.

`completionLowerBound start fixed` adds the unmet minimums for a group of rules that cannot share any future output. It considers rules in reverse declaration order. It skips any rule whose minimum is already met or that can share an output with a retained rule. `completionLowerBound_le` proves that every valid extension needs at least that many outputs.

The estimate can be low. A broad rule accepting either a bell or a tap can overlap two separate requirements, one for each sound. If the broad rule comes last, the estimate can be one even though the plan needs two sounds. Use `completion?` to get the exact minimum or detect an impossible plan.

See the example in {ref "systems-find-a-shortest-feedback-recording"}[Find a shortest feedback recording].

## Catch a conflict that every pair misses
%%%
tag := "systems-catch-a-conflict-that-every-pair-misses"
%%%

The two required sounds each fit the shared limit on their own. Together they require two outputs, while the cap allows only one.

Import `Gamelib.Presentation.CueConflict`.

```lean
namespace SystemsExamples.CatchAConflictThatEveryPairMisses
open Gamelib

def rule (variants : List String) (count : Interval Nat) : CueRule Unit Unit String :=
  ⟨⟨0,()⟩,(),variants,⟨0,2,by decide⟩,count⟩
def bell := rule ["bell"] ⟨1,1,by decide⟩
def tap := rule ["tap"] ⟨1,1,by decide⟩
def cap := rule ["bell","tap"] ⟨0,1,by decide⟩
def plan (rules : List (CueRule Unit Unit String)) : CuePlan Unit Unit String :=
  ⟨⟨[("bell",[()]),("tap",[()])]⟩,rules⟩

#guard (plan [bell,tap]).synthesize?.isSome
#guard (plan [bell,cap]).synthesize?.isSome
#guard (plan [tap,cap]).synthesize?.isSome
def sounds := plan [bell,tap,cap]
#guard !sounds.canComplete 0 2 []
#guard sounds.diagnoseCompletion 0 2 [] == .conflict [0,1,2]

def fixed : Timeline Nat (Cue Unit Unit String) := [⟨0,(),(),"bell"⟩]
#guard sounds.diagnoseCompletion 1 2 fixed == .conflict [1,2]
#guard sounds.completionWitness? 1 2 fixed [1,2] 1 == some []
#guard sounds.completionWitness? 1 2 fixed [1,2] 2 == some [⟨1,(),(),"tap"⟩]
#guard sounds.diagnoseCompletion 1 1 fixed ==
  .issues [.unfinished 0 2,.unfinished 1 2,.unfinished 2 2]
end SystemsExamples.CatchAConflictThatEveryPairMisses
```

With the bell already recorded, the tap and the cap alone explain the failure. Dropping the tap requirement needs no additions. Dropping the cap allows a tap at tick 1. Both checks preserve the original bell.

Use `canComplete` to test feasibility without minimizing the additions. `diagnoseCompletion start through fixed` returns one of three results.

- `.issues errors` lists invalid bindings, empty required variant sets, unfinished windows, future or unexpected fixed outputs, and violations of zero caps. These issues prevent any extension from succeeding.
- `.completed additions` returns a shortest completion in time order.
- `.conflict indices` gives zero-based rule positions from the original list. Every proper sublist admits a completion. Other conflicts can exist, and another group may contain fewer rules.

Pass the same plan, times, fixed recording and conflict indices to `completionWitness?`. The result contains only the additions. The check for a smaller group uses `selectRules` and `relevant` to ignore fixed outputs that none of its rules count. This keeps unrelated outputs from becoming unexpected when a rule is removed. `relevant_count` proves that every retained rule still counts the same fixed outputs. `completionWitness_spec` proves that the original fixed recording plus the additions violates the removed rule and satisfies the counts of every other rule in the group.

The search tries the first allowed tick, each rule opening and the tick after each inclusive deadline. Between those boundaries all rules classify a given output identically. When several candidates count for exactly the same rules, the search keeps the first one. Search cost can grow exponentially with the number of required outputs and the available choices. Isolating a conflict can run an additional feasibility check per rule. Declaration order can affect which shortest recording or conflict appears.
