import VersoManual
import Gamelib.Verification.CueWindow.Search
import Gamelib.Verification.CueWindow.Stall
import Gamelib.Verification.CueWindow.Timing
import Gamelib.Verification.Cues
import Gamelib.Verification.Matching.Solve
import Gamelib.Verification.ReplayAudit.Basic

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Trigger timing and cue attribution" =>

# Check feedback while a game runs
%%%
tag := "systems-check-feedback-while-a-game-runs"
%%%

A pickup at tick 1 needs an icon immediately and a bell by tick 3. At tick 1 the bell can still arrive. A second bell at that tick already exceeds the cap.

Import `Gamelib.Verification.Cues`.

```lean
namespace SystemsExamples.CheckFeedbackWhileAGameRuns
open Gamelib

abbrev Output := Timed Nat (Cue Nat String String)
def icon : Output := ⟨1,7,"ui","icon"⟩
def bell : Output := ⟨3,7,"audio","bell"⟩

def plan : CuePlan Nat String String :=
  ⟨⟨[("icon",["ui"]),("bell",["audio"])]⟩,
   [⟨⟨1,7⟩,"ui",["icon"],⟨0,0,by decide⟩,⟨1,1,by decide⟩⟩,
    ⟨⟨1,7⟩,"audio",["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩]⟩

def read : Nat → CueRecording Nat String String
  | 0 => ⟨0,[],false⟩
  | 1 => ⟨1,[icon],false⟩
  | 2 => ⟨3,[icon,bell],true⟩
  | _ => ⟨3,[icon],true⟩

def game : System Nat Bool Output where
  initial := 0
  step s audible :=
    match s with
    | 0 => some ⟨1,[icon]⟩
    | 1 => if audible then some ⟨2,[bell]⟩ else some ⟨3,[]⟩
    | _ => none

def checks : ReplayAudit Nat Bool Output (RecordingIssue String) :=
  plan.replayAudit read (fun output => [output])

#guard plan.liveIssues 1 [icon] == []
#guard checks.findIssue game [true,false] 2 == .found [true,false]
#guard checks.inspect game [true,false] == .failed 1 1 false 3 [] (.cues [.count 1 0])
#guard checks.inspect game [true,true] == .passed 2
end SystemsExamples.CheckFeedbackWhileAGameRuns
```

Set `through` to the last fully observed tick. Include all outputs for that tick before advancing the clock. New outputs must fall strictly after the previous tick and at or before the current tick. Include tick-zero outputs in the opening recording. The trace must append the projected signals in emission order. Project unrelated signals to an empty list. A closed recording must stay unchanged.

`liveIssues` checks the catalog, output bindings, unexpected events and count caps immediately. A missing required output fails at the inclusive deadline. Closing early reports unfinished windows. Once all deadlines pass, `liveIssues_closed` proves that the live and closed reports agree.

The plan describes a fixed set of trigger occurrences. Include the recording in the game state or derive it from the state. `CuePlan.recording_trace` proves that a valid audit preserves the opening trace followed by the emitted cues. `closed_accepts` proves the plan accepts that combined trace whenever a successful replay ends closed. It does not require the game to close a recording eventually.

# Generate feedback rules from actual triggers
%%%
tag := "systems-generate-feedback-rules-from-actual-triggers"
%%%

Two button presses have overlapping response windows. Each needs its own sound. Use the occurrence ID as the cause of each output and the trigger kind to choose the response rules.

Import `Gamelib.Verification.Cues`.

```lean
namespace SystemsExamples.GenerateFeedbackRulesFromActualTriggers
open Gamelib

abbrev Trigger := Timed Nat (Nat × String)
abbrev Output := Timed Nat (Cue Nat String String)
abbrev Signal := Trigger ⊕ Output

def program : CueProgram String String String where
  catalog := ⟨[("click",["audio"])]⟩
  responses kind :=
    if kind == "press" then [⟨"audio",["click"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩]
    else []

def presses : List Trigger := [⟨1,10,"press"⟩,⟨2,11,"press"⟩]
def clicks (both : Bool) : List Output :=
  [⟨2,10,"audio","click"⟩] ++ if both then [⟨2,11,"audio","click"⟩] else []

def read : Option Bool → CueSession Nat String String String
  | none => ⟨[],⟨0,[],false⟩⟩
  | some both => ⟨presses,⟨4,clicks both,true⟩⟩

def game : System (Option Bool) Bool Signal where
  initial := none
  step s both :=
    if s.isSome then none
    else some ⟨some both,presses.map Sum.inl ++ (clicks both).map Sum.inr⟩

def checks : ReplayAudit (Option Bool) Bool Signal (CueSessionIssue Nat String) :=
  program.replayAudit read (fun e => e.getLeft?.toList) (fun e => e.getRight?.toList)

#guard checks.findIssue game [true,false] 1 == .found [false]
#guard checks.diagnose game [false] == some (.feedback (.cues [.count 1 0]))
#guard checks.inspect game [true] == .passed (some true)
end SystemsExamples.GenerateFeedbackRulesFromActualTriggers
```

Each trigger carries a tick, an occurrence ID and a kind. A kind may generate several responses, such as an icon, a sound and a particle effect. Rule indices follow trigger order, then response order within that kind. The same output can satisfy overlapping rules for one occurrence. Distinct occurrence IDs keep separate presses independent.

`CueProgram.replayAudit` checks both projections of the signal stream against the stored histories. A new trigger must fall after the previous completed tick and no later than the current tick. Duplicate IDs fail even for silent triggers. Use independent gameplay events to generate triggers. Deriving them from the outputs under test could hide a missing response.

`CueProgram.session_trace` proves that both histories extend the opening records with the emitted events. `CueProgram.closed_accepts` proves that a valid audit gives distinct occurrence IDs and a complete response for the generated plan on every replay that ends closed. Keep replay searches bounded when the model retains an unbounded trigger history.

# Check feedback in a repeating game
%%%
tag := "systems-check-feedback-in-a-repeating-game"
%%%

Use `CueProgram.findTickIssue` when each accepted input advances one tick. The game below alternates between pressing a button and playing its sound. Each press requires one click by the following tick. The player can suppress the click with `false`.

Import `Gamelib.Verification.CueWindow.Search`.

```lean
namespace SystemsExamples.CheckFeedbackInARepeatingGame
open Gamelib

def clicks : CueProgram Unit Unit String where
  catalog := ⟨[("click",[()])]⟩
  responses _ := [⟨(),["click"],⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩]

def loopGame : System Bool Bool Unit :=
  ⟨false,fun s _ => some ⟨!s,[]⟩⟩

def events (pending play : Bool) (_ : Change Bool Unit) : CueTick Nat Unit Unit String :=
  if !pending then {triggers := [(0,())]}
  else if play then {outputs := [⟨0,(),"click"⟩]}
  else {}

def closed (_ : Bool) := false
#guard clicks.findTickIssue loopGame events closed [true] 2 == .unreachable
#guard clicks.findTickIssue loopGame events closed [true,false] 2 == .found [true,false]
#guard clicks.diagnoseTicks loopGame events closed [true,false] ==
  some (.response 0 [.count 0 0])
end SystemsExamples.CheckFeedbackInARepeatingGame
```

`events` reads the state, action and transition result. Return all trigger IDs, kinds and outputs for the tick. The monitor starts with no pending requests. A new trigger can receive an output on the same tick. A rejected input ends the branch without advancing time. For games with an explicit clock, model idle ticks as accepted inputs.

A request remains active through its last inclusive deadline, even if its minimum count has already been met. This catches extra outputs. Reuse an ID only on a later tick after its window expires. A response to an inactive ID gives `.orphan` with the output index in this tick. Rule and event indices inside `.response` refer to the individual trigger's rules and outputs. Set `closed` on terminal states to report unfinished windows. An open prefix may still owe responses.

`CueProgram.watch` pairs the game state with pending windows and emits the first problem per tick. `CueTick.retired_accepts` proves that each window discarded after a successful tick satisfies its complete plan. `watch_bound` bounds the number of retained windows by the maximum triggers per tick times the longest response delay. Each window stores its own outputs. Finite search also depends on the game state, ID range and possible output lists. Use {ref "systems-generate-feedback-rules-from-actual-triggers"}[full recordings] when IDs must stay unique for the entire session.

# Advance several feedback ticks per input
%%%
tag := "systems-advance-several-feedback-ticks-per-input"
%%%

A press starts a one-tick deadline. A pause advances no time. A long animation can miss the deadline before its sound plays.

Import `Gamelib.Verification.CueWindow.Search`.

```lean
namespace SystemsExamples.AdvanceSeveralFeedbackTicksPerInput
open Gamelib

abbrev Tick := CueTick Nat Unit Unit String
def press : Tick := {triggers := [(0,())]}
def sound : Tick := {outputs := [⟨0,(),"click"⟩]}
def quiet : Tick := {}

def clicks : CueProgram Unit Unit String where
  catalog := ⟨[("click",[()])]⟩
  responses _ := [⟨(),["click"],⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩]

inductive Input where
  | pause | play | late
  deriving DecidableEq

def game : System Bool Input Unit :=
  ⟨false,fun s a => some ⟨if a == .pause then s else !s,[]⟩⟩

def frames (pending : Bool) (a : Input) (_ : Change Bool Unit) : List Tick :=
  if a == .pause then []
  else if !pending then [press]
  else if a == .late then [quiet,sound] else [sound]

def watched := clicks.watchBatches game frames (fun _ => false)
#guard ReplayAudit.firstSignal.findIssue watched [.pause,.play] 2 == .unreachable
#guard ReplayAudit.firstSignal.diagnose watched [.play,.pause,.play] == none
#guard ReplayAudit.firstSignal.diagnose watched [.play,.pause,.late] ==
  some (.tick 0 (.response 0 [.count 0 0]))

def pair : Tick := {triggers := [(0,()),(1,())]}
#guard clicks.firstIssues [] [pair,quiet,sound] ==
  [.tick 1 (.response 0 [.count 0 0]),.tick 1 (.response 1 [.count 0 0])]
#guard clicks.firstIssues [] [pair] true == [.unfinished 0,.unfinished 1]

example {s : Bool} {ws : List (CueWindow Nat Unit Unit String)}
    (seen : watched.Reachable (s,some ws)) : ws.length ≤ 1 := by
  apply clicks.watchBatches_bound game frames (fun _ => false) 1 1 _ _ seen
  · intro state a out _ tick m
    cases state <;> cases a <;> simp [frames] at m <;> grind [press,quiet,sound]
  · simp [clicks]
end SystemsExamples.AdvanceSeveralFeedbackTicksPerInput
```

Use `[]` for a pause and `[quiet]` for one tick without triggers or outputs. The monitor emits only the first problem and then stops accepting inputs. `ReplayAudit.firstSignal.inspect` gives the input index. The index in `.tick` counts from zero inside that input. Search limits and shortest paths count inputs, regardless of batch size.

Each tick in this game introduces at most one trigger. Its deadline is one tick later, so the monitor retains at most one window after a successful input. In general, `watchBatches_bound` bounds the retained count by the maximum triggers per tick times the maximum delay. Pauses preserve pending windows, and a long batch can open and retire many windows before it ends.

For direct checks, import `Gamelib.Verification.CueWindow.Batch` and pass pending windows and a list of ticks to `CueProgram.runTicks`. Closing a batch with outstanding windows returns `.unfinished id`, even if the batch is empty. To split a recording, leave earlier batches open and pass the number of ticks already processed as the next offset. `runTicks_append` proves that this preserves the result and the original failure index. `runTicks_failure` identifies the successful prefix and the exact failing tick.

Use `CueProgram.firstIssues` to inspect every diagnostic at the first failing tick. The two presses above both miss their deadline on tick 1. `firstIssues_append` proves that splitting the input preserves the full list in order when you carry over the windows and offset. The later sound is never checked. If all ticks pass but the batch closes with pending requests, the result lists every unfinished ID in window order. `firstIssues_head` proves that the first entry agrees with `runTicks`.

For one tick, import `Gamelib.Verification.CueWindow.Tick`. `CueTick.issues` reports duplicate IDs first, once for each occurrence with a later copy. Orphan outputs follow in output order, then failed responses in window order. An output for a duplicated ID has no unique owner, so the check skips response rules for that ID. Other IDs still receive their checks. `issues_head` proves agreement with `CueTick.check`.

# Find the earliest failure in game time
%%%
tag := "systems-find-the-earliest-failure-in-game-time"
%%%

A long animation misses a click on its fifth tick. Two shorter actions miss it after two ticks. Searching by input count finds the long animation. Searching by elapsed ticks finds the earlier error.

Import `Gamelib.Verification.CueWindow.Stall`, `Gamelib.Verification.CueWindow.Timing`, `Gamelib.Verification.ReplayAudit.Basic`.

```lean
namespace SystemsExamples.FindTheEarliestFailureInGameTime
open Gamelib

abbrev Tick := CueTick Nat Unit Unit String
def press : Tick := {triggers := [(0,())]}
def quiet : Tick := {}
def clicks : CueProgram Unit Unit String where
  catalog := ⟨[("click",[()])]⟩
  responses _ := [⟨(),["click"],⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩]

inductive Input where
  | long | start | finish | pause
  deriving DecidableEq

def game : System Bool Input Unit where
  initial := false
  step s a := match s,a with
    | _,.pause => some ⟨s,[]⟩
    | false,.long | false,.start => some ⟨true,[]⟩
    | true,.finish => some ⟨false,[]⟩
    | _,_ => none

def frames (_ : Bool) (a : Input) (_ : Change Bool Unit) : List Tick :=
  match a with
  | .long => [quiet,quiet,quiet,press,quiet]
  | .start => [press]
  | .finish => [quiet,quiet,quiet,quiet,quiet]
  | .pause => []

def keys : List Input := [.long,.start,.finish,.pause]
def running (_ : Bool) := false
#guard clicks.findStall game frames running keys 2 == .found [.start] [.pause]
#guard clicks.findStall game frames running [.pause] 2 == .unreachable
#guard clicks.longestStall game frames running [.start,.pause,.finish] 1 == .unbounded [.start] [.pause]
#guard clicks.longestStall game frames running [.start,.finish] 2 == .longest [] []
#guard clicks.findStallOver game frames running keys 3 4 == .cutoff
#guard clicks.findStallOver game frames running keys 3 5 ==
  .found [.start,.pause,.pause,.pause,.pause]

def watched := clicks.watchBatches game frames running
#guard ReplayAudit.firstSignal.findIssue watched keys 2 == .found [.long]
#guard clicks.earliestIssue game frames running keys 10 == .found 2 [.start,.finish]
#guard clicks.earliestIssueWithin game frames running keys 0 10 == .unreachable
#guard clicks.earliestIssueWithin game frames running keys 1 10 == .found 5 [.long]
#guard clicks.earliestIssueWithin game frames running keys 2 10 == .found 2 [.start,.finish]
#guard clicks.failureTime game frames running [.start,.pause,.finish] ==
  some (2,.tick 0 (.response 0 [.count 0 0]))

def recording := [Input.start,.pause,.finish,.pause]
#guard clicks.failureTime game frames running recording == none
#guard clicks.firstFailureTime game frames running recording ==
  some ⟨3,2,.tick 0 (.response 0 [.count 0 0])⟩

private def checkResult1 : Bool :=
  match clicks.issueTradeoffs game frames running keys 10 with
    | .complete plans =>
      plans.length == 2 &&
      Tradeoff.bestWithin plans 1 == some ⟨5,1,[.long]⟩ &&
      Tradeoff.bestWithin plans 2 == some ⟨2,2,[.start,.finish]⟩
    | _ => false
#guard checkResult1

def unfinished : CueBatchIssue Nat String → Bool
  | .unfinished _ => true
  | _ => false

#guard clicks.earliestIssue game frames id keys 10 unfinished == .found 1 [.start]
#guard clicks.earliestIssue game frames id keys 10 (fun e => !unfinished e) ==
  .found 5 [.long]

def paired (s : Bool) (a : Input) (out : Change Bool Unit) : List Tick :=
  if a == .start then [{triggers := [(0,()),(1,())]}] else frames s a out

def missingSecond : CueBatchIssue Nat String → Bool
  | .tick _ (.response 1 _) => true
  | _ => false

#guard clicks.earliestIssue game paired running keys 10 missingSecond == .unreachable
#guard clicks.earliestIssue game paired running keys 10 missingSecond (simultaneous := true) ==
  .found 2 [.start,.finish]
#guard clicks.failureTime game paired running [.start,.finish] missingSecond
  (simultaneous := true) == some (2,.tick 0 (.response 1 [.count 0 0]))
end SystemsExamples.FindTheEarliestFailureInGameTime
```

A deadline measured in game ticks cannot expire while the clock is stopped. `findStall` finds a {ref "planning-find-a-repeatable-input-sequence"}[repeatable input loop] that keeps at least one response window open without advancing a tick. The example needs one press before a pause can hold a window open. Pausing from the initial state alone is harmless. A pending window may already contain a response and still need observation until its deadline.

`findStall_sound` minimizes the combined number of setup and loop inputs. `stall_step_iff` proves that each loop input leaves the windows unchanged and the recording open. A witness shows that the player can delay observation indefinitely. Other inputs may still advance the clock.

Use `longestStall` to measure the maximum number of consecutive tickless inputs with windows pending. It uses the {ref "planning-find-a-repeatable-input-sequence"}[longest run check]. Only the setup can advance the clock. The example finds a repeatable pause at depth one even though the failure after Finish lies beyond that depth. Removing Pause makes the maximum zero. `longestStall_sound` covers all reachable setups for the supplied inputs when the result is finite. The limit bounds state discovery depth. A cutoff gives no maximum.

For a fixed {ref "planning-check-a-limit-on-consecutive-inputs"}[cap on consecutive inputs], use `findStallOver`. The example permits three consecutive pauses while waiting for feedback. Start opens the response window, so the earliest violation takes five inputs. `findStallOver_sound` proves that a cutoff at four inputs rules out violations through length four.

`failureTime` returns the elapsed ticks and diagnostic when the first failure occurs on the final input. It returns `none` for a clean path, a prior rejection or unused trailing inputs. A failure at local tick zero costs one tick. An unfinished recording costs the full closing batch, which can take zero ticks.

For a recording that continues past a failure, import `Gamelib.Verification.CueWindow.Timing.Replay` and use `firstFailureTime`. It stops at the first failure. In the example, Start, Pause and Finish consume three inputs. Pause advances no ticks, so the failure occurs after two ticks. The diagnostic names tick zero within Finish. The final Pause goes unread.

`TimedCueIssue.inputs` counts inputs through the failure. `firstFailureTime_take` proves that passing `recording.take hit.inputs` to `failureTime` reproduces the elapsed ticks and diagnostic. A rejected input stops the scan. A filter that misses the first failure also returns `none`, even if a later input would match. Set `simultaneous` to consider other diagnostics at that same tick or closing boundary.

`earliestIssue` uses {ref "planning-find-the-cheapest-action-sequence"}[cost search]. The limit counts state expansions. A cutoff gives a lower bound in ticks. `earliestIssue_sound` proves minimal elapsed time among failing paths using the listed actions. It makes no promise about the number of inputs among equally fast paths.

Use `earliestIssueWithin` when a player has a fixed number of inputs left. The first number caps accepted inputs, including pauses and the input that fails. The second caps search expansions. The search tracks inputs spent alongside the game state and pending cues. With one input left, only the long animation can fail. With two, the shorter route wins. `earliestIssueWithin_sound` restricts the minimum, the cutoff bound and the unreachable result to paths within that input budget. An invalid certificate gives no guarantee.

To compare several input budgets, run `issueTradeoffs` once. Each {ref "planning-compare-time-and-energy-across-deadlines"}[frontier] entry stores elapsed ticks in `price`, input count in `usage` and a replay in `path`. Pass the path to `failureTime` to recover its diagnostic. A pause can change which failures are reachable even when it costs zero ticks.

For a complete result, `issueTradeoffs_sound` proves that every entry reproduces a failure and every failing path has an entry at least as fast and as short. `Tradeoff.bestWithin` picks the earliest failure within a budget and breaks time ties in favor of fewer inputs. The proofs are `issueTradeoffs_bestWithin` and `issueTradeoffs_shortest`. Multiple paths with identical costs share one representative, even if they produce different diagnostics.

The limit counts expanded non-goal labels. A complete empty list rules out failures for the supplied inputs. A cutoff or invalid certificate gives no frontier.

All three searches and `failureTime` take an optional predicate `accept`. It defaults to accepting every diagnostic. Pass it before comparing costs to keep a specific first failure even when another diagnostic is cheaper or ties it. In the checks for unfinished responses, `id` closes the recording when the state becomes true. The start input leaves a pending response at closure. Excluding unfinished recordings leaves the missed click during the long animation.

By default, only the first diagnostic reaches `accept`. Set `simultaneous := true` to test all diagnostics at the first failing tick or all unfinished IDs at closure. In the paired example both clicks fail together. The default search sees only ID 0. The second search finds ID 1. Pass the same options to `failureTime` to retrieve the first matching diagnostic in report order.

The timed searches and `failureTime` count elapsed ticks while scanning the batch. They stop at the first failure. If the first diagnostic fails the predicate and simultaneous matching is enabled, the scan collects the other diagnostics. It uses the active windows at that tick. It never replays the successful prefix to select a match.

Neither mode searches later ticks after a failure. The minimum, coverage and unreachable guarantees apply to paths that match the selected mode. `failureTime_selected` proves that the reported diagnostic passes the predicate and the elapsed time agrees with the unfiltered result.

# Check a matchmaker's role assignment
%%%
tag := "systems-check-match-result"
%%%

Use {name}`Gamelib.Matching.checkResult` to check a result from another service against your original roster. Each player needs one role. The party needs exactly one tank (role 0) and one healer (role 1). The first player can fill either role. The second can only tank. List the assigned roles in player order.

Import `Gamelib.Verification.Matching.Solve`.

```lean
namespace SystemsExamples.CheckMatchResult
open Gamelib

def one : Interval Nat := ⟨1,1,by decide⟩
def party : Matching := ⟨[[0,1],[0]],[one,one]⟩
def solo : Matching := ⟨[[0,1]],[one,one]⟩

#guard party.checkResult (.assigned [1,0])
#guard !party.checkResult (.assigned [0,1])
#guard !solo.checkResult (.shortage [0])
#guard solo.checkResult (.shortage [0,1])
#guard !solo.checkResult .invalidCertificate

example (owners : List Nat) : solo.accepts owners = false :=
  solo.checkResult_impossible (bins := [0,1]) (.inl (by decide)) owners

end SystemsExamples.CheckMatchResult
```

After the second player leaves, the remaining player can cover either role alone. Both roles together require two players. Use {name}`Gamelib.Matching.checkResult_impossible` to rule out all assignments from a verified shortage or overload.

To find an assignment yourself, call {name}`Gamelib.Matching.solve` with each player's eligible role indices and each role's inclusive count limits. A zero maximum excludes a role. When all role indices are valid, a player with no eligible roles makes `.overload []` a valid certificate.

{name}`Gamelib.Matching.solve_spec` gives no guarantee for `.invalidCertificate`. By {name}`Gamelib.Matching.checkResult_solve`, the checker accepts every other result from the solver. It accepts `.invalidInput` exactly when a role index falls outside the list of limits.
