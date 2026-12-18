import VersoManual
import Gamelib.Logic.Leaderboard.Index
import Gamelib.Presentation.RemoteView
import Gamelib.Simulation.Outbox
import Gamelib.Simulation.ReceiptBook

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Submissions and receipts" =>

# Count a submitted run only once
%%%
tag := "systems-count-a-submitted-run-only-once"
%%%

Give each run a stable key. Here the key combines the player ID and a run number, so two players can both submit run one. The check accepts a claimed score only when it matches a replayed score. The example supplies both numbers directly to illustrate the decision.

Import `Gamelib.Simulation.ReceiptBook`, `Gamelib.Logic.Leaderboard.Index`.

```lean
namespace SystemsExamples.CountASubmittedRunOnlyOnce
open Gamelib

abbrev Key := String × Nat
abbrev Score := String × Nat
def receipts : ReceiptBook Key Score := {}

def check (key : Key) (scores : Nat × Nat) : Option Score :=
  if scores.1 == scores.2 then some (key.1,scores.2) else none

def initial := receipts.run check
  [(("Lee",1),(90,40)), (("Kim",1),(60,60)), (("Lee",1),(40,40))]
def later := initial.state.run check
  [(("Lee",1),(99,99)), (("Lee",2),(80,80))]

#guard initial.signals == [.rejected ("Lee",1), .accepted ("Kim",1) ("Kim",60),
  .accepted ("Lee",1) ("Lee",40)]
#guard later.signals == [.replayed ("Lee",1) ("Lee",40), .accepted ("Lee",2) ("Lee",80)]

def newScores (events : List (ReceiptBook.Event Key Score)) :=
  (events.filterMap ReceiptBook.Event.fresh).map Prod.snd

def board := Leaderboard.higher.index (newScores initial.signals)
#guard (board.update (newScores later.signals)).page 0 2 ==
  [⟨"Lee",80,1⟩, ⟨"Kim",60,2⟩]
end SystemsExamples.CountASubmittedRunOnlyOnce
```

Rejection leaves the key available. After acceptance, the book returns the original value for that key without checking another payload. Lee's retry claiming 99 therefore returns 40. Only the new run adds 80 to the board. Use `Event.fresh` to select the new results from a batch, and retain the returned state for the next batch.

`ReceiptBook.lookup_run` identifies the first valid result per key. `fresh_nodup` rules out duplicate accepted keys. `run_append` proves that splitting the request stream preserves the final state and reply order. With the same check, `retry_state` and `retry` prove that repeating the batch preserves the book and produces no fresh results.

The model processes requests sequentially. Supply trusted replay results and scope keys to the player and competition before lookup. The model does not coordinate concurrent writers or persist the book and leaderboard together.

# Retry a timed out submission
%%%
tag := "systems-retry-a-timed-out-submission"
%%%

The server accepts run 7, but the first reply arrives after the client starts another attempt. Keep the saved submission until the current attempt succeeds.

Import `Gamelib.Simulation.Outbox`.

```lean
namespace SystemsExamples.RetryATimedOutSubmission
open Gamelib

def job := (7,80)
def saved := some job
def queue := ({} : Outbox Nat Nat).enqueue job
def active := {queue with running := true}
#guard queue.start = some (active,0,job)
#guard active.enqueue (7,99) = active

def book : ReceiptBook Nat Nat := {}
def check (_ : Nat) (score : Nat) := some score
def posted := book.submit check job
def timeout : Outbox Nat Nat := {ticket := 1}
#guard active.finish 0 7 = some timeout

def retry := timeout.enqueue job
def current := {retry with running := true}
#guard retry.start = some (current,1,job)
#guard current.resolve saved 0 posted.2 = (current,saved)

def reply := (posted.1.submit check job).2
#guard reply = .replayed 7 80
#guard current.resolve saved 1 reply = ({ticket := 2},none)
#guard current.resolve (some (8,90)) 1 reply = ({ticket := 2},some (8,90))

def pending := current.enqueue (8,90)
def batch := [(7,99),(9,60),(8,10),(9,70),(10,50)]
#guard pending.enqueueMany batch ==
  {current with jobs := [(7,80),(8,90),(9,60),(10,50)]}
#guard (pending.enqueueMany batch).jobs.lookup 9 == some 60

example (q : Outbox Nat Nat) (jobs : List (Nat × Nat)) :
    q.system.replay (jobs.map Outbox.Action.enqueue) = some ⟨q.enqueueMany jobs,[]⟩ :=
  q.replay_enqueueMany jobs
end SystemsExamples.RetryATimedOutSubmission
```

Use the ticket returned by `start` in the callback. A timeout calls `finish` and leaves the saved job alone. A reply calls `resolve` instead. Rejection releases the worker and keeps the saved job. The caller chooses when to enqueue it again. If callbacks survive a restart, preserve the next unused ticket or include a session identifier in the key.

`Outbox.resolve_clears` gives the exact conditions for clearing the saved job. `finish_valid` proves that completing an attempt removes the head, preserves the order of the remaining keys and advances the ticket. `resolve_stale` rules out changes from older tickets. Use a pair of operation and run ID as the key when submitting and fetching the same run must occupy separate positions. Compiled `finish` checks the running flag, ticket and head job without visiting waiting jobs. `enqueue` stops at the first matching key. A new key still requires a scan of the whole queue.

When several submissions arrive together, use `enqueueMany` with hashable keys.
Run 7 keeps its active score of 80, and run 8 keeps its place in line.
The first score for run 9 wins. The worker keeps ticket 1.

For two or more requests, `enqueueMany` indexes the existing keys once and appends
the new jobs in one batch. {name Gamelib.Outbox.enqueueMany_eq}`Outbox.enqueueMany_eq`
proves that the result matches repeated calls to `enqueue` in input order.
{name Gamelib.Outbox.enqueueMany_append}`Outbox.enqueueMany_append` shows that splitting
the batch preserves the result when no other operation intervenes.
{name Gamelib.Outbox.replay_enqueueMany}`Outbox.replay_enqueueMany` proves that replaying
the enqueue actions reaches the same queue without dispatching a job. Call `start`
when the worker is idle to dispatch the head job.

# Resume a queue after a restart
%%%
tag := "systems-resume-a-queue-after-a-restart"
%%%

A submission starts before a second job arrives. On restart, retry the interrupted submission first. Its old completion must leave the new attempt running.

Import `Gamelib.Simulation.Outbox`.

```lean
namespace SystemsExamples.ResumeAQueueAfterARestart
open Gamelib

def worker := ({} : Outbox Nat Nat).system
def inputs : List (Outbox.Action Nat Nat) :=
  [.enqueue (7,80), .start, .enqueue (8,90), .recover,
   .start, .finish 0 7, .start, .finish 1 7, .start]

#guard (worker.replay inputs).map (·.signals) =
  some [(0,7,80), (1,7,80), (2,8,90)]
#guard (worker.replay inputs).map (·.state.jobs) = some [(8,90)]
end SystemsExamples.ResumeAQueueAfterARestart
```

Each signal carries the ticket, key and payload to dispatch. A busy or empty worker emits nothing on `.start`. Use `.finish` for both replies and timeouts when tracking only the queue. Use `resolve` separately when the same transition must also update a saved submission.

`Outbox.recover` assumes the latest queue snapshot survived, including its running flag and ticket. Save that snapshot before dispatch. Restoring an older copy can reuse a ticket. If only one saved submission survives, create an empty queue with the persisted `nextTicket` as its ticket and enqueue that submission.

`Outbox.reachable_valid` preserves unique keys and a nonempty queue while running from any valid initial state. `run_tickets` proves that the dispatch numbers in any replay form a consecutive range starting at the initial state's `nextTicket`. This counts attempts. A job may appear more than once.

# Keep late results off the current panel
%%%
tag := "systems-keep-late-results-off-the-current-panel"
%%%

Run 8 starts loading while the worker is still fetching run 7. Run 7 supplies a personal rank but no top rows. Keep run 8 loading and save that rank for fallback. When run 8 times out, display the cached rank.

Import `Gamelib.Presentation.RemoteView`, `Gamelib.Logic.Leaderboard.Index`.

```lean
namespace SystemsExamples.KeepLateResultsOffTheCurrentPanel
open Gamelib

abbrev Board := Leaderboard.View String Nat
def usable (b : Board) := !b.top.isEmpty || b.me.isSome
def board := Leaderboard.higher.index [("Kim",(25 : Nat)),("Lee",10)]
def rankOnly := board.view 0 "Lee"
def panel : RemoteView Nat Board := {status := .loading 8}
def worker : Outbox Nat Unit := {jobs := [(7,()),(8,())],running := true}

def old := panel.complete usable worker 0 7 (some rankOnly)
#guard old.2.status = .loading 8
#guard old.2.cache = some rankOnly
def next := {old.1 with running := true}
#guard old.1.start = some (next,1,8,())

def timeout := old.2.complete usable next 1 8 none
#guard timeout.2.status = .cached rankOnly
#guard timeout.2.complete usable timeout.1 1 8 (some (board.view 5 "Lee")) = timeout
end SystemsExamples.KeepLateResultsOffTheCurrentPanel
```

Use `request` with a fresh key for each generation and `close` when the player leaves. Keep one cache per player and competition. Pass `some` for a validated response, including an empty board. Pass `none` for timeout, failure or invalid data. The latest successful fetch replaces the cache. On failure, `usable` decides whether to show that snapshot or switch to `.offline`.

`RemoteView.complete_changes_iff` proves that the display changes exactly when the active ticket, queue head and loading generation match the callback. `complete_twice` proves that a duplicate callback cannot change the queue, display or cache. Use `receive` directly only when the caller has already checked the attempt. It accepts every successful cache write in arrival order.

# Merge receipts from two devices
%%%
tag := "systems-merge-receipts-from-two-devices"
%%%

Two devices record the same score for Lee's first run. Import the second device's new run once. If the devices disagree about an earlier score, inspect the conflicting values before applying any changes.

Import `Gamelib.Simulation.ReceiptBook`, `Gamelib.Logic.Leaderboard.Index`.

```lean
namespace SystemsExamples.MergeReceiptsFromTwoDevices
open Gamelib

abbrev Key := String × Nat
def initial : ReceiptBook Key (String × Nat) := {}
def accepted (k : Key) (points : Nat) := some (k.1,points)

def localBook := (initial.run accepted [(("Lee",1),40)]).state
def remoteBook := (initial.run accepted [(("Lee",1),40),(("Lee",2),80)]).state
def board := Leaderboard.higher.index [("Lee",(40 : Nat))]

private def checkResult1 : Bool :=
  match localBook.merge remoteBook with
    | .error _ => false
    | .ok merged =>
      let updated := board.update (merged.signals.map Prod.snd)
      updated.lookup "Lee" == some ⟨"Lee",80,1⟩ &&
        (merged.state.merge remoteBook).toOption.any (fun retry => retry.signals.isEmpty)
#guard checkResult1

def disputed := (initial.run accepted [(("Lee",1),50),(("Lee",2),80)]).state
private def checkResult2 : Bool :=
  localBook.merge disputed matches
    .error [⟨("Lee",1),("Lee",40),("Lee",50)⟩]
#guard checkResult2
end SystemsExamples.MergeReceiptsFromTwoDevices
```

Use `merge` on already validated books. On success, keep `merged.state` and apply only `merged.signals` to the local board. Each signal pairs a previously absent key with its accepted value. On failure, the error lists every disputed key with its local and incoming values. No partial update accompanies the error. Hash table traversal determines the order of both lists.

For two batches from the same starting book with the same check, `ReceiptBook.merge_runs_iff` proves that merging succeeds exactly when both serial orders yield the same stored values. The order can still affect which request receives the first acceptance. `merge_retry` proves that importing the same book again emits no new rows. It cannot undo effects that both devices already applied independently.
