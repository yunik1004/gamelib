import VersoManual
import Gamelib.Logic.Unlock
import Gamelib.Presentation.Markers.Seek
import Gamelib.Simulation.Claims
import Gamelib.Simulation.Milestone
import Gamelib.Simulation.Milestone.Tally
import Gamelib.Simulation.StackBag.Pickup
import Gamelib.Simulation.Standing
import Gamelib.Simulation.StandingIndex
import Gamelib.Simulation.StandingIndex.Basic
import Gamelib.Simulation.StandingIndex.Save
import Gamelib.Simulation.Workflow
import Gamelib.Verification.DialogueReward
import Gamelib.Verification.TableAudit
import Gamelib.Verification.Temporal

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Prerequisites and progress" =>
%%%
tag := "systems-prerequisites-and-progress"
%%%

See {ref "recharge"}[Recharge] for timed recovery of stored uses, tuning and replay diagnostics.

# Settle relationship changes at scene boundaries
%%%
tag := "systems-settle-relationship-changes-at-scene-boundaries"
%%%

Give each relationship a key. Here `(1,2,.trust)` means actor 1 trusts actor 2.
The reverse direction and the rapport axis each have their own level and
history. For a shared relationship, use {name Gamelib.Standing.sharedKey?}`Standing.sharedKey?`
for updates and lookups. It puts the smaller ID first and rejects equal IDs.
Keep the same order on IDs when you restore a save.

Import `Gamelib.Simulation.Standing`.

```lean
namespace SystemsExamples.SettleRelationshipChangesAtSceneBoundaries
open Gamelib

#guard Standing.sharedKey? 2 1 == some (1,2)
#guard (Standing.sharedKey? 1 1).isNone

inductive Axis where
  | trust | rapport
  deriving DecidableEq

inductive Cause where
  | helped | lied | returned
  deriving DecidableEq

abbrev Key := Nat × Nat × Axis

def rules (k : Key) : Standing Cause where
  low := 1
  initial := 3
  high := 5
  rise := if k.2.2 == .trust then 1 else 2
  weight := fun c => if c == .lied then -1 else 1

def trust : Key := (1,2,.trust)
def rapport : Key := (1,2,.rapport)
def scene : List (Key × Cause) :=
  [(trust,.helped),(trust,.lied),(rapport,.helped),(rapport,.returned)]

private def checkResult1 : Bool :=
  match (Standing.system rules).replay [scene,[(trust,.helped)]] with
    | none => false
    | some c =>
      (c.state trust).level == 3 && (c.state rapport).level == 5 &&
      (c.state (2,1,.rapport)).level == 3 &&
      c.signals == [(rapport,⟨3,[.helped,.returned],2,5⟩)]
#guard checkResult1
end SystemsExamples.SettleRelationshipChangesAtSceneBoundaries
```

The trust changes cancel. Replaying the help event in the next scene earns
nothing. Use a distinct occurrence ID for each repeatable action, such as
a pair of quest ID and completion number. Save each entry's `seen` list along
with its level. Causes count as seen even when they cancel or hit a bound
(`Standing.seen_run`).

For one track, call `rule.report entry scene` with a list of cause IDs.
It returns the starting level, fresh IDs, signed sum and final level.
`rule.settle` updates the entry. Each scene sums fresh weights before applying
the rise and fall limits, then clamps to the track bounds. Both limits default
to one. Splitting a scene can change the result because each scene gets its
own limits.

`Standing.same_causes` proves that rearranging or duplicating IDs within a
scene preserves the net sum and final level. Reports retain first occurrence
order. `Standing.signal_keys` and `Standing.signal_keys_nodup` give the order
and uniqueness of notifications for changed keys. Use `Standing.valid_reachable`
to prove that a reachable level stays within its bounds.

# Grant a reward once and track re-entry
%%%
tag := "systems-grant-a-reward-once-and-track-re-entry"
%%%

Wrap a system with `Milestone.system` to distinguish a first unlock from
regaining access. Each key names a predicate over the whole state.
In this example a scene requires both trust and rapport. The first scene
raises both levels, the second lowers trust and the third restores it.

Import `Gamelib.Simulation.Milestone`, `Gamelib.Simulation.StandingIndex.Basic`.

```lean
namespace SystemsExamples.GrantARewardOnceAndTrackReEntry
open Gamelib

inductive Axis where
  | trust | rapport
  deriving DecidableEq, Hashable

def rules (_ : Axis) : Standing Nat where
  low := 0
  initial := 1
  high := 2
  weight := fun id => if id == 1 then -1 else 1

def goals : Milestone (Standing.Index rules) String where
  keys := ["invitation"]
  active := fun s _ => (s.read .trust).level ≥ 2 && (s.read .rapport).level ≥ 2

def game := goals.system (Standing.Index.system rules)

private def checkResult1 : Bool :=
  match game.replay [[(.trust,0),(.rapport,0)],[(.trust,1)],[(.trust,2)]] with
    | none => false
    | some c =>
      c.signals.filter (fun e => e.original.isNone) ==
        [.first "invitation",.lost "invitation",.again "invitation"] &&
      c.signals.filterMap Milestone.Event.reward == ["invitation"] &&
      c.state.2 == ["invitation"]
#guard checkResult1
end SystemsExamples.GrantARewardOnceAndTrackReEntry
```

Use `.first` for one-time rewards, `.again` for repeat visits and `.lost` to
close access. Each accepted action emits the original signals as `.source`
first. The wrapper compares the states before and after the action and
emits changes in key declaration order. Duplicate keys count once.
A transient condition inside one action produces no event.

Startup emits nothing. Pass `goals.activeKeys base.initial` as the second
argument to `goals.system base` to count initially active goals as already
earned. Otherwise their first exit and return can earn a reward. When
saving, keep the earned list in `state.2` alongside the source state in
`state.1`. Restore both with `runFrom`. Use `goals.activeKeys` on the
current source state to check which scenes are available now.

`Milestone.replay_rewards` proves that the saved keys and all first rewards
form a list without duplicates after the initial keys are deduplicated.
`Milestone.project` recovers the original run, including rejection and
signal order. The game decides how to deliver a reward in response to an
event.

# Check a reward with missing results
%%%
tag := "systems-missing-results"
%%%

A bonus requires three of four trials. Two trials passed. One failed.
The fourth result can still change the decision.

Import `Gamelib.Simulation.Milestone.Tally`.

```lean
namespace ProgressExamples.Trials
open Gamelib.Milestone

def results := [(1,true),(2,true),(3,false)]
#guard tally? 4 results == some ⟨2,1⟩
#guard (tally? 4 results).map (·.meets? 2) == some (some true)
#guard (tally? 4 results).map (·.meets? 3) == some none
#guard (tally? 4 results).map (·.meets? 4) == some (some false)
#guard tally? 4 (results ++ [(1,true)]) == none
#guard tallyFor? [1,2,3,4] results == some ⟨2,1⟩
#guard tallyFor? [1,2,4,5] results == none
end ProgressExamples.Trials
```

Give {name Gamelib.Milestone.tally?}`tally?` the total number of eligible trials.
Exclude the bonus itself. Check that each key belongs to the trial set.
Omit results you do not know. A failure uses one slot.
Duplicate keys or more observations than slots give an outer `none`.

Use {name Gamelib.Milestone.tallyFor?}`tallyFor?` when you have a list of eligible keys.
The second list excludes trial 3. The check rejects its result even though both lists have four slots.
The check also rejects a repeated key in the list of eligible trials.

{name Gamelib.Milestone.Tally.meets?}`Tally.meets?` returns an inner `none` when the outcome can change.
{name Gamelib.Milestone.Tally.meets?_none_iff}`meets?_none_iff` compares the two extreme counts.
This check allows each missing trial to pass or fail independently.
It does not establish which combinations are reachable in a game.

# Cancel a purchase if delivery fails
%%%
tag := "systems-batch-purchase"
%%%

Charge two coins, then check whether the player can carry the parcel. If delivery fails, the caller keeps the original balance and receives no receipt.

Import `Gamelib.Simulation.Workflow`.

```lean
namespace SystemsExamples.Purchase
open Gamelib

def pay : List (Effect Nat String) :=
  [.require (· ≥ 2), .update (· - 2), .emit "paid"]

def deliver (space : Bool) : List (Effect Nat String) :=
  [.require (fun _ => space), .emit "delivered"]

def buy (coins : Nat) (space : Bool) :=
  (Effect.batch (pay ++ deliver space) coins).map fun c => (c.state,c.signals)

#guard buy 10 true == some (8,["paid","delivered"])
#guard buy 10 false == none
#guard buy 1 true == none
end SystemsExamples.Purchase
```

Use `Effect.batch_append` to reason about payment and delivery separately. On success the signals from payment precede those from delivery. Commit the result only after both succeed. By `Effect.batch_flatten`, you can also group each stage into its own effect and run `Effect.batch [Effect.batch pay, Effect.batch (deliver space)]` with the same result.

# Deliver a quest parcel and play its cues
%%%
tag := "systems-quest-parcel"
%%%

A courier offers two tokens. The player can collect both or leave the parcel for later. A single stack holds five tokens. Hide the collection reply when only one token fits.

Use `Effect.focus` to run the inventory operation on the player's bag. The setter replaces that field and keeps the coin balance. Translate the accepted count into a delivery signal. A partial pickup fails the guard before the player receives either the updated bag or the signal.

Import `Gamelib.Presentation.Markers.Seek`, `Gamelib.Simulation.StackBag.Pickup`, `Gamelib.Verification.DialogueReward`.

```lean
namespace SystemsExamples.QuestParcel
open Gamelib Gamelib.Dialogue Gamelib.Animation

abbrev Bag := List (Unit × Nat)
structure Player where
  bag : Bag
  coins : Nat
  deriving DecidableEq, Hashable

inductive ReplyId where | collect | leave deriving DecidableEq
inductive Signal where | delivered (count : Nat) | left deriving DecidableEq
inductive Cue where | flash | chime deriving DecidableEq

def parcel : Effect Bag Nat := fun items => do
  let bag : StackBag Unit := ⟨1,fun _ => 5⟩
  let (updated,part) ← (bag.applyPickup items () 2).toOption
  guard (part.leftover == 0)
  return ⟨updated,[part.accepted]⟩

def collect : Effect Player Signal :=
  Effect.focus Player.bag (fun p b => { p with bag := b }) Signal.delivered parcel

inductive PageId where | desk | paid | exit deriving DecidableEq, Hashable

def visit (held : Nat) : Script PageId Player ReplyId Unit String Bool Signal where
  start := .desk
  initial := ⟨[((),held)],7⟩
  page
    | .desk => .menu () "desk"
        [⟨.collect,"collect",.paid,[collect]⟩,⟨.leave,"leave",.exit,[.emit .left]⟩]
    | .paid => .ending () "thanks" true
    | .exit => .ending () "later" false

def checkVisit (held : Nat) (answer : ReplyId) :=
  (visit held).inspectReward [.collect,.leave] (· == .delivered 2)
    (fun paid _ => paid) [.choose answer]

#guard checkVisit 3 .collect == .passed ((.paid,⟨[((),5)],7⟩),1)
#guard checkVisit 4 .collect == .rejected 0 ((.desk,⟨[((),4)],7⟩),0) (.choose .collect)
#guard checkVisit 4 .leave == .passed ((.exit,⟨[((),4)],7⟩),0)

def preview (held : Nat) (answer : ReplyId) : Option (Timeline Nat Cue) := do
  let out ← (visit held).system.replay [.choose answer]
  unless out.signals.contains (.delivered 2) do return []
  let pose : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩]⟩
  let clip ← pose.prepare 4
  let cues ← (clip.markers [⟨1,Cue.flash⟩,⟨1,.chime⟩]).toOption
  let layer : Layer Unit := { clip, slot := ⟨10,14,by decide⟩, mode := .override }
  return layer.eventSlice cues 10 14 0 2

#guard preview 3 .collect == some [⟨11,.flash⟩,⟨11,.chime⟩]
#guard preview 4 .collect == none
#guard preview 4 .leave == some []
end SystemsExamples.QuestParcel
```

With three tokens, the player receives two and keeps seven coins. Both cues play at tick 11 in declaration order. With four tokens, a recorded attempt to collect fails at input zero. Leaving still works and produces an empty timeline. An overfull starting bag also blocks collection. The player can still leave even when the collection check fails. In this example `none` also covers a clip or marker preparation failure.

Use `Effect.focus_batch` to write back a whole batch at once. The getter must read back the last write. Writing the current value must leave the player unchanged, and two writes must have the same effect as the last write alone.

See {ref "economy-partial-pickup"}[partial pickups], {ref "text-audit-grant"}[dialogue reward checks] and {ref "assets-seek-emission"}[marker slices].

## Prove the parcel rule for every starting quantity
%%%
tag := "systems-quest-parcel-proof"
%%%

The six checks above sample two starting quantities. To cover every natural number, split the proof at four tokens. Four and five fit the bag but leave too little room for the parcel. Above five, the starting inventory itself exceeds capacity.

Use `checkedParcel` to make the failure case reduce without evaluating the stack count for an unknown quantity. The equality `parcel_eq` justifies that substitution. For the animation, rewrite the slice as a portion of the full timeline before computing the cues.

Continue in the same file.

```lean
namespace SystemsExamples.QuestParcel
open Gamelib Gamelib.Dialogue Gamelib.Animation

private theorem parcel_full (held : Nat) (full : 3 < held) : parcel [((),held)] = none := by
  by_cases valid : held ≤ 5
  · have h : held = 4 ∨ held = 5 := by omega
    rcases h with rfl | rfl <;> rfl
  let b : StackBag Unit := ⟨1,fun _ => 5⟩
  have fails : ¬ ∃ used, b.occupancy [((),held)] = .ok used := by
    rintro ⟨n,h⟩
    obtain ⟨_,h₁,h₂⟩ := (b.occupancy_ok_iff _ _).mp h
    have pos : 0 < held := by omega
    rw [StackBag.pack_cons] at h₁
    simp [Exchange.amount,show StackBag.pack ([] : Bag) = [] by rfl,b,pos] at h₁
    have le : StackBag.stacks 5 held ≤ 1 := by rw [h₁]; exact h₂
    exact valid ((StackBag.stacks_le_iff (by decide : 0 < 5) held 1).mp le)
  cases h : b.occupancy [((),held)] with
  | ok n => exact (fails ⟨n,h⟩).elim
  | error f =>
    have err := (b.applyPickup_error_iff [((),held)] () 2 f).mpr h
    unfold parcel
    dsimp only
    rw [err]
    rfl

private def checkedParcel : Effect Bag Nat
  | [(_, _+4)] => none
  | items => parcel items

private theorem parcel_eq : parcel = checkedParcel := by
  funext items
  unfold checkedParcel
  split
  · apply parcel_full
    omega
  · rfl

private theorem openingCues :
    preview 0 .collect = some [⟨11,.flash⟩,⟨11,.chime⟩] := by
  simp only [preview,Layer.eventSlice_eq]
  cbv

theorem collect_all (held : Nat) :
    (checkVisit held .collect =
      if held ≤ 3 then .passed ((.paid,⟨[((),held+2)],7⟩),1)
      else .rejected 0 ((.desk,⟨[((),held)],7⟩),0) (.choose .collect)) ∧
    (preview held .collect =
      if held ≤ 3 then some [⟨11,.flash⟩,⟨11,.chime⟩] else none) := by
  match held with
  | 0 | 1 | 2 | 3 => exact ⟨rfl,openingCues⟩
  | n+4 =>
    simp only [ite_eq_right (show ¬ n+4 ≤ 3 by omega)]
    unfold checkVisit preview visit collect
    rw [parcel_eq]
    exact ⟨rfl,rfl⟩

theorem leave_all (held : Nat) :
    checkVisit held .leave = .passed ((.exit,⟨[((),held)],7⟩),0) ∧
    preview held .leave = some [] := by
  match held with
  | 0 | 1 | 2 | 3 => exact ⟨rfl,rfl⟩
  | n+4 =>
    unfold checkVisit preview visit collect
    rw [parcel_eq]
    exact ⟨rfl,rfl⟩
end SystemsExamples.QuestParcel
```

# Retry a reward when inventory is full
%%%
tag := "systems-retry-a-reward-when-inventory-is-full"
%%%

Use `Claims` when the player can earn a reward before collecting it.
The source system accepts ordinary actions as `.inl action` and grant
requests as `.inr key`. Model a grant as one transition that returns
`none` if the entire reward cannot fit.

The inventory below starts full. Reaching the goal unlocks a parcel.
The first request fails, the player clears space and the retry succeeds.

Import `Gamelib.Simulation.Claims`, `Gamelib.Simulation.Milestone`.

```lean
namespace SystemsExamples.RetryARewardWhenInventoryIsFull
open Gamelib

structure Player where
  finished : Bool := false
  full : Bool := true

inductive Move where
  | finish | clear

def inventory : Gamelib.System Player (Move ⊕ Unit) String where
  initial := {}
  step s
    | .inl .finish => some ⟨{s with finished := true},[]⟩
    | .inl .clear => some ⟨{s with full := false},[]⟩
    | .inr () => if s.full then none else some ⟨{s with full := true},["parcel"]⟩

def goals : Milestone Player Unit := ⟨[()],fun p _ => p.finished⟩
def rewards : Claims (Player × List Unit) Move Unit (Milestone.Event String Unit) :=
  ⟨goals.system inventory,fun s k => s.2.contains k⟩

private def checkResult1 : Bool :=
  match (rewards.system []).replay
      [.inl .finish,.inr (),.inl .clear,.inr (),.inr ()] with
    | none => false
    | some c => c.signals == [.source (.first ()),.denied () .blocked,
        .source (.source "parcel"),.granted (),.denied () .paid] &&
        c.signals.filterMap Claims.Event.receipt == [()]
#guard checkResult1
end SystemsExamples.RetryARewardWhenInventoryIsFull
```

The wrapper checks prior payment first (`.paid`), then eligibility
(`.locked`), then the source grant (`.blocked` on rejection).
A denial leaves the state intact and emits one event. A rejected ordinary
action still rejects the trace. A successful grant emits the source events
in order followed by a receipt. Only a successful grant consumes the key.

Here eligibility reads the earned list so losing access leaves the parcel
available. To require current access too, check `goals.active s.1 k` in the
eligibility function. Use a distinct key for each repeatable reward.
Save the source state and receipt list together and resume with `runFrom`.

`System.run_receipts` lifts a single-step receipt check to any accepted
continuation. `Claims.replay_receipts` proves that the final payment list
contains the deduplicated starting keys followed by all new receipts with
no repeats. `Claims.source_reachable` preserves source reachability.
These guarantees cover the modeled transitions. The caller must keep
ordinary actions from bypassing the grant check and handle persistence.

# Save and resume relationship history
%%%
tag := "systems-save-and-resume-relationship-history"
%%%

Use `Standing.Index.system` for long replays. Its hash table stores only the
keys a scene touches. Each row holds the current level and all consumed
cause IDs. This includes causes whose effects cancelled before any report
appeared.

Import `Gamelib.Simulation.StandingIndex`.

```lean
namespace SystemsExamples.SaveAndResumeRelationshipHistory
open Gamelib

def rules (_ : Nat) : Standing Nat where
  low := 0
  initial := 2
  high := 5
  weight := fun id => if id == 7 then -1 else 1

def game := Standing.Index.system rules
def checkpoint := game.initial.advance [(3,6),(3,7)]

#guard checkpoint.read 3 == ⟨2,[6,7]⟩
#guard checkpoint.save.length == 1
private def checkResult1 : Bool :=
  match Standing.Index.load? rules checkpoint.save with
    | none => false
    | some restored =>
      let next := restored.advance [(3,6),(4,6)]
      next.read 3 == ⟨2,[6,7]⟩ && next.read 4 == ⟨3,[6]⟩
#guard checkResult1

#guard (Standing.Index.load? rules [(3,⟨2,[6,6]⟩)]).isNone

#guard (Standing.Index.loadIndexed? rules [(3,⟨2,List.range 9⟩),(4,⟨3,[6]⟩)]).isSome
#guard (Standing.Index.loadIndexed? rules [(3,⟨2,List.range 9 ++ [6]⟩),(4,⟨3,[6]⟩)]).isNone

example (rows : List (Nat × Standing.Entry Nat)) :
    Standing.Index.loadIndexed? rules rows = Standing.Index.load? rules rows :=
  Standing.Index.loadIndexed?_eq rules rows

def checkSecond (key : Nat) (level : Int) : Option (Standing.Index.LoadIssue Nat Nat) :=
  let rows : List (Nat × Standing.Entry Nat) := [(3,⟨2,[6,7]⟩),(key,⟨level,[6,7,6,7]⟩)]
  match Standing.Index.loadChecked rules rows with
  | .error issue => some issue
  | .ok _ => none

#guard checkSecond 3 8 == some (.duplicateKey 1 3)
#guard checkSecond 4 8 == some (.invalidLevel 1 4 8 0 5)
#guard checkSecond 4 3 == some (.duplicateCause 1 4 2 6)

example (rows : List (Nat × Standing.Entry Nat)) :
    (Standing.Index.loadChecked rules rows).toOption = Standing.Index.load? rules rows :=
  Standing.Index.loadChecked_toOption rules rows
end SystemsExamples.SaveAndResumeRelationshipHistory
```

`save` returns rows in hash table order. Store them in any order and preserve
the cause list within each row. {name Gamelib.Standing.Index.load?}`load?`
rejects duplicate keys, repeated causes within a row and levels outside
the key's bounds. A missing key starts at its initial level. These checks
cannot detect a deleted row or prove that the supplied history produced
the stored level.

The compiled `load?` uses a hash table to detect duplicate keys and keeps
that table as the restored index on success. It scans each row's history
for repeated causes. Only the row keys require a `Hashable` instance.

For long histories with hashable cause IDs, use
{name Gamelib.Standing.Index.loadIndexed?}`Standing.Index.loadIndexed?`.
For each row with more than eight causes it calls
{name Gamelib.nodupIndexed}`nodupIndexed` with a fresh hash set.
Shorter histories use the list check.
Keys 3 and 4 can both record cause 6. Recording it twice under key 3
invalidates the save. {name Gamelib.Standing.Index.loadIndexed?_eq}`loadIndexed?_eq`
proves that both loaders return the same result for any list of rows.

Use {name Gamelib.Standing.Index.loadChecked}`Standing.Index.loadChecked`
with hashable cause IDs to locate the first bad row. Within each row the loader checks the key
for duplicates, the level against its bounds and the history for repeated
causes, in that order. It returns the first failure as a
{name Gamelib.Standing.Index.LoadIssue}`LoadIssue`.

Row and cause positions start at zero. Once you fix the key and level in
row 1, the error points to the second occurrence of cause 6 at position 2.
Cause 7 repeats later, at position 3. {name Gamelib.Standing.Index.loadChecked_toOption}`loadChecked_toOption`
proves that discarding the error gives the same result as `load?`.
{name Gamelib.Standing.Index.loadChecked_evidence}`loadChecked_evidence`
proves that all earlier rows pass validation. For a repeated cause,
the history before the reported position contains that cause exactly once.

`Index.run_eq` proves that the indexed replay agrees with `Standing.system`
on every key and the ordered reports. Under the same rules, `Index.resume_eq`
extends that guarantee to any continuation after a save and reload.
Looking up a key in the restored index requires no replay of earlier scenes.

# Compare saved rows with a trusted checkpoint
%%%
tag := "systems-compare-saved-rows-with-a-trusted-checkpoint"
%%%

Use {name Gamelib.TableAudit.diagnose}`TableAudit.diagnose` to compare saved rows with an expected
hash table. Pass the original rows directly. Converting them to a hash table
first can hide duplicate keys.

Here two causes cancel for key 0. Its level stays at one, but the row must
still record both causes. Rebuild the expected table from a trusted scene
log without collecting the change reports.

Import `Gamelib.Simulation.StandingIndex.Save`, `Gamelib.Verification.TableAudit`.

```lean
namespace SystemsExamples.CompareSavedRowsWithATrustedCheckpoint
open Gamelib

def rules (_ : Nat) : Standing Nat where
  low := 0
  initial := 1
  high := 2
  weight := fun id => if id == 1 then -1 else 1

def checkpoint := (Standing.Index.empty rules).rebuild [[(0,0),(0,1)],[(3,2)]]
def checkRows := TableAudit.diagnose checkpoint.table

#guard checkRows [(3,⟨2,[2]⟩)] == some (.missing 0 ⟨1,[0,1]⟩)
#guard checkRows [(3,⟨2,[2]⟩),(0,⟨1,[]⟩)] ==
  some (.changed 1 0 ⟨1,[0,1]⟩ ⟨1,[]⟩)
#guard checkRows checkpoint.save.reverse == none

def ascending (a b : Nat) : Bool := a ≤ b
def expected := checkpoint.saveSorted ascending

#guard expected == [(0,⟨1,[0,1]⟩),(3,⟨2,[2]⟩)]
#guard TableAudit.diagnoseOrdered expected [] == some (.missing 0 ⟨1,[0,1]⟩)
#guard TableAudit.diagnoseOrdered (checkpoint.saveSorted (fun a b => b ≤ a)) [] ==
  some (.missing 3 ⟨2,[2]⟩)
#guard TableAudit.diagnoseOrdered expected expected.reverse == none

example : (Standing.Index.load? rules expected).map Standing.Index.read = some checkpoint.read :=
  checkpoint.load_saveSorted ascending

example (rows : List (Nat × Standing.Entry Nat)) (ok : checkRows rows = none) :
    (Standing.Index.load? rules rows).map Standing.Index.read = some checkpoint.read :=
  checkpoint.load_perm ((TableAudit.diagnose_iff _ _).mp ok)
end SystemsExamples.CompareSavedRowsWithATrustedCheckpoint
```

The first unexpected key, duplicate key or changed value stops the scan.
The index starts at zero. Repeating a key with a different value counts as
a duplicate. If all supplied rows match, the audit reports one missing key
in hash table traversal order. An empty result means the rows are a
permutation of the expected table (`diagnose_iff`). Values must match
exactly, including the order of each cause list.

For a repeatable choice among missing keys, sort the trusted rows with
{name Gamelib.Standing.Index.saveSorted}`Standing.Index.saveSorted` and pass them
first to {name Gamelib.TableAudit.diagnoseOrdered}`TableAudit.diagnoseOrdered`.
Choose a total, transitive, antisymmetric order so distinct keys cannot tie.
An empty save omits both keys. Ascending order reports 0 first and descending
order reports 3. A complete save passes in either order.

Sorting moves whole rows and preserves the cause history within each row.
{name Gamelib.Standing.Index.saveSorted_perm}`saveSorted_perm` proves that sorting
keeps all rows. After reload, {name Gamelib.Standing.Index.load_saveSorted}`load_saveSorted`
preserves every lookup. For any sequence of later scenes,
{name Gamelib.Standing.Index.resume_sorted_eq}`resume_sorted_eq` also preserves
the final standings and the order of change reports.

An absent key and a stored starting entry give the same reading. Their saved
rows differ. With the key order above,
{name Gamelib.Standing.Index.saveSorted_eq_iff}`saveSorted_eq_iff` compares the
stored entries, including which keys are present.
{name Gamelib.Standing.Index.saveSorted_load_perm}`saveSorted_load_perm` proves
that loading the rows in any order and sorting again reproduces the same list.

`diagnose_evidence` proves that the reported fault exists and that all
preceding rows match distinct expected keys. `Index.rebuild_eq` proves
that rebuilding produces the same state as replay. Both checks depend on
the supplied starting state, rules and scene log. They cannot establish
that the log itself is complete.

# Diagnose circular prerequisites
%%%
tag := "systems-diagnose-circular-prerequisites"
%%%

Import `Gamelib.Logic.Unlock`.

```lean
namespace SystemsExamples.DiagnoseCircularPrerequisites
open Gamelib

def gates : List (Unlock String) :=
  [⟨["badge"], "quest"⟩, ⟨["quest"], "badge"⟩]

#guard Unlock.blocked gates [] == [("quest", ["badge"]), ("badge", ["quest"])]
example : ¬ Unlock.Obtainable gates [] "quest" :=
  Unlock.unreachable gates [] [] (by simp) (by decide) (by decide)

#guard (Unlock.blocked gates ["badge"]).isEmpty
#guard (Unlock.plan? gates [] "quest").isNone
def routes := gates ++ [⟨["ticket"], "badge"⟩, ⟨[], "map"⟩]
#guard Unlock.blocked routes ["badge"] == [("badge", ["ticket"])]
#guard (Unlock.plan? routes ["ticket"] "quest").map (·.map Unlock.grants) ==
  some ["badge", "quest"]
end SystemsExamples.DiagnoseCircularPrerequisites
```

{name Gamelib.Unlock.blocked}`Unlock.blocked` lists each producer with missing prerequisites.
Another producer can grant the same fact.

Use {name Gamelib.Unlock.plan?}`Unlock.plan?` to inspect one route. Each round uses facts from previous rounds.
The first eligible producer for each fact wins. The plan omits unrelated facts such as the map.
A shorter route can exist.

Facts persist. Each producer requires all its prerequisites, and multiple producers for one fact offer alternatives. For consumable keys, model the inventory with a `System` instead. In the proof above, the empty set contains the starting facts and remains closed under every producer.

# Check saved rewards after an upgrade
%%%
tag := "systems-saved-rewards"
%%%

The trial records a map and a cave key. The player can use only the map.
The full edition also permits the cave key and a compass.

Import `Gamelib.Logic.Unlock`.

```lean
namespace SystemsExamples.SavedRewards
open Gamelib

def earned := ["map","key"]
def trial (item : String) := item == "map"
def full (item : String) := ["map","key","compass"].contains item

#guard Unlock.availability earned trial "key" == .deferred
#guard Unlock.availability earned full "key" == .usable
#guard Unlock.availability earned full "compass" == .locked
#guard Unlock.newlyUsable earned trial full == ["key"]

end SystemsExamples.SavedRewards
```

Pass the saved grants to {name Gamelib.Unlock.availability}`Unlock.availability`.
Use {name Gamelib.Unlock.newlyUsable}`Unlock.newlyUsable` to list each new usable item once in grant order.
The policy change gives no compass to a player who has yet to earn it.
This check assumes that the same grants reach both editions.

# Open stages in order
%%%
tag := "systems-stage-chain"
%%%

A campaign has four stages. Each stage opens the next one.

Import `Gamelib.Logic.Unlock`.

```lean
namespace SystemsExamples.StageChain
open Gamelib

def stages := Unlock.chain ["dock", "forest", "tower", "summit"]
#guard Unlock.closure stages ["dock"] == ["dock", "forest", "tower", "summit"]
#guard (Unlock.replayIndices stages ["dock"] [0, 1]).toOption ==
  some ["dock", "forest", "tower"]
#guard (Unlock.replayIndices stages ["dock"] [1]).toOption.isNone
end SystemsExamples.StageChain
```

{name Gamelib.Unlock.chain}`Unlock.chain` gives one rule per adjacent pair. Supply the first stage in the seed.
{name Gamelib.Unlock.chain_grants}`Unlock.chain_grants` proves that the rules grant every later stage in order.
Add separate rules to the list for branches or shortcuts.

# Check a submitted unlock order
%%%
tag := "systems-check-unlock-order"
%%%

An add-on requires a map. The map requires the base pack.
Supply the authorized rules separately from the submitted steps.

Import `Gamelib.Logic.Unlock`.

```lean
namespace SystemsExamples.CheckUnlockOrder
open Gamelib

def mapPack : Unlock String := ⟨["base"], "map"⟩
def addOn : Unlock String := ⟨["map"], "add-on"⟩
def rules := [addOn, mapPack]

#guard (Unlock.replay rules ["base"] [mapPack, addOn]).toOption ==
  some ["base", "map", "add-on"]

def failure (steps : List (Unlock String)) :=
  match Unlock.replay rules ["base"] steps with
  | .ok _ => none
  | .error issue => some issue

#guard failure [addOn, mapPack] == some (.missing 0 "add-on" ["map"])
#guard failure [mapPack, mapPack] == some (.repeated 1 "map")
#guard failure [⟨[], "add-on"⟩] == some (.unauthorized 0 "add-on")

end SystemsExamples.CheckUnlockOrder
```

{name Gamelib.Unlock.replay}`Unlock.replay` checks each step in order.
First it checks the entire rule, including prerequisite order and repetitions.
Then it rejects an existing grant or reports missing prerequisites.
{name Gamelib.Unlock.ReplayIssue}`Unlock.ReplayIssue` gives the first failing index, starting at zero.

On success, {name Gamelib.Unlock.replay_spec}`Unlock.replay_spec` proves that every step belongs to the authorized list.
Each returned fact follows from the seed and those rules.
An empty plan returns the seed unchanged. Check that the result contains the desired fact.

If the trace stores rule indices, use {name Gamelib.Unlock.replayIndices}`Unlock.replayIndices`.
Rule zero is the add-on. Rule one is the map. The trace must put the map first.

Continue in the same file.

```lean
namespace SystemsExamples.CheckUnlockOrder
open Gamelib

def byIndex (ids : List Nat) := Unlock.replayIndices rules ["base"] ids
def firstIssue (ids : List Nat) :=
  match byIndex ids with
  | .ok _ => none
  | .error issue => some issue

#guard (byIndex [1,0]).toOption == some ["base", "map", "add-on"]
#guard firstIssue [1,2,0] == some (.unknownIndex 1 2)
#guard firstIssue [0,2] == some (.missing 0 "add-on" ["map"])

end SystemsExamples.CheckUnlockOrder
```

In the second trace, step one refers to rule two, which does not exist.
In the last trace, the missing map stops replay before the unknown rule.
{name Gamelib.Unlock.replayIndices_spec}`Unlock.replayIndices_spec` proves that every index in a successful trace resolves and the steps pass ordinary replay.

# Check deadlines and eventual progress
%%%
tag := "systems-check-deadlines-and-eventual-progress"
%%%

Use `Response.obligations now log` to inspect each trigger observed through tick `now`. The delay interval includes both endpoints. A response may discharge multiple triggers. Include a request identifier in the matching predicate when requests need separate acknowledgements. A missed deadline assumes a complete log through that tick.

Import `Gamelib.Verification.Temporal`.

```lean
namespace SystemsExamples.CheckDeadlinesAndEventualProgress
open Gamelib

def reply : Response Bool :=
  ⟨(!·), fun _ event => event, ⟨1, 3, by decide⟩⟩

def log : Timeline Nat Bool := [⟨2, false⟩, ⟨5, true⟩, ⟨6, false⟩]
#guard (reply.obligations 4 log).map Prod.snd == [.pending]
#guard (reply.obligations 9 log).map Prod.snd == [.met, .missed]

def roundEnd : Progress Nat :=
  ⟨[0, 1, 2], fun n => [n-1], (· == 0), id⟩

example : roundEnd.Inevitable 2 := roundEnd.mustFinish 2
def withWait := { roundEnd with next := fun n => [n, n-1] }
example : withWait.SoftlockFree 2 := withWait.canFinish 2
#guard withWait.stalls == [1, 2]
end SystemsExamples.CheckDeadlinesAndEventualProgress
```

`canFinish` requires a path to a goal from each reachable state. For `mustFinish`, every listed non-goal needs at least one successor, and every successor must stay in the list and decrease the rank. The proof stops at the first goal. Both helpers use `decide` on concrete inputs. A failed rank check may reflect the choice of rank.
