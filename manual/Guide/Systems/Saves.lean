import VersoManual
import Gamelib.Logic.Leaderboard.Index
import Gamelib.Simulation.Outbox
import Gamelib.Simulation.ReceiptBook
import Gamelib.Verification.Migration
import Gamelib.Verification.Save.Basic
import Gamelib.Verification.Save.Batch
import Gamelib.Verification.Save.Collision
import Gamelib.Verification.Save.Conversion
import Gamelib.Verification.Save.Drift
import Gamelib.Verification.Save.Envelope
import Gamelib.Verification.Save.Index
import Gamelib.Verification.Save.Loss
import Gamelib.Verification.Save.Recovery
import Gamelib.Verification.Save.Reload
import Gamelib.Verification.Save.Repair
import Gamelib.Verification.Save.Slots
import Gamelib.Verification.Save.Storage
import Gamelib.Verification.Save.Upgrade
import Gamelib.Verification.Save.UpgradeSearch

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Recovery and save migration" =>

# Load a save only for its owner
%%%
tag := "systems-save-owner"
%%%

Player 1 has a durable save at room 4. Player 2 then plays on the same device and
keeps a session copy at room 7. Each record stores the player first.

Import `Gamelib.Verification.Save.Storage`.

```lean
namespace SystemsExamples.SaveOwner
open Gamelib

def slot : SaveSlot (Nat × Nat) :=
  (({} : SaveSlot (Nat × Nat)).write (1, 4) .persisted).write (2, 7) .sessionOnly

#guard slot.readOwned? 2 == some 7
#guard slot.readOwned? 1 == none
#guard slot.restart.readOwned? 1 == some 4
#guard slot.restart.readOwned? 2 == none
end SystemsExamples.SaveOwner
```

{name Gamelib.SaveSlot.readOwned?}`SaveSlot.readOwned?` checks the visible record. The session copy of player 2 hides
the save of player 1 until a restart. The result `none` covers an empty slot and another owner.
Use a separate slot for each player to keep both records visible.

# Recover a prebattle save without changing the regular save
%%%
tag := "systems-recover-prebattle-save"
%%%

The player saved in room 4 and reached a battle in room 7.
Keep the prebattle checkpoint in a separate slot. A later session copy contains room 0, outside the campaign's range of 1 through 10.
For Continue, compare the save times in ticks. Put the regular slot first to prefer it on ties.

Import `Gamelib.Verification.Save.Index`, `Gamelib.Verification.Save.Slots`, `Gamelib.Verification.Save.Recovery`, `Gamelib.Verification.Save.Basic`.

```lean
namespace SystemsExamples.PreBattleSave
open Gamelib

inductive Slot where
  | regular | prebattle
  deriving DecidableEq, Hashable

def decodeRoom (room : Nat) : Except String Nat :=
  if room == 0 then .error "missing room"
  else if room > 10 then .error "unknown room"
  else .ok room

def start : SaveSlots Slot Nat := {}
def regular := start.write .regular 4 .persisted
def battle := regular.write .prebattle 7 .persisted
def damaged := battle.write .prebattle 0 .sessionOnly

def timed := ({} : SaveSlots Slot (Nat × Nat)).writes
  [(.regular, (10, 4), .persisted), (.prebattle, (11, 7), .sessionOnly)]
#guard timed.latest? [.regular, .prebattle] Prod.fst == some (.prebattle, (11, 7))
#guard timed.restart.latest? [.regular, .prebattle] Prod.fst == some (.regular, (10, 4))

def onMap (record : Nat × Nat) := (decodeRoom record.2).toOption.isSome
def moved := timed.write .prebattle (12, 11) .sessionOnly
#guard moved.latest? [.regular, .prebattle] Prod.fst == some (.prebattle, (12, 11))
#guard moved.latestValid? [.regular, .prebattle] onMap Prod.fst == some (.regular, (10, 4))
#guard moved.latestValid? [.prebattle] onMap Prod.fst == none

#guard (regular.get .prebattle).recover decodeRoom == .empty
#guard damaged.get .regular == regular.get .regular
#guard (damaged.get .prebattle).read == some 0
#guard (damaged.get .prebattle).recover decodeRoom == .fallback "missing room" 7
#guard (damaged.restart.get .prebattle).recover decodeRoom == .loaded 7
#guard (damaged.restart.get .regular).recover decodeRoom == .loaded 4

def noBackup := regular.write .prebattle 0 .sessionOnly
#guard (noBackup.get .prebattle).recover decodeRoom == .rejected (some "missing room") none

def badBackup := (regular.write .prebattle 11 .persisted).write .prebattle 0 .sessionOnly
#guard (badBackup.get .prebattle).recover decodeRoom ==
  .rejected (some "missing room") (some "unknown room")
def rooms : SaveCodec Nat Nat := ⟨id, fun room => (decodeRoom room).toOption⟩
#guard (damaged.get .prebattle).recover rooms.readChecked == .fallback 0 7

def indexed := battle.index.write .prebattle 0 .sessionOnly
#guard indexed.get .prebattle == damaged.get .prebattle
#guard (indexed.restart.get .prebattle).read == some 7
#guard (indexed.restart.get .regular).read == some 4
end SystemsExamples.PreBattleSave
```

The newest save in `moved` points to room 11. The map ends at room 10.
{name Gamelib.SaveSlots.latestValid?}`latestValid?` skips that save and selects room 4.
If you list only the prebattle slot, no visible save passes the test.

{name Gamelib.SaveSlot.read}`read` returns the raw session value.
When that value fails validation, {name Gamelib.SaveSlot.recover}`recover` tries the durable copy in the same slot and keeps the session error in the result. It leaves both copies untouched.
With no prebattle backup, recovery fails even though the regular save is valid.
For a plain codec, {name Gamelib.SaveCodec.readChecked}`readChecked` returns the rejected record itself as the error. Here the fallback contains room 0 and the restored room 7.
{name Gamelib.SaveSlots.restart}`restart` clears the session copies across all slots.

For frequent reads between writes, call {name Gamelib.SaveSlots.index}`index` before the stream begins.
The index keeps one entry per changed slot and reads untouched slots from the original snapshot.
{name Gamelib.SaveSlots.Index.toSlots_writes}`toSlots_writes` proves that applying a batch through the index gives the same snapshot as applying it directly.

# Check a save format for lost progress
%%%
tag := "systems-check-a-save-format-for-lost-progress"
%%%

Supply a `SaveCodec` with an encoder and decoder for the data that the game stores. Use `findLoss` to check whether a permitted save restores exactly. Use `findCollision` to see which two distinct states encode to the same data.

This game saves a room number after leaving room 0. Keeping only the low bit restores room 2 as room 0. Rooms 1 and 3 also produce identical saves.

Import `Gamelib.Verification.Save.Loss`, `Gamelib.Verification.Save.Collision`.

```lean
namespace SystemsExamples.CheckASaveFormatForLostProgress
open Gamelib

def rooms : Gamelib.System Nat Unit Unit :=
  ⟨0, fun room _ => if room < 3 then some ⟨room + 1, []⟩ else none⟩

def canSave (room : Nat) := decide (0 < room)
def oneBit : SaveCodec Nat Nat := ⟨(· % 2), some⟩

#guard oneBit.findLoss rooms canSave [()] 2 == .found [(), ()]
#guard oneBit.diagnose 2 == some (.changed 0 0)
#guard oneBit.diagnoseLoss rooms canSave [()] 2 == .found [(),()] 2 (.changed 0 0)

def menu (room : Nat) : List Unit := if room < 2 then [()] else []
#guard oneBit.diagnoseLossBy rooms canSave menu 1 == .cutoff
#guard oneBit.diagnoseLossBy rooms canSave menu 2 == .found [(),()] 2 (.changed 0 0)
#guard oneBit.findCollision rooms canSave [()] 3 == .cutoff
private def checkResult1 : Bool :=
  match oneBit.findCollision rooms canSave [()] 4 with
    | .found left right =>
      let a := rooms.endpoint rooms.initial left
      let b := rooms.endpoint rooms.initial right
      (a == some 1 && b == some 3) || (a == some 3 && b == some 1)
    | _ => false
#guard checkResult1

def full : SaveCodec Nat Nat := ⟨id, some⟩
#guard full.findLoss rooms canSave [()] 3 == .unreachable
end SystemsExamples.CheckASaveFormatForLostProgress
```

`findLoss_sound` proves that a found path is shortest. `diagnose` returns the encoded data and either the changed state or an unreadable-data error. States outside `canSave` can still appear on the way to a checkpoint.

Use `diagnoseLoss` to see the failing checkpoint and the stored data alongside the shortest route. The report above shows that room 2 encodes as 0 and restores as room 0. An unreadable save yields `.unreadable data`. The limit counts inputs to the checkpoint. Saving there costs no extra input.

`findLossBy` and `diagnoseLossBy` follow a menu at each state. Here the menu stops at room 2, so the check says nothing about room 3. To infer losslessness for unrestricted play from `.unreachable`, supply `lossless_of_unreachableBy` with a proof that the menu covers every accepted step at reachable states.

`findCollision` minimizes the *sum* of the two path lengths. A limit of three in this example can reach any room individually. It takes four inputs in total to exhibit the collision. The search explores the single game graph through the limit and keeps one nearest state per encoding, so it needs `Hashable` for the stored representation. The number of stored entries grows linearly with the number of discovered states. The checker replays the winning paths and uses the recorded depths to exclude a shorter collision. `findCollision_sound` states the guarantee.

`SaveCodec.collision_loss` proves that at least one of the two recordings reaches a checkpoint that fails exact restoration.

The search compares encoded data only. An injective encoder can still have a faulty decoder, so check restoration too. If restoration already passes for every eligible state, `SaveCodec.injective` rules out collisions without a search.

For both searches, `.unreachable` covers paths over the supplied actions. `.cutoff` covers only paths within the limit. `.invalidCertificate` gives no guarantee. With all reachable enabled actions listed, `lossless_of_unreachable` and `injective_of_unreachable` extend the guarantees to all permitted reachable saves.

For an update that changes the save format, {ref "systems-check-converted-save"}[check the converted data before resuming play]. `Migration.resume_converted` proves that the new save supports the translated continuation when the migration is compatible and both codecs restore their respective states. The theorem covers saves produced by the supplied encoder.

# Check a save version, checksum and restored progress
%%%
tag := "systems-save-envelope"
%%%

The game stores the number of completed rooms, from 0 through 12. On load it replaces the timestamp with the current tick. Require the same progress and allow the timestamp to change.

Import `Gamelib.Verification.Save.Envelope`.

```lean
namespace SystemsExamples.SaveEnvelope
open Gamelib

structure Player where
  rooms : Nat
  timestamp : Nat
  deriving DecidableEq

def payload (now : Nat) : SaveCodec Player Nat :=
  ⟨Player.rooms, fun n => if n ≤ 12 then some ⟨n,now⟩ else none⟩

def digest (n : Nat) := n % 10
def save := (payload 90).enveloped 3 digest
def inspect := (payload 90).readEnvelope 3 digest
def before : Player := ⟨2,50⟩
def stored := save.encode before
def progress (old loaded : Player) : Option String :=
  if old.rooms = loaded.rooms then none else some "room count changed"

#guard save.decode stored == some ⟨2,90⟩
#guard save.checkRestore progress before == none
#guard save.checkRestore SaveCodec.checkExact before == some (.rejected stored ⟨2,90⟩ ())
#guard (save.decode {stored with version := 2}).isNone
#guard (save.decode {stored with checksum := 7}).isNone
#guard (save.decode ⟨3,13,3⟩).isNone
#guard save.checkRestore progress ⟨13,50⟩ == some (.unreadable ⟨3,13,3⟩)
#guard save.decode {stored with payload := 12} == some ⟨12,90⟩

def failure (record : SaveCodec.Envelope Nat Nat Nat) :=
  match inspect record with
  | .ok _ => none
  | .error issue => some issue

#guard failure stored == none
#guard failure {stored with version := 2} == some (.version 3 2)
#guard failure {stored with checksum := 7} == some (.checksum 2 7)
#guard failure ⟨3,13,3⟩ == some .unreadable
end SystemsExamples.SaveEnvelope
```

Use `decode` to test an existing record. A version mismatch, a wrong checksum and an invalid room count all return `none`. Use `readEnvelope` to distinguish these failures. Version and checksum errors give the expected value first and the stored value second. The record with 13 rooms has a matching checksum, but the inner decoder rejects it.

`checkRestore` encodes a fresh record and reports `.unreadable` if decoding fails or `.rejected` if the restored state fails the supplied check.

The caller chooses the digest. Here 2 and 12 both give checksum 2, so changing the payload from 2 to 12 goes undetected. `SaveCodec.enveloped_restores_iff` covers records produced by the encoder. It gives no guarantee about later edits.

# Check gameplay after a partial save
%%%
tag := "systems-check-gameplay-after-a-partial-save"
%%%

Import `Gamelib.Verification.Save.Basic` for the codec alone. Use `Gamelib.Verification.Save.Reload` for explicit reload commands that replace the live state. To test a save after each input while continuing from the original state, {ref "assets-restore-equipped-icon"}[check permitted checkpoints].

A save can omit a cache or a visual timer. Use `SaveCodec.findDrift` to test whether the omitted state changes later play. An `Observation` selects the state values and signals to compare. Its event function can omit an event with `[]` or translate one event into several.

Here a counter cycles through three phases. Saving resets the counter. The first game uses the counter only for display. The second also grants a reward on every third tick.

Import `Gamelib.Verification.Save.Loss`, `Gamelib.Verification.Save.Drift`, `Gamelib.Verification.Save.Repair`.

```lean
namespace SystemsExamples.CheckGameplayAfterAPartialSave
open Gamelib

def timer : Gamelib.System Nat Unit String :=
  ⟨0, fun n _ => some ⟨(n + 1) % 3, []⟩⟩

def rewards : Gamelib.System Nat Unit String :=
  ⟨0, fun n _ => some ⟨(n + 1) % 3, if n == 2 then ["reward"] else []⟩⟩

def reset : SaveCodec Nat Unit := ⟨fun _ => (), fun _ => some 0⟩
def view : Observation Nat String Unit String := ⟨fun _ => (), fun event => [event]⟩
def anywhere (_ : Nat) := true

def logCommands : List (SaveCodec.Command Unit) := [.input (), .reload, .input (), .input ()]
#guard reset.inspectReloads rewards anywhere [] == .passed 0
#guard reset.inspectReloads rewards (· != 0) [.reload] == .rejected 0 0 .reload
#guard reset.inspectReloads rewards anywhere logCommands ==
  .failed 1 1 .reload 1 [] (.changed () 0)
#guard reset.firstLoss rewards anywhere logCommands == some ⟨2,1,.changed () 0⟩
#guard reset.singleRepairs rewards anywhere view logCommands == [2]
#guard reset.repairRecord rewards anywhere view (· == 2) logCommands ==
  view.record (SaveCodec.reference rewards anywhere) logCommands
#guard view.diagnose view (SaveCodec.reference rewards anywhere)
    (reset.withReload rewards anywhere) logCommands ==
  some (.step 4 (.input ()) (some ((), ["reward"])) (some ((), [])))

#guard reset.findLoss timer anywhere [()] 1 == .found [()]
#guard reset.findDrift timer anywhere view [()] 9 == .unreachable
#guard reset.findDrift rewards anywhere view [()] 3 == .cutoff
private def checkResult1 : Bool :=
  match reset.findDrift rewards anywhere view [()] 4 with
    | .found path =>
      view.diagnose view (SaveCodec.reference rewards anywhere)
        (reset.withReload rewards anywhere) path ==
          some (.step 4 (.input ()) (some ((), ["reward"])) (some ((), [])))
    | _ => false
#guard checkResult1
end SystemsExamples.CheckGameplayAfterAPartialSave
```

The reference game leaves the state unchanged at a permitted reload. The other game encodes and decodes its current state. Both reject reloads where saving is disabled. A failed decode rejects the reload in the second game. Each gameplay input and each reload costs one step, including consecutive reloads.

`Observation.record` collects the initial observation and a separate entry for each accepted input up to the first rejection. Each entry contains the resulting state projection and that step's ordered events. A difference in acceptance, event timing or a projected value distinguishes two runs. Both games rejecting the same input ends the comparison.

In `logCommands`, command two saves counter value 1 as `()` and restores 0. At command four only the reference game pays a reward. `inspectReloads` reports the failure at zero-based index 1. The reference state stays at 1 and the reload emits no signals. The diagnostic `.changed () 0` gives the stored data and the actual restored state. A decoder that returns `none` produces `.unreadable`.

Use `inspectReloads` to distinguish a completed log from a rejected input or disabled reload. A `.passed` report guarantees that both runs finish with the same state and ordered signals. A `.rejected` report stops at the first rejected command. The audit has no opening check.

{name Gamelib.SaveCodec.firstLoss_eq_some_iff}`firstLoss_eq_some_iff` relates the two reports. For a failure at index `n`, `firstLoss` returns position `n + 1` with the same state and issue. It returns `none` for both completion and rejection. `SaveCodec.lossless_iff_firstLoss` relates exact restoration at every reachable save point to the absence of a failure on *every* finite log. Use `findLoss` to search across paths within a supplied limit.

`record_eq_of_no_loss` proves that a log with no failed round trip preserves every observation. `loss_of_drift` places the first failed round trip at or before the first visible change. An earlier loss can be harmless, as in the timer example. The report alone cannot establish which reload caused a later change.

Use `singleRepairs` on a log with visible drift to find every reload that restores the entire observed record when corrected alone. Here the result `[2]` identifies the reload at command two. The check tries each reload through the first visible difference and compares the full log each time. An empty result means the original records agree or no single correction suffices.

To test several corrections together, pass `repairRecord` a predicate on one-based command positions. For example, `fun i => i == 2 || i == 5` restores the current state exactly at those reloads. Gameplay inputs and save permissions stay in effect. The result covers only the supplied log and observation.

`Observation.diagnose` compares a supplied path in one pass. It returns `none` for matching records, `.initial` for a difference at position zero or `.step` with the one-based input position, action and both outcomes. Inside a step, `none` means that side rejected the action.

`diagnose_first` proves that every shorter prefix agrees and every prefix reaching the reported position differs. `findDifference_diagnose` proves that a shortest witness ends at that position.

Use `Observation.findDifference` directly to compare two games with the same input type. Their internal state and event types can differ. `findDifference_sound` and `findDrift_sound` prove shortest distinguishing paths. A cutoff excludes differences through the supplied limit. An unreachable result covers every length over the supplied inputs. This guarantee depends on the projections. Include every value and event that matters to the player. A failed certificate gives no guarantee.

# Check saves across game versions
%%%
tag := "systems-check-saves-across-game-versions"
%%%

Use `Migration` when a release changes the state type, controls or events. Supply a loader for old states, translations for old actions and events, and a predicate for the progress a player must retain. The loader receives the modeled save state. Use {ref "systems-check-a-save-format-for-lost-progress"}[SaveCodec] to check the stored representation.

This game records whether a player has unlocked a room. The update stores the unlock as a number. It accidentally removes the reset action. Loading a completed save still succeeds.

Import `Gamelib.Verification.Migration`.

```lean
namespace SystemsExamples.CheckSavesAcrossGameVersions
open Gamelib

def oldGame : Gamelib.System Bool Bool String where
  initial := false
  step unlocked request :=
    if unlocked == request then none else some ⟨request, ["changed"]⟩

def patch : Gamelib.System Nat String String where
  initial := 0
  step room action :=
    if room == 0 && action == "unlock" then some ⟨1, ["changed"]⟩ else none

def upgrade : Migration Bool Bool String Nat String String where
  load unlocked := some unlocked.toNat
  action request := [if request then "unlock" else "reset"]
  event e := [e]
  preserves unlocked room := unlocked.toNat == room

#guard upgrade.findFailure oldGame patch [true, false] 0 == .cutoff
#guard upgrade.findFailure oldGame patch [true, false] 1 == .found [true]
#guard upgrade.diagnose oldGame patch [true, false] true == some (.rejected false)

def fixedGame : Gamelib.System Nat String String :=
  {patch with step := fun room action =>
    if room == 1 && action == "reset" then some ⟨0, ["changed"]⟩
    else patch.step room action}

example : upgrade.Compatible oldGame fixedGame := by
  apply upgrade.compatible_of_unreachable oldGame fixedGame
    (actions := [true, false]) (limit := 1)
  · native_decide
  · intro _ _ a _ _
    cases a <;> simp
end SystemsExamples.CheckSavesAcrossGameVersions
```

`findFailure` returns a shortest old input sequence reaching a failing save. The depth limit counts inputs to reach the save. At depth zero, the checker already tries every listed action from the initial save. A cutoff excludes failures through the limit. An unreachable result covers all depths over the supplied actions. A failed certificate gives no guarantee.

`diagnose` first checks whether the save loads and passes `preserves`. For each enabled old action it runs the translated input sequence from the loaded state. The resulting state must equal the conversion of the old successor. Events must match the translated list in order. The check allows new actions and ignores inputs the old game rejected. A translation can emit zero, one or several actions or events. Intermediate states within a translated action can differ.

With full action coverage, `compatible_of_unreachable` establishes compatibility for all reachable saves. `Migration.resume` extends that guarantee to any accepted continuation. The proof concerns the conversion and progress checks you supplied. Include every field whose loss would matter to players.

For two releases, `first.thenUpgrade second` composes the loaders, translations and progress checks. `compatible_chain` requires the first loader to produce states reachable in the intermediate game. `compatible_chain_initial` derives that condition when the first upgrade maps the initial state to the intermediate game's initial state.

# Check a converted save before resuming play
%%%
tag := "systems-check-converted-save"
%%%

The player cleared four rooms and wears a hood. The old format stores a room count and a hood flag.
The update stores the next room number and an optional cosmetic ID. Writing the count into the new room field
would send the player back to room 4.

Import `Gamelib.Verification.Save.Conversion`, `Gamelib.Verification.Save.Upgrade`, `Gamelib.Verification.Save.Batch`, `Gamelib.Verification.Save.UpgradeSearch`.

```lean
namespace SystemsExamples.ConvertedSave
open Gamelib

abbrev Legacy := Nat × Bool
structure Player where
  nextRoom : Nat
  hat : Option String
  deriving DecidableEq

def source : SaveCodec Legacy Legacy := ⟨id,some⟩
def target : SaveCodec Player (Nat × Option String) where
  encode p := (p.nextRoom,p.hat)
  decode data := if data.1 == 0 then none else some ⟨data.1,data.2⟩

inductive Input where
  | finish | showMap

def cosmetic (hood : Bool) : Option String := if hood then some "hood" else none
def upgrade : Migration Legacy Unit Unit Player Input String where
  load old := some ⟨old.1 + 1,cosmetic old.2⟩
  preserves old p := p.nextRoom == old.1 + 1 && p.hat == cosmetic old.2
  action _ := [.finish,.showMap]
  event _ := ["room-cleared","map-opened"]

def saved : Legacy := (4,true)
def offByOne := { target with encode := fun (p : Player) => (p.nextRoom - 1,p.hat) }

def failure? {E V : Type} : Except E V → Option E
  | .error e => some e
  | .ok _ => none

#guard upgrade.convertSave source offByOne saved == some (4,some "hood")
#guard failure? (upgrade.checkedConvert source offByOne saved) ==
  some (.changedTarget (4,some "hood") ⟨5,some "hood"⟩ ⟨4,some "hood"⟩)
#guard failure? (upgrade.checkedConvert source offByOne (0,false)) ==
  some (.unreadableTarget (0,none))

def converted := upgrade.checkedConvert source target saved
#guard converted.toOption == some (5,some "hood")

def updated : Gamelib.System Player Input String where
  initial := ⟨1,none⟩
  step p input := some <| match input with
    | .finish => ⟨{p with nextRoom := p.nextRoom + 1},["room-cleared"]⟩
    | .showMap => ⟨p,["map-opened"]⟩

def resume := do
  let data ← converted.toOption
  let player ← target.decode data
  updated.runFrom player ([()].flatMap upgrade.action)

#guard resume.any fun out =>
  out.state == ⟨6,some "hood"⟩ && out.signals == [()].flatMap upgrade.event

def roomsOnly : SaveCodec Legacy Nat := ⟨Prod.fst,fun n => some (n,false)⟩
#guard (upgrade.checkedConvert roomsOnly target (roomsOnly.encode saved)).toOption == some (5,none)
#guard upgrade.checkpointIssue? roomsOnly target saved ==
  some (.source (.changed 4 (4,false)))
end SystemsExamples.ConvertedSave
```

{name Gamelib.Migration.convertSave}`convertSave` returns the data that the target encoder wrote.
{name Gamelib.Migration.checkedConvert}`checkedConvert` checks progress after loading the old state, then decodes the new data and compares the result with that upgrade.
With no completed rooms, the faulty encoder writes room 0, which the new decoder rejects.

`resume` replays one translated input from the restored save. The player keeps the hood, advances to room 6 and receives the room event before the map event.

`roomsOnly` discards the hood flag before conversion. The converter sees a player without a hood and preserves that state.
When the original state is available, use {name Gamelib.Migration.checkpointIssue?}`checkpointIssue?` to catch the loss in the old format.
For arbitrary external saves, validate the source data separately. The source decoder here accepts every room count, including counts the old game might never reach.

# Convert a batch of player saves
%%%
tag := "systems-batch-save-upgrades"
%%%

The old campaign ends after four rooms. Reject records that claim more progress.
Two players have identical saves. Keep both records in their original positions.

Continue in the same file.

```lean
namespace SystemsExamples.ConvertedSave
open Gamelib

def campaign : SaveCodec Legacy Legacy :=
  { source with decode := fun data => if data.1 ≤ 4 then some data else none }

def records : List Legacy := [(1,false),saved,saved]
#guard (upgrade.checkedBatch campaign target records).toOption ==
  some [(2,none),(5,some "hood"),(5,some "hood")]

def damaged : List Legacy := [saved,(8,false),saved,(9,true)]
#guard failure? (upgrade.checkedBatch campaign target damaged) == some (1,.unreadableSource)
#guard upgrade.conversionIssues campaign target damaged ==
  [(1,.unreadableSource),(3,.unreadableSource)]
end SystemsExamples.ConvertedSave
```

{name Gamelib.Migration.checkedBatch}`checkedBatch` stops at the first error and returns its zero-based position.
Use {name Gamelib.Migration.conversionIssues}`conversionIssues` to list every failure before requesting replacement records.
Both checks start with stored data. Neither can recover a hood flag that the old encoder discarded.

# Find a reachable save that loses an item
%%%
tag := "systems-search-save-upgrades"
%%%

Start a new campaign and award the hood when the player clears room 2.
First allow saves after every room. Then allow saves only when the player has completed exactly three rooms.
The search can still pass through rooms where saving is disabled.

Continue in the same file.

```lean
namespace SystemsExamples.ConvertedSave
open Gamelib

def oldGame : Gamelib.System Legacy Unit Unit where
  initial := (0,false)
  step s _ :=
    if s.1 < 4 then some ⟨(s.1 + 1,s.2 || s.1 == 1),[()]⟩ else none

def afterEveryRoom (s : Legacy) := s.1 != 0
def thirdOnly (s : Legacy) := s.1 == 3

#guard upgrade.findCheckpointIssue roomsOnly target oldGame afterEveryRoom [()] 2 ==
  .found [(),()] (2,true) (.source (.changed 2 (2,false)))
#guard upgrade.findCheckpointIssue roomsOnly target oldGame thirdOnly [()] 2 == .cutoff
#guard upgrade.findCheckpointIssue roomsOnly target oldGame thirdOnly [()] 3 ==
  .found [(),(),()] (3,true) (.source (.changed 3 (3,false)))
#guard upgrade.findCheckpointIssue campaign target oldGame afterEveryRoom [()] 4 == .unreachable

example : ∀ s, oldGame.Reachable s → afterEveryRoom s →
    upgrade.checkpointIssue? campaign target s = none := by
  apply upgrade.checkpoints_of_unreachable campaign target oldGame afterEveryRoom
    (actions := [()]) (limit := 4)
  · native_decide
  · intro _ _ a _ _
    cases a
    simp
end SystemsExamples.ConvertedSave
```

{name Gamelib.Migration.findCheckpointIssue}`findCheckpointIssue` counts inputs from the initial state.
Restricting saves moves the earliest failure from room 2 to room 3. A two-input cutoff misses that failure.
With the full campaign format, the search exhausts the four-room game. The only input is `()`, so this result covers all reachable save points under `afterEveryRoom`.
It says nothing about records from outside the game or gameplay after conversion.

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
