import VersoManual
import Gamelib.Interaction.Feedback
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

# Check which save survives a restart
%%%
tag := "systems-save-slot-restart"
%%%

The player saved at room 4. At room 5 the game can keep a copy only for this session.
A later attempt to save room 6 fails. Check which room the player can load before and after a restart.

Import `Gamelib.Verification.Save.Storage`, `Gamelib.Interaction.Feedback`.

```lean
namespace SystemsExamples.SaveSlotRestart
open Gamelib

def confirm : Feedback SaveSlot.Outcome String := ⟨(· == .persisted),fun _ => "Saved"⟩
def attempt (slot : SaveSlot Nat) (room : Nat) (result : SaveSlot.Outcome) :=
  (slot.write room result,respond [confirm] result)

def saved := attempt {} 4 .persisted
def fallback := attempt saved.1 5 .sessionOnly
def failed := attempt fallback.1 6 .failed

#guard fallback.2 == [] && failed.2 == []
#guard failed.1 == fallback.1
#guard failed.1.read == some 5
#guard failed.1.restart.read == some 4

def resumed := failed.1.consume
#guard resumed.1 == some 5
#guard resumed.2.consume.1 == none
#guard resumed.2.restart.read == none

def retry := attempt failed.1 6 .persisted
#guard retry.2 == ["Saved"]
#guard retry.1.temporary == none
#guard retry.1.read == some 6
#guard retry.1.restart.read == some 6

#guard fallback.1.checkWrite 6 some fun outcome live restored =>
  live == some (if outcome == .failed then 5 else 6) &&
  restored == some (if outcome == .persisted then 6 else 4)

def target : SaveSlot Nat := {}
#guard target.importIfEmpty? failed.1.restart some .persisted == some saved.1
#guard saved.1.importIfEmpty? failed.1 some .persisted == none
#guard target.importIfEmpty? failed.1 some .failed == some target
end SystemsExamples.SaveSlotRestart
```

Use {name Gamelib.SaveSlot.checkWrite}`SaveSlot.checkWrite` to test all three outcomes from the same slot.
Here the loader accepts each room number. A failed write keeps room 5 until restart.
Only a durable write makes room 6 available after restart.

{name Gamelib.SaveSlot.read}`SaveSlot.read` prefers the session copy. A successful retry replaces the durable save and clears that copy.
With the `confirm` rule, {name Gamelib.respond}`respond` emits “Saved” only for `.persisted`.
The caller supplies each write outcome. This example checks the fallback policy without writing to disk.

Use {name Gamelib.SaveSlot.importIfEmpty?}`importIfEmpty?` to copy a record into an empty slot.
The example uses `restart` to select room 4 and `some` to accept any room.
An occupied target blocks the import. A failed write leaves the empty target available for a retry.

For a suspend record that can resume only once, call {name Gamelib.SaveSlot.consume}`consume`.
The first result holds room 5. Use the second result as the next slot.
It has neither the temporary copy of room 5 nor the durable copy of room 4.
If a regular checkpoint must survive, store it in a separate slot.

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
  match oneBit.findCollisionIndexed rooms canSave [()] 4 with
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

Both collision searches minimize the *sum* of the two path lengths. A limit of three in this example can reach any room individually. It takes four inputs in total to exhibit the collision. `findCollision_sound` and `findCollisionIndexed_sound` prove the same guarantees. The order of the paths and the choice among ties can differ. The indexed search can report `.unreachable` at a limit where `findCollision` still reports `.cutoff`.

- `findCollision` explores pairs of states and can stop at an early collision. It needs only equality on the stored representation. The number of pairs can grow quadratically.
- `findCollisionIndexed` also requires `Hashable` for the stored representation. It explores the single game graph through the limit and keeps one nearest state per encoding. The number of stored entries grows linearly with the number of discovered states. The checker replays the winning paths and uses the recorded depths to exclude a shorter collision.

`SaveCodec.collision_length_eq` proves that when both searches find a collision, their combined lengths agree even if the limits differ. `SaveCodec.collision_loss` proves that at least one of the two recordings reaches a checkpoint that fails exact restoration.

Both searches compare encoded data only. An injective encoder can still have a faulty decoder, so check restoration too. If restoration already passes for every eligible state, `SaveCodec.injective` rules out collisions without running either search.

For all three searches, `.unreachable` covers paths over the supplied actions. `.cutoff` covers only paths within the limit. `.invalidCertificate` gives no guarantee. With all reachable enabled actions listed, `lossless_of_unreachable`, `injective_of_unreachable` and `injective_of_indexed_unreachable` extend the guarantees to all permitted reachable saves.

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
