import VersoManual
import Gamelib.Logic.Unlock
import Gamelib.Simulation.Claims
import Gamelib.Simulation.Milestone
import Gamelib.Simulation.Milestone.Tally
import Gamelib.Simulation.Workflow
import Gamelib.Verification.Temporal

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Prerequisites and progress" =>
%%%
tag := "systems-prerequisites-and-progress"
%%%

See {ref "recharge"}[Recharge] for timed recovery of stored uses, tuning and replay diagnostics.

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
