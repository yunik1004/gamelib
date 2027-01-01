import VersoManual
import Gamelib.Presentation.RGB
import Gamelib.Presentation.Template
import Gamelib.Simulation.StepCheck
import Gamelib.Tactic.RuleSuite
import Gamelib.Verification.DesignDiff

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Model rules and check assumptions" =>
%%%
tag := "modeling-model-rules-and-check-assumptions"
%%%

# Check a balance change and its dependent rules
%%%
tag := "modeling-design-review"
%%%

A heavy strike now costs nine stamina instead of eight. The training bar holds 24, so the third strike fails. The veteran bar holds 30. Compare both revisions and keep the wrist clearance rule open until a pose is available.

Import `Gamelib.Verification.DesignDiff`.

```lean
namespace ModelingExamples.Strike
open Gamelib Gamelib.DesignDoc

def reserve (cost : Nat) : Requirement Nat :=
  ⟨"A strike cannot spend more stamina than is available",fun n => min cost n ≤ n⟩

def enough : Check (Nat × Nat) :=
  ⟨"A full bar pays for three strikes",fun (cost,bar) => 3 * cost ≤ bar⟩

def proposal (cost : Nat) : List (Row String) := [
  { key := "cost", label := "Heavy strike", content := .parameter cost "stamina" },
  { key := "blade", label := "Steel blade", content := .asset "v2" },
  requirement "reserve" (reserve cost) (.proof "Nat.min_le_right" (Nat.min_le_right cost)) ["cost"],
  versionedCheck "combo" enough "Training / veteran" "three strikes"
    (fun (c,b) => toString c ++ "/" ++ toString b) [(cost,24),(cost,30)] ["cost"],
  checked "budget" ⟨"Strike has a positive cost",fun n : Nat => 0 < n⟩
    "Current cost" [cost] ["cost"],
  requirement "pose" (⟨"Wrist clearance reaches two units",fun d : Nat => 2 ≤ d⟩ :
    Requirement Nat) .pending ["combo","blade"]]

def draft := proposal 9
#guard (impactPaths draft ["cost"]).contains ⟨"pose",2,["combo","cost"]⟩
#guard coverage draft == ⟨1,1,1,1⟩
#guard issues draft == [.failed "combo" "Training / veteran" [0]]
#guard repairs [enough] [("reduce cost",(8,24)),("unchanged",(9,24))] ==
  [("reduce cost",(8,24))]
#guard (diff (proposal 8) draft).toOption.any fun report =>
  report.edits.map (·.key) == ["cost","combo"] && report.affected.contains ("pose",0)

end ModelingExamples.Strike
```

{name Gamelib.DesignDoc.requirement}`DesignDoc.requirement` ties a proof to the declared predicate. {name Gamelib.DesignDoc.checked}`DesignDoc.checked` runs the check on the listed inputs. A failed index starts at zero. An empty sample counts as unchecked. {name Gamelib.DesignDoc.repairs}`DesignDoc.repairs` keeps the supplied candidates that pass every listed check.

{name Gamelib.DesignDoc.diff}`DesignDoc.diff` compares snapshots by key. {name Gamelib.DesignDoc.versionedCheck}`DesignDoc.versionedCheck` stores an implementation revision and ordered case encodings. Choose an encoding that distinguishes inputs and change the revision when you edit the rule.
A revision with only spaces or invisible formatting marks requires a new review.
{name Gamelib.DesignDoc.impactPaths}`DesignDoc.impactPaths` shows why a change affects a row.
The pose depends on the combo. The combo depends on the cost.
Use {name Gamelib.DesignDoc.impact}`DesignDoc.impact` for distances alone.
The comparison also selects requirements without a revision at distance zero.
This includes the pose, even if its row stays the same.
See {ref "verification-trace-design"}[the shop example] to track Lean definitions without manual revision labels.

# Give content a checked type
%%%
tag := "modeling-give-content-a-checked-type"
%%%

Use a channel type for the kinds of output your game supports. A slot accepts an identifier only when the catalog lists it once and includes the requested channel.

Import `Gamelib.Presentation.Template`.

```lean
namespace ModelingExamples.GiveContentACheckedType
open Gamelib

inductive Channel where
  | icon | sound
  deriving DecidableEq

def catalog : Catalog String Channel :=
  ⟨[("bell", [.sound]), ("coin", [.icon])]⟩

structure Reward where
  icon : SlotRef catalog .icon
  cue : SlotRef catalog .sound
  amount : Nat

def reward : Template Nat Reward :=
  ⟨fun n => ⟨{ id := "coin" }, { id := "bell" }, n⟩⟩

def bonus := reward.derive fun _ r => { r with amount := 2 * r.amount }
def amounts := Distribution.percent [(1,75), (3,25)]
#guard (bonus.sample amounts [74,75,100]).map (·.amount) == [2,6,2]
end ModelingExamples.GiveContentACheckedType
```

Each `derive` applies its edit after the parent builds the value. Use `adapt` to change the input type. Use `generate` to retain the full distribution. For reproducible samples, `sample` reduces each supplied number modulo the total weight. Uniform sampling requires uniform residues.

For a known value, use `rule.certify` with evidence that the check passes. For values loaded at runtime, `rule.validate` returns an optional `Checked rule`. A `Ref scope` proves membership only. Use `SlotRef` when duplicate identifiers must fail. An `Inventory Item n` counts list entries, including duplicates.

# Limit a blade tint to approved swatches
%%%
tag := "modeling-swatch-budget"
%%%

Both approved swatches differ from the blade tint by 3 green levels and 4 blue levels.
Their squared RGB distance is `3² + 4² = 25`. This measures changes in byte values.
It does not predict how different the colors will look.

Import `Gamelib.Presentation.RGB`.

```lean
namespace ModelingExamples.BladeTint
open Gamelib

def blade : RGB := ⟨0,100,220⟩
def dark : RGB := ⟨0,97,216⟩
def light : RGB := ⟨0,103,224⟩

example : blade.nearest? [dark,light] = some dark := by
  apply (blade.nearest?_eq_some_iff [dark,light] dark).mpr
  decide

#guard blade.nearestWithin? [dark,light] 24 == none
#guard blade.nearestWithin? [dark,light] 25 == some dark
#guard blade.nearestWithin? [light,dark] 25 == some light
#guard blade.nearestWithin? [dark,light] 0 == none
#guard blade.nearestWithin? [dark,blade] 0 == some blade
end ModelingExamples.BladeTint
```

{name Gamelib.RGB.nearest?_eq_some_iff}`RGB.nearest?_eq_some_iff` checks two conditions. No swatch is closer, and `dark` comes first among swatches at the winning distance. For a custom score, use {name Gamelib.minOn?_eq_some_iff}`minOn?_eq_some_iff` from `Gamelib.Core.Minimum`.

{name Gamelib.RGB.nearestWithin?}`RGB.nearestWithin?` accepts the limit itself and breaks ties
in list order. Set the limit to zero to require an exact match.

# Record a reward once
%%%
tag := "modeling-record-once"
%%%

A save contains reward 7. Let the player collect rewards 2 and 3.
Reject a request for 7 or a second request for 2.

Import `Gamelib.Simulation.StepCheck`.

```lean
namespace ModelingExamples.Rewards
open Gamelib

def rewards := Gamelib.System.recordOnce Nat [7]
#guard rewards.rejectsAt [2, 7, 3] 1
#guard rewards.rejectsLast [2, 3, 2]
#guard rewards.endpoint [7] [2, 3] == some [3, 2, 7]
#guard rewards.endpoint [7] [2, 7] == none
#guard rewards.endpoint [] [7] == some [7]
end ModelingExamples.Rewards
```

{name Gamelib.System.recordOnce}`System.recordOnce` adds each new key
at the front of the list. The rejection checks use the initial list.
The endpoint uses the list you supply to that call.
With lawful equality, {name Gamelib.System.endpoint_recordOnce_iff}`System.endpoint_recordOnce_iff`
requires distinct inputs and excludes keys already in the supplied list.
The result keeps the old list after the new keys in reverse input order.

# Check an input sequence with an expected rejection
%%%
tag := "modeling-check-steps"
%%%

A player has five coins. The second purchase costs more than the balance.
The last purchase uses the two remaining coins.

Import `Gamelib.Tactic.RuleSuite`.

```lean
namespace ModelingExamples.Purchases
open Gamelib

def shop : Gamelib.System Nat Nat Nat :=
  ⟨5,fun cash price => if price ≤ cash then some ⟨cash-price,[price]⟩ else none⟩

def orders : List (StepCheck String Nat (Nat × List Nat)) :=
  [⟨"first",3,some (2,[3])⟩,⟨"over",3,none⟩,⟨"last",2,some (0,[2])⟩]

def receipt (c : Change Nat Nat) := (c.state,c.signals)
run_cmd shop.guardSteps receipt orders
#guard (shop.checkSteps receipt orders).toOption == some 0
#guard StepCheck.accepted orders == [3,2]
#guard shop.rejectsAt [3,3,2] 1
#guard shop.rejectsLast [3,3]
#guard !shop.rejectsLast [6,3]
#guard shop.rejectsAtFrom 2 [3] 0
def debit (cash price : Nat) : Option Nat :=
  if price ≤ cash then some (cash-price) else none
def wallet := Gamelib.System.ofPartial 5 debit
#guard wallet.rejectsLast [3,3]
#guard wallet.endpoint 5 [3,2] == some 0
end ModelingExamples.Purchases
```

Use {name Gamelib.System.ofPartial}`System.ofPartial` if your update returns an optional state.
It emits no signals. The theorem {name Gamelib.System.endpoint_ofPartial}`System.endpoint_ofPartial`
shows that the endpoint agrees with the original fold.

Use {name Gamelib.System.rejectsAt}`System.rejectsAt` to check the index of the first rejected purchase.
Count from zero. Use {name Gamelib.System.rejectsLast}`System.rejectsLast` for the last purchase.
The test with prices 6 and 3 returns false because the first purchase fails.
Use {name Gamelib.System.rejectsAtFrom}`System.rejectsAtFrom` to start with a saved balance.

Use {name Gamelib.System.guardSteps}`System.guardSteps` for a nonempty test.
A failure shows the row index, key and both responses.
Use {name Gamelib.System.checkSteps}`System.checkSteps` to get the result as data.
The theorem {name Gamelib.System.checkSteps_ok}`System.checkSteps_ok` links the final state to the accepted inputs.

Use {name Gamelib.System.checkStepsFrom}`System.checkStepsFrom` to resume from a saved balance.
The first purchase leaves two coins. If you restore three coins by mistake,
the shop accepts the next purchase. The failure index starts at zero in the remaining rows.

Continue in the same file.

```lean
namespace ModelingExamples.Purchases

def resume (cash : Nat) := shop.checkStepsFrom receipt cash (orders.drop 1)
#guard ((shop.checkSteps receipt (orders.take 1)).bind resume).toOption == some 0
def wrongBalanceDetected : Bool := match resume 3 with
  | .error f => f.index == 0 && f.row.key == "over" && f.actual == some (0,[3])
  | .ok _ => false
#guard wrongBalanceDetected

end ModelingExamples.Purchases
```
