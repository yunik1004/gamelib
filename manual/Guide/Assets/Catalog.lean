import VersoManual
import Gamelib.Presentation.AssetMetadata
import Gamelib.Verification.Assignment.CountAudit
import Gamelib.Verification.Assignment.Limits
import Gamelib.Verification.Assignment.Optimization.Minimum
import Gamelib.Verification.Assignment.Shared
import Gamelib.Verification.Residency.Memory

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Catalog selection" =>
%%%
tag := "assets-catalog-selection"
%%%

# Check a quota against several other quotas
%%%
tag := "assets-count-audit"
%%%

A courier fills three slots with bags, lamps or maps. Exactly one bag and one lamp leave one slot for a map. Neither quota alone guarantees a map.

Import `Gamelib.Verification.Assignment.CountAudit`.

```lean
namespace AssetsExamples.CountAudit
open Gamelib.Assignment

def slots := List.replicate 3 ["bag","lamp","map"]
def quota (item : String) (n : Nat) : CountRule String :=
  ⟨(· == item),⟨n,n,Nat.le_refl n⟩⟩

def bag := quota "bag" 1
def lamp := quota "lamp" 1
def chart := quota "map" 1

#guard !chart.impliedBy slots [bag,lamp]
def both := chart.auditCounts slots [bag,lamp]
#guard both.pass.any fun xs => bag.accepts xs && lamp.accepts xs && chart.accepts xs
#guard both.fail.isNone

def relaxed := chart.auditCounts slots [bag]
#guard relaxed.pass.isSome && relaxed.fail.isSome
#guard relaxed.fail.any fun xs => bag.accepts xs && !chart.accepts xs

def impossible := chart.auditCounts slots [quota "bag" 3,lamp]
#guard impossible.pass.isNone && impossible.fail.isNone
#guard (countProfiles [bag,lamp,chart] slots).length == 10
end AssetsExamples.CountAudit
```

{name Gamelib.Assignment.CountRule.auditCounts_spec}`Assignment.CountRule.auditCounts_spec` proves that each returned selection meets the required counts and has the indicated verdict. An empty field rules out that verdict. Check that `pass` contains a selection before treating an empty `fail` as a playable guarantee.

{name Gamelib.Assignment.countProfiles}`Assignment.countProfiles` keeps one selection per reachable list of counts. {name Gamelib.Assignment.countProfiles_spec}`Assignment.countProfiles_spec` proves coverage and {name Gamelib.Assignment.countProfiles_nodup}`Assignment.countProfiles_nodup` proves uniqueness of the count lists. The example has 27 selections and 10 distinct totals across the three items.

Both `auditCounts` and `auditCompatibleCounts` discard a partial selection if it exceeds a required maximum or needs more matches than there are slots left. The target stays outside this check so the audit can return counterexamples. Use `countProfiles` or `compatibleCountProfiles` to inspect all reachable counts, including those outside the required intervals. The number of distinct totals can grow exponentially with the number of rules. `auditCounts` and `countProfiles` assume independent slots. Use {ref "assets-compatible-count-audit"}[a compatibility check] when items restrict one another.

# Check a quota with incompatible items
%%%
tag := "assets-compatible-count-audit"
%%%

A courier carries a lamp, chooses a map or a bag, and wears a red or blue sash. The lamp rules out the red sash. The bag requires red. Only the map with blue remains, even though the lamp and sash occupy nonadjacent slots.

Import `Gamelib.Verification.Assignment.CountAudit`.

```lean
namespace AssetsExamples.CompatibleCounts
open Gamelib.Assignment

def slots := [["lamp"],["bag","map"],["red","blue"]]
def chart : CountRule String := ⟨(· == "map"),⟨1,1,by decide⟩⟩
def allowed (earlier later : String) :=
  !(earlier == "lamp" && later == "red") &&
  !(earlier == "bag" && later == "blue")

#guard (chart.auditCounts slots []).fail.isSome
def checked := chart.auditCompatibleCounts allowed slots []
#guard checked.pass == some ["lamp","map","blue"]
#guard checked.fail.isNone
#guard compatibleCountProfiles [chart] allowed slots ==
  [([1],["lamp","map","blue"])]
end AssetsExamples.CompatibleCounts
```

{name Gamelib.Assignment.CountRule.auditCompatibleCounts}`Assignment.CountRule.auditCompatibleCounts` checks every pair in row order. For a symmetric exclusion, make the predicate reject both orders. {name Gamelib.Assignment.CountRule.auditCompatibleCounts_spec}`Assignment.CountRule.auditCompatibleCounts_spec` covers all selections that satisfy the pair checks and required counts. As in the {ref "assets-count-audit"}[independent case], two empty fields mean the premises admit no selection.

{name Gamelib.Assignment.compatibleCountProfiles}`Assignment.compatibleCountProfiles` works from the last slot to the first. The sashes contribute the same map count, but they allow different earlier items. The search keeps both until it can tell which one works. It merges partial selections only when their counts and permitted earlier candidates agree.

The search checks each pair of candidate positions from different slots at most once. Repeated values still occupy separate positions. An empty slot rules out all selections before any pair checks. The number of partial selections can still grow exponentially. For a predicate on the full list, use {ref "assets-count-where"}[a final selection check].

# Audit a quota after checking the full selection
%%%
tag := "assets-count-where"
%%%

A three-slot display must place a lamp in the middle. The artist allows at most one bag. Check whether every display has exactly one lamp. Two displays with the same counts can differ on the middle slot, so a single representative per count could miss a valid arrangement.

Import `Gamelib.Verification.Assignment.CountAudit`.

```lean
namespace AssetsExamples.DisplayOrder
open Gamelib.Assignment

def slots := List.replicate 3 ["bag","lamp","map"]
def oneLamp : CountRule String := ⟨(· == "lamp"),⟨1,1,by decide⟩⟩
def tooManyBags : CountRule String := ⟨(· == "bag"),⟨2,3,by decide⟩⟩
def centerLit (xs : List String) := xs[1]? == some "lamp"
def allowed (_ _ : String) := true

def result := oneLamp.auditCountsWhere allowed slots [] centerLit [tooManyBags]
#guard result.pass == some ["bag","lamp","map"]
#guard result.fail == some ["bag","lamp","lamp"]
#guard solveCountedExcept allowed slots [] [tooManyBags,oneLamp] centerLit ==
  result.fail
end AssetsExamples.DisplayOrder
```

{name Gamelib.Assignment.CountRule.auditCountsWhere}`Assignment.CountRule.auditCountsWhere` checks pairwise compatibility, required counts, optional forbidden counts and a predicate on the complete selection. {name Gamelib.Assignment.CountRule.auditCountsWhere_spec}`Assignment.CountRule.auditCountsWhere_spec` proves that each returned example satisfies those conditions and that an empty field rules out its verdict.

Use {name Gamelib.Assignment.solveCountedExcept}`Assignment.solveCountedExcept` for a single search. Each forbidden interval excludes both endpoints and all counts between them. The solver skips a branch when every completion must hit a forbidden interval. {name Gamelib.Assignment.solveCountedExcept_eq}`Assignment.solveCountedExcept_eq` proves that pruning preserves the first result in row and candidate order. An arbitrary final predicate can still require visiting every compatible selection.

# Charge once for shared resources
%%%
tag := "assets-charge-once-for-shared-resources"
%%%

A menu needs a confirm sound and a cancel sound. The standalone clips cost four units each. The alternate clips use one shared bank that costs six units. Both choices in each row also use a common mixer that costs one unit.

Import `Gamelib.Verification.Assignment.Shared`, `Gamelib.Verification.Assignment.Optimization.Minimum`.

```lean
namespace AssetsExamples.ChargeOnceForSharedResources
open Gamelib

abbrev Clip := String × List String

def clips : List (List Clip) :=
  [[("confirm",["mixer","a"]), ("confirm-alt",["mixer","bank"])],
   [("cancel",["mixer","b"]), ("cancel-alt",["mixer","bank"])]]

def size : String → Nat
  | "mixer" => 1
  | "bank" => 6
  | _ => 4

def memory : Assignment.Objective Clip := .shared Prod.snd size

#guard Assignment.forcedKeys Prod.snd clips == ["mixer"]
private def checkResult1 : Bool :=
  (Assignment.minimizeWith (fun _ _ => true) clips [] memory).any fun (chosen,total) =>
    chosen.map Prod.fst == ["confirm-alt","cancel-alt"] &&
      Assignment.sharedKeys Prod.snd chosen == ["mixer","bank"] && total == 7
#guard checkResult1

def threeKeys : Assignment.Limit Clip := .distinct Prod.snd ⟨3,3,by decide⟩
private def checkResult2 : Bool :=
  (Assignment.minimizeWithin (fun _ _ => true) clips [] [threeKeys] memory).any
    fun (chosen,total) => Assignment.sharedKeys Prod.snd chosen == ["mixer","a","b"] && total == 9
#guard checkResult2
end AssetsExamples.ChargeOnceForSharedResources
```

`Objective.shared` charges each resource key once across the whole selection, including keys repeated within an item. Supply a stable key and one price per resource. The example assumes that the two sounds stay loaded together. If each occurrence also needs its own buffer, add an `Objective.additive` charge for that buffer.

`Limit.distinct` sets an inclusive range for the number of keys. Requiring three keys excludes the two clips that share the bank. The solver drops a branch if selected and forced keys exceed the maximum or if all remaining candidates together cannot supply enough keys. Each row contributes at most the largest number of new keys offered by one candidate. The solver also checks this upper bound. Both bounds can still overestimate the number of keys when choices in different rows conflict.

`sharedKeys` lists the selected keys in order of first use. `forcedKeys` finds keys common to every candidate of at least one nonempty row. With nonempty rows, `mem_forcedKeys_iff` proves that these are exactly the keys used by every independent selection. Extra constraints can force more keys. The search combines forced keys with those already selected to bound the cost of each branch.

For assets that enter and leave memory, {ref "transitions-memory-over-time"}[compare peak and cumulative memory] or {ref "transitions-loading-costs"}[price repeated loads]. To schedule preparation around an audio cue, {ref "transitions-schedule-a-cut-under-audio-and-memory-limits"}[check both budgets together].

# Keep several budgets while minimizing delay
%%%
tag := "assets-keep-several-budgets-while-minimizing-delay"
%%%

A transition can preload its textures to reduce delay. The fastest variant uses too much texture memory. The next variant plays too many voices. The third reaches both limits exactly. The fourth is cheaper to run but takes another tick.

Import `Gamelib.Verification.Residency.Memory`, `Gamelib.Verification.Assignment.Limits`.

```lean
namespace AssetsExamples.KeepSeveralBudgetsWhileMinimizingDelay
open Gamelib

structure Variant where
  texture : Nat
  voices : Nat
  delay : Nat
  deriving DecidableEq

def variants : List Variant := [⟨8,1,0⟩,⟨6,3,1⟩,⟨6,2,2⟩,⟨4,1,3⟩]

def bookings (v : Variant) : List (Booking Unit Variant) :=
  [⟨(),v,⟨2,7,by decide⟩⟩]

def selectVariant (memory voices : Nat) :=
  Assignment.minimizeWithin (fun _ _ => true) [variants] []
    [⟨.peakShared () bookings Variant.texture,memory⟩,⟨.additive Variant.voices,voices⟩]
    (.additive Variant.delay)

#guard (selectVariant 6 2).map Prod.snd == some 2
#guard (selectVariant 6 3).map Prod.snd == some 1
#guard (selectVariant 8 2).map Prod.snd == some 0
#guard (selectVariant 3 2).isNone

inductive Budget where
  | memory | voices | delay | storage

def cap : Budget → Assignment.Limit Variant
  | .memory => ⟨.peakShared () bookings Variant.texture,6⟩
  | .voices => ⟨.additive Variant.voices,1⟩
  | .delay => ⟨.additive Variant.delay,2⟩
  | .storage => ⟨.additive Variant.texture,10⟩

private def checkResult1 : Bool :=
  Assignment.diagnoseLimits (fun _ _ => true) [variants] [] cap
    [.memory,.storage,.voices,.delay] matches .conflict [.memory,.voices,.delay]
#guard checkResult1
private def checkResult2 : Bool :=
  Assignment.diagnoseLimits (fun _ _ => true) [variants] [] cap
    [.memory,.voices] matches .assigned _
#guard checkResult2
private def checkResult3 : Bool :=
  Assignment.diagnoseLimits (fun _ _ => true) [variants] [] cap
    [.memory] (fun xs => xs.isEmpty) matches .impossible
#guard checkResult3

def unitPrice : Budget → Nat
  | .memory => 1
  | .delay => 3
  | _ => 0

private def checkResult4 : Bool :=
  Assignment.repairLimitsWith (fun _ _ => true) [variants] [] cap (.linear <| unitPrice ·)
    [.voices,.storage] [.memory,.delay] matches some ([⟨8,1,0⟩],[(.memory,2)],2)
#guard checkResult4
private def checkResult5 : Bool :=
  Assignment.repairLimitsWith (fun _ _ => true) [variants] [] cap (.linear <| unitPrice ·)
    [.memory,.voices,.storage] [.delay] matches some ([⟨4,1,3⟩],[(.delay,1)],3)
#guard checkResult5
#guard (Assignment.repairLimitsWith (fun _ _ => true) [variants] [] cap (.linear <| unitPrice ·)
  [.memory,.voices,.delay] []).isNone

def charge : Budget → Charge
  | .memory => (Charge.fixed 1).add (.blocks 4 5)
  | .delay => .tiered [(1,3)] 8
  | _ => .linear 0

private def checkResult6 : Bool :=
  Assignment.repairLimitsWith (fun _ _ => true) [variants] [] cap charge
    [.voices,.storage] [.memory,.delay] matches some ([⟨4,1,3⟩],[(.delay,1)],3)
#guard checkResult6
#guard (charge .memory).cost 2 == 6
#guard (charge .memory).cost 5 == 11
#guard (charge .delay).cost 2 == 11
end AssetsExamples.KeepSeveralBudgetsWhileMinimizingDelay
```

Each `Assignment.Limit` pairs a measure with an inclusive maximum. Only the final objective determines which feasible assignment wins. Each variant here uses its own texture. For several slots, give different textures distinct keys even when they have the same size.

The solver checks each limit's lower bound before exploring a branch and its exact score at the end. It keeps the best feasible selection and its cost together. When that cost reaches the lower bound for a partial selection, the solver skips all remaining alternatives for the next slot. The first minimum in candidate order wins ties.

`Assignment.minimizeWithin_spec` proves feasibility and minimum cost, or that no assignment fits. Pass an empty list of limits to use costs only.

# Isolate conflicting budgets
%%%
tag := "assets-isolate-conflicting-budgets"
%%%

In the example, every pair of the memory, voice and delay limits admits a variant. All three together exclude every variant. The storage limit permits all four, so it drops out of the conflict.

Pass labels and a function from labels to limits to `Assignment.diagnoseLimits`. A successful result gives one feasible assignment. Use `minimizeWithin` to optimize it. The diagnostic keeps compatibility, required counts and the final predicate fixed throughout the search.

- `.impossible` means the fixed rules fail even with no limits.
- `.conflict core` gives a nonempty sublist of the labels that fails on its own. Every proper sublist of that core is feasible. Label order can change which conflict appears. Other limits outside the core may still conflict.

`diagnoseLimits_spec` proves the conflict and feasibility guarantees. Isolating a conflict can require one additional search per label.

See the example in {ref "assets-keep-several-budgets-while-minimizing-delay"}[Keep several budgets while minimizing delay].

# Price the smallest budget increases
%%%
tag := "assets-price-the-smallest-budget-increases"
%%%

Keep the voice and storage limits fixed. Raising the memory limit from six to eight costs two units. Allowing a third tick of delay costs three. The first call selects the faster variant and reports a memory increase of two. Fixing memory as well leaves only the delay increase.

Pass the fixed labels first, followed by the flexible labels. `Assignment.repairLimitsWith` returns the selection, the positive increases in flexible label order and their total price. For a unit price, pass `fun label => .linear (price label)`. An increase is the amount to add to a cap. A free increase still appears in the report. Repeated flexible labels incur repeated charges.

`Limit.excess_le_iff` proves that each increase is the smallest one that admits the selected combination. `Assignment.repairLimitsWith_spec` proves that no other eligible selection and sufficient increases cost less. The result minimizes total price. Depending on the prices, several small increases can cost less than changing a single cap. For a combined objective, add `Objective.overagesWith` to another cost with `Objective.add`.

See the example in {ref "assets-keep-several-budgets-while-minimizing-delay"}[Keep several budgets while minimizing delay].

# Charge for blocks and tiers
%%%
tag := "assets-charge-for-blocks-and-tiers"
%%%

The last example changes the optimal choice. Memory costs one setup unit plus five units for each started block of four. Increasing memory by two costs six. The first extra tick costs three, so the solver now chooses the delay increase.

Use `repairLimitsWith` on an assignment to supply a `Charge` per label. The report still lists the minimum extra quantities needed. A block charge rounds the bill up without rounding the reported quantity.

- `Charge.fixed fee` charges once for a positive quantity.
- `Charge.linear price` multiplies the quantity by the unit price.
- `Charge.blocks width price` charges for each started block. The width must be positive.
- `Charge.tiered [(2,3),(4,1)] 5` charges three each for the first two units, one each for the next four and five each thereafter. Tier widths count units within that tier.
- `Charge.add` combines two charges on the same quantity.

Custom charges must prove zero cost at zero and a nondecreasing total cost. Unit prices can fall between tiers. A discount that lowers the total bill when quantity increases violates the assumption behind `repairLimitsWith_spec`.

See the example in {ref "assets-keep-several-budgets-while-minimizing-delay"}[Keep several budgets while minimizing delay].

# Check image and sound metadata before loading
%%%
tag := "assets-check-metadata"
%%%

The icon header reports a width of two pixels. The design requires four. The sound file is missing.

Import `Gamelib.Presentation.AssetMetadata`.

```lean
namespace AssetExamples.Headers
open Gamelib.AssetMetadata

def icon := ByteArray.mk #[137,80,78,71,13,10,26,10,0,0,0,13,
  73,72,68,82,0,0,0,2,0,0,0,3,8,6,0,0,0,185,234,222,129]
def read (key : String) := if key == "icon" then some icon else none

#guard audit read [("icon",.png {width := some 4}),("hit",.wav {rate := some 48000})] ==
  [("icon",.mismatch .width 4 2),("hit",.absent)]
#guard (pngContainer icon).toOption.isNone

def cue := ByteArray.mk #[82,73,70,70,38,0,0,0,87,65,86,69,102,109,116,32,
  16,0,0,0,1,0,1,0,64,31,0,0,64,31,0,0,1,0,8,0,100,97,116,97,2,0,0,0,128,192]
#guard (wavCheckedMask cue).toOption == (wav cue).toOption
#guard (levels cue).toOption.any fun x => x.peak == 1/2 && x.meanSquare == 1/8 && x.rails == 0
end AssetExamples.Headers
```

{name Gamelib.AssetMetadata.audit}`AssetMetadata.audit` lists every mismatch in input order. {name Gamelib.AssetMetadata.png}`AssetMetadata.png` needs only the header and its checksum. {name Gamelib.AssetMetadata.wav}`AssetMetadata.wav` checks the whole PCM container. Use {name Gamelib.AssetMetadata.pngContainer}`pngContainer` to check critical chunk order, gamma chunks and checksums. It rejects the incomplete icon. It does not decode pixels.

Use {name Gamelib.AssetMetadata.wavCheckedMask}`wavCheckedMask` to check speaker counts in extensible PCM.
A zero mask leaves the speakers unassigned. A nonzero mask must have one set bit per channel.

Use {name Gamelib.AssetMetadata.levels}`levels` to read the PCM samples. The cue has two samples. The first is silent. The second reaches half of full scale. Neither sample reaches the minimum or maximum value.
