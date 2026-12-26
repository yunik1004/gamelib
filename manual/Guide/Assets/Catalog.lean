import VersoManual
import Gamelib.Presentation.AssetMetadata
import Gamelib.Presentation.Assembly.Pairs
import Gamelib.Presentation.Assembly.Quotas
import Gamelib.Presentation.RGB
import Gamelib.Presentation.Selection
import Gamelib.Presentation.Selection.Basic
import Gamelib.Presentation.Selection.Budgets
import Gamelib.Presentation.Selection.Counts
import Gamelib.Presentation.Selection.Preferences
import Gamelib.Verification.Assignment.CountAudit
import Gamelib.Verification.Assignment.Limits
import Gamelib.Verification.Assignment.Optimization.Costs
import Gamelib.Verification.Assignment.Optimization.Minimum
import Gamelib.Verification.Assignment.Shared
import Gamelib.Verification.Residency.Memory

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Catalog selection" =>
%%%
tag := "assets-catalog-selection"
%%%

# Select compatible assets from a catalog
%%%
tag := "assets-select-compatible-assets-from-a-catalog"
%%%

The costume needs three enamel badges with distinct IDs and a shared color. Two blue badges and one red badge can fill any two slots. A third blue badge makes the full costume possible.

Import `Gamelib.Presentation.Selection.Basic`, `Gamelib.Presentation.Assembly.Pairs`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.SelectCompatibleAssetsFromACatalog
open Gamelib

abbrev Badge := Asset String (Visual Unit String RGB)
abbrev Rule := VisualRule String Unit String RGB
def blue : RGB := ⟨24,60,150⟩
def red : RGB := ⟨190,30,20⟩
def badge (name : String) (color : RGB) : Badge :=
  ⟨name,"",⟨(),"enamel",color⟩⟩

def stock := [badge "wave" blue,badge "leaf" red,badge "star" blue]
def slots := ["left","right","center"]
def plan (catalog : List Badge) :=
  AssetPlan.ofRules catalog VisualRule.accepts VisualRelation.accepts
    (fun _ => [.material "enamel"] : String → List Rule)
    (fun _ _ => [.different .id,.same .color])

#guard (plan stock).canAssign ["left","right"]
#guard !((plan stock).canAssign slots)
private def checkResult1 : Bool :=
  match (plan stock).select slots with
    | .conflict core => core == slots
    | _ => false
#guard checkResult1
#guard (plan stock).viableIds ["left","right"] "left" == some ["wave","star"]
#guard (plan stock).viableIds slots "left" == some []

def available := plan (stock ++ [badge "moon" blue])
private def checkResult2 : Bool :=
  match available.select slots with
    | .selected bs => bs.map (fun b => (b.1,b.2.id)) ==
      [("left","wave"),("right","star"),("center","moon")]
    | _ => false
#guard checkResult2

def costume : Badge := ⟨"costume","",⟨(),"cloth",blue⟩⟩
#guard (available.assemble costume slots).any fun parts =>
  parts.issues.isEmpty &&
  (parts.resolve "costume" ["center"]).any (·.id == "moon") &&
  (parts.auditPairs VisualRelation.accepts
    (MountPair.allPairs [.same .color,.different .id]
      (slots.map fun s => ⟨"costume",[s]⟩))).isEmpty
end AssetsExamples.SelectCompatibleAssetsFromACatalog
```

Supply a rule list for each slot and a relation list for each ordered pair of distinct slots. The search checks both directions. For a one-way requirement, return an empty list in the other direction. Assets can fill multiple slots unless a rule forbids reuse. The same predicates work with `Assembly.audit` and `Assembly.auditPairs` after mounting. Selection alone does not check the mount hierarchy.

Use `assemble` to attach the selected assets directly to a root. The search excludes candidates with the root ID before choosing a combination. If assembly returns `none`, use `(available.forRoot costume).select slots` for the corresponding diagnostic. Duplicate IDs anywhere in the catalog still cause failure.

`assemble_iff` characterizes success by unique IDs, unique slots and a feasible selection with the root reserved. `assemble_valid` proves that the assembly passes structural checks and each requested path resolves to the complete selected asset. `assemble_exact` rules out extra slots, unused assets and duplicate entries. Several slots can share one leaf. The root comes first, followed by the used assets in catalog order.

For nested instances, use {ref "assets-assemble-nested-assets"}[path-based selection]. You can also construct the parts and child lists directly. To prove structural validity with `Assembly.issues_eq_nil_of_rank`, show that IDs and sibling slots are unique and every child exists. Also assign a natural number to each ID that strictly decreases along each link. Each rank must be at most the number of parts.

`select` checks for duplicate catalog IDs before duplicate slot names. It then tries eligible assets in catalog order. `select_sound` proves that a successful result fills every requested slot in order. A conflict identifies a failing sublist of slots. Every proper sublist of that conflict admits a selection. Other conflicts may remain elsewhere.

Use `candidates` for local eligibility. `choices` pairs each candidate with its slot. `compatible` checks both directed relations between two bindings. `fits_iff` connects the resulting assignment problem to `AssetPlan.Fits` and `feasible_iff` gives the same equivalence for existence.

Use `canAssign` to test whether the catalog can fill all slots together. It returns false for duplicate catalog IDs, duplicate slots or an unsatisfiable selection. It skips conflict analysis. Use `select` when you need the bindings or a reason for failure.

Use `viableIds` for IDs that occur in at least one complete selection, as proved by `viableIds_iff`. An unknown slot or duplicate identifiers give `none`. A valid slot list with no solution gives `some []`. Each candidate can require a separate search, and the worst case is exponential in the number of slots.

# Check a visual rule across all allowed loadouts
%%%
tag := "assets-audit-loadouts"
%%%

A courier must carry exactly one lantern. The artist wants to know whether every allowed loadout puts a blue lantern in the right hand. The first choice passes. A red lantern still fits the slot, so the audit returns both loadouts.

Import `Gamelib.Presentation.Selection.Counts`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.AuditLoadouts
open Gamelib

abbrev Look := Visual String String RGB
def blue : RGB := ⟨0,100,220⟩
def red : RGB := ⟨190,30,20⟩
def body : Asset String Look := ⟨"courier","",⟨"body","cloth",blue⟩⟩
def gear : AssetPlan String String Look where
  catalog := [⟨"bag","",⟨"bag","cloth",blue⟩⟩,
              ⟨"sky","",⟨"lantern","brass",blue⟩⟩,
              ⟨"ember","",⟨"lantern","brass",red⟩⟩]
  eligible _ _ := true

def oneLamp : Assignment.CountRule (String × Asset String Look) :=
  ⟨fun b => b.2.content.geometry == "lantern",⟨1,1,by decide⟩⟩
def right (parts : Assembly String String Look) := parts.resolve body.id ["right"]
def blueLamp (parts : Assembly String String Look) :=
  (right parts).any fun a => a.content.geometry == "lantern" && a.content.color == blue

def audit (admit : Assembly String String Look → Bool) :=
  gear.auditRule body ["left","right"] [oneLamp] blueLamp admit
private def mixedExample : Bool :=
  match audit (fun _ => true) with
  | .mixed pass fail =>
    (right pass).map Asset.id == some "sky" && (right fail).map Asset.id == some "ember"
  | _ => false
private def skyExample : Bool :=
  audit (fun p => (right p).any (·.id == "sky")) matches .always _
private def bagExample : Bool :=
  audit (fun p => (right p).any (·.id == "bag")) matches .never _
private def isNoneExample : Bool :=
  audit (fun p => (right p).isNone) matches .infeasible
#guard mixedExample && skyExample && bagExample && isNoneExample
end AssetsExamples.AuditLoadouts
```

Keep the rule under test separate from the admission predicate. The latter restricts the question to a subset of loadouts. The audit checks duplicate catalog IDs before duplicate slots, then searches for an admitted assembly and a second one with the opposite verdict. A uniform verdict can require searching every compatible combination.

{name Gamelib.AssetPlan.auditRule_spec}`AssetPlan.auditRule_spec` proves that `.always` and `.never` cover every admitted assembly and include an example. With `.infeasible`, no assembly meets the assumptions. {name Gamelib.AssetPlan.admitted_valid}`AssetPlan.admitted_valid` proves that each witness resolves every requested slot to a catalog entry. This audit covers direct attachments to the supplied root.

# Check a quota against several other quotas
%%%
tag := "assets-count-audit"
%%%

A courier fills three slots with bags, lamps or maps. Exactly one bag and one lamp leave one slot for a map. Neither quota alone guarantees a map. Use {name Gamelib.Assignment.CountRule.auditCounts}`Assignment.CountRule.auditCounts` when the {ref "assets-select-assets-under-a-shared-quota"}[quick count check] leaves the result open.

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

The search checks each pair of candidate positions from different slots at most once. Repeated values still occupy separate positions. An empty slot rules out all selections before any pair checks. The number of partial selections can still grow exponentially. For a predicate on the full list, use {ref "assets-count-where"}[a final selection check]. For checks on a complete assembly, use {ref "assets-audit-tree-rule"}[a rule audit].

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

# Select assets under a shared quota
%%%
tag := "assets-select-assets-under-a-shared-quota"
%%%

A courier carries a bag and a blue lantern. Either hand can hold either item. The bag comes first in the catalog, so selecting each hand independently would give the courier two bags.

Import `Gamelib.Presentation.Selection`, `Gamelib.Presentation.Assembly.Quotas`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.SelectAssetsUnderASharedQuota
open Gamelib

abbrev Look := Visual String String RGB
def blue : RGB := ⟨0,100,220⟩
def body : Asset String Look := ⟨"courier","",⟨"body","cloth",blue⟩⟩
def gear : AssetPlan String String Look where
  catalog := [⟨"bag","",⟨"bag","cloth",blue⟩⟩,
              ⟨"lamp","",⟨"lantern","brass",blue⟩⟩]
  eligible _ _ := true

def hands := ["left","right"]
def lamp : MountQuota String String (VisualRule String String String RGB) where
  paths := hands.map fun hand => ⟨body.id,[hand]⟩
  rules := [.geometry "lantern",.color blue]
  count := ⟨1,1,by decide⟩

def ready (parts : Assembly String String Look) :=
  (parts.auditQuotas VisualRule.accepts [lamp]).isEmpty

def oneBlueLamp : Assignment.CountRule (String × Asset String Look) :=
  ⟨fun b => lamp.rules.all (fun r => VisualRule.accepts r b.2),lamp.count⟩

#guard (gear.assembleCounted body hands [oneBlueLamp]).any ready

def byId : Assignment.CountRule (String × Asset String Look) :=
  ⟨fun b => b.2.id == "lamp",⟨1,1,by decide⟩⟩

#guard byId.impliedBy (hands.map gear.choices) [oneBlueLamp]
#guard !byId.impliedBy (hands.map gear.choices) []

def oneBag : Assignment.CountRule (String × Asset String Look) :=
  ⟨fun b => b.2.id == "bag",⟨1,1,by decide⟩⟩

#guard byId.impliedBy (hands.map gear.choices) [oneBag]
def parcel : Asset String Look := ⟨"parcel","",⟨"box","cloth",blue⟩⟩
def expanded := { gear with catalog := parcel :: gear.catalog }
#guard !byId.impliedBy (hands.map expanded.choices) [oneBag]

inductive Loadout where
  | oneLamp
  | twoBags

def countRule : Loadout → Assignment.CountRule (String × Asset String Look)
  | .oneLamp => oneBlueLamp
  | .twoBags => ⟨fun b => b.2.id == "bag",⟨2,2,by decide⟩⟩

private def checkResult1 : Bool :=
  gear.diagnoseCounts body hands countRule [.oneLamp,.twoBags]
    matches .conflict [.oneLamp,.twoBags]
#guard checkResult1
private def checkResult2 : Bool :=
  gear.diagnoseCounts body hands countRule [.oneLamp,.twoBags] ready
    matches .conflict [.twoBags]
#guard checkResult2

def penalty : Loadout → Nat
  | .oneLamp => 5
  | .twoBags => 2

private def checkResult3 : Bool :=
  (gear.repairCounts body hands countRule penalty [] [.oneLamp,.twoBags]).any
    fun (parts,unmet,total) => ready parts && (unmet matches [.twoBags]) && total == 2
#guard checkResult3
private def checkResult4 : Bool :=
  gear.repairCounts body hands countRule penalty [.twoBags] [.oneLamp]
    matches some (_, [.oneLamp], 5)
#guard checkResult4

def prices : List (Assignment.CountCost (String × Asset String Look)) :=
  [⟨oneBlueLamp,5,1⟩, ⟨countRule .twoBags,3,0⟩]

private def checkResult5 : Bool :=
  (gear.minimizeWithin body hands [] [] (.counts prices)).any fun (parts,total) =>
    ready parts && total == 3
#guard checkResult5
#guard (gear.minimizeWithin body hands [countRule .twoBags] [] (.counts prices)).map Prod.snd == some 5

def mounting : Assignment.Objective (String × Asset String Look) :=
  .additive fun (hand,item) => if hand == "right" && item.id == "lamp" then 4 else 0

private def checkResult6 : Bool :=
  (gear.minimizeWithin body hands [oneBlueLamp] []
      (mounting.add (.counts prices))).any fun (parts,total) =>
    total == 3 && (parts.resolve body.id ["left"]).any (·.id == "lamp")
#guard checkResult6

#guard (gear.assemble body hands).any (fun parts => !ready parts)
#guard (gear.assembleCounted body hands [] ready).any fun parts =>
  (parts.resolve body.id ["left"]).any (·.id == "bag") &&
  (parts.resolve body.id ["right"]).any (·.id == "lamp")
end AssetsExamples.SelectAssetsUnderASharedQuota
```

With an empty count list, `assembleCounted` uses only the final check. It reserves the root ID and fills each requested slot with a direct attachment. It tries slots in the supplied order and candidates in catalog order. It checks eligibility and both directions of each pairwise relation before applying the final predicate to a complete assembly. A failed predicate sends the search back to the remaining choices. The number of complete combinations can grow exponentially. Put single-slot checks in `eligible` and pairwise checks in `relates` to prune candidates early.

`assembleCounted_spec` proves that a returned assembly has valid links, resolves every selected asset and passes the final check. By `assembleCounted_iff`, failure means duplicate catalog IDs, duplicate slots or no satisfying assignment. `AssetPlan.joined` builds the assembly from given bindings without checking them. For other kinds of assignments, use `Assignment.solveWhere` with a predicate on the selected list.

Use `assembleCounted` when the rule counts slots. Each `Assignment.CountRule` tests a slot and its proposed asset. A shared asset counts once per matching slot. Include the slot in the test to restrict the count to selected locations. To count distinct IDs, pass a final predicate using `MountQuota` with `unit := .asset`.

For each count rule, the search adds the current count to the number of remaining slots where every candidate matches. This gives a lower bound. Counting slots with at least one matching candidate gives the corresponding upper bound. If the resulting range misses the required interval, the search skips the entire branch. Other constraints may still rule out counts inside that range.

Use {name Gamelib.Assignment.CountRule.impliedBy}`Assignment.CountRule.impliedBy` to check whether existing counts and candidate rows guarantee a new count. In this catalog, the lamp is the only blue lantern, so requiring one blue lantern guarantees one item with the lamp ID. The hands alone provide no such guarantee.

A bag in exactly one hand also guarantees one lamp because each hand must hold one of the two items. Add a parcel to the catalog and the other hand could hold that parcel instead. The check uses the complement of each count and accounts for rows where the two predicates overlap or both fail.

{name Gamelib.Assignment.CountRule.accepts_of_impliedBy}`Assignment.CountRule.accepts_of_impliedBy` covers every selection of one candidate per row that meets the existing counts. Each bound can use a different rule. A true result can also mean no assignment satisfies the premises, as when a row has no candidates. Use `solveCounted` to check existence. A false result leaves the question open. The check ignores pairwise compatibility and can miss implications that require combining counts.

`Assignment.solveCounted_eq` proves that pruning returns the same first assignment as testing the counts on complete combinations with `solveWhere`. `AssetPlan.assembleCounted_spec` proves that a returned assembly meets all counts and the optional final predicate. With unique catalog IDs and slots, `none` rules out every assignment meeting those conditions.

Use `diagnoseCounts` to find which named counts conflict. Two hands can hold one lamp or two bags. Requiring both fails. When the final check `ready` already requires a lamp, the two-bag rule alone causes the conflict.

The result distinguishes duplicate catalog IDs, duplicate slots, failure even without counts (`.impossible`), a valid assembly (`.assembled`) and a nonempty list of conflicting labels (`.conflict`). The search keeps the root, slots, base constraints and final check fixed. On failure it can repeat the search once per label.

`diagnoseCounts_spec` proves that the reported labels form an infeasible sublist and every proper sublist is feasible. Input order can affect which conflict you see. Another conflict may have fewer labels.

Use `repairCounts` to keep mandatory counts and minimize the total penalty for missed preferences. In the example, skipping the lamp costs 5 and skipping the two-bag rule costs 2. When both are preferences, the solver picks a lamp and a bag. Making the two bags mandatory forces a penalty of 5.

The result contains the assembly, missed labels in input order and the total penalty. Each missed occurrence costs its full weight regardless of the shortage or excess. Zero-cost misses still appear in the list. Equal totals can have different solutions. Duplicate IDs, repeated slots or infeasible mandatory checks return `none`. The search can explore exponentially many preference subsets and assignments.

`AssetPlan.repairCounts_spec` proves the assembly passes the final check, meets all required counts and has minimum penalty across all eligible combinations. For arbitrary rows of choices, `Assignment.repairCounts` gives the same guarantee under the supplied compatibility and final checks.

Use `minimizeWithin` with a `.counts` objective when the size of a shortage matters. Each `Assignment.CountCost` specifies a preferred count interval, a cost per missing unit and a cost per excess unit. Counts inside the interval cost zero. The example charges 5 for a missing lamp, 1 for each extra lamp and 3 for each missing bag.

:::table +header
*
  * Contents
  * Lamp penalty
  * Bag penalty
  * Total
*
  * Two bags
  * 5
  * 0
  * 5
*
  * One lamp and one bag
  * 0
  * 3
  * 3
*
  * Two lamps
  * 1
  * 6
  * 7
:::

The first call picks one lamp and one bag. The second requires two bags, so the missing lamp costs 5. Both calls return the assembly and total cost. Duplicate catalog IDs, repeated slots or infeasible mandatory checks return `none`.

To inspect an existing selection, check the count and cost separately. A free excess can still violate a required count.

Import `Gamelib.Verification.Assignment.Optimization.Costs`.

```lean
namespace AssetsExamples.CheckLampCounts
open Gamelib.Assignment

def lamps : CountRule String := ⟨(· == "lamp"),⟨1,1,by decide⟩⟩
def price : CountCost String := ⟨lamps,5,0⟩
def power : Limit String := ⟨.additive (fun item => if item == "lamp" then 3 else 0),4⟩
def pair := ["lamp","lamp"]

#guard lamps.shortage ["bag","bag"] == 1
#guard lamps.excess pair == 1 && !lamps.accepts pair
#guard price.penalty pair == 0
#guard !power.accepts pair && power.excess pair == 2
end AssetsExamples.CheckLampCounts
```

{name Gamelib.Assignment.CountRule.accepts_iff}`CountRule.accepts_iff` requires both shortage and excess to be zero. With positive prices on both sides, {name Gamelib.Assignment.CountCost.penalty_eq_zero_iff}`CountCost.penalty_eq_zero_iff` proves that zero penalty implies acceptance and conversely. For a budget, {name Gamelib.Assignment.Limit.accepts_iff}`Limit.accepts_iff` requires only zero excess.

`Assignment.minimizeWith_spec` and `AssetPlan.minimizeWithin_spec` prove that the total is minimal among all assignments passing the required counts and final check. The search keeps the first solution in input order on ties. It bounds each count using the remaining slots that must or could contribute. Then it skips branches whose minimum possible cost cannot improve the best result so far. In the worst case it visits every combination.

## Combine mounting costs and quotas
%%%
tag := "assets-combine-mounting-costs-and-quotas"
%%%

The example requires one blue lamp. Mounting it on the right costs four extra units. The left hand has no mounting charge, so the cheapest assembly places the lamp there and pays three units for the missing second bag.

`AssetPlan.minimizeWithin` checks the same slot, catalog, count and final assembly requirements for every objective. The example has no limits. `Assignment.minimizeWith` works on arbitrary candidate rows. Pass either one `.counts prices` to balance counts. Both return the first minimum in search order. `AssetPlan.minimizeWithin_spec` and `Assignment.minimizeWith_spec` prove that the reported score is minimal.

- `Objective.additive` charges each selected occurrence. Its lower bound includes the cheapest remaining choice in each unfilled row.
- `Objective.counts` charges for missing and excess units.
- `Objective.shared` charges once per resource key across the selection.
- `Objective.ofScore` prices a complete selection, for example by comparing the final layout to a reference. Its lower bound is zero.
- `Objective.add` sums two scores and their lower bounds.

A custom `Objective` supplies a score, a lower bound and a proof that the bound holds for every completion. The bound receives the selected prefix in reverse order and the remaining rows after compatibility filtering. Better bounds can skip more combinations. The search can still visit every complete assignment.

See the example in {ref "assets-select-assets-under-a-shared-quota"}[Select assets under a shared quota].

## Charge once for shared resources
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

## Keep several budgets while minimizing delay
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

`Assignment.minimizeWithin_spec` proves feasibility and minimum cost, or that no assignment fits. `AssetPlan.minimizeWithin` applies these checks to direct attachments. A duplicate catalog ID or slot also yields `none` there. Pass an empty list of limits to use costs only.

## Compare the cost of slot alternatives
%%%
tag := "assets-compare-the-cost-of-slot-alternatives"
%%%

Two sleeves must use the same fabric. Each catalog entry gives a per-sleeve cost. The budget covers both sleeves.

Import `Gamelib.Presentation.Selection.Budgets`, `Gamelib.Presentation.Selection.Preferences`.

```lean
namespace AssetsExamples.CompareTheCostOfSlotAlternatives
open Gamelib

def coat : Asset String Nat := ⟨"coat","",0⟩
def sleeves : AssetPlan String String Nat where
  catalog := [⟨"linen","",2⟩,⟨"cotton","",2⟩,⟨"wool","",3⟩,⟨"silk","",5⟩]
  eligible _ _ := true
  relates _ _ a b := a.id == b.id

def cost : Assignment.Objective (String × Asset String Nat) :=
  .additive (fun b => b.2.content)

def options (budget : Nat) :=
  sleeves.minimumById coat ["left","right"] "left" [] [⟨cost,budget⟩] cost

#guard options 6 == some [("linen",4),("cotton",4),("wool",6)]
#guard (options 6).map Assignment.cheapestKeys == some ["linen","cotton"]
#guard options 3 == some []

def assemblies :=
  sleeves.assembliesById coat ["left","right"] "left" [] [⟨cost,6⟩] cost

private def checkResult1 : Bool :=
  assemblies.any fun results =>
    (results.map fun (id,parts,total) =>
      (id,(parts.resolve coat.id ["right"]).map Asset.id,total)) ==
      [("linen",some "linen",4),("cotton",some "cotton",4),("wool",some "wool",6)]
#guard checkResult1

#guard sleeves.optimalIds coat ["left","right"] [] [⟨cost,6⟩] cost ==
  some (4,[("left",["linen","cotton"]),("right",["linen","cotton"])])

private def checkResult2 : Bool :=
  match sleeves.classifyMinimum coat ["left","right"] [] [⟨cost,6⟩] cost with
    | some (.multiple xs ys) =>
      xs.map (fun b => b.2.id) == ["linen","linen"] &&
      ys.map (fun b => b.2.id) == ["cotton","cotton"]
    | _ => false
#guard checkResult2

def choose (r : String × String) : AssetPlan.Requirement String String Nat :=
  .atSlot r.1 (fun a => a.id == r.2)

def checkRequests := sleeves.requestCost choose coat ["left","right"] [] [⟨cost,6⟩] cost

private def checkResult3 : Bool :=
  checkRequests [("left","cotton")] matches some (.priced 4 _ 4 [])
#guard checkResult3
private def checkResult4 : Bool :=
  checkRequests [("left","wool")] matches some (.priced 4 _ 6 [("left","wool")])
#guard checkResult4
private def checkResult5 : Bool :=
  checkRequests [("left","linen"),("right","cotton")] matches
    some (.conflict [("left","linen"),("right","cotton")])
#guard checkResult5
end AssetsExamples.CompareTheCostOfSlotAlternatives
```

Each number is the minimum cost of the whole assembly with that ID in the requested slot. Switching the left sleeve to wool forces the right sleeve to change too. Silk would cost ten and exceeds the budget. A missing slot, duplicate slot or duplicate catalog ID gives `none`. A valid request with no feasible assembly gives `some []`.

`Assignment.cheapestKeys` keeps all ties in list order. A single cheapest ID means every minimum-cost assembly uses that ID in this slot. Choices from separate slots may require different assemblies, so check compatibility before combining them.

Use `AssetPlan.optimalIds` to get the minimum cost and every slot's alternatives together. It returns slots in request order and IDs in catalog order. A slot with one ID is fixed across all minimum-cost assemblies. Both sleeves above allow linen and cotton, but a linen left sleeve still requires a linen right sleeve. Duplicate IDs, repeated slots and infeasible constraints all give `none`.

Use `AssetPlan.requestCost` to check several requests together. Cotton keeps the total at four. Wool raises it to six. The two different fabrics conflict because the sleeves must match. The same check accepts directed `Requirement.between` rules. Duplicate catalog IDs, repeated slots and invalid slot references give `none`. See {ref "modeling-explain-the-cost-of-combined-requests"}[request costs] for the meaning of each result.

Use `AssetPlan.classifyMinimum` to check whether the entire list of asset IDs is fixed at minimum cost. The example returns two lists of slot bindings, one for linen and one for cotton. Wool meets the budget but costs more. A unique minimum gives `some (.unique bindings)`. Infeasible constraints give `some .impossible`, while duplicate catalog IDs or repeated slots give `none`.

Use `AssetPlan.assembliesById` when you need the other slots too. Each entry holds the requested ID, one complete assembly and its cost. The search keeps the first minimum for each ID in candidate order. `assembliesById_sound` proves that the requested slot resolves to that ID and every other binding resolves to its selected asset. `assembliesById_costs` proves that dropping the assemblies gives exactly the list from `minimumById`.

For other assignments, `Assignment.minimumByKey` groups candidates at a zero-based row by a key you supply. It runs one constrained search per distinct key, keeping the original count rules, limits and final predicate. `mem_minimumByKey` and `AssetPlan.minimumById_spec` prove that each reported cost is attainable and minimal for its key. Use `Assignment.solutionsByKey` to keep the full selection for each key.

## Isolate conflicting budgets
%%%
tag := "assets-isolate-conflicting-budgets"
%%%

In the example, every pair of the memory, voice and delay limits admits a variant. All three together exclude every variant. The storage limit permits all four, so it drops out of the conflict.

Pass labels and a function from labels to limits to `Assignment.diagnoseLimits`. A successful result gives one feasible assignment. Use `minimizeWithin` to optimize it. The diagnostic keeps compatibility, required counts and the final predicate fixed throughout the search.

- `.impossible` means the fixed rules fail even with no limits.
- `.conflict core` gives a nonempty sublist of the labels that fails on its own. Every proper sublist of that core is feasible. Label order can change which conflict appears. Other limits outside the core may still conflict.

`AssetPlan.diagnoseLimits` checks duplicate catalog IDs and duplicate slots before searching. On success it returns an assembled asset. Both `diagnoseLimits_spec` theorems prove the conflict and feasibility guarantees. Isolating a conflict can require one additional search per label.

See the example in {ref "assets-keep-several-budgets-while-minimizing-delay"}[Keep several budgets while minimizing delay].

## Price the smallest budget increases
%%%
tag := "assets-price-the-smallest-budget-increases"
%%%

Keep the voice and storage limits fixed. Raising the memory limit from six to eight costs two units. Allowing a third tick of delay costs three. The first call selects the faster variant and reports a memory increase of two. Fixing memory as well leaves only the delay increase.

Pass the fixed labels first, followed by the flexible labels. `Assignment.repairLimitsWith` returns the selection, the positive increases in flexible label order and their total price. `AssetPlan.repairLimitsWith` returns the assembled parts with the same report. For a unit price, pass `fun label => .linear (price label)`. An increase is the amount to add to a cap. A free increase still appears in the report. Repeated flexible labels incur repeated charges.

`Limit.excess_le_iff` proves that each increase is the smallest one that admits the selected combination. `Assignment.repairLimitsWith_spec` and `AssetPlan.repairLimitsWith_spec` prove that no other eligible selection and sufficient increases cost less. The result minimizes total price. Depending on the prices, several small increases can cost less than changing a single cap. For a combined objective, add `Objective.overagesWith` to another cost with `Objective.add`.

See the example in {ref "assets-keep-several-budgets-while-minimizing-delay"}[Keep several budgets while minimizing delay].

## Charge for blocks and tiers
%%%
tag := "assets-charge-for-blocks-and-tiers"
%%%

The last example changes the optimal choice. Memory costs one setup unit plus five units for each started block of four. Increasing memory by two costs six. The first extra tick costs three, so the solver now chooses the delay increase.

Use `repairLimitsWith` on an assignment or asset plan to supply a `Charge` per label. The report still lists the minimum extra quantities needed. A block charge rounds the bill up without rounding the reported quantity.

- `Charge.fixed fee` charges once for a positive quantity.
- `Charge.linear price` multiplies the quantity by the unit price.
- `Charge.blocks width price` charges for each started block. The width must be positive.
- `Charge.tiered [(2,3),(4,1)] 5` charges three each for the first two units, one each for the next four and five each thereafter. Tier widths count units within that tier.
- `Charge.add` combines two charges on the same quantity.

Custom charges must prove zero cost at zero and a nondecreasing total cost. Unit prices can fall between tiers. A discount that lowers the total bill when quantity increases violates the assumption behind `repairLimitsWith_spec`.

See the example in {ref "assets-keep-several-budgets-while-minimizing-delay"}[Keep several budgets while minimizing delay].

# Identify conflicting asset rules
%%%
tag := "assets-identify-conflicting-asset-rules"
%%%

A costume has two ribbons. The left ribbon must be blue, the right ribbon must be red, and the two ribbons must match. Each pair of requirements works. All three together fail. A fourth request for silk has no bearing on the conflict.

Import `Gamelib.Presentation.Selection.Preferences`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.IdentifyConflictingAssetRules
open Gamelib

inductive Request where
  | blueLeft | redRight | matchColors | silkLeft
  deriving DecidableEq

abbrev Ribbon := Visual Unit String RGB
def blue : RGB := ⟨24,60,150⟩
def red : RGB := ⟨190,30,20⟩
def ribbons : AssetPlan String String Ribbon where
  catalog := [⟨"sky","",⟨(),"silk",blue⟩⟩,⟨"rose","",⟨(),"silk",red⟩⟩]
  eligible := fun _ _ => true

def rule : Request → AssetPlan.Requirement String String Ribbon
  | .blueLeft => .atSlot "left" (VisualRule.accepts (.color blue))
  | .redRight => .atSlot "right" (VisualRule.accepts (.color red))
  | .matchColors => .between "right" "left" (VisualRelation.accepts (.same .color))
  | .silkLeft => .atSlot "left" (VisualRule.accepts (.material "silk"))

private def checkResult1 : Bool :=
  match ribbons.diagnose rule ["left","right"]
      [.blueLeft,.silkLeft,.redRight,.matchColors] with
    | .conflict core => core == [.blueLeft,.redRight,.matchColors]
    | _ => false
#guard checkResult1

#guard (ribbons.constrain rule [.redRight,.matchColors]).viableIds
  ["left","right"] "left" == some ["rose"]

def penalty : Request → Nat
  | .blueLeft => 2
  | .redRight => 7
  | _ => 1

private def checkResult2 : Bool :=
  match ribbons.repair rule penalty ["left","right"]
      [.matchColors] [.blueLeft,.redRight,.silkLeft] with
    | some (bs,unmet,total) =>
      bs.map (fun b => b.2.id) == ["rose","rose"] &&
      unmet == [.blueLeft] && total == 2
    | none => false
#guard checkResult2
end AssetsExamples.IdentifyConflictingAssetRules
```

Use `AssetPlan.diagnose` to keep every slot and base condition fixed. It checks duplicate catalog IDs, duplicate slots, then the first request with an unknown slot or a relation from a slot to itself. A valid request list yields a selection, an impossible base plan or a conflict among the requests.

`diagnose_sound` proves that every proper sublist of the reported conflict works. Other conflicts can remain in the full list. Request order can change which conflict appears. The search can try one additional selection per request.

Use `constrain` to pass a revised plan to selection or assembly. It assumes the same slot names you validated with `diagnose`. An absent slot never triggers its predicate.

Use `repair` when some requests can yield. The example requires matching colors. Giving up blue costs 2 and giving up red costs 7, so both slots get the red ribbon. `repair_spec` proves that the selection meets every hard requirement and minimizes the total penalty across all such selections.

The result lists unmet preferences in input order. Repeated preferences count separately, including entries with zero cost. Ties favor satisfying earlier preferences. Invalid slot references, duplicate identifiers or infeasible hard requirements yield `none`. Use `diagnose` to check the hard requirements and `Requirement.valid` to check each preference.

`Preference.minimize` also works with a custom solver. Each search step first tries all remaining preferences together. If that fails, the solver checks each preference against the current requirements. It adds the cost of every impossible preference once per occurrence and branches on the first remaining choice. It skips relaxing that choice when the penalty alone would meet or exceed the cost of keeping it. The worst case takes exponentially many solver calls. To use `minimize_spec`, prove `Preference.SolverSpec` for the supplied solver, base condition and request predicate.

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
