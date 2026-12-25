import VersoManual
import Gamelib.Presentation.Hierarchy.Audit
import Gamelib.Presentation.Hierarchy.Bindings
import Gamelib.Presentation.Hierarchy.Changes
import Gamelib.Presentation.Hierarchy.Diagnosis
import Gamelib.Presentation.Hierarchy.EditCost
import Gamelib.Presentation.Hierarchy.Groups
import Gamelib.Presentation.Hierarchy.Optimization
import Gamelib.Presentation.Hierarchy.Paths
import Gamelib.Presentation.Hierarchy.Rebuild
import Gamelib.Presentation.Hierarchy.Repair
import Gamelib.Presentation.RGB
import Gamelib.Verification.Assignment.Shared

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Nested assets and revisions" =>
%%%
tag := "assets-nested-assets-and-revisions"
%%%

# Assemble nested assets
%%%
tag := "assets-assemble-nested-assets"
%%%

Two lamps use the same frame asset. The left lamp has a blue lens and the right one has an amber lens. Each instance has its own children because the mounting path identifies the instance.

Import `Gamelib.Presentation.Hierarchy.Optimization`, `Gamelib.Verification.Assignment.Shared`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.AssembleNestedAssets
open Gamelib

inductive Slot where
  | left | right | lens
  deriving DecidableEq
open Slot

abbrev Model := Visual String Unit RGB
abbrev Rule := VisualRule String String Unit RGB
def blue : RGB := ⟨0,90,255⟩
def amber : RGB := ⟨255,150,10⟩
def stock : List (Asset String Model) :=
  [⟨"stand","",⟨"base",(),amber⟩⟩,⟨"frame","",⟨"lamp",(),amber⟩⟩,
   ⟨"cool","",⟨"glass",(),blue⟩⟩,⟨"warm","",⟨"glass",(),amber⟩⟩]

def rules : List Slot → List Rule
  | [] => [.id "stand"]
  | [left,lens] => [.geometry "glass",.color blue]
  | [right,lens] => [.geometry "glass",.color amber]
  | _ => [.id "frame"]

def plan := AssetPlan.ofRules stock VisualRule.accepts VisualRelation.accepts rules
  (fun p q => if p == [left] && q == [right] then [.same .id] else [])

def paths := [[],[left],[right],[left,lens],[right,lens]]
private def checkResult1 : Bool :=
  match plan.assembleTree paths with
    | .built parts =>
      (plan.auditTree paths parts.reverse).isEmpty &&
      (parts.source [left,lens]).map Asset.id == some "cool" &&
      (parts.source [right,lens]).map Asset.id == some "warm"
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match plan.assembleTree [[],[left,lens]] with
    | .missingPath [left] => true
    | _ => false
#guard checkResult2

abbrev Binding := List Slot × Asset String Model

def options := {plan with catalog := stock ++ [(⟨"compact","",⟨"glass",(),blue⟩⟩ : Asset String Model)]}
def memory : Assignment.Objective Binding :=
  .shared (fun b => [b.2.id]) (fun id => if id == "cool" then 4 else 1)
def qualityLoss : Assignment.Objective Binding :=
  .additive fun b => if b.2.id == "compact" then 1 else 0

def build (budget : Nat) := options.minimizeTree paths qualityLoss [] [⟨memory,budget⟩]

#guard (build 7).map Prod.snd == some 0
private def checkResult3 : Bool :=
  (build 4).any fun (parts,loss) =>
    loss == 1 && (parts.source [left,lens]).map Asset.id == some "compact" &&
      (options.auditTree paths parts).isEmpty
#guard checkResult3
#guard (build 3).isNone

def singleLamp := AssetPlan.completePaths [[left,lens]]
def layouts := AssetPlan.pathLayouts [[left,lens]] [[right,lens]]
#guard layouts == [[[],[left],[left,lens],[right],[right,lens]],singleLamp]
def chooseLayout (budget : Nat) :=
  options.minimizeTrees layouts qualityLoss [] [⟨memory,budget⟩]

#guard (chooseLayout 7).map Prod.fst == layouts.head?
private def checkResult4 : Bool :=
  (chooseLayout 6).any fun (ps,parts,loss) =>
    ps == singleLamp && loss == 0 && (options.auditTree ps parts).isEmpty
#guard checkResult4
#guard (chooseLayout 2).isNone

def noAmberLens := {options with catalog := options.catalog.filter (·.id != "warm")}
def inStock := noAmberLens.feasibleLayouts [[left,lens]] [[right,lens]]
#guard inStock == [singleLamp]
#guard (noAmberLens.minimizeTrees inStock qualityLoss).map Prod.fst == some singleLamp
end AssetsExamples.AssembleNestedAssets
```

Include the root `[]` and every intermediate path exactly once. Paths can appear in any order. The search checks for a missing root first, then missing parents in input order, duplicate catalog IDs and duplicate paths. A `.conflict` lists incompatible selection requirements. That sublist can omit parents because it describes a conflict among choices.

`assembleTree_iff` proves that a tree exists exactly when the paths are complete, both sets of identifiers are unique and the selection is feasible. `assembleTree_sound` proves structural validity, preservation of the path list and recovery of every chosen source asset. Use `parts.source path` to retrieve the original ID and payload. In the underlying assembly the instance ID is the full path and the content is the original asset. For example, `Assembly.resolve parts [] [left]` returns the left instance.

# Select catalog parts with relative mount rules
%%%
tag := "assets-select-catalog-parts-with-relative-mount-rules"
%%%

Both hands use the same lantern model. Each instance needs a blue pane. The catalog offers a cheaper amber pane, so cost alone would choose the wrong color.

Import `Gamelib.Presentation.Hierarchy.Groups`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.SelectCatalogPartsWithRelativeMountRules
open Gamelib

abbrev Look := Visual String String RGB
abbrev RuleForPart := VisualRule String String String RGB
def blue : RGB := ⟨0,100,220⟩
def amber : RGB := ⟨230,160,50⟩

def plan : AssetPlan String (List String) Look where
  catalog := [
    ⟨"courier","",⟨"body","cloth",blue⟩⟩,
    ⟨"lamp","",⟨"lantern","brass",amber⟩⟩,
    ⟨"warm","",⟨"pane","glass",amber⟩⟩,
    ⟨"cool","",⟨"pane","glass",blue⟩⟩]
  eligible path a := a.content.geometry == match path.length with
    | 0 => "body"
    | 1 => "lantern"
    | _ => "pane"

def lamps : MountGroup (List String) String RuleForPart where
  quota := {
    paths := [⟨[],["left"]⟩,⟨[],["right"]⟩]
    rules := [.geometry "lantern"]
    count := ⟨1,1,by decide⟩
    unit := .asset }
  each := [⟨[],[.id "lamp",.material "brass"],none⟩,
           ⟨["window"],[.color blue],some []⟩]

def paths := [[],["left"],["right"],["left","window"],["right","window"]]
def price : Assignment.Objective (List String × Asset String Look) :=
  .additive fun b => if b.2.id == "cool" then 2 else 1

def missingPane := paths.erase ["right","window"]
#guard (plan.screenLayout VisualRule.accepts [lamps] missingPane).candidates ["right"] |>.isEmpty
#guard (plan.minimizeTree paths price).map Prod.snd == some 5
private def checkResult1 : Bool :=
  (plan.minimizeGroupedTree VisualRule.accepts [lamps] paths price).any fun (parts,total) =>
    total == 7 && (parts.auditSourceGroups VisualRule.accepts [lamps]).isEmpty &&
      (parts.source ["left","window"]).map Asset.id == some "cool" &&
      (parts.source ["right","window"]).map Asset.id == some "cool"
#guard checkResult1
end AssetsExamples.SelectCatalogPartsWithRelativeMountRules
```

Use `[]` for the root instance. In `Hierarchy.acceptsGroups`, rules inspect the source asset, so `.id "lamp"` refers to the catalog ID. The quota counts distinct source IDs with `.asset` and distinct matching paths with `.path`. A path is a pair of a root and a relative path. For example, `⟨[],["left","window"]⟩` and `⟨["left"],["window"]⟩` count as two paths and one asset when both resolve to the same pane. Repeating either pair adds nothing. Both choices check the details at every matched position. Here the layout and eligibility rules require both hands to carry lanterns. The quota alone would also allow a single lantern.

`minimizeGroupedTree` first checks the layout. A missing window or a child attached to a pane excludes the lantern at that position. Other assets can still fill the position if their own rules allow it. The solver checks brass when it considers a lantern and checks blue when it pairs the lantern with a pane. During search, `groupLimits` applies a distinct-key limit for each quota. The solver checks the full group again on the finished assembly. `minimizeGroupedTree_spec` proves minimum cost against the original plan with all group rules and any extra `accept` predicate.

For a fixed layout, use `plan.screenLayout VisualRule.accepts [lamps] paths` with `rebuildWithin`. For multiple layouts, use `plan.screenGroups VisualRule.accepts [lamps]` with `minimizeTrees` or `rebuildLayouts`. A missing path in one layout may exist in another. In both cases add `AssetPlan.groupLimits VisualRule.accepts [lamps]` to `limits` for early quota checks and pass `AssetPlan.Hierarchy.acceptsGroups VisualRule.accepts [lamps]` as `accept`. Screening alone skips the final group check.

To diagnose a supplied hierarchy, use `auditSourceGroups` for group failures and `auditTree` for catalog and layout consistency. Failure IDs in the group report are instance paths.

For other assembly types, `Assembly.auditGroupsBy` takes a key function on instance IDs. Only distinct-asset counts use that key. `auditGroupsBy_iff` characterizes a clean report and `auditGroupsBy_resolves` proves detail resolution for each match.

# Check a nested rule across alternative layouts
%%%
tag := "assets-audit-tree-rule"
%%%

A courier carries a lantern. The full layout mounts a lens under the lantern. A compact layout omits it. A palette rule excludes amber lenses, but the compact layout still fails the requirement that a blue lens be present.

Import `Gamelib.Presentation.Hierarchy.Diagnosis`.

```lean
namespace AssetsExamples.AuditTreeRule
open Gamelib

def plan : AssetPlan String (List String) String where
  catalog := [⟨"courier","","body"⟩,⟨"lantern","","lamp"⟩,
              ⟨"glass","","blue"⟩,⟨"resin","","amber"⟩]
  eligible path a := match path with
    | [] => a.id == "courier"
    | ["hand"] => a.id == "lantern"
    | ["hand","lens"] => a.id == "glass" || a.id == "resin"
    | _ => false

def compact := [[],["hand"]]
def full := compact ++ [["hand","lens"]]
def color (name : String) (a : Asset String String) := a.content == name
def palette (_ : Unit) : AssetPlan.TreeRules String String String String where
  counts := [⟨fun b => color "amber" b.2,⟨0,0,by decide⟩⟩]

def hasBlue (h : AssetPlan.Hierarchy String String String) :=
  (h.source ["hand","lens"]).any (color "blue")

def audit (layouts : List (List (List String))) :=
  plan.auditTreeRule color palette [()] layouts hasBlue

private def examples : Bool :=
  match audit [compact,full], audit [full], audit [compact] with
  | .mixed pass fail, .always _, .never _ =>
    pass.paths == full && fail.paths == compact &&
    (pass.parts.source ["hand","lens"]).map Asset.id == some "glass" &&
    (fail.parts.source ["hand","lens"]).isNone
  | _, _, _ => false
#guard examples

inductive Requirement where
  | lens | noAmber | lamp | blueGlass | noLens
  deriving DecidableEq

def requirements : Requirement → AssetPlan.TreeRules String String String String
  | .lens => { counts := [⟨fun b => b.1 == ["hand","lens"],⟨1,1,by decide⟩⟩] }
  | .noAmber => palette ()
  | .noLens => { counts := [⟨fun b => b.1 == ["hand","lens"],⟨0,0,by decide⟩⟩] }
  | .blueGlass => { counts := [⟨fun b => b.2.id == "glass",⟨1,1,by decide⟩⟩] }
  | .lamp => { counts := [⟨fun b => b.2.id == "lantern",⟨1,1,by decide⟩⟩] }

#guard !AssetPlan.validLayout [["hand"]]
#guard (plan.findTree? color requirements [.lamp] [[["hand"]],compact,full]).any fun x =>
  x.paths == compact &&
    AssetPlan.TreeRules.missed color requirements [.lens,.lamp,.blueGlass,.lens] x.parts ==
      [.lens,.blueGlass,.lens]
#guard (plan.findTree? color requirements [.blueGlass] [compact,full]).map (·.paths) == some full

def explain (labels : List Requirement) :=
  plan.explainTreeRule color requirements labels [compact,full] hasBlue

#guard explain [.lens,.lamp,.noAmber] == some (true,[.lens,.noAmber])
#guard explain [.lens] == none
#guard explain [.noAmber] == none

def counterexample (labels : List Requirement) :=
  match plan.auditTreeRule color requirements labels [compact,full] hasBlue with
  | .mixed _ fail => some fail
  | _ => none

#guard (counterexample [.lens]).any fun x =>
  (x.parts.source ["hand","lens"]).any (color "amber")
#guard (counterexample [.noAmber]).any fun x => x.paths == compact

def labels : List Requirement := [.blueGlass,.lens,.noAmber,.lamp]
def price : Requirement → Nat
  | .blueGlass => 5
  | _ => 1

#guard plan.minimumTreeExplanation color requirements labels [compact,full] hasBlue ==
  some (true,[.blueGlass])
#guard plan.minimumTreeExplanation color requirements labels [compact,full] hasBlue price ==
  some (true,[.lens,.noAmber])

def compactOnly (p : AssetPlan.Hierarchy String String String) :=
  (p.source ["hand","lens"]).isNone

def hasLens (p : AssetPlan.Hierarchy String String String) := !compactOnly p
def allowed (p : AssetPlan.Hierarchy String String String) := compactOnly p || hasBlue p
def changeCost (l : Requirement) := if l == .noLens then 1 else 2
def choose (keep : List (AssetPlan.Hierarchy String String String → Bool)) :=
  plan.enforceTreeRule color requirements [.lamp] [.noLens,.noAmber] [compact,full]
    allowed changeCost (keep := keep)

#guard choose [] == some [.noLens]
#guard choose [compactOnly,hasLens] == some [.noAmber]
#guard plan.enforceTreeRule color requirements [.lamp] labels [compact,full] hasBlue price ==
  some [.lens,.noAmber]
#guard plan.enforceTreeRule color requirements [.lamp] labels [compact,full] hasBlue price
  (keep := [compactOnly]) == none

inductive Model where
  | compact | full | anyModel
  deriving DecidableEq

def protect : Model → AssetPlan.Hierarchy String String String → Bool
  | .compact => compactOnly
  | .full => hasLens
  | .anyModel => fun _ => true

def diagnose (options : List Requirement) (models : List Model) :=
  plan.diagnoseEnforcement color requirements [.lamp] options [compact,full] allowed protect models

private def diagnosisExamples : Bool :=
  let both := [Model.compact,.anyModel,.full]
  match diagnose [.noLens,.blueGlass] both, diagnose [.lens] [], diagnose [.noAmber] both with
  | .conflict core, .insufficient passing, .enforced added =>
    core == [.compact,.full] && allowed passing.parts && added == [.noAmber]
  | _, _, _ => false
#guard diagnosisExamples
def previews (added : List Requirement) :=
  plan.treeCaseExamples color requirements ([.lamp] ++ added) [compact,full]
    protect [.compact,.full]

def previewPaths (added : List Requirement) :=
  (previews added).map fun rows => rows.map fun (key,x) => (key,x.map AssetPlan.TreeExample.paths)

#guard (choose [compactOnly,hasLens] >>= previewPaths) ==
  some [(.compact,some compact),(.full,some full)]
#guard previewPaths [.noLens] == some [(.compact,some compact),(.full,none)]
#guard (previews [.noAmber]).any fun rows =>
  rows.any fun (key,x) => key == .full && x.any fun y =>
    (y.parts.source ["hand","lens"]).map Asset.id == some "glass"
def compareModels (old new : List Requirement) :=
  plan.compareTreeRules color requirements old new [compact,full]

#guard (compareModels [.noLens] [.blueGlass]).any fun change =>
  change.lost.any (fun row => row.1.paths == compact && row.2 == [.blueGlass]) &&
  change.gained.any (fun row => hasBlue row.1.parts && row.2 == [.noLens])

#guard (compareModels [.blueGlass] [.lens,.noAmber]).any fun change =>
  change.lost.isNone && change.gained.isNone
end AssetsExamples.AuditTreeRule
```

Use {name Gamelib.AssetPlan.findTree?}`AssetPlan.findTree?` when you need one assembly. It skips the layout missing its root and picks the compact model for the lamp. Requiring blue glass forces the full model. {name Gamelib.AssetPlan.findTree?_spec}`AssetPlan.findTree?_spec` proves that no earlier layout admits a solution. A result of `none` rules out every admitted assembly. It gives no reason for failure.

{name Gamelib.AssetPlan.auditTreeRule}`AssetPlan.auditTreeRule` checks duplicate catalog IDs first. It then rejects the first layout with a missing root, missing parent or duplicate path. Each witness includes its layout and mounted instances. Use the optional final predicate to restrict admission independently of the rule under test.

{name Gamelib.AssetPlan.auditTreeRule_spec}`AssetPlan.auditTreeRule_spec` covers all admitted bindings across the supplied layouts, including group, count and budget restrictions. Both uniform verdicts require a witness. An empty list of layouts yields `.infeasible` for a valid catalog. To investigate a single infeasible layout, {ref "assets-isolate-conflicting-assembly-rules"}[check its labeled rules].

# Explain a uniform verdict
%%%
tag := "assets-explain-tree-rule"
%%%

In the {ref "assets-audit-tree-rule"}[courier example], the lantern requirement adds nothing because both layouts already include the lantern. Requiring a lens and excluding amber together guarantee blue. Removing the color restriction allows an amber lens. Removing the lens requirement allows the compact layout.

{name Gamelib.AssetPlan.explainTreeRule}`AssetPlan.explainTreeRule` returns the verdict and one sufficient sublist of labels. An empty sublist means the fixed assumptions alone determine the verdict. A result of `none` means there is no uniform verdict. Use `auditTreeRule` to distinguish mixed outcomes, infeasibility and input errors.

{name Gamelib.AssetPlan.explainTreeRule_spec}`AssetPlan.explainTreeRule_spec` proves that every proper sublist of the explanation admits an opposite example. Run the audit on that shorter list to retrieve both examples. Label order can affect which explanation survives. Another explanation may use fewer labels.

# Choose the cheapest explanation
%%%
tag := "assets-minimum-tree-explanation"
%%%

In the {ref "assets-audit-tree-rule"}[courier example], requiring the glass asset alone guarantees a blue lens. Assigning that label a cost of five makes the two general rules cheaper. Requiring a lens and excluding amber costs two.

{name Gamelib.AssetPlan.minimumTreeExplanation}`AssetPlan.minimumTreeExplanation` chooses the fewest labels by default. Supply a natural number cost per label to minimize their sum first. Equal costs favor fewer labels. Remaining ties favor skipping the earliest differing input label. The result preserves input order.

{name Gamelib.AssetPlan.minimumTreeExplanation_spec}`AssetPlan.minimumTreeExplanation_spec` compares the result with every sufficient sublist of the original labels. The search discards a branch when even keeping all remaining labels admits a counterexample. It can still take exponential time. Use {ref "assets-explain-tree-rule"}[deletion] when any irreducible explanation will do.

# Add rules while preserving loadout choices
%%%
tag := "assets-enforce-tree-rule"
%%%

In the {ref "assets-audit-tree-rule"}[courier example], the artist allows a missing lens or a blue one. Omitting the lens costs one unit and removes the full layout. Excluding amber costs two units and preserves both layouts. Passing `[compactOnly,hasLens]` as `keep` selects the second change. Requiring a blue lens on every model while preserving a model without a lens has no solution.

{name Gamelib.AssetPlan.enforceTreeRule}`AssetPlan.enforceTreeRule` keeps the required labels and returns only the additions. Each protected predicate must hold for at least one surviving assembly. Different assemblies can satisfy different predicates. At least one assembly must survive even with an empty protection list. The optional admission predicate restricts the entire search.

{name Gamelib.AssetPlan.enforceTreeRule_spec}`AssetPlan.enforceTreeRule_spec` proves that the result minimizes added cost, then the number of additions. Omitting costs selects the fewest additions. A result of `some []` means the required labels already suffice. For a valid catalog and layouts, `none` rules out every candidate sublist. Invalid inputs also return `none`. Use `auditTreeRule` to check for duplicate IDs or malformed layouts. The search can take exponential time in the number of candidates.

# Compare all permitted assemblies before and after a change
%%%
tag := "assets-compare-tree-rules"
%%%

In the {ref "assets-audit-tree-rule"}[courier example], replacing the ban on lenses with a blue glass requirement removes the compact model and admits a full model. Replacing the glass requirement with a lens requirement and a ban on amber preserves every assembly in this catalog.

Use {name Gamelib.AssetPlan.compareTreeRules}`AssetPlan.compareTreeRules` with the old and new label lists. Keep the catalog, label definitions, layouts and optional admission check fixed. Duplicate catalog IDs or an invalid layout give an outer `none`. Otherwise, inspect `lost` for one assembly that only the old rules admit and `gained` for one that only the new rules admit. Each example lists all labels that reject it on the other side, including duplicates in input order.

{name Gamelib.AssetPlan.compareTreeRules_spec}`AssetPlan.compareTreeRules_spec` proves that an empty `lost` field guarantees every previously allowed assembly still works. If both fields are empty, the two lists admit the same assemblies. Both sets can be empty. Use {ref "assets-audit-tree-rule"}[a rule audit] to verify that a model exists.

The search skips a direction when the other list only uses labels already required on this side. For each layout, it also skips the search if the only new restrictions are counts that {ref "assets-select-assets-under-a-shared-quota"}[follow from candidate rows and existing counts]. Otherwise it can visit every eligible assembly to rule out a difference.

# Preview each loadout after a rule change
%%%
tag := "assets-tree-case-examples"
%%%

Pass the required labels and the proposed additions together to {name Gamelib.AssetPlan.treeCaseExamples}`AssetPlan.treeCaseExamples`. In the {ref "assets-audit-tree-rule"}[courier example], excluding amber leaves a compact model and a full model with the glass lens. Removing all lenses leaves the compact preview intact and gives `none` for the full model.

You get one row per case in input order, including repeated cases. Each search stops at the first layout with a matching assembly. Two cases can use the same assembly. The outer result is `none` for duplicate catalog IDs or any invalid layout. With valid inputs, an empty case list gives `some []` even when no assembly exists.

{name Gamelib.AssetPlan.treeCaseExamples_spec}`AssetPlan.treeCaseExamples_spec` proves that each preview meets its case, all labels and the admission check. A missing preview rules out a match across all supplied layouts. Use {ref "assets-audit-tree-rule"}[a rule audit] to check whether every assembly passes.

# Diagnose a failed rule change
%%%
tag := "assets-diagnose-enforcement"
%%%

In the {ref "assets-audit-tree-rule"}[courier example], removing every lens saves the compact model. Requiring blue glass saves the full model. Neither change keeps both models, and combining them leaves no model. The conflict names the compact and full models. It drops the redundant request for any model. Adding the option to exclude amber solves the conflict.

{name Gamelib.AssetPlan.diagnoseEnforcement}`AssetPlan.diagnoseEnforcement` reports duplicate IDs or an invalid layout before searching. With valid inputs, `.infeasible` means no assembly meets the fixed requirements. A `.noPassing` result includes a failing assembly and means every eligible assembly fails. An `.insufficient` result includes a passing assembly, but no candidate subset can enforce the rule even without protected cases.

{name Gamelib.AssetPlan.diagnoseEnforcement_spec}`AssetPlan.diagnoseEnforcement_spec` proves that a reported conflict has no solution on its own and every proper sublist has a solution. Another conflict can survive outside that sublist. On success, `.enforced` returns the same additions as {ref "assets-enforce-tree-rule"}[the minimum-cost search].

# Isolate conflicting assembly rules
%%%
tag := "assets-isolate-conflicting-assembly-rules"
%%%

Two lights share a memory budget. The left light must be blue, at least one must be amber, and the budget covers only one distinct color. Any two of these requirements can hold together.

Import `Gamelib.Presentation.Hierarchy.Repair`.

```lean
namespace AssetsExamples.IsolateConflictingAssemblyRules
open Gamelib

inductive Request where
  | leftBlue | amber | memory | bothLights
  deriving DecidableEq
open Request

def plan : AssetPlan String (List Nat) Unit where
  catalog := [⟨"base","",()⟩,⟨"blue","",()⟩,⟨"amber","",()⟩]
  eligible p a := p.isEmpty == (a.id == "base")

def rules : Request → AssetPlan.TreeRules String Nat Unit String
  | leftBlue => { groups := [{
      quota := { paths := [⟨[],[0]⟩], rules := ["blue"], count := ⟨1,1,by decide⟩ }
      each := [] }] }
  | amber => { counts := [⟨fun b => b.2.id == "amber",⟨1,2,by decide⟩⟩] }
  | memory => { limits := [⟨.shared (fun b => [b.2.id]) (fun _ => 1),2⟩] }
  | bothLights => { counts := [⟨fun b => !b.1.isEmpty,⟨2,2,by decide⟩⟩] }

def check (color : String) (a : Asset String Unit) := a.id == color
def paths := [[],[0],[1]]
private def checkResult1 : Bool :=
  match plan.diagnoseTree check paths rules [bothLights,leftBlue,amber,memory] with
    | .conflict labels => labels == [leftBlue,amber,memory]
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match plan.diagnoseTree check paths rules [leftBlue,amber] with
    | .built parts => (parts.source [1]).map Asset.id == some "amber"
    | _ => false
#guard checkResult2

def penalty : Request → Nat
  | leftBlue => 5
  | amber => 2
  | _ => 1

private def checkResult3 : Bool :=
  (plan.repairTree check paths rules penalty [memory] [leftBlue,amber]).any
    fun (parts,missed,total) =>
      missed == [amber] && total == 2 &&
      (parts.source [0]).map Asset.id == some "blue" &&
      (parts.source [1]).map Asset.id == some "blue"
#guard checkResult3

def old := (plan.repairTree check paths rules penalty [memory,amber] []).map Prod.fst
private def checkResult4 : Bool :=
  old.any fun parts =>
    (plan.repairRebuild check [[[],[0]],paths] rules (fun _ => 1) [memory]
      [leftBlue,amber] parts (fun _ => 3) (fun _ => 1)).any fun (edit,missed,total) =>
        missed == [leftBlue] && total == 1 && edit.paths == paths &&
        edit.changed.isEmpty && edit.removed.isEmpty && edit.total == 0
#guard checkResult4
end AssetsExamples.IsolateConflictingAssemblyRules
```

The base consumes one of the two memory units. Sharing a color costs one more unit. The two different colors required together cost two more. The layout already requires both lights, so the solver drops `bothLights` from the conflict.

Each label can bundle several groups, counts and limits. `diagnoseTree` holds the catalog, layout, eligibility, relations and optional `accept` predicate fixed. It reports missing parents or a missing root before duplicate catalog IDs and duplicate paths. For valid inputs, `.built` gives a feasible assembly and `.impossible` means the fixed constraints fail even without labels.

`diagnoseTree_spec` proves that the reported conflict fails on its own and every proper sublist succeeds. Input order can change which conflict the solver reports. Other conflicts may contain fewer labels or persist after a label is removed from the full request.

# Minimize penalties for unmet assembly rules
%%%
tag := "assets-minimize-penalties-for-unmet-assembly-rules"
%%%

In the {ref "assets-isolate-conflicting-assembly-rules"}[two-light example], `repairTree` keeps the memory budget fixed. Two blue lights miss the amber preference at a cost of 2. Two amber lights miss the left blue preference at a cost of 5. The solver returns the two blue lights, the list `[amber]` and the penalty `2`.

Pass required labels first, then preferences. The optional `accept` predicate always applies. A preference incurs its cost once per occurrence if any rule in its bundle fails. The returned list preserves input order, duplicates and missed preferences with zero cost. To charge once for each label, supply unique preferences.

`repairTree_spec` proves that no feasible assembly has a lower penalty. A tie can yield multiple optimal assemblies. If the result is `none`, run `diagnoseTree` with the required labels and the same final predicate to check the layout, catalog and required rules.

`TreeRules.accepts` evaluates one bundle on an assembly. {name Gamelib.AssetPlan.TreeRules.missed}`TreeRules.missed` checks a list of labels against the same parts and returns each failed occurrence in input order. An empty result covers only those labels. Use `auditTree` to check the assembly itself.

`Hierarchy.bindings` reads its path and source pairs in storage order. Generated assemblies follow the supplied path order. For imported assemblies, check that order before applying an order-sensitive limit.

# Break preference ties across layouts
%%%
tag := "assets-break-preference-ties-across-layouts"
%%%

The {ref "assets-isolate-conflicting-assembly-rules"}[two-light example] starts the rebuild with two amber lights. Both color preferences now have weight 1. Keeping both lights, removing one or switching both to blue each misses one preference. Keeping both amber lights costs nothing to edit, so the solver keeps them.

Use `repairLayouts` with a secondary `Assignment.Objective` such as memory use. The solver finds the lowest penalty for each feasible layout. It revisits all layouts tied for the lowest penalty and considers every way to attain that penalty, including different sets of missed labels. Ties on both scores favor the first layout. `LayoutRepair.penalty` records the preference cost and `LayoutRepair.score` records the secondary cost.

Use `repairRebuild` to minimize edit cost after preference cost. Supply separate prices for changing or adding a path and for removing one. The result contains a `RebuildResult`, the missed labels and the preference penalty. `RebuildResult.total` covers edits alone. A cheaper edit cannot justify a higher preference penalty. Use a single layout in the list to keep the paths fixed.

`repairLayouts_spec` and `repairRebuild_spec` prove both minima. Both solvers skip invalid or infeasible target layouts and return `none` if none qualify. `repairRebuild` also returns `none` if the old assembly has structural errors. Inspect those with `Assembly.issues`.

# Optimize nested assets under a budget
%%%
tag := "assets-optimize-nested-assets-under-a-budget"
%%%

The lamp example adds a compact blue lens. The stand, shared frame and amber lens each cost one memory unit. The original blue lens costs four more. A budget of seven preserves full quality. At four units the solver switches to the compact lens. The shared frame costs one unit even though the design mounts it twice.

`AssetPlan.minimizeTree` takes the paths and a cost objective. Optional arguments supply count rules, hard limits and a final check on the assembled hierarchy. The root participates in the selection. Count rules and additive costs apply per path, including repeated uses of an asset. Use `Objective.shared` to charge once per source ID. The returned number is the objective score, which measures quality loss in this example.

`minimizeTree_spec` proves that a solution meets the constraints and has minimum cost. With unique catalog IDs and complete, unique paths, `none` rules out every selection satisfying the checks. `minimizeTree_audit` proves that the result passes `auditTree`. `Hierarchy.ofBindings` builds instances from supplied bindings without validating them.

See the example in {ref "assets-assemble-nested-assets"}[Assemble nested assets].

# Choose optional branches
%%%
tag := "assets-choose-optional-branches"
%%%

Use `AssetPlan.missingPath?` to check a path list before choosing assets. It reports the root first if absent, then the first missing parent in child order. A result of `none` means the path list is closed. Check for duplicates separately.

Pass the required endpoints to `AssetPlan.completePaths` to add the root and all missing ancestors. With no endpoints you get just the root. Use `AssetPlan.pathLayouts required optional` to try subsets of optional endpoints. Here the left lens is required. Choosing the right lens adds its frame too. Include the frame in `required` if it must stay when the lens is absent.

The full layout visits required paths first, then optional paths, adding ancestors before children and keeping the first occurrence of each path. Every smaller layout preserves that order. The search tries inclusion before omission for each optional endpoint in input order. It removes duplicate layouts at each step. Independent branches can still produce exponentially many layouts.

`mem_pathLayouts` characterizes the results by the chosen subset. `pathLayouts_valid` proves that every layout includes all required paths and their ancestors, has no duplicate paths and stays within the full design. `pathLayouts_nodup` rules out repeated layouts.

Use `minimizeTrees` to compare the layouts. At seven units both layouts can use the blue lens at full quality. The first layout wins the tie. At six units only the single lamp can keep that lens. The search skips malformed and infeasible layouts. It runs `minimizeTree` once per supplied layout and returns the winning paths, instances and cost. `minimizeTrees_spec` proves optimality across all valid bindings for the supplied layouts. If none qualify, the result is `none`.

See the example in {ref "assets-assemble-nested-assets"}[Assemble nested assets].

# Skip layouts the catalog cannot fill
%%%
tag := "assets-skip-layouts-the-catalog-cannot-fill"
%%%

Use `plan.feasibleLayouts required optional` when many combinations lack compatible assets. In the lamp example, removing the amber lens rules out every layout that includes the right lens. The generator also checks whether all slots can satisfy their relations together. For example, three lamps that require distinct lens colors cannot share a catalog of two colors, even though every pair can.

`mem_feasibleLayouts` proves that the result contains exactly the generated layouts that `assembleTree` can build. Duplicate catalog IDs rule out every layout. The check runs during generation, so it can save work when conflicts are common. If most layouts work, `pathLayouts` avoids a separate assignment search for each new candidate.

Pass the surviving layouts to `minimizeTrees` for quotas, resource limits and final checks. `minimizeTrees_feasibleLayouts` proves that the optimizer returns the same result as it would with every layout, including ties and failure.

See the example in {ref "assets-assemble-nested-assets"}[Assemble nested assets].

# Limit paths during generation
%%%
tag := "assets-limit-paths-during-generation"
%%%

Use `pathLayoutsWithin` when each mounted instance has a known cost before asset selection. The design supports up to two lamps. Each lamp needs a frame and a lens. The stand takes no space in this limit. With three slots, the optional right lamp cannot fit.

Import `Gamelib.Presentation.Hierarchy.Paths`.

```lean
namespace AssetsExamples.LimitPathsDuringGeneration
open Gamelib.AssetPlan

#guard missingPath? [[],["left","lens"]] == some ["left"]
#guard missingPath? (completePaths [["left","lens"]]) == none

def slots (p : List String) := if p.isEmpty then 0 else 1
def lamps (limit : Nat) :=
  pathLayoutsWithin [["left","lens"]] [["right","lens"]] slots limit

#guard lamps 1 == []
#guard lamps 3 == [[[],["left"],["left","lens"]]]
#guard (lamps 4).length == 2
end AssetsExamples.LimitPathsDuringGeneration
```

The generator charges each distinct path once, including the root and any parents it inserts. It stops expanding a layout when its cost exceeds the limit. `pathLayoutsWithin_eq` proves that this gives the same layouts in the same order as filtering the full list. Pass the result to `minimizeTrees` for limits that depend on the selected assets, such as memory shared across instances.

For other checks, `pathLayoutsWhere` requires a proof that every sublist of a passing layout also passes. An upper bound on the number of paths qualifies. A minimum count can fail on a partial layout and pass after another branch joins it. Apply minimum counts during asset selection. `pathLayoutsWhere_eq` proves the same filtering guarantee for custom checks.

# Check a supplied assembly against the plan
%%%
tag := "assets-check-a-supplied-assembly-against-the-plan"
%%%

If you already have a source asset for each path, `ofBindings` creates the parent links. The following layout uses one lens twice and lists the frame last.

Import `Gamelib.Presentation.Hierarchy.Bindings`.

```lean
namespace AssetsExamples.SuppliedBindings
open Gamelib Gamelib.AssetPlan

def frame : Asset Nat Bool := ⟨0,"frame",false⟩
def lens : Asset Nat Bool := ⟨1,"lens",true⟩
def supplied : List (List String × Asset Nat Bool) :=
  [(["left"],lens),(["right"],lens),([],frame)]
def parts := Hierarchy.ofBindings (supplied.map Prod.fst) supplied

#guard parts.source ["right"] == some lens
#guard parts.source ["center"] == none
#guard parts.resolveSources [["left"],["center"],["left"]] ==
  ([["center"]],[(["left"],lens),(["left"],lens)])
example : parts.bindings = supplied := Hierarchy.bindings_ofBindings _ _
end AssetsExamples.SuppliedBindings
```

`bindings` preserves the supplied order even when a parent is missing. Lookup with `source` follows links from the root. For a list of requests, `resolveSources` returns unresolved paths first and resolved bindings second. Both lists keep the request order and duplicates. The example requests the left lens twice.

Use `resolveSources_eq_iff` to prove that a batch resolved completely. The returned keys must match the requests in order and each returned asset must match its individual lookup. For a hierarchy built with `ofBindings`, `source_ofBindings_iff` relates individual lookups to the supplied bindings. The keys must match the declared paths in order, the paths must be unique and every prefix must be present.

Use `auditTree` on a hierarchy supplied by another tool or assembled by hand. In this example the frame and the lens have the right IDs. Changing the recorded lens color without updating the catalog triggers a `.changed` issue.

Import `Gamelib.Presentation.Hierarchy.Audit`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.CheckASuppliedAssemblyAgainstThePlan
open Gamelib

def frame : Asset String RGB := ⟨"frame","",⟨40,40,40⟩⟩
def lens : Asset String RGB := ⟨"lens","",⟨0,90,255⟩⟩
def plan : AssetPlan String (List String) RGB where
  catalog := [frame,lens]
  eligible path a := a.id == (if path.isEmpty then "frame" else "lens")

def received (color : RGB) : AssetPlan.Hierarchy String String RGB :=
  [⟨⟨["glass"],"",{lens with content := color}⟩,[]⟩,
   ⟨⟨[],"",frame⟩,[⟨"glass",["glass"]⟩]⟩]

#guard plan.auditTree [[],["glass"]] (received lens.content) == []
#guard plan.auditTree [[],["glass"]] (received ⟨255,150,10⟩) ==
  [.changed ["glass"] "lens"]
end AssetsExamples.CheckASuppliedAssemblyAgainstThePlan
```

The audit accepts any part order and any selection that satisfies the plan. Structural errors, duplicate identifiers and missing parent declarations take precedence. The audit reports extra parts and incorrect links in part order. It then reports missing paths in request order, followed by unknown, changed or ineligible sources in request order. Finally it checks each pair of resolved paths in both directions, starting with the earlier path as the source. A pair can produce two errors.

The audit requires decidable equality on the payload. It compares the source ID, intent string and payload with the catalog entry. The outer instance's intent string is independent. `auditTree_iff` characterizes an empty report. In `Gamelib.Presentation.Hierarchy.Basic`, `assembleTree_audit` proves that every successful automatic assembly passes this audit.

# Rebuild a costume after a rule change
%%%
tag := "assets-rebuild-a-costume-after-a-rule-change"
%%%

To compare two assemblies, pass the target paths to `changes` and `removals`. Moving the same patch from one sleeve to the other changes the right sleeve and removes the old left path.

Import `Gamelib.Presentation.Hierarchy.Changes`.

```lean
namespace AssetsExamples.CompareSleeves
open Gamelib Gamelib.AssetPlan

def coat : Asset Nat Bool := ⟨0,"coat",false⟩
def patch : Asset Nat Bool := ⟨1,"patch",true⟩
def old := Hierarchy.ofBindings [[],["left"]] [([],coat),(["left"],patch)]
def target := [[],["right"]]
def updated := Hierarchy.ofBindings target [([],coat),(["right"],patch)]

#guard old.changes target updated == [["right"]]
#guard old.removals target == [["left"]]
#guard missed old.retains updated.bindings == [["right"]]
end AssetsExamples.CompareSleeves
```

`changes` compares full source entries in request order, including repeated paths. A path missing from both assemblies contributes no change. `removals` lists the old instances whose paths the target omits, in the order stored in the old assembly.

To price a proposed update before searching for alternatives, pass the bindings to `editCost`. This example charges two points for the new path and one for the old path.

Import `Gamelib.Presentation.Hierarchy.EditCost`.

```lean
namespace AssetsExamples.PriceSleeves
open Gamelib Gamelib.AssetPlan

def coat : Asset Nat Bool := ⟨0,"coat",false⟩
def patch : Asset Nat Bool := ⟨1,"patch",true⟩
def old := Hierarchy.ofBindings [[],["left"]] [([],coat),(["left"],patch)]
def proposed := [([],coat),(["right"],patch)]
def price := old.editCost (fun _ => 2) (fun _ => 1)

#guard price.score proposed == 3
#guard price.score (proposed ++ [(["right"],patch)]) == 5
end AssetsExamples.PriceSleeves
```

Direct scoring charges each supplied binding independently. It does not validate the layout. If `updated.resolveSources paths = ([],bs)`, `editCost_eq_of_resolved` proves that scoring `bs` gives the sum of the change and removal fees. This equality requires no catalog.

The two sleeve patches used to match. A new rule requires distinct colors. Replacing the left patch costs eight points and replacing the right one costs two. The new assembly keeps the left patch.

Import `Gamelib.Presentation.Hierarchy.Rebuild`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.RebuildACostumeAfterARuleChange
open Gamelib

def coat : Asset String RGB := ⟨"coat","",⟨40,40,40⟩⟩
def blue : Asset String RGB := ⟨"blue","",⟨0,90,255⟩⟩
def gold : Asset String RGB := ⟨"gold","",⟨255,180,0⟩⟩
def original : AssetPlan String (List String) RGB where
  catalog := [coat,blue,gold]
  eligible path a := if path.isEmpty then a.id == "coat" else a.id != "coat"

def revised := { original with relates := fun p q a b =>
  p.isEmpty || q.isEmpty || a.content != b.content }
def price (p : List String) := if p == ["left"] then 8 else 2
def paths := [[],["left"],["right"]]

private def checkResult1 : Bool :=
  match original.assembleTree paths with
    | .built old =>
      match revised.rebuild old price paths with
      | some (parts,changed,total) =>
        changed == [["right"]] && total == 2 &&
        parts.source ["left"] == some blue && parts.source ["right"] == some gold
      | none => false
    | _ => false
#guard checkResult1

abbrev Binding := List String × Asset String RGB
def embroidery : Assignment.Objective Binding :=
  .additive fun b =>
    if b.2.id != "gold" then 0 else if b.1 == ["right"] then 4 else 2

def updateCoat (budget : Nat) :=
  match original.assembleTree paths with
  | .built old => revised.rebuildWithin old price paths [] [⟨embroidery,budget⟩]
  | _ => none

#guard (updateCoat 4).map Prod.snd == some ([["right"]],2)
#guard (updateCoat 2).map Prod.snd == some ([["left"]],8)
#guard (updateCoat 1).isNone

def compareCoats (removalFee : Nat) :=
  match original.assembleTree paths with
  | .built old =>
    revised.rebuildLayouts old price (fun _ => removalFee) [paths,[[],["left"]]]
  | _ => none

#guard (compareCoats 1).any fun r =>
  r.changed.isEmpty && r.removed == [["right"]] && r.total == 1
#guard (compareCoats 2).any fun r =>
  r.changed == [["right"]] && r.removed.isEmpty && r.total == 2

example (old : AssetPlan.Hierarchy String String RGB) :
    old.prepareEditCost price (fun _ => 1) [paths,[[],["left"]]] =
      old.editCost price (fun _ => 1) :=
  old.prepareEditCost_eq _ _ _
end AssetsExamples.RebuildACostumeAfterARuleChange
```

Pass the old hierarchy, a cost per path and the target path list. `rebuild` returns the new hierarchy, the changed paths in target order and their total cost. A change to a source ID, intent string or payload incurs the full cost of that path. New paths also count. Removed paths incur no cost. Two instances of one asset count separately. Equal costs can yield several optimal results.

`rebuild_valid` proves that the result passes `auditTree` and minimizes total cost across all hierarchies that pass it. By `rebuild_iff`, failure means the old assembly has structural issues or the new plan admits no hierarchy. Check `Assembly.issues old` and `revised.assembleTree paths` to diagnose failures. The old selection can violate the revised rules.

For a flat selection or a custom definition of change, use `plan.prefer keep cost slots`. The predicate `keep slot asset` identifies choices that incur no cost. The theorem `prefer_spec` covers the returned bindings, missed preferences and minimum cost. Both searches can take exponential time.

# Rebuild under a budget
%%%
tag := "assets-rebuild-under-a-budget"
%%%

In the coat example, gold embroidery uses four units of thread on the right sleeve and two on the left. With four units available, changing the right patch costs two points. With only two units of thread, the solver must change the left patch for eight points. One unit cannot cover either patch.

`rebuildWithin` takes the same inputs as `rebuild`, followed by optional count rules, hard limits and a final check. Counts and limits apply to the entire target assembly, including unchanged parts. The final check sees the new instances in target path order. `rebuildWithin_spec` proves that the returned assembly passes the audit and the supplied checks, the reported paths match the changes and the replacement cost is minimal. Failure means the old assembly has structural errors or no target assignment qualifies.

Use `old.changeCost price` as an objective or a hard limit in `minimizeTree` when you want to combine replacement costs with another measure. The objective alone does not validate the old assembly.

See the example in {ref "assets-rebuild-a-costume-after-a-rule-change"}[Rebuild a costume after a rule change].

# Compare replacement and removal costs
%%%
tag := "assets-compare-replacement-and-removal-costs"
%%%

Use `rebuildLayouts` to choose between keeping both patches and removing the right one. A removal fee of one point makes the single-patch coat cheaper. At two points the layouts tie, so the first layout wins and the right patch changes color.

The solver takes separate price functions for changes and removals, a list of target layouts and the same optional checks as `rebuildWithin`. Each new or replaced source costs one change fee. Each old path absent from the target costs one removal fee, including parents that disappear with a branch. Moving an instance to a new path incurs both fees.

The result includes the winning `paths`, assembled `parts` and combined `total`. The `changed` list follows target path order and the `removed` list follows old assembly order. Both include edits priced at zero. `rebuildLayouts_spec` proves that the total matches these lists and is minimal across all qualifying layouts and assignments. Use `old.editCost price remove` as a separate budget when optimizing another objective.

For repeated scoring, `old.prepareChangeCost price paths` saves the old sources for one layout. `old.prepareEditCost price remove layouts` shares the saved sources across layouts and charges removals for the assignment under review. Both objectives resolve unlisted paths directly. The equalities `prepareChangeCost_eq` and `prepareEditCost_eq` cover both the final score and the lower bound used during search.

See the example in {ref "assets-rebuild-a-costume-after-a-rule-change"}[Rebuild a costume after a rule change].
