import VersoManual
import Gamelib.Interaction.MountContrast
import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.Assembly.Paths
import Gamelib.Presentation.Assembly.Validation
import Gamelib.Presentation.Assembly.Variants
import Gamelib.Presentation.ContentRepair
import Gamelib.Presentation.RGB
import Gamelib.Presentation.Revision
import Gamelib.Verification.MountWaivers
import Gamelib.Verification.Mounts.Replay
import Gamelib.Verification.VariantBudget
import Gamelib.Verification.VariantCost
import Gamelib.Verification.VariantStrategy

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Mount paths, exceptions and themes" =>

# Add delays along a mount path
%%%
tag := "assets-add-delays-along-a-mount-path"
%%%

A light cue passes from a character rig through a lamp to its lens. Each part adds a delay in ticks. The lens starts after 10 ticks through the lamp and after 5 through the badge.

Import `Gamelib.Presentation.Assembly.Audit`.

```lean
namespace AssetsExamples.AddDelaysAlongAMountPath
open Gamelib

def rig : Assembly String String Nat :=
  [⟨⟨"rig","",2⟩,[⟨"hand","lamp"⟩,⟨"badge","lens"⟩]⟩,
   ⟨⟨"lamp","",5⟩,[⟨"window","lens"⟩]⟩,
   ⟨⟨"lens","",3⟩,[]⟩]

def delay := rig.foldPath (fun ticks part => ticks + part.content) 0 "rig"
private def checkResult1 : Bool :=
  (delay ["hand","window"]).toOption.map (fun (t,p) => (t,p.asset.id)) ==
    some (10,"lens")
#guard checkResult1
#guard (delay ["badge"]).toOption.map Prod.fst == some 5
#guard (delay []).toOption.map Prod.fst == some 2
private def checkResult2 : Bool :=
  delay ["hand","badge"] matches .error (.missingSlot "lamp" "badge")
#guard checkResult2

#guard rig.prepareAudit.errors.isEmpty
def broken : Assembly String String Nat :=
  [⟨⟨"rig","",2⟩,[⟨"badge","lens"⟩,⟨"badge","rig"⟩]⟩]
#guard broken.prepareAudit.errors ==
  [.occupied "rig" "badge",.missing "rig" "badge" "lens",.cycle ["rig","rig"]]

def catalog := rig.index
#guard (rig.inspectChain "rig" ["hand","window"]).toOption.map (·.map Asset.id) ==
  some ["rig","lamp","lens"]
private def missingBadge : Bool :=
  catalog.inspectChain "rig" ["hand","badge"] matches .error (.missingSlot "lamp" "badge")
#guard missingBadge
#guard (catalog.resolve "rig" ["badge"]).map Asset.id == some "lens"
#guard catalog.child "rig" "hand" == some "lamp"
#guard (catalog.foldPath (fun t p => t + p.content) 0 "rig" ["hand","window"]).toOption.map
  Prod.fst == some 10

def plan := rig.prepareAudit
def faster := plan.mapContent fun key ticks => if key == "lens" then 1 else ticks
def limits : List (MountSpec String String Nat) :=
  [⟨"rig",["badge"],[1],none⟩, ⟨"rig",["hand","window"],[1],none⟩]
def withinLimit (ticks : Nat) (a : Asset String Nat) := decide (a.content ≤ ticks)
#guard (plan.audit withinLimit limits).length == 2
#guard (faster.audit withinLimit limits).isEmpty
end AssetsExamples.AddDelaysAlongAMountPath
```

`foldPath` applies the supplied function to the root and each subsequent placement in order. It returns the accumulated value and the terminal part, including its child slots. It stops at the first missing part or slot. Use `issues` to check the entire assembly for duplicates, missing links and cycles.

`foldPath_value` proves agreement with a left fold over `lineage`. `foldPath_resolve` proves the terminal asset matches `resolve`. By `foldPath_error_iff`, changing the accumulator or update function preserves the path error.

For a large catalog, `prepareAudit.errors` uses hash tables to count IDs and slots, resolve children and track visited parts. It reports duplicate IDs first. For each part in source order it lists occupied slots before missing children. It then reports the first cycle found in traversal order. `prepareAudit_errors` proves that this list matches `issues` exactly.

A shared child can occur on several branches. The traversal remembers completed parts across branches and removes each part from the active path on return. Only a link back to an active ancestor closes a cycle. For a path `[0,1,2,3,2]`, the diagnostic contains `[2,3,2]`. The indexed traversal stores pending visits and returns in a list. It processes each child before its next sibling without adding a call frame for each level. The list still needs memory for pending work.

If you also need path checks, use `prepareAudit` once and read `plan.errors`. The structural check shares its index with the plan.

Use `inspectChain` to see the assets along a path and identify its first missing part or slot. The lamp has no badge slot, so the error names the lamp and the requested slot. An empty path still checks the root. `inspectChain_toOption` proves that discarding the error gives the same result as `lineage`. Import `Gamelib.Presentation.Assembly.Index` for these operations alone.

For repeated queries, build `rig.index` once and reuse it across roots and paths. On the first occurrence of each part ID, the index stores the part and builds its slot table. It skips slot construction for later copies. Both ID and slot types need `Hashable` instances. Rebuild the index when parts, IDs, order or links change. For payload edits, use `catalog.mapContent` to keep both tables. A direct lookup avoids building tables for a single short path.

`index_foldPath` and `index_resolve` prove agreement with direct lookup, including failures. The first part with a given ID supplies all its slots. A later duplicate cannot add a slot. Within the chosen part, the first matching slot wins. Indexing leaves structural validation to `issues` and `audit`.

Both the badge and the lamp window use the same lens. Reducing its delay from three ticks to one clears both failures. `prepareAudit` saves the structural diagnostics and index. Start each independent preview from the original plan. Each lookup applies the edit again, so chaining previews also chains their edits.

`prepareAudit_mapContent` and `prepareAudit_audit` prove that a preview reports the same issues in the same order as a fresh audit. If the assembly has structural errors, both audits return those errors before checking any paths.

# Check inherited opacity along a mount path
%%%
tag := "assets-check-inherited-opacity-along-a-mount-path"
%%%

Two placements share the same blue lens. One sits behind a dimmed lantern. The other sits directly on the courier. The courier fades to half opacity and the lantern transmits one third. Only the first lens falls below the required quarter opacity.

Import `Gamelib.Interaction.MountContrast`, `Gamelib.Presentation.Assembly.Paths`, `Gamelib.Presentation.Assembly.Validation`.

```lean
namespace AssetsExamples.CheckInheritedOpacityAlongAMountPath
open Gamelib

def parts : Assembly String String RGB :=
  [⟨⟨"courier","",⟨0,0,0⟩⟩,[⟨"hand","lamp"⟩,⟨"badge","lens"⟩]⟩,
   ⟨⟨"lamp","",⟨230,160,50⟩⟩,[⟨"window","lens"⟩]⟩,
   ⟨⟨"lens","",⟨0,100,220⟩⟩,[]⟩]

def level (lamp : Rat) (part : Asset String RGB) : Rat :=
  match part.id with
  | "courier" => 1/2
  | "lamp" => lamp
  | _ => 1

def glass := ["hand","window"]
def brightEnough (path : List String) :=
  (parts.opacityAt (level (1/3)) "courier" path).any (· ≥ 1/4)

#guard parts.issues.isEmpty
#guard (parts.lineage "courier" glass).map (·.map Asset.id) ==
  some ["courier","lamp","lens"]
#guard parts.needs "courier" glass (· == ⟨0,100,220⟩)
#guard parts.opacityAt (level (1/3)) "courier" glass == some (1/6)
#guard !brightEnough glass && brightEnough ["badge"]
#guard parts.opacityAt (level 0) "courier" glass == some 0
#guard parts.opacityAt (level (4/3)) "courier" glass == none

private def checkResult1 : Bool :=
  match parts.checkOpacity (level (1/3)) "courier" glass (1/4) with
    | .error (.below 1 "lamp" prior after) => prior == 1/2 && after == 1/6
    | _ => false
#guard checkResult1
#guard (parts.checkOpacity (level (1/3)) "courier" glass (1/6)).toOption == some (1/6)
private def checkResult2 : Bool :=
  parts.checkOpacity (level 0) "courier" ["hand","lid"] (1/4) matches
    .error (.missingSlot "lamp" "lid")
#guard checkResult2

def black : RGB := ⟨0,0,0⟩
def lensContrast (path : List String) :=
  parts.contrastAt Asset.content (level (1/3)) "courier" path black 2

#guard lensContrast glass == some .fail
#guard lensContrast ["badge"] == some .pass
#guard lensContrast ["hand","lid"] == none
#guard parts.index.contrastAt Asset.content (level (1/3)) "courier" glass black 2 ==
  lensContrast glass
end AssetsExamples.CheckInheritedOpacityAlongAMountPath
```

`lineage` follows one slot path. Entry zero is the root. By `lineage_spec`, entry i matches `resolve` on the first i slots. Both functions use the first matching ID and slot. Check `issues` or `audit` separately to reject malformed assemblies.

`opacityAt` models multiplicative inheritance. It returns `none` for an unresolved path or a factor outside the closed interval from 0 to 1, even if an earlier factor was zero. `opacityAt_spec` proves that a successful result stays in that interval and equals zero exactly when some part on the path has zero opacity. Camera framing and occlusion require separate checks.

`checkOpacity` reports where the cumulative opacity first falls below the minimum. Here the lamp at depth 1 reduces the value from `1/2` to `1/6`. The lens inherits the deficit. The root has depth 0. Use `path.take depth` to locate the reported part.

The same index supports `lineage`, `opacityAt` and `checkOpacity`. The check rejects an out-of-range minimum first, then a missing part or slot, then the first invalid local factor in root-to-leaf order. Even a fully transparent parent cannot hide malformed data. A valid minimum is inclusive. `checkOpacity_ok` relates success to `opacityAt`. `checkOpacity_below` proves the reported change and that all earlier steps met the minimum.

Both placements use the same blue lens against black. At half opacity the badge meets the minimum contrast ratio of 2. Behind the lantern the lens has only 1/6 opacity and fails. Use {name Gamelib.Assembly.contrastAt}`Assembly.contrastAt` to check the final asset color with the opacity of every part on its path. The check assumes a solid background and linear-light compositing. Ancestors contribute opacity only. It does not sample pixels, lighting or occlusion.

A missing path or invalid opacity gives `none`. Use `checkOpacity` with a minimum of zero to locate that error. On a valid path a ratio below one gives `some .invalid`. Increasing precision preserves a missing result or a definite verdict by {name Gamelib.Assembly.contrastAt_stable}`Assembly.contrastAt_stable`. For `some .uncertain`, see {ref "systems-translucent-srgb"}[translucent color precision].

# Repair a payload shared by several paths
%%%
tag := "assets-repair-a-payload-shared-by-several-paths"
%%%

Two slots show the same light. The first permits blue or ice. The second permits green or ice. Trying blue at the first slot would leave the second one wrong. The only color that works for both is ice.

Import `Gamelib.Presentation.ContentRepair`, `Gamelib.Presentation.Revision`.

```lean
namespace AssetsExamples.RepairAPayloadSharedBySeveralPaths
open Gamelib

inductive Tint where
  | amber | blue | green | ice
  deriving DecidableEq

abbrev Look := Visual Unit Unit Tint
abbrev Requirement := VisualRule Nat Unit Unit Tint

def display (tint : Tint) : Assembly Nat Nat Look :=
  [⟨⟨0,"panel",⟨(),(),.amber⟩⟩,[⟨1,1⟩,⟨2,1⟩]⟩,
   ⟨⟨1,"light",⟨(),(),tint⟩⟩,[]⟩]

def limits : List (MountSpec Nat Nat Requirement) :=
  [⟨0,[1],[.palette [.blue,.ice]],none⟩,
   ⟨0,[2],[.palette [.green,.ice]],none⟩]

def recolor (_ : Nat) (old : Look) :=
  [Tint.blue,.green,.ice].map fun c => {old with color := c}

def before := display .amber
def repaired := before.repairContent VisualRule.accepts recolor limits

#guard repaired.toOption == some (display .ice)
#guard (repaired.toOption.map fun after => before.contentDiff after) ==
  some [⟨⟨1,[]⟩,⟨(),(),.ice⟩⟩]

def incompatible : List (MountSpec Nat Nat Requirement) :=
  [⟨0,[1],[.geometry (),.color .amber],none⟩,
   ⟨0,[2],[.color .green],none⟩]

#guard (before.contentConflicts VisualRule.accepts recolor limits).toOption == some []
#guard (before.contentConflicts VisualRule.accepts recolor incompatible).toOption ==
  some [⟨⟨1,"light",⟨(),(),.amber⟩⟩,
    [(⟨0,[1]⟩,.color .amber),(⟨0,[2]⟩,.color .green)]⟩]

def alternatives := before.contentAlternatives VisualRule.accepts recolor incompatible 1
#guard alternatives.toOption ==
  some [⟨⟨(),(),.amber⟩,[(⟨0,[2]⟩,.color .green)]⟩,
        ⟨⟨(),(),.green⟩,[(⟨0,[1]⟩,.color .amber)]⟩]

def exceptions : List (MountWaiver Nat Nat Requirement) :=
  [⟨1,⟨0,[1]⟩,.color .amber⟩]

#guard (alternatives.toOption.map fun rows => rows.map (·.coveredBy 1 exceptions)) ==
  some [false,true]
#guard before.staleWaivers incompatible exceptions == []
#guard before.auditWithWaivers VisualRule.accepts incompatible exceptions ==
  [.atPath 0 [2] (.rejected 1 (.color .green))]
#guard (before.repairWithWaivers VisualRule.accepts recolor incompatible exceptions).toOption ==
  some (display .green)
#guard before.staleWaivers limits exceptions == exceptions

#guard (before.reviewWaivers VisualRule.accepts incompatible exceptions).toOption ==
  some ⟨[],exceptions,[]⟩
#guard ((display .green).reviewWaivers VisualRule.accepts incompatible
  (exceptions ++ exceptions)).toOption == some ⟨exceptions,[],[]⟩
#guard (before.reviewWaivers VisualRule.accepts limits exceptions).toOption ==
  some ⟨[],[],exceptions⟩
end AssetsExamples.RepairAPayloadSharedBySeveralPaths
```

`repairContent` checks the current payload first. When it fails, the function tries the candidates for that ID in order. It selects the first one that passes every rule on every path to the ID. The panel stays amber, and `contentDiff` reports one edit for the shared light.

The function runs a final audit and returns either the complete assembly or a list of mount issues. If no candidate fits an ID, the audit reports failures against its original payload. A report can therefore omit rules that the original passes but a candidate would fail. Missing mounts and unexpected children require structural edits.

`repairContent_sound` proves the result passes the audit and uses only the original or listed payloads. `repairContent_complete` proves the search preserves any asset that another permitted repair could leave unchanged. By `repairContent_iff`, failure rules out every combination of the supplied choices. These guarantees cover independent payload rules in `MountSpec`. For constraints between different assets, use {ref "assets-select-compatible-assets-from-a-catalog"}[catalog selection].

# Explain conflicting rules on a shared asset
%%%
tag := "assets-explain-conflicting-rules-on-a-shared-asset"
%%%

In the previous example, the amber light passes the first slot’s color rule. The ordinary audit flags only the second slot. Changing the light to green would break the first rule. `contentConflicts` identifies both paths and drops the unrelated geometry check.

The result is an `Except`. Structural errors, unresolved paths and unexpected children produce `.error` with the corresponding audit issues. Otherwise `.ok` lists one conflict per unrepairable asset in first reference order. Each entry includes the original asset and a list of path and rule pairs. Use `contentRules` to see the full set for an ID.

`contentConflicts_minimal` proves that none of the original or listed payloads can satisfy the reported rules together. Removing any one rule from that group makes the rest of the group satisfiable. Other conflicts can remain in the full specification, and a smaller conflicting group may exist. `contentConflicts_iff` proves that `.ok []` means exactly that `repairContent` succeeds.

See the example in {ref "assets-repair-a-payload-shared-by-several-paths"}[Repair a payload shared by several paths].

# Compare exceptions for one asset
%%%
tag := "assets-compare-exceptions-for-one-asset"
%%%

Use `contentAlternatives test options specs id` to compare the original payload and its replacements against every rule for that ID. In the light example, keeping amber requires an exception at slot 2. Switching to green requires one at slot 1. Blue and ice would violate both rules, so neither appears.

Each row contains a proposed `value` and its `rejected` path and rule pairs. The list keeps a candidate when no other choice violates a strict subset of those pairs. Two choices can both matter even when one violates more rules. Equal sets keep the original first, then the earliest replacement. Repeated rules remain visible in the report and count as a single exception at the same path. Rules must support `DecidableEq`.

`contentAlternatives_spec` proves that each row reports its exact failures and every omitted choice has a representative with the same or fewer failures by inclusion. By `contentAlternatives_waive`, a proposed set of exceptions suffices for this ID exactly when it covers every rejection in at least one row. These reports leave the assembly and the requirements unchanged. Invalid structure, unresolved paths, unexpected children and unknown IDs produce errors.

See the example in {ref "assets-repair-a-payload-shared-by-several-paths"}[Repair a payload shared by several paths].

# Apply an exception at one path
%%%
tag := "assets-apply-an-exception-at-one-path"
%%%

In the example above, `exceptions` permits asset 1 at slot 1 of root 0 to skip the amber requirement. Slot 2 still requires green. `auditWithWaivers` reports that violation, and `repairWithWaivers` finds a green replacement. Passing the original specifications to `audit` still checks both colors.

`row.coveredBy id exceptions` checks the exceptions you already have. The example returns `[false,true]` because only the green alternative passes with the exception at slot 1. `contentAlternatives_withWaivers` proves that at least one row passes exactly when the original payload or a listed replacement satisfies every remaining rule for that ID. Other assets can still fail their checks.

Use `row.proposedWaivers id` with the ID passed to `contentAlternatives` to turn a row’s rejections into proposed exceptions. Each `MountWaiver` matches an asset ID, a root and slot path, and a rule. It covers repeated occurrences of that rule at that path. Changing the payload can move the exception between active and satisfied. Replacing the mounted ID or removing the rule makes it stale. Restoring the original ID and rule puts the exception back in scope.

`staleWaivers` lists exceptions whose target or rule no longer matches. It does not check the assembly structure. `mem_auditWithWaivers` proves that only matching rule rejections disappear. Structural issues, missing paths and unexpected children remain visible. `repairWithWaivers_iff` proves the search succeeds exactly when some permitted combination passes that audit.

For a custom selection policy, `filterRules` retains rules by root, path, resolved ID and rule. Recompute its output whenever links change. `filterRules_mapContent` proves that edits limited to payloads preserve the selection.

See the example in {ref "assets-repair-a-payload-shared-by-several-paths"}[Repair a payload shared by several paths].

# Review exceptions after an edit
%%%
tag := "assets-review-exceptions-after-an-edit"
%%%

Run `reviewWaivers` on the assembly you intend to ship. It returns three lists in first occurrence order, with duplicate exceptions removed.

:::table +header
*
  * Field
  * Meaning
*
  * `active`
  * The rule fails at the specified path and ID. The exception suppresses a rejection.
*
  * `satisfied`
  * The rule still applies and the asset passes it without the exception.
*
  * `stale`
  * The path, ID or rule no longer matches the declaration.
:::

The amber exception in the example starts in `satisfied`. Recoloring the light green moves it to `active`. Replacing the exact color rule with a palette moves it to `stale`. If the assembly has structural errors, missing paths or unexpected children, the review returns those issues instead of classifying exceptions.

`reviewWaivers_minimum` proves that keeping only `active` preserves the full ordered audit report. Every list producing the same report must include those exceptions. This applies to the current assembly and specifications. Removing a satisfied exception before a repair can change which replacement the search selects. The review itself makes no edits.

See the example in {ref "assets-repair-a-payload-shared-by-several-paths"}[Repair a payload shared by several paths].

# Review exceptions across game states
%%%
tag := "assets-review-exceptions-across-game-states"
%%%

A signal starts at level zero. One input raises it to level one. The opening rule requires zero in both states. An exception looks unnecessary at the opening but suppresses a rejection after the input.

Import `Gamelib.Verification.MountWaivers`, `Gamelib.Verification.Mounts.Replay`.

```lean
namespace AssetsExamples.ReviewExceptionsAcrossGameStates
open Gamelib

abbrev ExceptionList := List (MountWaiver Nat Nat Nat)

def plan : MountPlan Nat Unit Unit Nat Nat Nat Nat Unit where
  parts s := [⟨⟨0,"signal",s⟩,[]⟩]
  accept level a := a.content == level
  rules _ := [⟨0,[],[0],none⟩]
  compare _ a b := a.content == b.content
  changes _ _ _ := [⟨⟨0,[]⟩,⟨0,[]⟩,[()]⟩]

def game : Gamelib.System Nat Unit Unit := ⟨0,fun _ _ => some ⟨1,[]⟩⟩
def exceptions : ExceptionList := [⟨0,⟨0,[]⟩,0⟩]

#guard plan.reviewWaivers exceptions [0,1] ==
  .reviewed [(0,⟨[],exceptions,[]⟩),(1,⟨exceptions,[],[]⟩)] exceptions
#guard plan.activeWaivers exceptions [0,1] == .active exceptions
#guard plan.activeReachable exceptions game [()] 1 == .exact (.active exceptions)
#guard plan.reviewReachable exceptions game [()] 0 ==
  .throughLimit (.reviewed [(0,⟨[],exceptions,[]⟩)] [])
#guard (plan.withWaivers exceptions).audit 1 == []
#guard (plan.withWaivers exceptions).findIssue game [()] 1 == .found [()]
#guard plan.findWaiverUse game ⟨0,⟨0,[]⟩,0⟩ [()] 1 == .found [()]
#guard plan.findWaiverChange exceptions game [] [()] 0 == .cutoff
#guard plan.findWaiverChange exceptions game [] [()] 1 == .found [()]
#guard plan.waiverChanges exceptions [] 1 == exceptions
end AssetsExamples.ReviewExceptionsAcrossGameStates
```

`MountPlan.reviewWaivers` takes an explicit state list. A successful `.reviewed rows active` contains a review for each state in input order. The shared list keeps each exception needed anywhere in those states once, in exception declaration order. A structural or path error returns `.blocked state issues` at the first affected state. `reviewWaivers_order` proves this ordering, including repeated states.

The survey removes duplicate exceptions once before checking the states. It keeps a review for every listed state, so memory still grows with the number of rows. For a custom traversal, `Assembly.reviewDistinctWaivers` accepts a precomputed list and a proof that it has no duplicates.

Use `activeWaivers` or `activeReachable` when you only need the shared list. Both discard each state’s audit after checking it. They keep checking for structural errors even after every exception has matched. `activeWaivers_eq` and `activeReachable_eq` prove that the exception order and first failure agree with the full survey. Reachability still stores the checked states.

`reviewReachable` uses `System.checkedStates`. An `.exact` result covers every state reachable with the listed actions. A `.throughLimit` result covers only paths up to the given input count. The order of those states is unspecified. An `.invalidCertificate` result gives no recommendation. In the example, the empty list at depth zero misses the exception needed at depth one.

`withWaivers` applies exceptions to each state's own rules. The transition still fails because the comparison requires the signal level to stay constant. `reviewReachable_spec` proves the shared list is the least set preserving all state audits in scope. `SurveySpec.auditStep_eq` extends that guarantee to the full transition report when both endpoints are in scope.

# Replay the first use of an exception
%%%
tag := "assets-replay-the-first-use-of-an-exception"
%%%

In the signal example, `findWaiverUse` returns the shortest input sequence to a rejected state. In that state the original audit rejects the specified rule at that path and asset ID. The query works before the exception has been granted. It searches for an actual rejection. If a structural issue prevents the rule check, use `reviewReachable` to investigate the blocked review.

Use `findWaiverChange old game new actions limit` to compare two exception lists. It detects differences anywhere in the state report, even if both versions fail on the same first rule. Replay a returned path and pass its final state to `waiverChanges old new state` to list the exceptions responsible. Reordering or repeating entries alone cannot change the report.

A result of `.found []` points to the opening state. A `.cutoff` rules out differences through the inclusive limit. An `.unreachable` result rules them out at every depth for the listed actions. With coverage of every enabled action, `findWaiverChange_unreachable` extends this guarantee to all reachable state and transition reports. An `.invalidCertificate` result gives no guarantee.

See the example in {ref "assets-review-exceptions-across-game-states"}[Review exceptions across game states].

# Keep mounted assets in one theme
%%%
tag := "assets-keep-mounted-assets-in-one-theme"
%%%

A courier has two outfits. The river outfit pairs a blue scarf with a silver clasp. The autumn outfit pairs an amber scarf with a brass clasp. Checking each part against its own list of allowed values would also admit a blue scarf with a brass clasp.

Import `Gamelib.Presentation.Assembly.Variants`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.KeepMountedAssetsInOneTheme
open Gamelib

inductive Theme where
  | river | autumn
  deriving DecidableEq

abbrev Look := Visual String String RGB
abbrev Rule := VisualRule String String String RGB
def blue : RGB := ⟨0,100,220⟩
def amber : RGB := ⟨230,160,50⟩

def outfit (color : RGB) (metal : String) : Assembly String String Look :=
  [⟨⟨"body","",⟨"coat","cloth",blue⟩⟩,[⟨"neck","scarf"⟩]⟩,
   ⟨⟨"scarf","",⟨"scarf","silk",color⟩⟩,[⟨"pin","clasp"⟩]⟩,
   ⟨⟨"clasp","",⟨"clasp",metal,amber⟩⟩,[]⟩]

inductive Detail where
  | coat | scarf | clasp
  deriving DecidableEq

def spec (theme : Theme) : Detail → MountSpec String String Rule
  | .coat => ⟨"body",[],[.geometry "coat"],none⟩
  | .scarf => ⟨"body",["neck"],[.color (if theme == .river then blue else amber)],none⟩
  | .clasp => ⟨"body",["neck","pin"],
      [.material (if theme == .river then "silver" else "brass")],some []⟩

def checkOutfit (color : RGB) (metal : String) :=
  (outfit color metal).matchVariants VisualRule.accepts [.river,.autumn] spec
    [.coat,.scarf,.clasp]

private def checkResult1 : Bool :=
  checkOutfit blue "silver" == .matches [.river]
#guard checkResult1
private def checkResult2 : Bool :=
  checkOutfit amber "brass" == .matches [.autumn]
#guard checkResult2
#guard checkOutfit blue "brass" == .conflict [.scarf,.clasp]

def price (_ : Theme) : Detail → Nat
  | .coat => 0
  | .scarf => 5
  | .clasp => 2

def rankOutfits := (outfit blue "brass").preferVariants VisualRule.accepts
  [.river,.autumn] spec

private def checkResult3 : Bool :=
  rankOutfits [.coat] [.scarf,.clasp] price ==
    .matches [⟨.river,[(.clasp,[.atPath "body" ["neck","pin"]
      (.rejected "clasp" (.material "silver"))])],2⟩]
#guard checkResult3
private def checkResult4 : Bool :=
  rankOutfits [.coat,.clasp] [.scarf] price ==
    .matches [⟨.autumn,[(.scarf,[.atPath "body" ["neck"]
      (.rejected "scarf" (.color amber))])],5⟩]
#guard checkResult4
end AssetsExamples.KeepMountedAssetsInOneTheme
```

`Assembly.matchVariants` checks the assembly structure first. An invalid assembly returns `.invalid` even when the variant list is empty. With a valid assembly, an empty list of variants returns `.noVariants`. An empty list of requirements admits every supplied variant. Matches retain input order and duplicates.

`matchVariants_spec` proves that every returned variant satisfies all requirements and every qualifying variant appears. When no variant works, the conflict contains only requirements that are necessary for that particular conflict. Every proper sublist admits a variant. Another conflict may involve fewer requirements. In the example the coat drops out because both themes accept it.

Use `preferVariants` to separate required details from preferences. With only the coat required, the river outfit wins because replacing the clasp costs two points and recoloring the scarf costs five. Requiring the existing brass clasp leaves only autumn. The report names the missing amber color and the path to the scarf. It scores the existing assembly and leaves all assets unchanged.

`preferVariants_spec` proves that the result includes every eligible variant tied for the lowest cost, in input order. If required details conflict, the report isolates those details before scoring preferences. A zero price permits a mismatch and keeps it in the report. Put a detail in the required list to forbid a mismatch.

Each preference entry incurs its price once if any of its checks fail. Repeating the entry repeats the charge. `variantReport_cost` proves this accounting rule and `variantReport_issues` shows that the reported failures agree with a full audit of the preferred details.

# Keep a theme consistent across a replay
%%%
tag := "assets-keep-a-theme-consistent-across-a-replay"
%%%

A courier carries a lantern. Its glass changes color as scenes advance. Each theme allows two colors. Blue and amber share the coast theme, and amber and green share the forest theme. No single theme covers all three scenes. Only a wardrobe change permits switching themes.

Import `Gamelib.Presentation.Assembly.Variants`, `Gamelib.Verification.VariantCost`.

```lean
namespace AssetsExamples.KeepAThemeConsistentAcrossAReplay
open Gamelib

inductive Tint where
  | blue | amber | green
  deriving DecidableEq, Hashable
inductive Theme where
  | coast | forest | lake
  deriving DecidableEq, Hashable

abbrev Look := Visual String String Tint
abbrev Rule := VisualRule String String String Tint

def outfit (t : Tint) : Assembly String String Look :=
  [⟨⟨"courier","",⟨"body","cloth",.blue⟩⟩,[⟨"hand","lamp"⟩]⟩,
   ⟨⟨"lamp","",⟨"lantern","glass",t⟩⟩,[]⟩]

def colors : Theme → List Tint
  | .coast => [.blue,.amber]
  | .forest => [.amber,.green]
  | .lake => [.green,.blue]

def spec (theme : Theme) (_ : Unit) : MountSpec String String Rule :=
  ⟨"courier",["hand"],[.geometry "lantern",.palette (colors theme)],some []⟩

def next : Tint → Tint
  | .blue => .amber
  | .amber => .green
  | .green => .blue

def game : System Tint Bool Unit := ⟨.blue,fun t _ => some ⟨next t,[]⟩⟩

def plan : VariantPlan Tint Bool Unit Theme where
  available t := (outfit t).viableVariants VisualRule.accepts [.coast,.forest,.lake] spec [()]
  allows _ wardrobe _ before after := wardrobe || before == after

#guard plan.survivors game [false] == some [.coast]
#guard plan.survivors game [false,false] == some []
#guard plan.survivors game [false,true] == some [.forest,.lake]
#guard plan.findConflict game [false,true] 2 == .found [false,false]

def prices : VariantPlan.Pricing Tint Bool Unit Theme where
  visit t theme := if t == .blue && theme == .coast then 2 else 0
  change _ _ _ u v := if u == v then 0 else 3
  finish theme := theme == .forest

#guard (plan.minimize game prices [true,false]).map (fun r => (r.values,r.cost)) ==
  some ([.lake,.forest,.forest],3)
#guard plan.minimize game prices [false,true] == some ⟨.coast,[.coast,.forest],5⟩
#guard plan.minimize game prices [false,false] == none
end AssetsExamples.KeepAThemeConsistentAcrossAReplay
```

`Assembly.viableVariants` checks the assembly once and keeps matching themes in catalog order. Invalid assemblies yield no candidates. Use `matchVariants` for a structural diagnosis. The checks read declared asset properties.

`VariantPlan.survivors` returns `none` for a rejected recording. For a playable recording, `survivors_spec` proves that each returned variant ends at least one allowed sequence and that every possible ending appears. Once the list becomes empty, later changes cannot repair the earlier conflict.

`findConflict_sound` guarantees a shortest conflicting replay among the supplied actions when the result is `.found`. A cutoff excludes conflicts through the depth limit. An unreachable result covers all depths for those actions. An invalid certificate gives no guarantee. The search tracks both the game state and its surviving list. With a fixed catalog of distinct variants, one game state can have up to one search entry per subset.

# Choose the cheapest theme sequence
%%%
tag := "assets-choose-the-cheapest-theme-sequence"
%%%

In the {ref "assets-keep-a-theme-consistent-across-a-replay"}[courier example], the last scene requires forest. A wardrobe change on the first step lets the courier start with lake and pay only the change cost of three. Delaying the change forces the courier to wear coast in the blue scene, adding two.

Use `VariantPlan.minimize` for a known recording. `Pricing.visit` charges every state, including the initial state and repeated visits. `Pricing.change` charges every transition and can inspect the action and emitted events. `Pricing.finish` restricts the last variant. By default both charges are zero and every ending is allowed.

The search works backward, keeping one cheapest continuation per variant at each step. Catalog order breaks ties. `Selection.values` includes the initial variant. `minimize_spec` proves the returned choices satisfy the rules and have minimum total cost. `minimize_isSome` connects success to the possible endings. If the result is `none`, check `survivors` to distinguish rejected input, incompatible transitions and an excluded ending.

# Choose a theme before the next player input
%%%
tag := "assets-choose-a-theme-before-the-next-player-input"
%%%

A player can enter a snowfield or a forest. Each destination requires a matching cloak. If the cloak cannot change after the player chooses a route, every recorded route has a solution but no opening cloak works for both routes.

Import `Gamelib.Verification.VariantStrategy`.

```lean
namespace AssetsExamples.ChooseAThemeBeforeTheNextPlayerInput
open Gamelib

inductive Route where
  | snow | forest
  deriving DecidableEq, Hashable

def routes := [Route.snow,.forest]
def game : System (Option Route) Route Unit :=
  ⟨none,fun s a => if s.isSome then none else some ⟨some a,[]⟩⟩

def locked : VariantPlan (Option Route) Route Unit Route where
  available
    | none => routes
    | some route => [route]
  allows _ _ _ u v := u == v

#guard locked.findConflict game routes 2 == .unreachable
#guard locked.strategy game routes routes 1 == .impossible

-- Only the forest cloak can switch to the other appearance.
def reversible : VariantPlan (Option Route) Route Unit Route :=
  { locked with allows := fun _ _ _ u v => u == v || u == .forest }

def showCloaks (path : List Route) :=
  match reversible.strategy game routes routes 1 with
  | .ready safe => reversible.display game routes routes safe path
  | _ => none

#guard showCloaks [] == some [.forest]
#guard showCloaks [.snow] == some [.forest,.snow]
#guard showCloaks [.forest] == some [.forest,.forest]
end AssetsExamples.ChooseAThemeBeforeTheNextPlayerInput
```

Pass the player actions, the variant catalog and the exploration depth to `strategy`. The depth counts game actions after the opening choice. A ready table covers every playable sequence of the supplied actions, including longer paths than the exploration depth. An impossible result rules out a strategy using that catalog. A cutoff leaves the question open.

Reuse the same ready table for every input. `display_spec` verifies each choice against the state and transition rules. `display_prefix` proves that extending a recording keeps the earlier choices. To update one step at a time, use `(plan.online game actions catalog).reply` with the table. Start with state `none` and input `none`, then pass the returned state and `some action` for each move. See {ref "controls-choose-controls-during-live-play"}[live controls] for the underlying search.

# Budget for every player branch
%%%
tag := "assets-budget-for-every-player-branch"
%%%

The player chooses a snowfield or a forest after the opening scene. Starting with the matching cloak costs nothing. Changing to the snow cloak costs two, while changing to the forest cloak costs seven. Each known route admits a free choice. To cover both routes with one opening choice, start with the forest cloak and reserve two.

Import `Gamelib.Verification.VariantBudget`.

```lean
namespace AssetsExamples.BudgetForEveryPlayerBranch
open Gamelib

inductive Route where
  | snow | forest
  deriving DecidableEq, Hashable

def routes := [Route.snow,.forest]
def game : System (Option Route) Route Unit :=
  ⟨none,fun s a => if s.isSome then none else some ⟨some a,[]⟩⟩

def plan : VariantPlan (Option Route) Route Unit Route where
  available
    | none => routes
    | some route => [route]
  allows _ _ _ _ _ := true

def fees : VariantPlan.Pricing (Option Route) Route Unit Route where
  change _ _ _ u v := if u == v then 0 else if v == .snow then 2 else 7

#guard routes.all fun a => (plan.minimize game fees [a]).map (·.cost) == some 0
#guard plan.budgetStrategy game routes routes fees 1 1 == .impossible
def strategy := plan.budgetStrategy game routes routes fees 2 1
def showRoute (path : List Route) :=
  match strategy with
  | .ready safe => plan.budgetDisplay game routes routes fees 2 safe path
  | _ => none

#guard showRoute [] == some ⟨.forest,[],0⟩
#guard showRoute [.snow] == some ⟨.forest,[.snow],2⟩
#guard showRoute [.forest] == some ⟨.forest,[.forest],0⟩
end AssetsExamples.BudgetForEveryPlayerBranch
```

The last two arguments to `budgetStrategy` are the total budget and the exploration depth. A ready table covers all playable continuations within the supplied actions. A cutoff means the search needs more information. An impossible result rules out any such table for that budget. `affordable_mono` proves that a feasible budget stays feasible when increased.

The opening visit and every later visit count toward the total. A transition also incurs its change cost. The budget cannot disable player actions. A forced loop that charges on every visit eventually exhausts any finite budget. The search tracks the remaining balance, so a large budget can increase the number of states.

`Pricing.finish` applies when no listed action is playable. Stopping a recording midway leaves this check pending. `budgetDisplay_spec` proves that a ready table returns an allowed sequence with its exact accumulated cost within budget. The first safe reply in catalog order may cost more than the cheapest choice for a known route.

# Find the minimum live budget
%%%
tag := "assets-find-the-minimum-live-budget"
%%%

A player can keep entering rooms. Renting a costume costs one per entry. Buying it costs five at the start. The opening choice is permanent. A short search can verify that buying works before it can rule out renting at every lower budget.

Import `Gamelib.Verification.VariantBudget`.

```lean
namespace AssetsExamples.FindTheMinimumLiveBudget
open Gamelib

def rooms : System Bool Unit Unit := ⟨false,fun _ _ => some ⟨true,[]⟩⟩
def options := [false,true]
def styles : VariantPlan Bool Unit Unit Bool :=
  ⟨fun _ => options,fun _ _ _ before after => before == after⟩
def fees : VariantPlan.Pricing Bool Unit Unit Bool where
  visit entered buy :=
    if buy then (if entered then 0 else 5) else (if entered then 1 else 0)

def quote := styles.minimumBudget rooms [()] options fees
private def checkResult1 : Bool :=
  quote 1 10 matches .unresolved 2 (some (5,_))
#guard checkResult1
#guard quote 1 4 == .unresolved 2 none
#guard quote 4 4 == .overCap
private def checkResult2 : Bool :=
  quote 4 10 matches .minimum 5 _
#guard checkResult2
end AssetsExamples.FindTheMinimumLiveBudget
```

The last two arguments are exploration depth and inclusive budget cap. `minimumBudget_spec` gives these guarantees.

- `.minimum n table` returns a strategy at the least feasible budget. Every larger budget is feasible.
- `.overCap` rules out every budget through the cap.
- `.unresolved lower upper` rules out every budget below `lower`. The search at `lower` reached its depth limit. If `upper` contains an amount and a table, pass both to `budgetDisplay` for a verified strategy. Otherwise the cap itself was inconclusive.

The search uses binary probes. It checks the lower boundary first, then looks for a ready table if the boundary was inconclusive. The bounds need not be tight. They remain valid even if the search reaches its depth limit at scattered budgets.
