import VersoManual
import Gamelib.Logic.Basic
import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.RGB
import Gamelib.Verification.Inspection.Evidence
import Gamelib.Verification.MountWaivers
import Gamelib.Verification.Mounts.Replay
import Gamelib.Verification.VariantPlan.Budget
import Gamelib.Verification.VariantPlan.Strategy

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Inventory rules and mounts" =>
%%%
tag := "assets-inventory-rules-and-mounts"
%%%

Check what a character carries, where each asset is mounted and which exceptions a game state permits.

# Require exactly one matching accessory
%%%
tag := "assets-require-exactly-one-matching-accessory"
%%%

Import `Gamelib.Logic.Basic`.

```lean
namespace AssetsExamples.RequireExactlyOneMatchingAccessory
open Gamelib

inductive Tag where
  | avatar | blue

def look : LinkRule Tag Unit :=
  ⟨.has .avatar,⟨1,1,by decide⟩,(),⟨1,1,by decide⟩,.has .blue⟩

def scene (ids : List Nat) : Graph Nat Tag Unit where
  nodes := ids
  has i tag := match tag with
    | .avatar => i == 0
    | .blue => i == 1
  link i _ j := i == 0 && j != 0

def needsBlue : Rule Tag Unit := .whenTrue (.has .avatar) (.needs () (.has .blue))
#guard violations (scene [0]) needsBlue == [0]
#guard violations (scene [0,1,2]) needsBlue == []

#guard (scene [0,1]).accepts look
#guard !(scene [0,1,2]).accepts look
#guard (scene [0,1,2]).wrongCounts look == [0]
#guard (scene [0,1,2]).wrongTargets look 0 == [2]
end AssetsExamples.RequireExactlyOneMatchingAccessory
```

Node 0 needs a blue accessory. With only node 0, {name Gamelib.violations}`violations` reports the avatar. Adding nodes 1 and 2 satisfies {name Gamelib.Rule.needs}`Rule.needs` because node 1 is blue. The stricter rule rejects the extra accessory. `Graph.accepts` also rejects duplicate node IDs, checks both inclusive count ranges and tests every target. Both operations inspect only registered nodes. Set the minimum source count to one when a missing source must fail.

Use `Assembly.mount` when the relation has a specific slot path. Unlike the first-match lookup in `resolve`, it rejects any assembly issue, including an unrelated cycle. A successful `Mounted` value carries evidence of the path, structural validity and the payload check.

# Check a character and its mounted assets
%%%
tag := "assets-check-a-character-and-its-mounted-assets"
%%%

The courier carries a brass lantern in the right hand. Its glass must use one of two blue shades. Only the right hand may have an attachment on the courier, and nothing may attach to the glass.

Import `Gamelib.Presentation.Assembly.Audit`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.CheckACharacterAndItsMountedAssets
open Gamelib

inductive PartId where
  | courier | lamp | lens
  deriving DecidableEq
inductive Slot where
  | rightHand | leftHand | window
  deriving DecidableEq
inductive Shape where
  | body | lantern | pane
  deriving DecidableEq
inductive Surface where
  | cloth | brass | glass
  deriving DecidableEq

abbrev Look := VisualRule PartId Shape Surface RGB
def blue : RGB := ⟨0,100,220⟩
def ice : RGB := ⟨180,220,255⟩
def amber : RGB := ⟨230,160,50⟩

def courier (tint : RGB) : Assembly PartId Slot (Visual Shape Surface RGB) :=
  [⟨⟨.courier,"",⟨.body,.cloth,blue⟩⟩,[⟨.rightHand,.lamp⟩]⟩,
   ⟨⟨.lamp,"",⟨.lantern,.brass,amber⟩⟩,[⟨.window,.lens⟩]⟩,
   ⟨⟨.lens,"",⟨.pane,.glass,tint⟩⟩,[]⟩]

def outfit : List (MountSpec PartId Slot Look) :=
  [⟨.courier,[],[],some [.rightHand]⟩,
   ⟨.courier,[.rightHand],[.id .lamp,.geometry .lantern,.material .brass,.color amber],none⟩,
   ⟨.courier,[.rightHand,.window],[.material .glass,.palette [blue,ice]],some []⟩]

#guard (courier ice).audit VisualRule.accepts outfit == []
#guard (courier amber).audit VisualRule.accepts outfit ==
  [.atPath .courier [.rightHand,.window] (.rejected .lens (.palette [blue,ice]))]
end AssetsExamples.CheckACharacterAndItsMountedAssets
```

Each `MountSpec` requires the full path to exist even when the rule list is empty. Use `[]` for the root path. The optional slot list restricts immediate children. Use `none` to allow any children and `some []` to require a leaf. Listing a slot permits it. Add a path through that slot to require it.

`Assembly.audit` checks the assembly structure once. If it finds structural errors, it returns those errors and skips path checks. Otherwise it reports the first missing step on each unresolved path, every failed rule and each unexpected child. Shared assets retain the path of each failed request.

`audit_iff` characterizes an empty report. By `audit_resolves`, all rules for a path hold on the same asset. Supply a custom rule type and a function from a rule and an asset to `Bool` for other payloads. These checks cover declared asset data. They do not inspect rendered pixels or infer properties from the intent string.

# Check the equipped sword and its HUD icon against measured revisions
%%%
tag := "assets-inspect-mounted-loadout"
%%%

The hero carries revision 7 of the sword. The HUD uses revision 3 of its icon.
An image report for revision 2 cannot certify the current icon, even if every pixel check passes.
Store the revision in each asset's content and keep mesh and image measurements in separate lists.

Import `Gamelib.Verification.Inspection.Evidence`.

```lean
namespace AssetsExamples.InspectLoadout
open Gamelib

inductive Id where
  | hero | sword | hud | icon
  deriving DecidableEq, Hashable

def loadout : Assembly Id String Nat :=
  [⟨⟨.hero,"",1⟩,[⟨"hand",.sword⟩]⟩, ⟨⟨.sword,"",7⟩,[]⟩,
   ⟨⟨.hud,"",1⟩,[⟨"weapon",.icon⟩]⟩, ⟨⟨.icon,"",3⟩,[]⟩]
def hand : MountPath Id String := ⟨.hero,["hand"]⟩
def weapon : MountPath Id String := ⟨.hud,["weapon"]⟩
def blue : RGB := ⟨0,100,220⟩

def mesh : MeshFacts :=
  ⟨300,[⟨"blade","steel",some blue,⟨⟨0,0,0⟩,⟨4,90,1⟩⟩,500⟩]⟩
def image : ImageFacts :=
  ⟨32,32,400,380,some ⟨2,2,28,28⟩,some blue,300⟩
def modelChecks : Inspection MeshFacts :=
  [MeshFacts.budget 400 600, MeshFacts.component "blade" "steel",
   MeshFacts.materialColor "steel" blue 0]
def iconChecks : Inspection ImageFacts :=
  [ImageFacts.dimensions 32 32, ImageFacts.transparentMargin 2, ImageFacts.color blue 0 300]

def audit (models : List (AssetEvidence Id Nat MeshFacts))
    (icons : List (AssetEvidence Id Nat ImageFacts)) :=
  [loadout.evidenceIssue? hand Asset.content modelChecks models,
   loadout.evidenceIssue? weapon Asset.content iconChecks icons].filterMap id

def models : List (AssetEvidence Id Nat MeshFacts) := [⟨.sword,7,mesh⟩]
#guard audit models [⟨.icon,2,image⟩] == [.evidence weapon (.stale .icon 3 [2])]
#guard audit models [⟨.icon,2,image⟩,⟨.icon,3,image⟩] == []
#guard audit [⟨.sword,7,{mesh with vertices := 401}⟩] [] ==
  [.evidence hand (.failed .sword 7 [(0,"budget 400 vertices, 600 triangles")]),
   .evidence weapon (.missing .icon 3)]

def measured := AssetEvidence.index models
def mounts := loadout.index
#guard (measured.evidenceIssue? modelChecks .sword 7).isNone
#guard measured.evidenceIssue? modelChecks .sword 8 == some (.stale .sword 8 [7])
#guard (mounts.evidenceIssue? hand Asset.content modelChecks measured).isNone
#guard mounts.evidenceIssue? hand Asset.content [MeshFacts.budget 200 600] measured ==
  some (.evidence hand (.failed .sword 7 [(0,"budget 200 vertices, 600 triangles")]))

def sameColor (m : MeshFacts) (i : ImageFacts) : Bool :=
  match m.select "blade" with
  | [blade] => i.consistent && blade.diffuse.any (fun rgb => i.dominant == some rgb)
  | _ => false

def pairChecks : Inspection (MeshFacts × ImageFacts) :=
  [⟨"Expected matching blade and icon colors", fun pair => sameColor pair.1 pair.2⟩]

def compareReports := loadout.pairEvidenceIssue? hand weapon Asset.content pairChecks
def icons : List (AssetEvidence Id Nat ImageFacts) := [⟨.icon,3,image⟩]
def recolor (color : Option RGB) : MeshFacts :=
  {mesh with parts := mesh.parts.map fun part => {part with diffuse := color}}
def gold : RGB := ⟨240,180,20⟩
def mismatch : PairEvidenceIssue Id String Nat :=
  .failed hand weapon (.sword,7) (.icon,3) [(0,"Expected matching blade and icon colors")]

#guard compareReports [⟨.sword,7,recolor (some gold)⟩]
  [⟨.icon,3,{image with dominant := some gold}⟩] == none
#guard compareReports [⟨.sword,7,recolor (some gold)⟩] icons == some mismatch
#guard compareReports [⟨.sword,7,recolor none⟩]
  [⟨.icon,3,{image with dominant := none, dominantCount := 0, opaqueCount := 0}⟩] == some mismatch
#guard compareReports [] [] == some (.left (.evidence hand (.missing .sword 7)))
#guard compareReports models [] == some (.right (.evidence weapon (.missing .icon 3)))

example : mounts.pairEvidenceIssue? hand weapon Asset.content pairChecks measured
    (AssetEvidence.index icons) = compareReports models icons :=
  loadout.index_pairEvidenceIssue? hand weapon Asset.content pairChecks models icons
end AssetsExamples.InspectLoadout
```

{name Gamelib.Assembly.evidenceIssue?}`Assembly.evidenceIssue?` follows the first matching
link at each step and reads the mounted asset's ID and revision. A broken path gives
`.broken` before any measurement check runs. Check the assembly separately for duplicate
declarations and verify which weapon should occupy the hand.

Each {name Gamelib.AssetEvidence}`AssetEvidence` record describes one ID and revision.
{name Gamelib.Inspection.evidenceIssue?}`Inspection.evidenceIssue?` requires one exact
match even when the inspection has no rules. An absent ID gives `.missing`.
If the ID exists only at other revisions, `.stale` lists those revisions in input order.
Two or more exact matches give `.ambiguous`, even if the measurements agree.
With one match, `.failed` lists every failed rule by zero-based index and message.

The third audit flags both the mesh with 401 vertices and the missing icon report.

Use {name Gamelib.Assembly.pairEvidenceIssue?}`Assembly.pairEvidenceIssue?` when
the icon should follow the equipped blade's color. Here the pair rule requires
exactly one blade, a consistent image report and two measured colors.
It compares the blade's diffuse color with the icon's dominant opaque color.
Two gold measurements pass even though the earlier checks require blue.
Two absent measurements fail.

The pair check resolves the left path and its evidence first, then the right.
If both reports are missing, you see the missing sword report first.
With one matching report per side, the check runs all pair rules.
A `.failed` result lists each failed rule in order and identifies both
assets by mount path, ID and revision.
{name Gamelib.Assembly.pairEvidenceIssue?_eq_none_iff}`Assembly.pairEvidenceIssue?_eq_none_iff`
proves that success requires both paths to resolve, one matching report
per side and every pair rule to pass. An empty rule list still checks both reports.

For repeated checks, build {name Gamelib.AssetEvidence.index}`AssetEvidence.index` once per
measurement list. The same record passes a budget of 400 vertices and fails at 200.
The index stores a count for duplicate records and keeps each ID's revision list in
input order. Repeated stale lookups reuse that list. Printing the full history
still visits every revision.
{name Gamelib.Assembly.index_evidenceIssue?}`Assembly.index_evidenceIssue?` proves that using
both indexes gives the same diagnostic as scanning the lists.
{name Gamelib.Assembly.index_pairEvidenceIssue?}`Assembly.index_pairEvidenceIssue?`
gives the same guarantee for {name Gamelib.Assembly.Index.pairEvidenceIssue?}`Assembly.Index.pairEvidenceIssue?`
with a separate evidence index for each side. Rebuild the evidence index
when the records change. Rebuild the mount index when the loadout changes.

{name Gamelib.Assembly.evidenceIssue?_eq_none_iff}`Assembly.evidenceIssue?_eq_none_iff`
ties a clean result to a resolved path, one matching record and passing checks.
The caller reads the files and assigns revision IDs. These checks cannot verify the
origin of the measurements or recognize a sword from its shape.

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

# Choose a theme before the next player input
%%%
tag := "assets-choose-a-theme-before-the-next-player-input"
%%%

A player can enter a snowfield or a forest. Each destination requires a matching cloak. If the cloak cannot change after the player chooses a route, every recorded route has a solution but no opening cloak works for both routes.

Import `Gamelib.Verification.VariantPlan.Strategy`.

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

Reuse the same ready table for every input. `display_spec` verifies each choice against the state and transition rules. `display_prefix` proves that extending a recording keeps the earlier choices. To update one step at a time, use `(plan.online game actions catalog).reply` with the table. Start with state `none` and input `none`, then pass the returned state and `some action` for each move.

# Budget for every player branch
%%%
tag := "assets-budget-for-every-player-branch"
%%%

The player chooses a snowfield or a forest after the opening scene. Starting with the matching cloak costs nothing. Changing to the snow cloak costs two, while changing to the forest cloak costs seven. Each known route admits a free choice. To cover both routes with one opening choice, start with the forest cloak and reserve two.

Import `Gamelib.Verification.VariantPlan.Budget`.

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

Import `Gamelib.Verification.VariantPlan.Budget`.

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
