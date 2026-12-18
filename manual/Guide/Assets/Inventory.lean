import VersoManual
import Gamelib.Logic.Basic
import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.ParticleMotion
import Gamelib.Presentation.PoseBlend
import Gamelib.Presentation.RGB
import Gamelib.Presentation.Surface
import Gamelib.Verification.Inspection.Evidence

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Inventory rules and mounts" =>
%%%
tag := "assets-inventory-rules-and-mounts"
%%%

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

# Check a sword strike from material to sparks
%%%
tag := "assets-sword-strike"
%%%

The sword uses a blue steel tint and a normal map stored as data.
At tick 15 the hand reaches halfway between the guard and thrust poses.
Use the grip position to solve the elbow bend. Start a spark two units
beyond the grip along the blade.

Import `Gamelib.Presentation.Surface`, `Gamelib.Presentation.PoseBlend`, `Gamelib.Presentation.ParticleMotion`.

```lean
namespace AssetsExamples.SwordStrike
open Gamelib

def steel : RGB := ⟨90,150,210⟩
def normal : Surface.Texture String := {id := "blade-normal", encoding := .data}
def sword : Visual String (Surface String String String) RGB :=
  ⟨"longsword",⟨"metal",[("normal",normal)],
    [("metallic",.scalar (4/5)),("roughness",.scalar (1/5))]⟩,steel⟩

def style : List (Surface.Rule String String String) :=
  [.shader "metal",.texture "normal" normal,.palette [steel],
   .parameter "metallic" (.scalar (4/5)),.scalar "roughness" ⟨0,1/5,by decide +kernel⟩]

#guard (Surface.issues style sword).isEmpty
#guard Surface.issues style {sword with material.textures := []} == [(1,.texture "normal" [])]

def strike : Animation.BlendTree String Nat :=
  .mix (fun tick bone => if bone == "hand" then (tick : Rat) / 30 else 0)
    (.leaf fun _ bone => if bone == "hand" then {position := ⟨4,0,0⟩} else {})
    (.leaf fun _ _ => {position := ⟨8,0,0⟩})

def grip := strike.sample 15 "hand"
def arm : Animation.TwoBone := ⟨⟨0,0,0⟩,⟨5,0,0⟩,⟨10,0,0⟩⟩
#guard (strike.sample 15 "foot").position == ⟨0,0,0⟩
#guard arm.solve? grip.position ⟨0,1,0⟩ == some ⟨arm.root,⟨3,4,0⟩,⟨6,0,0⟩⟩
#guard (arm.solve? ⟨11,0,0⟩ ⟨0,1,0⟩).isNone

def sparks : Particle.Emitter String :=
  {id := "steel", start := 15, lifetime := 3, burst := 1}
def flight : Particle.Motion :=
  {origin := grip.point ⟨2,0,0⟩, velocity := ⟨1,2,0⟩, acceleration := ⟨0,-1,0⟩}
def glow : Animation.Clip Particle.Appearance :=
  { first := ⟨2,⟨1,1,0⟩,1⟩
    rest := [⟨2,⟨0,⟨1,0,0⟩,0⟩⟩]
    duration := 3
    positive := by decide
    ordered := by simp
    inside := by simp }

def sparkAt := sparks.sample? flight glow.index 15 0
#guard sparkAt 16 == some ⟨⟨9,3/2,0⟩,⟨1,1,0⟩,⟨1,⟨1,1/2,0⟩,1/2⟩⟩
#guard (sparkAt 18).isNone
end AssetsExamples.SwordStrike
```

{name Gamelib.Surface.issues}`Surface.issues` reports the missing normal map at rule
index 1. Duplicate bindings also fail. The check uses the declared inputs and
cannot verify the texture file or the rendered color.

{name Gamelib.Animation.BlendTree.sample}`BlendTree.sample` takes a separate weight
for each bone. Here both poses use the same world frame.
{name Gamelib.Animation.TwoBone.solve?}`TwoBone.solve?` bends the elbow toward
the pole above the shoulder. Both links have length five, so a grip eleven units
away is out of reach. A reachable grip can also give `none` if the bend direction
is ambiguous or the calculation needs an irrational square root. For the latter,
{ref "assets-radical-joint"}[keep the exact bend or request a numeric pose].

{name Gamelib.Particle.Emitter.sample?}`Emitter.sample?` selects birth tick 15 and
ordinal 0. At tick 16 the spark has moved for one tick under constant acceleration.
Size, linear RGB and opacity are halfway between the two keys. At tick 18
the spark has expired.
