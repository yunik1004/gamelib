import VersoManual
import Gamelib.Core.CheckTable
import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.Assembly.Chain
import Gamelib.Presentation.Assembly.Slots
import Gamelib.Presentation.ContentRepair.Colors
import Gamelib.Presentation.RGB
import Gamelib.Presentation.Representation.Color
import Gamelib.Presentation.Representation.ColorConflict
import Gamelib.Presentation.Representation.ColorIssues
import Gamelib.Simulation.StateAudit
import Gamelib.Verification.Inspection.Conflict
import Gamelib.Verification.Inspection.Evidence
import Gamelib.Verification.Save.Checkpoints
import Gamelib.Verification.Save.Restore

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Strike timing and equipment appearance" =>

# Check impact timing across animation, sound and visual effects
%%%
tag := "assets-check-impact-timing"
%%%

The blade makes contact on frame 15 at 60 frames per second. Allow the
impact sound to start up to 10 milliseconds early or late. Require the
first spark to appear at contact or within one frame of the 24 fps
effect. All three clips start at the same time.

Import `Gamelib.Verification.Inspection.Conflict`, `Gamelib.Verification.Inspection.Evidence`.

```lean
namespace AssetsExamples.CheckImpactTiming
open Gamelib

def attack : Assembly String String Nat :=
  [⟨⟨"slash","",1⟩,[⟨"motion","swing"⟩,⟨"sound","clang"⟩,⟨"effect","sparks"⟩]⟩,
   ⟨⟨"swing","",4⟩,[]⟩, ⟨⟨"clang","",2⟩,[]⟩, ⟨⟨"sparks","",5⟩,[]⟩]

def motion : MountPath String String := ⟨"slash",["motion"]⟩
def sound : MountPath String String := ⟨"slash",["sound"]⟩
def effect : MountPath String String := ⟨"slash",["effect"]⟩

def swing : MarkerFacts String := ⟨TickGrid.ofNat 0 60,60,[⟨15,"contact"⟩]⟩
def clang (sample : Nat) : MarkerFacts String :=
  ⟨TickGrid.ofNat 0 48000,48000,[⟨sample,"onset"⟩]⟩
def sparks (frame : Nat) : MarkerFacts String :=
  ⟨TickGrid.ofNat 0 24,24,[⟨frame,"flash"⟩]⟩

#guard (swing.time "contact").toOption == some (1/4)
#guard (MarkerFacts.lag "contact" "onset" swing (clang 12480)).toOption == some (1/100)
#guard (MarkerFacts.lag "contact" "flash" swing (sparks 7)).toOption == some (1/24)

def sourceRows : List (AssetEvidence String Nat (MarkerFacts String)) := [⟨"swing",4,swing⟩]

def soundWindow : Interval Rat := ⟨-1/100,1/100,by decide +kernel⟩

def checkSound (sample : Nat) :=
  attack.pairEvidenceIssue? motion sound Asset.content
    [MarkerFacts.lagWithin "sound outside 10 ms" "contact" "onset" soundWindow]
    sourceRows [⟨"clang",2,clang sample⟩]

def checkEffect (frame : Nat) :=
  attack.pairEvidenceIssue? motion effect Asset.content
    [MarkerFacts.lagWithin "flash outside impact window" "contact" "flash"
      ⟨0,1/24,by decide +kernel⟩]
    sourceRows [⟨"sparks",5,sparks frame⟩]

#guard (checkSound 11520).isNone && (checkSound 12480).isNone
#guard checkSound 12481 == some (.failed motion sound ("swing",4) ("clang",2)
  [(0,"sound outside 10 ms")])
#guard (checkEffect 6).isNone && (checkEffect 7).isNone
#guard (checkEffect 5).isSome && (checkEffect 8).isSome

def invalidFrame : Bool :=
  match MarkerFacts.lag "contact" "flash" swing (sparks 24) with
  | .error (.target (.outside 24 24)) => true
  | _ => false

#guard invalidFrame
#guard (checkEffect 24).isSome

def audioGrid : MarkerFacts String := {clang 12481 with markers := []}

def soundRange : Bool :=
  match MarkerFacts.targetTicks "contact" soundWindow swing audioGrid with
  | .ok (some ticks) => ticks.first == 11520 && ticks.last == 12480
  | _ => false

def corrected : Bool :=
  match MarkerFacts.closestTick "contact" soundWindow swing audioGrid 12481 with
  | .ok (some sample) => sample == 12480 && (checkSound sample).isNone
  | _ => false

#guard soundRange
#guard corrected

def halfFrame (event : String) :=
  MarkerFacts.targetTicks event ⟨1/48,1/48,by decide +kernel⟩ swing (sparks 6)

def noPlacement : Bool :=
  match halfFrame "contact", halfFrame "unknown" with
  | .ok none, .error .missing => true
  | _, _ => false

#guard noPlacement

def contactRule := MarkerFacts.constraintFor "contact" soundWindow swing
def flashRule (frame : Nat) :=
  MarkerFacts.constraintFor "flash" ⟨0,1/200,by decide +kernel⟩ (sparks frame)

def alignSound : Bool :=
  let both := [contactRule,flashRule 6]
  match MarkerFacts.commonTicks both audioGrid,
        MarkerFacts.closestCommonTick both audioGrid 12481,
        MarkerFacts.placementConflict both audioGrid with
  | .ok (some ticks), .ok (some sample), .ok none =>
    ticks.first == 12000 && ticks.last == 12240 && sample == 12240
  | _, _, _ => false

def conflictingWindows : Bool :=
  let apart := [contactRule,flashRule 7]
  let missing := MarkerFacts.constraintFor "unknown" soundWindow swing
  match MarkerFacts.commonTicks apart audioGrid,
        MarkerFacts.placementConflict apart audioGrid,
        MarkerFacts.placementConflict (apart ++ [missing]) audioGrid,
        MarkerFacts.commonTicks [] audioGrid with
  | .ok none, .ok (some (.pair 1 0)), .error (2,.missing), .ok (some ticks) =>
    ticks.first == 0 && ticks.last == 47999
  | _, _, _, _ => false

def shortClip : Bool :=
  let both := [contactRule,flashRule 6]
  match MarkerFacts.placementConflict both {audioGrid with duration := 12000},
        MarkerFacts.placementConflict both {audioGrid with duration := 0} with
  | .ok (some (.single 1)), .ok (some .emptyClip) => true
  | _, _ => false

#guard alignSound
#guard conflictingWindows
#guard shortClip
end AssetsExamples.CheckImpactTiming
```

Give each {name Gamelib.MarkerFacts}`MarkerFacts` report a time grid, a duration
in ticks and a list of markers. Here the grid rates count frames or samples
per second. {name Gamelib.MarkerFacts.time}`MarkerFacts.time` adds the grid
origin to the marker tick divided by the rate. The contact time is exactly
one quarter of a second, or sample 12,000. Both endpoints of
{name Gamelib.MarkerFacts.lagWithin}`MarkerFacts.lagWithin` count, so sample
12,480 passes and the next sample fails.

{name Gamelib.Assembly.pairEvidenceIssue?}`Assembly.pairEvidenceIssue?` checks
the mounted revisions before comparing their markers. A failed timing rule
can mean a bad marker or a delay outside the allowed interval. To distinguish
them, call {name Gamelib.MarkerFacts.lag}`MarkerFacts.lag` on the reports.
It checks the source first, then the target, and subtracts source time from
target time. Each selected event must occur exactly once at a tick below
its clip's duration. The effect has frames 0 through 23, so frame 24 gives
a target error. Markers for other events do not affect this check.
{name Gamelib.MarkerFacts.lagWithin_iff}`MarkerFacts.lagWithin_iff` gives the
exact conditions for a passing pair, including both local tick bounds.

To move a late sound, use {name Gamelib.MarkerFacts.targetTicks}`MarkerFacts.targetTicks`
to find the inclusive range of valid samples. The search needs the source
marker and only the target grid and duration. You can plan the sound before
you have an onset marker. {name Gamelib.MarkerFacts.closestTick}`MarkerFacts.closestTick`
moves the request from sample 12,481 to 12,480. The example puts the onset
there and checks the mounted pair again.

A spark exactly 1/48 second after contact would fall halfway between
frames 6 and 7. The source marker exists, but no frame fits, so the result
is `.ok none`. An unknown source marker gives `.error .missing`.
{name Gamelib.MarkerFacts.targetTicks_spec}`targetTicks_spec` characterizes
the valid target ticks. {name Gamelib.MarkerFacts.closestTick_spec}`closestTick_spec`
guarantees the unique nearest valid tick when one exists.
{name Gamelib.MarkerFacts.lagWithin_iff_feasible}`lagWithin_iff_feasible`
proves that the timing rule passes exactly when the selected target marker
occurs once at a valid tick.

Now require the sound to start at the first spark or up to 5 milliseconds
later. Use {name Gamelib.MarkerFacts.constraintFor}`MarkerFacts.constraintFor`
for each source. With the spark on frame 6, the contact and spark windows
overlap from sample 12,000 through 12,240.
{name Gamelib.MarkerFacts.commonTicks}`MarkerFacts.commonTicks` returns that
range. {name Gamelib.MarkerFacts.closestCommonTick}`MarkerFacts.closestCommonTick`
moves the late onset to 12,240.

Frame 7 still passes the visual check, but its window starts at sample
14,000. No sample satisfies both rules. With no constraints, every sample
in the clip qualifies.
{name Gamelib.MarkerFacts.commonTicks_spec}`commonTicks_spec` characterizes
the shared range and {name Gamelib.MarkerFacts.closestCommonTick_spec}`closestCommonTick_spec`
gives the nearest sample when one exists.

Use {name Gamelib.MarkerFacts.placementConflict}`MarkerFacts.placementConflict`
to find out why placement failed. For frame 7, `.pair 1 0` identifies the
spark window first because it starts latest. The contact window ends
before it starts. Adding a missing source marker as the third constraint
gives an error at index 2 even though the first two windows never overlap.

With the spark back on frame 6, trim the clip to 12,000 samples. Its last
sample is 11,999. The spark requires sample 12,000 or later, so that
constraint fails on its own (`.single 1`). A zero-length clip gives `.emptyClip`.
{name Gamelib.MarkerFacts.placementConflict_spec}`placementConflict_spec`
proves that the reported constraints prevent placement.

# Show which color channels to change
%%%
tag := "assets-color-issues"
%%%

The lantern lens has blue set to 218. The team palette allows 220 or 240. The night scene requires 240. Check the channel edits for each failed rule before choosing a color for both.

Import `Gamelib.Presentation.Representation.ColorIssues`.

```lean
namespace AssetsExamples.ColorIssues
open Gamelib

def lens : Asset String (Visual String String RGB) :=
  ⟨"lens","",⟨"pane","glass",⟨0,100,218⟩⟩⟩
def day : RGB := ⟨0,100,220⟩
def night : RGB := ⟨0,100,240⟩
def rules : List (VisualRule String String String RGB) :=
  [.material "glass",.palette [day,night],.color night]

def report := VisualRule.issues rules lens
#guard report == [(1,.palette ⟨0,100,218⟩ [day,night]),(2,.color ⟨0,100,218⟩ night)]
#guard report.map (·.2.channelEdits?) ==
  [some [⟨.blue,218,220⟩],some [⟨.blue,218,240⟩]]
#guard VisualRule.repairColor? rules lens == some night
#guard VisualRule.issues rules (lens.recolor night) == []
end AssetsExamples.ColorIssues
```

{name Gamelib.VisualRule.issues}`VisualRule.issues` keeps the original zero-based rule indices. Rule 0 passes. For rule 1, {name Gamelib.VisualRule.Issue.channelEdits?}`channelEdits?` suggests 220 because it minimizes squared RGB distance within the palette. If two swatches tie, the first in the palette wins. Changing the blue byte to 220 would still fail rule 2. Use {name Gamelib.VisualRule.repairColor?}`repairColor?` to satisfy both.

An empty palette or a failed ID, geometry or material check gives `none` for the channel edits. No recoloring can fix that rule. These checks use declared RGB bytes. They do not sample the rendered lens.

# Repair a guard's sword color
%%%
tag := "assets-sword-color"
%%%

The guard must hold a steel sword in the right hand. A red crystal gem belongs in the sword's socket. The team palette allows blue or ice. The weapon palette allows blue or red. Only blue satisfies both.

Check the IDs along the path before trusting the gem. An axe with the same gem fails at depth one. Use the mount audit to check the shape, material and colors and to reject structural errors anywhere in the assembly.

Import `Gamelib.Core.CheckTable`, `Gamelib.Presentation.Assembly.Audit`, `Gamelib.Presentation.Assembly.Chain`, `Gamelib.Presentation.Representation.Color`.

```lean
namespace AssetsExamples.GuardSword
open Gamelib

inductive Id where | guard | sword | axe | gem deriving DecidableEq
inductive Slot where | rightHand | socket deriving DecidableEq
inductive Shape where | body | blade | head | stone deriving DecidableEq
inductive Surface where | cloth | steel | crystal deriving DecidableEq
abbrev Look := Visual Shape Surface RGB
abbrev Rig := Assembly Id Slot Look
abbrev Rule := VisualRule Id Shape Surface RGB

def blue : RGB := ⟨20,60,180⟩
def ice : RGB := ⟨160,200,240⟩
def faded : RGB := ⟨21,62,180⟩
def red : RGB := ⟨190,20,30⟩

def equip (weapon : Id) (tint : RGB) : Rig :=
  [⟨⟨.guard,"",⟨.body,.cloth,blue⟩⟩,[⟨.rightHand,weapon⟩]⟩,
   ⟨⟨weapon,"",⟨if weapon == .sword then .blade else .head,.steel,tint⟩⟩,[⟨.socket,.gem⟩]⟩,
   ⟨⟨.gem,"",⟨.stone,.crystal,red⟩⟩,[]⟩]

def chain (rig : Rig) :=
  rig.firstChainIssue? Asset.id .guard .guard [(.rightHand,.sword),(.socket,.gem)]

def blade : List Rule :=
  [.id .sword,.geometry .blade,.material .steel,.palette [blue,ice],.palette [blue,red]]
def spec : List (MountSpec Id Slot Rule) :=
  [⟨.guard,[.rightHand],blade,none⟩,
   ⟨.guard,[.rightHand,.socket],[.id .gem,.geometry .stone,.material .crystal,.color red],some []⟩]

def checks : List (Check Rig) :=
  [⟨"weapon",fun r => (chain r).isNone⟩,
   ⟨"mount rules",fun r => (r.audit VisualRule.accepts spec).isEmpty⟩]

#guard chain (equip .axe blue) == some (.mismatch 1 .sword .axe)
#guard Check.tableFailures checks [equip .sword blue,equip .sword faded,equip .axe blue] ==
  [⟨1,1,"mount rules"⟩,⟨2,0,"weapon"⟩,⟨2,1,"mount rules"⟩]

def fix (rig : Rig) : Option Rig := do
  let item ← rig.resolve .guard [.rightHand]
  let color ← VisualRule.repairColor? blade item
  let result := rig.editContent item.id fun look => { look with color }
  guard (Check.passes checks result)
  return result

#guard (fix (equip .sword faded)).map (·.resolve .guard [.rightHand]) ==
  some (some ⟨.sword,"",⟨.blade,.steel,blue⟩⟩)
#guard (fix (equip .axe blue)).isNone

def fakeGem := (equip .sword blue).editContent .gem fun look => { look with material := .cloth }
#guard chain fakeGem == none
#guard (fix fakeGem).isNone
end AssetsExamples.GuardSword
```

The table uses zero-based row and rule positions. Row 1 has the right sword in the wrong color. Row 2 fails both checks. Use {ref "verification-check-table"}[table diagnostics] to locate individual failures. The chain check uses the first matching part and slot at each depth. It accepts the fake gem because the ID matches. The mount audit rejects its cloth material. Only the audit checks the whole assembly.

`VisualRule.repairColor?` keeps a valid color. Otherwise it minimizes squared RGB distance among colors that satisfy every rule. Ties follow the first color constraint's order. See {ref "modeling-swatch-budget"}[swatch distance] for the units. A wrong ID, shape or material cannot be fixed by recoloring. The theorem `repairColor?_eq_none_iff` covers every RGB value.

The example edits the asset by ID and checks the resulting assembly again. All mounts that share that ID see the same edit. Include their requirements in the audit if they must also pass.

The following proof covers every starting RGB value for these two loadouts. Blue is feasible for the sword. Any other result would have to equal both ice and red. The axe fails the ID check for every color.

Continue in the same file.

```lean
namespace AssetsExamples.GuardSword
open Gamelib

theorem fix_sword (tint : RGB) : fix (equip .sword tint) = some (equip .sword blue) := by
  let item : Asset Id Look := ⟨.sword,"",⟨.blade,.steel,tint⟩⟩
  have lookup : (equip .sword tint).resolve .guard [.rightHand] = some item := rfl
  have repair : VisualRule.repairColor? blade item = some blue := by
    have h := VisualRule.repairColor?_spec blade item
    cases hit : VisualRule.repairColor? blade item with
    | none =>
      rw [hit] at h
      have impossible : true = false := h blue
      contradiction
    | some c =>
      rw [hit] at h
      have ok := h.1
      simp [blade,VisualRule.accepts,Asset.recolor,item] at ok
      have distinct : ice ≠ red := by decide
      grind
  simp only [fix,lookup,Option.bind_eq_bind,Option.bind_some,repair]
  rfl

theorem fix_axe (tint : RGB) : fix (equip .axe tint) = none := by
  let item : Asset Id Look := ⟨.axe,"",⟨.head,.steel,tint⟩⟩
  have lookup : (equip .axe tint).resolve .guard [.rightHand] = some item := rfl
  have repair : VisualRule.repairColor? blade item = none :=
    (VisualRule.repairColor?_eq_none_iff blade item).mpr fun _ => rfl
  simp only [fix,lookup,Option.bind_eq_bind,Option.bind_some,repair]
  rfl

end AssetsExamples.GuardSword
```

# Recolor a sword shared by two characters
%%%
tag := "assets-shared-sword"
%%%

The guard holds a sword that the scout wears on a belt. Both paths refer to the same asset ID. The guard can keep the original ice tint, but the scout allows only red or blue. To meet both requirements, change the sword to blue.

Import `Gamelib.Presentation.ContentRepair.Colors`, `Gamelib.Presentation.Representation.ColorConflict`.

```lean
namespace AssetsExamples.SharedSword
open Gamelib

abbrev Look := Visual String String RGB
abbrev Rule := VisualRule String String String RGB

def blue : RGB := ⟨20,60,180⟩
def ice : RGB := ⟨160,200,240⟩
def red : RGB := ⟨190,20,30⟩

def sword : Asset String Look := ⟨"sword","",⟨"blade","steel",ice⟩⟩
def rig : Assembly String String Look :=
  [⟨⟨"guard","",⟨"body","cloth",blue⟩⟩,[⟨"hand","sword"⟩]⟩,
   ⟨⟨"scout","",⟨"body","cloth",red⟩⟩,[⟨"belt","sword"⟩]⟩,
   ⟨sword,[]⟩]

def specs : List (MountSpec String String Rule) :=
  [⟨"guard",["hand"],[.palette [ice,blue]],none⟩,
   ⟨"scout",["belt"],[.palette [red,blue]],none⟩]

#guard rig.contentRules specs "sword" ==
  [(⟨"guard",["hand"]⟩,.palette [ice,blue]),
   (⟨"scout",["belt"]⟩,.palette [red,blue])]
#guard VisualRule.repairColor? (rig.sharedRules (specs.take 1) "sword") sword == some ice
#guard VisualRule.repairColor? (rig.sharedRules specs "sword") sword == some blue

def repaired := (rig.repairColors specs).toOption

#guard repaired.bind (·.resolve "guard" ["hand"]) == some (sword.recolor blue)
#guard repaired.bind (·.resolve "scout" ["belt"]) == some (sword.recolor blue)

def exclusive : List (MountSpec String String Rule) :=
  [⟨"guard",["hand"],[.material "steel",.color ice],none⟩,
   ⟨"scout",["belt"],[.color red],none⟩]

def conflictingPaths := do
  let rows := rig.contentRules exclusive "sword"
  let ids ← VisualRule.colorConflict? (rows.map Prod.snd) sword
  return ids.filterMap fun i => rows[i]?.map Prod.fst

#guard (rig.repairColors exclusive).toOption.isNone
#guard conflictingPaths == some [⟨"guard",["hand"]⟩,⟨"scout",["belt"]⟩]
end AssetsExamples.SharedSword
```

Use `contentRules` to keep each rule paired with its path. Use `sharedRules` for the same rules without paths. Both lists preserve specification order and repeated rules. They skip unresolved paths. The final audit in `repairColors` rejects missing paths, forbidden children and structural errors.

In the second request, the guard requires ice and the scout requires red. The conflict indices select the two color rules and omit the steel requirement. See {ref "modeling-color-conflict"}[incompatible palettes] to test whether dropping one rule fixes the whole list.

On success, `repairColors_resolve` proves that each path still leads to the same asset with a color no farther from its original RGB value than in any other passing recoloring. By `repairColors_unchanged`, an assembly that passes already stays intact. The result covers the supplied specifications. It does not compare colors across different asset IDs.

On failure, the error list describes the remaining violations after other assets have received their proposed colors. No edited assembly accompanies the error. By `repairColors_iff`, no RGB-only edit can pass the entire audit.

# Check an equipped hat on the model and HUD
%%%
tag := "assets-check-equipped-model-and-icon"
%%%

The courier swaps a blue cap for an amber hood, then removes the hood.
Require a mesh on the model and a sprite on the HUD. Both must match the equipped style and color after each input.
When the player removes the hat, require both slots to be empty.

Import `Gamelib.Presentation.Assembly.Slots`, `Gamelib.Simulation.StateAudit`, `Gamelib.Verification.Save.Restore`, `Gamelib.Verification.Save.Checkpoints`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.EquippedHat
open Gamelib

abbrev Look := String × RGB
def cap : Look := ("cap",⟨0,100,220⟩)
def hood : Look := ("hood",⟨230,160,50⟩)

inductive Role where
  | mesh | sprite
  deriving DecidableEq

structure Outfit where
  equipped : Option Look
  model : Option String
  icon : Option String
  deriving DecidableEq

def parts (s : Outfit) : Assembly String String (Visual String Role RGB) :=
  [⟨⟨"courier","",⟨"body",.mesh,cap.2⟩⟩, (s.model.map (Mount.mk "head")).toList⟩,
   ⟨⟨"hud","",⟨"panel",.sprite,cap.2⟩⟩, (s.icon.map (Mount.mk "hat")).toList⟩,
   ⟨⟨"cap-model","",⟨"cap",.mesh,cap.2⟩⟩,[]⟩,
   ⟨⟨"cap-icon","",⟨"cap",.sprite,cap.2⟩⟩,[]⟩,
   ⟨⟨"blue-hood","",⟨"hood",.mesh,cap.2⟩⟩,[]⟩,
   ⟨⟨"hood-model","",⟨"hood",.mesh,hood.2⟩⟩,[]⟩,
   ⟨⟨"hood-icon","",⟨"hood",.sprite,hood.2⟩⟩,[]⟩]

def check (s : Outfit) :=
  (parts s).firstSlotIssue? (fun a => ((a.content.geometry,a.content.color),a.content.material))
    [⟨⟨"courier",[]⟩,"head",s.equipped.map (·,.mesh)⟩,
     ⟨⟨"hud",[]⟩,"hat",s.equipped.map (·,.sprite)⟩]

def bare : Outfit := ⟨none,none,none⟩
#guard (check bare).isNone
#guard check {bare with icon := some "hood-icon"} ==
  some (.mismatch 1 none (some (hood,.sprite)))
#guard check {bare with model := some "missing"} == some (.broken 0 (.missingPart "missing"))
#guard check ⟨some hood,some "blue-hood",some "hood-icon"⟩ ==
  some (.mismatch 0 (some (hood,.mesh)) (some (("hood",cap.2),.mesh)))
#guard check ⟨some hood,some "hood-icon",some "hood-model"⟩ ==
  some (.mismatch 0 (some (hood,.mesh)) (some (hood,.sprite)))
#guard check ⟨some cap,some "cap-model",some "cap-model"⟩ ==
  some (.mismatch 1 (some (cap,.sprite)) (some (cap,.mesh)))

inductive Action where
  | wearCap | wearHood | remove
  deriving DecidableEq

def game (refreshIcon : Bool) : Gamelib.System Outfit Action Unit :=
  ⟨bare,fun s action =>
    let next : Outfit := match action with
      | .wearCap => ⟨some cap,some "cap-model",some "cap-icon"⟩
      | .wearHood => ⟨some hood,some "hood-model",if refreshIcon then some "hood-icon" else s.icon⟩
      | .remove => bare
    some ⟨next,[]⟩⟩

def inputs : List Action := [.wearCap,.wearHood,.remove]
def audit (refreshIcon : Bool) := (game refreshIcon).firstStateIssue? check inputs

#guard (audit true).isNone
#guard audit false ==
  some (.after 1 .wearHood ⟨some hood,some "hood-model",some "cap-icon"⟩
    (.mismatch 1 (some (hood,.sprite)) (some (cap,.sprite))))

#guard (game false).endpoint bare inputs == some bare

theorem freshIcon (actions : List Action) :
    (game true).firstStateIssue? check actions = none := by
  rw [System.firstStateIssue?_eq_none]
  intro pre hpre
  clear hpre
  suffices ∀ s, check s = none →
      ∃ t, (game true).endpoint s pre = some t ∧ check t = none from
    this bare rfl
  induction pre with
  | nil => exact fun s ok => ⟨s,rfl,ok⟩
  | cons a rest ih =>
    intro s _
    cases a
    · exact ih ⟨some cap,some "cap-model",some "cap-icon"⟩ rfl
    · exact ih ⟨some hood,some "hood-model",some "hood-icon"⟩ rfl
    · exact ih bare rfl

end AssetsExamples.EquippedHat
```

{name Gamelib.Assembly.firstSlotIssue?}`firstSlotIssue?` distinguishes a missing asset record from an empty slot.
In this example the author records the mesh or sprite role in `Visual.material`. Swapping the mesh and sprite or using the mesh in both slots fails even when style and color match.
The first index in the replay failure identifies the second input, `.wearHood`. The second index identifies the HUD requirement.
Checking only the final outfit would miss the stale cap icon because `.remove` clears both slots.
{name Gamelib.System.firstStateIssue?}`firstStateIssue?` checks the initial state and every step of this input sequence.

`freshIcon` proves that the model and HUD agree with the equipment state after every prefix of any finite input sequence in `game true`. It checks the declared geometry, color and role for all three actions. It does not inspect mesh or sprite files.

# Restore the equipped hat and its icon
%%%
tag := "assets-restore-equipped-icon"
%%%

Save the equipped style and color. On load, rebuild the mesh and icon references from that pair.
Check the equipped item first. A decoder that drops the hood and clears both slots would pass the slot checks alone.

Continue in the same file.

```lean
namespace AssetsExamples.EquippedHat
open Gamelib

inductive LoadIssue where
  | changedItem
  | slot (issue : SlotIssue String String (Look × Role))
  deriving DecidableEq

def validate (before restored : Outfit) : Option LoadIssue :=
  if before.equipped != restored.equipped then some .changedItem
  else (check restored).map .slot

abbrev Save := SaveCodec Outfit (Option Look)
def rebuild : Save where
  encode := Outfit.equipped
  decode
    | none => some bare
    | some item =>
      if item == cap then some ⟨some cap,some "cap-model",some "cap-icon"⟩
      else if item == hood then some ⟨some hood,some "hood-model",some "hood-icon"⟩
      else none

def wearingHood : Outfit := ⟨some hood,some "hood-model",some "hood-icon"⟩
def stale := { wearingHood with icon := some "cap-icon" }
def copied := { wearingHood with icon := some "hood-model" }
#guard validate wearingHood copied ==
  some (.slot (.mismatch 1 (some (hood,.sprite)) (some (hood,.mesh))))
#guard rebuild.decode (rebuild.encode stale) == some wearingHood
#guard (rebuild.checkRestore validate stale).isNone

def wrongIcon : Save :=
  { rebuild with
    decode := fun data => if data == some hood then some stale else rebuild.decode data }
def lostItem : Save := { rebuild with decode := fun _ => some bare }

def checkpoints (codec : Save) :=
  codec.firstRestoreIssue? (game true) (fun _ => true) validate inputs

#guard (checkpoints rebuild).isNone
#guard checkpoints wrongIcon ==
  some (.after 1 .wearHood wearingHood
    (.rejected (some hood) stale (.slot (.mismatch 1 (some (hood,.sprite)) (some (cap,.sprite))))))
#guard checkpoints lostItem ==
  some (.after 0 .wearCap ⟨some cap,some "cap-model",some "cap-icon"⟩
    (.rejected (some cap) bare .changedItem))

theorem repairAcrossReplays (refresh : Bool) :
    rebuild.Restores (game refresh) (fun _ => true) validate := by
  intro s reach _
  cases reach with
  | start => rfl
  | @next s a c _ step =>
    cases a <;> simp [game] at step <;> subst c <;> rfl

theorem repairAtEachCheckpoint (refresh : Bool) (path : List Action)
    (out : Change Outfit Unit) (run : (game refresh).replay path = some out) :
    rebuild.firstRestoreIssue? (game refresh) (fun _ => true) validate path = none :=
  (rebuild.restores_iff_firstRestoreIssue ..).mp (repairAcrossReplays refresh) path out run

end AssetsExamples.EquippedHat
```

Here the player can save at the start and after every input.
{name Gamelib.SaveCodec.firstRestoreIssue?}`firstRestoreIssue?` finds the stale icon after the swap and the lost item after the first input.
{name Gamelib.SaveCodec.checkRestore}`checkRestore` accepts a repaired icon because the equipped item survives and the restored mesh and sprite match it.

The successful run covers four checkpoints in this recording. After each check, gameplay continues from the original state. The decoded copy never replaces it.
`repairAcrossReplays` proves that `rebuild` preserves the item and restores matching slots in every reachable state, even when gameplay left the old icon on screen. The proof checks the initial state and each possible last action. `repairAtEachCheckpoint` uses {name Gamelib.SaveCodec.restores_iff_firstRestoreIssue}`restores_iff_firstRestoreIssue` to apply that result to every successful recording.
