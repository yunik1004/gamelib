import VersoManual
import Gamelib.Presentation.Assembly.Pairs
import Gamelib.Presentation.Assembly.Quotas
import Gamelib.Presentation.RGB
import Gamelib.Verification.Mounts.Appearance
import Gamelib.Verification.Mounts.Ledger
import Gamelib.Verification.Mounts.Replay
import Gamelib.Verification.Relocation.Audit
import Gamelib.Verification.Relocation.Diagnostics
import Gamelib.Verification.Relocation.Loadout
import Gamelib.Verification.Relocation.Placement
import Gamelib.Verification.ReplayAudit.Changes

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Inventory transfers and attachments" =>

# Find the first input sequence that leaves a sword the wrong color
%%%
tag := "assets-find-appearance-issue"
%%%

A guard draws a steel sword and then charges it. Drawing moves the sword from the belt to the right hand. Charging should turn the blade blue. In this version the scene keeps the original gray blade.

Import `Gamelib.Verification.Mounts.Appearance`.

```lean
namespace AssetsExamples.MountAppearance
open Gamelib

def gray : RGB := ⟨150,150,150⟩
def blue : RGB := ⟨0,100,220⟩
def game : System Nat String Unit where
  initial := 0
  step phase input := match phase,input with
    | 0,"draw" => some ⟨1,[]⟩
    | 1,"charge" => some ⟨2,[]⟩
    | _,_ => none

def slot (phase : Nat) := if phase == 0 then "belt" else "right"
def sword (phase : Nat) : MountPath String String := ⟨"guard",[slot phase]⟩
def scene (phase : Nat) : Assembly String String (Visual String String RGB) :=
  [⟨⟨"guard","",⟨"body","cloth",gray⟩⟩,[⟨slot phase,"sword"⟩]⟩,
   ⟨⟨"sword","",⟨"blade","steel",gray⟩⟩,[]⟩]
def rules (phase : Nat) : List (VisualRule String String String RGB) :=
  [.id "sword",.material "steel",.color (if phase == 2 then blue else gray)]

def search := Assembly.findAppearanceIssue scene sword rules game ["draw","charge"]
#guard search 1 == .cutoff
#guard search 2 == .found ["draw","charge"] 2 (.rejected (sword 2) "sword" 2 (.color gray blue))
#guard (scene 0).firstAppearanceIssue? (sword 1) (rules 1) ==
  some (.broken (sword 1) (.missingSlot "guard" "right"))
end AssetsExamples.MountAppearance
```

{name Gamelib.Assembly.findAppearanceIssue}`Assembly.findAppearanceIssue` checks the opening state and searches through the inclusive input limit. At depth one, the search leaves the charge untested. At depth two, it returns a shortest failing sequence, the phase and the first failed rule. Rule 2 counts from zero. The {ref "assets-color-issues"}[channel edits] for that rule describe the change from gray to blue.

For a single state, use {name Gamelib.Assembly.firstAppearanceIssue?}`firstAppearanceIssue?`. Asking for the right hand before drawing gives a missing slot. The check follows the first matching path and stops at the first failure. Run {ref "assets-check-a-character-and-its-mounted-assets"}[the assembly audit] to catch duplicate slots and unrelated broken links.

# Check a carried item across game states
%%%
tag := "assets-check-a-carried-item-across-game-states"
%%%

The courier moves a lantern from one hand to the other. Either blue tint is valid in each pose. During a handoff, the lantern must keep its ID and color.

Import `Gamelib.Verification.Mounts.Replay`, `Gamelib.Verification.ReplayAudit.Changes`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.CheckACarriedItemAcrossGameStates
open Gamelib

abbrev Look := Visual String String RGB
abbrev Rule := VisualRule String String String RGB
abbrev Plan := MountPlan Bool Unit Unit String String Look Rule VisualRelation

def blue : RGB := ⟨0,100,220⟩
def ice : RGB := ⟨180,220,255⟩
def hand (right : Bool) := if right then "right" else "left"

def pose (right : Bool) (tint : RGB) : Assembly String String Look :=
  [⟨⟨"body","",⟨"courier","cloth",blue⟩⟩,[⟨hand right,"lamp"⟩]⟩,
   ⟨⟨"lamp","",⟨"lantern","glass",tint⟩⟩,[]⟩]

def carry (tint : RGB) : Plan where
  parts right := pose right (if right then tint else blue)
  accept := VisualRule.accepts
  rules s := [⟨"body",[hand s],[.geometry "lantern",.palette [blue,ice]],some []⟩]
  compare := VisualRelation.accepts
  changes s _ out := [⟨⟨"body",[hand s]⟩,⟨"body",[hand out.state]⟩,
    [.same .id,.same .color]⟩]

def game : System Bool Unit Unit := ⟨false,fun s _ => some ⟨!s,[]⟩⟩

#guard (carry ice).audit false == []
#guard (carry ice).audit true == []
#guard (carry ice).findIssue game [()] 2 == .found [()]
#guard (carry ice).diagnose game [()] ==
  some (.comparison (.rejected ⟨"body",["left"]⟩ ⟨"body",["right"]⟩
    "lamp" "lamp" (.same .color)))
#guard (carry blue).findIssue game [()] 2 == .unreachable

-- The destination pose uses the wrong geometry and a tint outside the palette.
def faulty : Plan := {carry blue with
  rules := fun right =>
    if right then [⟨"body",["right"],[.geometry "beacon",.palette [ice]],some []⟩]
    else (carry blue).rules false}

def palette : MountChangeIssue String String Rule VisualRelation → Option String
  | .after (.atPath _ _ (.rejected id (.palette _))) => some id
  | _ => none

#guard (faulty.replayAudit.filterMap palette).diagnose game [()] == none
def tints := faulty.fullAudit.filterEach palette
#guard tints.findIssue game [()] 1 == .found [()]
#guard tints.inspect game [()] == .failed 0 false () true [] ["lamp"]

-- Start in the faulty pose. The fault disappears and then returns.
def startRight := {game with initial := true}
#guard (ReplayAudit.regressions faulty.audit).findIssue startRight [()] 2 == .found [(),()]
#guard (ReplayAudit.regressions (carry ice).audit).findIssue game [()] 2 == .unreachable

abbrev Fault := MountIssue String String Rule

def identityOf : Fault → (String × Rule) ⊕ Fault
  | .atPath _ _ (.rejected id rule) => .inl (id,rule)
  | other => .inr other

def bothHands : Plan := {carry blue with
  rules := fun right => [⟨"body",[hand right],[.palette [ice]],none⟩]}

#guard (ReplayAudit.changes bothHands.audit).findIssue game [()] 1 == .found [()]
#guard (ReplayAudit.changesBy identityOf bothHands.audit).timeline game [(),()] == []
end AssetsExamples.CheckACarriedItemAcrossGameStates
```

`MountPlan.changes` receives the prior state, action and full result. For example, require a different color when the action emits a dye event. Each pair resolves its left path before the action and its right path after it. Both paths must exist even when the comparison list is empty.

Use `auditStep` for all issues on a supplied transition. It calls `Assembly.auditChange` to check both snapshots first. Issues carry `.before` or `.after` tags. When both snapshots pass, `.comparison` identifies the two paths and the failed relation. A supplied transition need not be playable.

`findIssue` checks the opening state at depth zero and searches accepted transitions in input order. `diagnose` returns the first issue on a path. Rejected inputs end the branch. A cutoff excludes issues through the limit. An invalid certificate gives no guarantee.

`findIssue_spec` and `findIssue_last` prove that a shortest failing path either starts with an invalid assembly or ends on the reported transition. If the action list covers every enabled input, `findIssue_unreachable` proves all reachable snapshots and transitions satisfy their rules. It uses `System.findInputIssue_unreachable` to cover accepted transitions. The checks use declared asset data.

In the faulty pose, the geometry error comes first. Filtering `replayAudit` sees only that error. {name Gamelib.MountPlan.fullAudit}`MountPlan.fullAudit` keeps the complete list at each observation, so the palette search finds the second error on the same handoff. {name Gamelib.MountPlan.fullAudit_head}`MountPlan.fullAudit_head` proves that taking the first error in each list recovers `replayAudit`.

The opening list uses `.before`. Each accepted step checks both poses again, so a persistent fault can appear in consecutive reports. Filtering snapshot errors cannot enable comparisons that `auditStep` skipped. Use {ref "verification-report-failures-after-the-first-error"}[a timeline] to inspect all matching observations.

Pass `faulty.audit` to {ref "verification-snapshot-regressions"}[a regression check] to find the return of a snapshot error. The full error includes the mount path. In `bothHands` the lantern violates the same palette rule in either hand. {name Gamelib.ReplayAudit.changesBy}`ReplayAudit.changesBy` uses `identityOf` to compare rejected assets by ID and rule. Other failures keep their full identity. A new occurrence still carries its original mount path. The ice tint passes both snapshots but violates a handoff rule. Use `fullAudit` for such comparisons.

# Detect duplicated or lost attachments
%%%
tag := "assets-detect-duplicated-or-lost-attachments"
%%%

A transfer can leave the same lantern in both hands. Comparing the old left hand with the new right hand alone would miss the duplicate. Use `attachmentLedger` to scan the entire outfit after each input. Use `ledger` to restrict the check to specific slots.

Import `Gamelib.Verification.Mounts.Ledger`.

```lean
namespace AssetsExamples.DetectDuplicatedOrLostAttachments
open Gamelib

def outfit : MountPlan Bool Unit Unit String String Unit Unit Unit where
  parts moved :=
    let slots := if moved then ["left","right"] else ["left"]
    [⟨⟨"body","",()⟩,slots.map fun s => ⟨s,"lamp"⟩⟩,⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  compare _ _ _ := true
  rules _ := []
  changes _ _ _ := []

def game : System Bool Unit Unit := ⟨false,fun _ _ => some ⟨true,[]⟩⟩
def lamps := outfit.attachmentLedger (fun _ => "body")
  (fun a => if a.id == "lamp" then some a.id else none) (fun _ => [])

example : ((outfit.parts true).attachmentPaths "body").Nodup :=
  (outfit.parts true).attachmentPaths_nodup "body"

#guard (outfit.parts true).mountedItems
  [⟨"body",["left"]⟩,⟨"body",["left"]⟩,⟨"body",["right"]⟩] Asset.id == ["lamp","lamp"]
#guard lamps.items false == ["lamp"]
#guard lamps.items true == ["lamp","lamp"]
def checks := outfit.replayAudit.combine (lamps.audit ["lamp"])
#guard checks.findIssue game [()] 1 == .found [()]
#guard checks.diagnose game [()] == some (.inr (.count "lamp" 1 2))
#guard checks.findIssue {game with initial := true} [] 0 == .found []
end AssetsExamples.DetectDuplicatedOrLostAttachments
```

The left and right slots both hold a lamp. Listing the left slot twice still gives two lamps because `Assembly.mountedItems` counts each distinct path once. `Assembly.slots_nodup` proves that slot names are unique within each part of a valid assembly. `Assembly.attachmentPaths_nodup` proves that the walk never repeats a path, even when several slots share a child. Choose `Asset.id` to track IDs or a key such as `fun a => (a.id,a.content.color)` to track tinted variants. Supply {ref "economy-reconcile-item-counts-with-events"}[exchanges for events] that grant or remove items.

`Assembly.attachmentPaths` walks occupied slots in depth-first declaration order and excludes the root. If a bag contains another lamp, the check counts it even when the design never names the pocket. Returning `none` for the bag skips its own count and still visits its contents. Shared subtrees contribute once per placement, so a small catalog can produce many paths.

The walk stops at the number of parts, which bounds the depth of an acyclic assembly. A missing root or any structural issue yields an empty list. Require the root with a mount rule at `[]` if its absence should fail the check. For a fixed list of paths, use `outfit.ledger (fun _ => hands) Asset.id (fun _ => [])` and include optional slots even when empty.

The {ref "verification-search-several-checks-in-one-pass"}[combined audit] checks the mount plan first, then compares counts with the declared starting list and the event history. A broken link or missing required item gives `.inl`. A count mismatch or unpaid cost gives `.inr`. If both fail at the same step, the mount error takes priority.

After an exhaustive check with complete input coverage, apply `ReplayAudit.combine_valid` to separate the results. `MountPlan.replayAudit_valid` covers each reachable assembly and transition. `Ledger.balance_of_valid` relates the declared opening inventory to the final counts of every successful replay.

# Check inventory across several characters
%%%
tag := "assets-check-inventory-across-several-characters"
%%%

A courier hands a lamp to a guide. The handoff changes the holder and preserves the party total. The design requires both characters to remain present, even when neither holds a lamp.

Import `Gamelib.Verification.Mounts.Ledger`.

```lean
namespace AssetsExamples.CheckInventoryAcrossSeveralCharacters
open Gamelib

def team : MountPlan Bool Unit Unit String String Unit Unit Unit where
  parts moved :=
    [⟨⟨"courier","",()⟩,if moved then [] else [⟨"hand","lamp"⟩]⟩,
     ⟨⟨"guide","",()⟩,if moved then [⟨"hand","lamp"⟩] else []⟩,
     ⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

def handoff : System Bool Unit Unit := ⟨false,fun _ _ => some ⟨true,[]⟩⟩
def owners (_ : Bool) := ["courier","guide"]
def checkTeam (p : MountPlan Bool Unit Unit String String Unit Unit Unit) :=
  p.attachmentAudit owners (fun a => some a.id) (fun _ => []) ["lamp"]

#guard (team.parts false).attachmentPathsFor ["guide","courier","guide"] ==
  [("guide",[]), ("courier",[⟨"courier",["hand"]⟩]), ("guide",[])]
#guard (checkTeam team).findIssue handoff [()] 2 == .unreachable

def missing : MountPlan Bool Unit Unit String String Unit Unit Unit :=
  {team with parts := fun s => if s then (team.parts s).drop 1 else team.parts s}

#guard (checkTeam missing).diagnose handoff [()] ==
  some (.inl (.after (.atPath "courier" [] (.missingPart "courier"))))
end AssetsExamples.CheckInventoryAcrossSeveralCharacters
```

Use `attachmentAudit` to require each listed root, check the original mount rules and reconcile the pooled inventory. The missing courier has empty hands, so the inventory alone would still balance. For one required owner, pass `fun _ => ["courier"]`.

Use `Assembly.attachmentPathsFor` to inspect several owners together. It checks the assembly once for a nonempty list and preserves the order and repetitions of the supplied IDs. An invalid assembly gives every owner an empty path list. A missing owner also has no paths, so use the audit to check presence.

Choose the owner list from the design for each state. Deriving it from the parts you inspect can hide a missing character. An empty list requires no owners. The three inventory audits count repeated IDs once. Distinct roots count as separate instances, so listing both a character and their backpack counts the backpack contents twice. Use path rules to require a particular holder.

`MountPlan.attachmentAudit_valid`, `MountPlan.ownerAudit_valid` and `MountPlan.placementAudit_valid` separate the mount rules, owner presence and inventory checks. Each takes the plan, owner list function, game, item selector, exchange function and opening stock in that order.

Use `MountPlan.attachment_balance_of_valid` when you have a proof that the pooled audit holds. For every successful replay, each required owner remains present at the end and the final counts match the opening stock adjusted by events. Use `MountPlan.attachment_balance` for the same guarantee after an exhaustive search covering all enabled inputs.

For many item kinds, `attachmentAuditIndexed` requires `Hashable` on the item key. For many owner and item pairs, `ownerAuditIndexed` also requires `Hashable` on owner IDs. Use `MountPlan.attachmentAuditIndexed_eq` or `MountPlan.ownerAuditIndexed_eq` to apply the corresponding balance theorem.

Use `team.ownerAudit owners select entries opening` when the event stream specifies who should receive each item. Supply owner and item pairs in `opening` and record each handoff with {ref "economy-verify-the-sender-and-recipient"}[`Exchange.transfer`]. A silent handoff then fails even if the party total stays constant. `MountPlan.owner_balance` relates the ordered events to each owner's final holdings for every successful replay of a valid audit. Moving an item between slots on the same character leaves their count unchanged. Use a {ref "assets-check-the-destination-slot-of-a-move"}[placement audit] to verify the recorded slot.

# Check the destination slot of a move
%%%
tag := "assets-check-the-destination-slot-of-a-move"
%%%

A courier puts a lamp in a bag. The event names the front pocket. The courier still owns the lamp if it lands in the back pocket, so check the full path.

Import `Gamelib.Verification.Mounts.Ledger`.

```lean
namespace AssetsExamples.CheckTheDestinationSlotOfAMove
open Gamelib

abbrev Place := MountPath String String
def hand : Place := ⟨"courier",["hand"]⟩
def pocket (name : String) : Place := ⟨"courier",["bag",name]⟩

def outfit (destination : String) : MountPlan Bool Unit Unit String String Unit Unit Unit where
  parts moved :=
    [⟨⟨"courier","",()⟩,⟨"bag","pack"⟩ :: (if moved then [] else [⟨"hand","lamp"⟩])⟩,
     ⟨⟨"pack","",()⟩,if moved then [⟨destination,"lamp"⟩] else []⟩,
     ⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

def stow : System Bool Unit Unit :=
  ⟨false,fun moved _ => if moved then none else some ⟨true,[()]⟩⟩

def owners (_ : Bool) := ["courier"]
def lamps (a : Asset String Unit) := if a.id == "lamp" then some a.id else none
def moves (_ : Unit) : List (Exchange (Place × String)) :=
  [.transfer hand (pocket "front") "lamp" 1]

def checkMove (destination : String) :=
  (outfit destination).placementAuditIndexed owners lamps moves [(hand,"lamp")]

example (destination : String) :
    checkMove destination =
      (outfit destination).placementAudit owners lamps moves [(hand,"lamp")] := by
  rw [checkMove, MountPlan.placementAuditIndexed_eq]

#guard (checkMove "front").findIssue stow [()] 2 == .unreachable
#guard (checkMove "back").findIssue stow [()] 1 == .found [()]
#guard (checkMove "back").diagnose stow [()] ==
  some (.inr (.count (pocket "back","lamp") 0 1))
end AssetsExamples.CheckTheDestinationSlotOfAMove
```

`placementLedger` tracks each selected item by root and slot sequence. `placementAudit` also checks required owners and mount rules. For exchanges that include grants or costs, record the changed path of each selected item. For pure moves, {ref "assets-move-a-container-with-its-contents"}[move the whole container]. The ledger checks the final positions after each accepted input. It checks affordability at each exchange within the input. Use separate inputs if intermediate placements must satisfy mount rules.

For many distinct placements, `placementAuditIndexed` uses hash maps to reconcile counts. It hashes the owner, every slot in the path and the item. It still walks the assembly and checks mount rules first. The example rewrites the indexed audit to use the same proofs as `placementAudit`.

`MountPlan.placement_stock` gives the exact count at a path. A listed owner's nonempty path contributes one when it resolves to the selected item in a valid assembly, within the assembly depth bound. Other paths contribute zero. For a valid audit, `MountPlan.placement_balance` proves that the opening placements and ordered exchanges reproduce the final counts on every successful replay.

# Move a container with its contents
%%%
tag := "assets-move-a-container-with-its-contents"
%%%

Ada hands Bo a pack containing a lamp. Record one move for the pack. The lamp must arrive in the same pocket, even when both characters still have the expected number of bags.

Import `Gamelib.Verification.Relocation.Audit`.

```lean
namespace AssetsExamples.MoveAContainerWithItsContents
open Gamelib

abbrev Move := Relocation String String
def roots := ["ada","bo"]
def give : Move := ⟨⟨"ada",["back"]⟩,⟨"bo",["hand"]⟩⟩
def pocket : MountPath String String := ⟨"bo",["hand","inside"]⟩

def loadout (lost : Bool) : MountPlan Bool Unit Move String String Unit Unit Unit where
  parts moved :=
    [⟨⟨"ada","",()⟩,if moved then [] else [⟨"back","pack"⟩]⟩,
     ⟨⟨"bo","",()⟩,if moved then [⟨"hand","pack"⟩] else []⟩,
     ⟨⟨"pack","",()⟩,if moved && lost then [] else [⟨"inside","lamp"⟩]⟩,
     ⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

def game : System Bool Unit Move :=
  ⟨false,fun moved _ => if moved then none else some ⟨true,[give]⟩⟩
def checkKit (lost : Bool) :=
  (loadout lost).relocationAudit roots Asset.id (fun move => [move])

#guard (checkKit false).findIssue game [()] 2 == .unreachable
#guard (checkKit true).findIssue game [()] 1 == .found [()]
#guard (checkKit true).diagnose game [()] == some (.inr (.inventory (.count (pocket,"lamp") 1 0)))
end AssetsExamples.MoveAContainerWithItsContents
```

`relocationAudit` checks the listed roots and mount rules first. It reads the starting placements from the model. Use opening mount rules to require specific contents. Choose `Asset.id` to detect substitutions or include appearance properties in the key to check those too. The check covers all attachments under a fixed set of owners.

Each move replaces the source path prefix and preserves the remaining slots. The next move sees the updated paths. Moving to the same slot requires an existing source. Moving a root, moving into a descendant, using a missing parent or filling an occupied slot fails at the zero-based move index within the input. Inventory errors compare the predicted placements with the observed ones after the input. Mount rules apply at input boundaries.

Use `Relocation.check` directly on complete placement lists with one entry per occupied path. `Relocation.check_iff` proves that success requires the same placements and multiplicities in any order. `MountPlan.relocation_preserves_items` proves that a valid audit preserves the initial item counts in every reachable state. Use {ref "assets-mix-moves-with-grants-and-consumption"}[ordered edits] to add grants or consumption to a container move.

# Mix moves with grants and consumption
%%%
tag := "assets-mix-moves-with-grants-and-consumption"
%%%

Ada gives Bo a pack. Bo uses the lamp inside and receives a map in the same pocket. The game records three edits in order. The pack move carries the lamp to Bo's pocket.

Import `Gamelib.Verification.Relocation.Placement`.

```lean
namespace AssetsExamples.MixMovesWithGrantsAndConsumption
open Gamelib

abbrev Place := MountPath String String
abbrev Edit := PlacementEdit String String String
def bag : Place := ⟨"ada",["back"]⟩
def hand : Place := ⟨"bo",["hand"]⟩
def pocket : Place := ⟨"bo",["hand","inside"]⟩
def before := [(bag,"pack"),(MountPath.mk "ada" ["back","inside"],"lamp")]
def after := [(hand,"pack"),(pocket,"map")]
def give : Edit := .move ⟨bag,hand⟩
def edits : List Edit := [give,.consume pocket "lamp",.grant pocket "map"]

#guard PlacementEdit.check ["ada","bo"] before after edits == none
#guard PlacementEdit.check ["ada","bo"] before [] [give,.consume hand "pack"] ==
  some (.nonempty 1 hand)
#guard PlacementEdit.check ["ada","bo"] before after [give,.grant pocket "map"] ==
  some (.occupied 1 pocket)
def blocked := PlacementEdit.check ["ada","bo"] before after [give,.grant pocket "map"]
def mismatch := PlacementEdit.check ["ada","bo"] before [] edits

#guard blocked.map (·.index?) == some (some 1)
#guard mismatch.map (·.index?) == some none
end AssetsExamples.MixMovesWithGrantsAndConsumption
```

The grant fails at index 1 because the lamp still occupies the pocket. In `mismatch` all three edits succeed, but the empty snapshot omits the pack and map. Mapping `index?` over the result preserves the difference between success (`none`), a failed edit (`some (some i)`) and a final snapshot mismatch (`some none`).

Import `Gamelib.Verification.Relocation.Diagnostics` for `PlacementEdit.check_index_iff` and `PlacementEdit.run_error`. For a run starting at index `base`, a failure at offset `n` carries index `base + n`. Every prefix of length at most `n` succeeds and the prefix of length `n + 1` reproduces the error. The same results hold for `Relocation` and `RosterEdit`.

Import `Gamelib.Verification.Relocation.Audit` and use `plan.editAudit roots Asset.id editsForSignal` to check all accepted inputs. Return an ordered list of edits for each signal. The audit reads the initial placements from the model and checks mount rules at input boundaries. It requires a fixed roster and includes every attachment under each listed root. For direct calls to `PlacementEdit.check`, supply complete snapshots with one item per occupied path.

Grant a container before granting its contents. Move or consume its children before consuming the container. A consumption must name the current item at the specified path. The first invalid edit reports its zero-based index within the input. After all edits, the check compares predicted and observed paths and item keys in any order.

`PlacementEdit.run_moves` proves that a sequence of moves behaves like `Relocation.run`. For every successful replay under a valid audit, `MountPlan.edit_balance` proves that each item's final count plus consumption equals its starting count plus grants.

# Check joins and departures during a handoff
%%%
tag := "assets-check-joins-and-departures-during-a-handoff"
%%%

Bo joins before Ada hands over a pack. Ada can leave once the transfer succeeds. Both the pack and its contents must appear under Bo's hand.

Import `Gamelib.Verification.Relocation.Audit`.

```lean
namespace AssetsExamples.CheckJoinsAndDeparturesDuringAHandoff
open Gamelib

abbrev Event := RosterEdit String String String
def bag : MountPath String String := ⟨"ada",["back"]⟩
def hand : MountPath String String := ⟨"bo",["hand"]⟩
def give : Event := .equipment (.move ⟨bag,hand⟩)
def owners (moved : Bool) := if moved then ["bo"] else ["ada"]

def team : MountPlan Bool Bool Event String String Unit Unit Unit where
  parts moved :=
    [⟨⟨if moved then "bo" else "ada","",()⟩,
       [⟨if moved then "hand" else "back","pack"⟩]⟩,
     ⟨⟨"pack","",()⟩,[⟨"inside","lamp"⟩]⟩,
     ⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

def game : System Bool Bool Event where
  initial := false
  step moved safe :=
    if moved then none
    else some ⟨true,if safe then [.join "bo",give,.leave "ada"]
                     else [.join "bo",.leave "ada",give]⟩

def checks := team.rosterAudit owners Asset.id (fun e => [e])
#guard checks.diagnose game [true] == none
#guard checks.findIssue game [true,false] 1 == .found [false]
#guard checks.diagnose game [false] == some (.inr (.stillEquipped 1 bag))
end AssetsExamples.CheckJoinsAndDeparturesDuringAHandoff
```

`rosterAudit` reads the initial roster and placements from the model. Supply the active owner IDs for each state. Order and duplicate IDs in this list do not affect membership. Each listed owner must exist in the assembly. Parts outside the roster can remain in the catalog.

The individual `.join` and `.leave` edits require empty hands. Use a {ref "assets-bring-equipment-into-and-out-of-the-party"}[loadout] to record an equipped arrival or departure in one event. Before departure, transfer or consume all attachments. Repeated joins and departures of absent owners fail at the offending edit. The index starts at zero for each input and includes equipment edits. The final roster must agree with the recorded changes even if nobody carries anything.

`RosterEdit.check_iff` characterizes agreement of both the roster and the complete placement list. For each successful replay under a valid audit, `MountPlan.roster_members` accounts for joins and departures per owner. `MountPlan.roster_balance` accounts for grants and consumption per item across changes of ownership.

# Bring equipment into and out of the party
%%%
tag := "assets-bring-equipment-into-and-out-of-the-party"
%%%

A recruit arrives with a pack and a lamp. List the lamp first if that matches the design sheet. Both paths are relative to the recruit.

Import `Gamelib.Verification.Relocation.Loadout`.

```lean
namespace AssetsExamples.BringEquipmentIntoAndOutOfTheParty
open Gamelib

def kit : Loadout String String :=
  [(["back","inside"],"lamp"),(["back"],"pack")]

inductive Event where
  | arrive | depart

def edits : Event → List (RosterEdit String String String)
  | .arrive => RosterEdit.joinWith "ada" kit
  | .depart => RosterEdit.leaveWith "ada" kit

#guard RosterEdit.check [] ["ada"] [] (kit.placements "ada") (edits .arrive) == none
#guard RosterEdit.check ["ada"] [] (kit.placements "ada") [] (edits .depart) == none
#guard RosterEdit.check ["ada"] [] (kit.placements "ada") []
  (RosterEdit.leaveWith "ada" [(["back"],"pack")]) ==
    some (.equipment (.nonempty 0 ⟨"ada",["back"]⟩))
end AssetsExamples.BringEquipmentIntoAndOutOfTheParty
```

Import `Gamelib.Verification.Relocation.Audit` to pass `edits` to `plan.rosterAudit owners Asset.id edits`. Use the expected equipment for each event. If a recruit gives away the lamp before leaving, remove it from the departure list.

`joinWith` joins the owner and grants items in increasing path depth. `leaveWith` consumes items in reverse order and then removes the owner. Both keep duplicate entries so the check can report a repeated path. An empty list describes an unequipped owner. An empty path names the owner and fails as an item location. Diagnostic indices count the expanded edits from zero.

The item balance counts arriving equipment as grants and departing equipment as consumption. `RosterEdit.run_joinWith` and `RosterEdit.run_leaveWith` account for the exact changes to the placement list. `RosterEdit.leaveWith_exact` proves that a successful departure lists every item the owner carried at departure, including repeated item keys at distinct paths.

# Require a matching asset in either hand
%%%
tag := "assets-require-a-matching-asset-in-either-hand"
%%%

Exactly one hand must hold a blue brass lantern. A blue bag in one hand and an amber lantern in the other fail the rule.

Import `Gamelib.Presentation.Assembly.Quotas`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.RequireAMatchingAssetInEitherHand
open Gamelib

abbrev Look := Visual String String RGB
abbrev RuleForPart := VisualRule String String String RGB
def blue : RGB := ⟨0,100,220⟩
def amber : RGB := ⟨230,160,50⟩

def courier (left right : String) : Assembly String String Look :=
  [⟨⟨"body","",⟨"body","cloth",blue⟩⟩,[⟨"left",left⟩,⟨"right",right⟩]⟩,
   ⟨⟨"bag","",⟨"bag","cloth",blue⟩⟩,[]⟩,
   ⟨⟨"warm","",⟨"lantern","brass",amber⟩⟩,[]⟩,
   ⟨⟨"cool","",⟨"lantern","brass",blue⟩⟩,[]⟩]

def oneLamp : MountQuota String String RuleForPart where
  paths := [⟨"body",["left"]⟩,⟨"body",["right"]⟩]
  rules := [.geometry "lantern",.material "brass",.color blue]
  count := ⟨1,1,by decide⟩

#guard (courier "bag" "cool").auditQuotas VisualRule.accepts [oneLamp] == []
#guard (courier "bag" "warm").auditQuotas VisualRule.accepts [oneLamp] == [.count 0 0 []]
private def checkResult1 : Bool :=
  match (courier "bag" "warm").explainQuota VisualRule.accepts oneLamp with
    | .ok report =>
      report.shortage == 1 && report.misses == [
        .atPath "body" ["left"] (.rejected "bag" (.geometry "lantern")),
        .atPath "body" ["left"] (.rejected "bag" (.material "brass")),
        .atPath "body" ["right"] (.rejected "warm" (.color blue))]
    | .error _ => false
#guard checkResult1
#guard (courier "cool" "cool").mountCount VisualRule.accepts oneLamp == 2
#guard (courier "cool" "cool").mountCount VisualRule.accepts {oneLamp with unit := .asset} == 1

def family (id : String) := if id == "warm" || id == "cool" then "lantern" else id
def oneFamily : MountQuota String String RuleForPart :=
  {oneLamp with unit := MountUnit.asset, rules := [.geometry "lantern"]}
def loadout := courier "warm" "cool"
#guard loadout.mountCount VisualRule.accepts oneFamily == 2
#guard loadout.auditQuotasBy VisualRule.accepts family [oneFamily] == []
#guard (loadout.explainQuotaBy VisualRule.accepts family oneFamily).toOption.any fun report =>
  report.actual == 1 && report.hits.length == 2
end AssetsExamples.RequireAMatchingAssetInEitherHand
```

`MountQuota` counts distinct candidate paths by default. Set `unit := .asset` to count distinct asset IDs across those paths. Repeating a path never increases the count. Both bounds are inclusive. An empty rule list counts every resolved candidate. A missing path contributes zero. Use `Assembly.audit` as well when a particular path must exist.

`auditQuotas` reports structural errors first and skips counting on invalid assemblies. Each failed quota reports its zero-based index, actual count and all matching path and ID pairs. Several paths can identify the same asset even when it counts once. `matchingMounts` and `mountCount` skip structural validation.

The warm and cool lanterns have different IDs but belong to one family. Pass the same key function after the rule predicate in `mountCountBy`, `auditQuotasBy` and `explainQuotaBy`. The key changes only the distinct asset count. Both paths and their original IDs remain in the report.

Use `explainQuota` to inspect a single quota. The left hand holds a bag with the wrong shape and material. The right hand holds a lantern with the wrong color. Recoloring that lantern would meet the quota.

The report gives the actual count, shortage below the minimum, excess above the maximum and matching paths with asset IDs. Its `misses` list shows the first missing part or slot on each unresolved path and every failed rule on resolved paths. A passing quota can still have misses. Structural errors return `.error` with the assembly issues.

`explainQuota_spec` proves that the hits and count agree with the quota checks and that the misses agree with auditing every distinct candidate individually. `explainQuota_ok_iff` proves that the quota passes exactly when shortage and excess are both zero.

`auditQuotas_iff` characterizes an empty report. `mem_matchingMounts` and `mountCount_pos` prove that each match resolves to one asset that meets every rule.

# Check details under every matching mount
%%%
tag := "assets-check-details-under-every-matching-mount"
%%%

The courier can carry a lantern in either hand. Require exactly one lantern, a brass frame and a blue glass pane. The bag in the other hand needs no pane.

Import `Gamelib.Presentation.Assembly.Quotas`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.CheckDetailsUnderEveryMatchingMount
open Gamelib

abbrev Look := Visual String String RGB
abbrev RuleForPart := VisualRule String String String RGB
def blue : RGB := ⟨0,100,220⟩
def amber : RGB := ⟨230,160,50⟩

def outfit (hand : String) (tint : RGB) : Assembly String String Look :=
  [⟨⟨"body","",⟨"body","cloth",blue⟩⟩,
    [⟨hand,"lamp"⟩,⟨if hand == "left" then "right" else "left","bag"⟩]⟩,
   ⟨⟨"bag","",⟨"bag","cloth",blue⟩⟩,[]⟩,
   ⟨⟨"lamp","",⟨"lantern","brass",amber⟩⟩,[⟨"window","pane"⟩]⟩,
   ⟨⟨"pane","",⟨"pane","glass",tint⟩⟩,[]⟩]

def lamp : MountGroup String String RuleForPart where
  quota := {
    paths := [⟨"body",["left"]⟩,⟨"body",["right"]⟩]
    rules := [.geometry "lantern"]
    count := ⟨1,1,by decide⟩ }
  each := [⟨[],[.material "brass"],some ["window"]⟩,
           ⟨["window"],[.material "glass",.color blue],some []⟩]

#guard (outfit "left" blue).auditGroups VisualRule.accepts [lamp] == []
#guard (outfit "right" blue).auditGroups VisualRule.accepts [lamp] == []
#guard (outfit "right" amber).auditGroups VisualRule.accepts [lamp] ==
  [.detail 0 ⟨"body",["right"]⟩ "lamp" ["window"] (.rejected "pane" (.color blue))]
end AssetsExamples.CheckDetailsUnderEveryMatchingMount
```

Use `quota.rules` to select the parts to count. Put properties that every selected part must have in `each`. This separation lets a lantern with the wrong frame count as a lantern and produce a material error. A detail with path `[]` checks the selected part itself. Longer paths start there. To make lanterns optional, set the minimum count to zero.

`auditGroups` checks the assembly structure first. On a valid assembly, each group reports its count failure, if any, followed by all detail failures. The report keeps the zero-based group index, original path, selected ID and relative path. Repeated paths count once. With `unit := .asset`, a shared lantern counts once but each distinct hand still receives its own detail checks.

`auditGroups_iff` characterizes an empty report. `auditGroups_resolves` proves that every required detail resolves under the selected asset and satisfies all its rules.

# Compare mounted assets
%%%
tag := "assets-compare-mounted-assets"
%%%

Three costume badges must use distinct asset IDs and the same enamel color. The designer can change the color without editing the rule. A shared asset fails the ID check even when the slots differ.

Import `Gamelib.Presentation.Assembly.Pairs`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.CompareMountedAssets
open Gamelib

def badges (last : Nat) : Assembly Nat Nat (Visual Unit Unit RGB) :=
  let enamel : Visual Unit Unit RGB := ⟨(),(),⟨24,60,150⟩⟩
  [⟨⟨0,"costume",enamel⟩,[⟨1,10⟩,⟨2,20⟩,⟨3,last⟩]⟩,
   ⟨⟨10,"left",enamel⟩,[]⟩,⟨⟨20,"right",enamel⟩,[]⟩,⟨⟨30,"center",enamel⟩,[]⟩]

def paths : List (MountPath Nat Nat) := [⟨0,[1]⟩,⟨0,[2]⟩,⟨0,[3]⟩]
def checks : List (MountPair Nat Nat VisualRelation) :=
  MountPair.allPairs [.different .id,.same .color] paths

#guard (badges 30).auditPairs VisualRelation.accepts checks == []
#guard (badges 10).auditPairs VisualRelation.accepts checks ==
  [.rejected ⟨0,[1]⟩ ⟨0,[3]⟩ 10 10 (.different .id)]
end AssetsExamples.CompareMountedAssets
```

Use one `MountPair` to compare two paths, even across different roots in the same assembly. Both paths must resolve. Each failed comparison includes both paths, both resolved IDs and the rule. Structural errors take precedence. Use `VisualRelation.same` or `VisualRelation.different` with `.id`, `.geometry`, `.material` or `.color`. For other relations, supply a function that takes a rule and two assets in left-to-right order.

`auditPairs_iff` proves that an empty report requires a valid structure and all comparisons to hold. `MountPair.allPairs` compares each earlier position with each later one, including repeated paths. The theorem `auditPairs_allPairs_iff` connects this check to Lean's `List.Pairwise`. An empty or singleton list generates no pairs. Use `Assembly.audit` to require individual paths regardless of group size.
