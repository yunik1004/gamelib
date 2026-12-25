import VersoManual
import Gamelib.Presentation.Merge
import Gamelib.Presentation.RGB
import Gamelib.Presentation.Revision
import Gamelib.Presentation.Revision.Patch

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Revisions and assembly changes" =>

# Revise a shared asset and check every required path
%%%
tag := "assets-revise-a-shared-asset-and-check-every-required-path"
%%%

Both sleeves use the same cuff asset. Recoloring the left cuff also changes the right cuff. The first edit fails because the right sleeve still requires blue. The second succeeds because both sleeves allow amber.

Import `Gamelib.Presentation.Revision`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.ReviseASharedAssetAndCheckEveryRequiredPath
open Gamelib

abbrev Look := Visual String String RGB
abbrev Detail := VisualRule String String String RGB
def blue : RGB := ⟨0,100,220⟩
def amber : RGB := ⟨230,160,50⟩

def jacket : Assembly String String Look :=
  [⟨⟨"coat","",⟨"jacket","cloth",blue⟩⟩,[⟨"left","cuff"⟩,⟨"right","cuff"⟩]⟩,
   ⟨⟨"cuff","trim",⟨"band","silk",blue⟩⟩,[]⟩]

def recolor (right : RGB) :=
  jacket.reviseAt VisualRule.accepts "coat" ["left"] (fun look => {look with color := amber})
    ([⟨"coat",["left"],[.color amber],none⟩,
      ⟨"coat",["right"],[.color right],none⟩] : List (MountSpec String String Detail))

private def checkResult1 : Bool :=
  match recolor blue with
    | .error errors => errors == [.atPath "coat" ["right"] (.rejected "cuff" (.color blue))]
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match recolor amber with
    | .ok updated =>
      updated.resolve "coat" ["right"] == some ⟨"cuff","trim",⟨"band","silk",amber⟩⟩
    | _ => false
#guard checkResult2
#guard jacket.needs "coat" ["left"] (fun look => look.color == blue)

-- Give only the left sleeve of the new coat an amber cuff.
def asymmetric : List (MountSpec String String Detail) :=
  [⟨"sample",["left"],[.color amber,.material "silk"],none⟩,
   ⟨"sample",["right"],[.color blue],none⟩]

private def checkResult3 : Bool :=
  match jacket.forkAt VisualRule.accepts "coat" "sample" [("left","gold-cuff")]
      (fun look => {look with color := amber}) asymmetric with
    | .ok out =>
      out.resolve "sample" ["left"] == some ⟨"gold-cuff","trim",⟨"band","silk",amber⟩⟩ &&
      out.resolve "sample" ["right"] == jacket.resolve "coat" ["right"] &&
      out.resolve "coat" ["left"] == jacket.resolve "coat" ["left"]
    | .error _ => false
#guard checkResult3

def edits (right : RGB) : List (ContentEdit String String Look) :=
  [⟨⟨"coat",[]⟩,⟨"jacket","linen",blue⟩⟩,
   ⟨⟨"coat",["left"]⟩,⟨"band","silk",amber⟩⟩,
   ⟨⟨"coat",["right"]⟩,⟨"band","silk",right⟩⟩]

def required : List (MountSpec String String Detail) :=
  [⟨"coat",[],[.material "linen"],none⟩,⟨"coat",["right"],[.color amber],none⟩]

def fitting := jacket.prepareAudit
private def checkResult4 : Bool :=
  match fitting.reviseMany VisualRule.accepts (edits blue) required with
    | .error e => e == .conflict "cuff" ⟨"coat",["left"]⟩ ⟨"coat",["right"]⟩
    | _ => false
#guard checkResult4
def accepted := fitting.reviseMany VisualRule.accepts (edits amber) required
private def checkResult5 : Bool :=
  match accepted with
    | .ok preview =>
      (preview.index.resolve "coat" ["left"]).map (fun a => a.content.color) == some amber
    | _ => false
#guard checkResult5

def result := accepted.map Assembly.AuditPlan.materialize
private def checkResult6 : Bool :=
  match result with
    | .ok updated => updated.needs "coat" [] (fun look => look.material == "linen") &&
        updated.needs "coat" ["left"] (fun look => look.color == amber)
    | _ => false
#guard checkResult6

def original : List (MountSpec String String Detail) :=
  [⟨"coat",[],[.material "cloth"],none⟩,⟨"coat",["right"],[.color blue],none⟩]

private def checkResult7 : Bool :=
  match fitting.forkAt VisualRule.accepts "coat" "sample" [("left","gold-cuff")]
      (fun look => {look with color := amber}) asymmetric with
    | .error _ => false
    | .ok sample =>
      let undo := fitting.ids.map PartEdit.keep
      (sample.previewPatch VisualRule.accepts undo original).toOption.any
        (fun restored => restored.materialize == jacket)
#guard checkResult7

private def checkResult8 : Bool :=
  match accepted with
    | .ok preview =>
      let undo := preview.contentDiff fitting
      undo == [⟨⟨"coat",[]⟩,⟨"jacket","cloth",blue⟩⟩,⟨⟨"cuff",[]⟩,⟨"band","silk",blue⟩⟩] &&
        (preview.reviseMany VisualRule.accepts undo original).toOption.any
          (fun restored => restored.materialize == jacket)
    | _ => false
#guard checkResult8
end AssetsExamples.ReviseASharedAssetAndCheckEveryRequiredPath
```

`reviseAt` returns a new Lean assembly. It leaves the original assembly and external files unchanged. Pass every mount requirement that must hold after the edit. A missing target fails even with an empty requirement list. Structural errors take precedence over missing paths and rule failures. `reviseAt_iff` states the exact conditions for success.

Use `forkAt` when only one placement should change. The example keeps the original coat and appends a second coat with an amber left cuff. The right sleeve still points to the original blue cuff. Each route pair supplies a slot and a fresh child ID. For a nested path, supply one pair per step. An empty route copies and edits only the root.

The operation checks the source first, then follows the route and audits the combined catalog. Missing slots identify the original parent. Reused IDs fail the final audit. `forkAt_sound` proves that the new endpoint has the edited content and original intent. `forkAt_preserves` proves that every previously resolved path still returns the same asset. `forkAt_ids` gives the exact output order. The original parts come first, followed by the new root and one copy per route step.

`forkAt_shared` covers every query from the new root whose path is not a prefix of the selected route. This includes paths that turn away at a sibling slot and paths that continue below the edited part. They return the same asset as the original root, or the same missing result. A later edit by shared ID can still affect both coats. Ancestors on the route have fresh IDs because their links point to the new copies.

For deep paths, `fitting.forkAt` looks up each step in the source index. It builds a new plan for the combined catalog after the entire route resolves. `prepareAudit_forkAt` proves agreement with the direct operation, including failures.

To discard the sample immediately, keep the original IDs in order. `AuditPlan.forkAt_undo` proves that the resulting plan equals the original when it passes the restoration checks. This operation reads the current parts. If you later change a shared cuff, keeping its ID retains that change. Restore the saved plan to recover its earlier value.

For coordinated changes, `reviseMany` resolves all targets on the original assembly and checks the final combination. Each `ContentEdit` supplies a complete replacement payload. Both sleeve paths must specify the same value for the shared cuff. The example changes the jacket material and cuff color together.

To try several batches against one outfit, call `jacket.prepareAudit` once. Each `fitting.reviseMany` call reuses the part and slot tables and indexes the first edit for each asset ID. A successful preview is another audit plan. Use it for cumulative edits, or start from `fitting` for an independent variant. `prepareAudit_reviseMany` proves that a successful preview equals the plan prepared from the directly edited assembly.

Use `preview.materialize` to obtain the full assembly in its original order, including parts outside the checked paths. It applies the accumulated edits in one pass over the list. Bind the result once if you need it again. Materialization runs no checks, so a plan created with `mapContent` can still contain errors. `materialize_reviseMany` proves that mapping this operation over a batch result gives exactly the assembly or error returned by `jacket.reviseMany`.

An invalid structure takes priority. Next, the first unresolved path or conflicting replacement in input order stops the batch. A conflict identifies the asset ID, the first path and the path that disagrees. If the final audit fails, `.rejected` carries the mount errors. No error returns a partial assembly. `reviseMany_sound` proves all requested replacements and supplied requirements hold on success. `reviseMany_shared` covers other paths to the same ID.

`reviseMany_iff` characterizes success. The original assembly must be valid and each target must resolve. All edits to the same ID must agree, and the final assembly must satisfy the supplied requirements. `Assembly.Applies` specifies the replacement for each ID and keeps untouched content unchanged.

`reviseMany_congr` proves that reordering or repeating edits and requirements preserves the successful result. On failure, the first diagnostic can change with the order. `reviseMany_idempotent` proves that applying the same successful batch to its output returns that output again. This holds for complete replacements. A function passed to `reviseAt` can change the result each time it runs.

Use `before.contentDiff after` to replay the changes and `after.contentDiff before` to undo them. The two sleeve edits share one cuff ID, so restoring the jacket takes only two replacements. Each replacement uses the asset ID as the root and an empty path. Check the restored version against its original requirements.

When both versions are audit plans, `preview.contentDiff fitting` uses their existing indexes. It visits IDs in the order stored by the source plan, without building either part list. `AuditPlan.reviseMany_undo` proves that undo returns the original plan when it passes the restoration checks.

For two large assembly lists, `before.contentDiffIndexed after` builds a hash table per list. Only IDs need a `Hashable` instance. Both indexed comparisons preserve the exact output of `Assembly.contentDiff`, even for malformed input. A repeated source ID can emit the same edit twice because each lookup uses the first matching part. Check `issues` before relying on unique IDs.

For a successful `reviseMany` batch, `reviseMany_replay` proves that replay produces the exact edited assembly. `reviseMany_undo` proves that undo restores the original assembly when it passes the supplied restoration checks. Between arbitrary assemblies, `contentDiff` compares only payloads for shared IDs. It ignores added or removed parts, intent, links and ordering. An empty difference alone cannot establish assembly equality.

Use `editContent` when you already know the ID, or `mapContent` to change several assets by ID in one pass. These operations skip validation. An unknown ID has no effect. `resolve_editContent` proves that all paths to the edited ID see the new content and other paths keep their previous results. `issues_mapContent` proves that content changes preserve structural diagnostics.

# Replace parts and rewire mounts
%%%
tag := "assets-replace-parts-and-rewire-mounts"
%%%

The courier keeps the same coat and badge, replaces a pouch with a lamp and moves the badge to a new slot. The new assembly lists the badge first.

Import `Gamelib.Presentation.Revision.Patch`.

```lean
namespace AssetsExamples.ReplacePartsAndRewireMounts
open Gamelib

def gear (id : String) (children : List (Mount String String)) : Part String String Unit :=
  ⟨⟨id,"",()⟩,children⟩
def before : Assembly String String Unit :=
  [gear "coat" [⟨"belt","pouch"⟩,⟨"chest","badge"⟩],gear "pouch" [],gear "badge" []]
def mounts : List (Mount String String) := [⟨"belt","lamp"⟩,⟨"collar","badge"⟩]
def after : Assembly String String Unit :=
  [gear "badge" [],gear "coat" mounts,gear "lamp" []]
def hasId (id : String) (asset : Asset String Unit) := asset.id == id
def checks : List (MountSpec String String String) :=
  [⟨"coat",["belt"],["lamp"],none⟩,⟨"coat",["collar"],["badge"],none⟩]

def source := before.prepareAudit
def patch := source.index.partDiff after
#guard patch == before.partDiff after
#guard patch == [.keep "badge",.relink "coat" mounts,.put (gear "lamp" [])]
#guard Assembly.payloadCount patch == 1
#guard (source.applyPatch hasId patch checks).toOption == some after
def originalChecks : List (MountSpec String String String) :=
  [⟨"coat",["belt"],["pouch"],none⟩,⟨"coat",["chest"],["badge"],none⟩]

private def checkResult1 : Bool :=
  match source.previewPatch hasId patch checks with
    | .error _ => false
    | .ok next =>
      let undo := next.index.partDiff before
      next.index.child "coat" "belt" == some "lamp" &&
        (next.previewPatch hasId undo originalChecks).toOption.any
          (fun restored => restored.materialize == before)
#guard checkResult1

def changedBadge : Assembly String String Unit :=
  [gear "coat" [],⟨⟨"badge","updated",()⟩,[]⟩]
def current := changedBadge.prepareAudit
#guard current.index.patchConflicts source.index patch == [.keep "badge"]
private def checkResult2 : Bool :=
  match current.applyPatchFrom hasId source.index patch checks with
    | .error (.stale [.keep "badge"]) => true
    | _ => false
#guard checkResult2

def detached : Assembly String String Unit := [gear "badge" [],gear "coat" []]
#guard (detached.prepareAudit.previewPatchFrom hasId source.index patch checks).toOption.any
  (fun next => next.materialize == after)
end AssetsExamples.ReplacePartsAndRewireMounts
```

Each entry produces one part in output order. `.keep` copies the source part by ID. `.relink` retains its asset and replaces the entire list of child links. `.put` supplies a complete part for a new ID or a changed asset, including a change of intent. Omitting the pouch removes it. An empty patch requests an empty assembly.

Use `applyPatch` on the original assembly. If the assembly has changed, pass the original as the base to `applyPatchFrom`. It reports all stale entries in patch order before running the usual checks. The changed badge conflicts because `.keep` reads the whole part. Detaching the badge succeeds because `.relink` replaces the coat’s links. The patch discards omitted parts, including any new parts added since the base.

For repeated layout changes, keep the original index for `Index.partDiff` and the current plan for `AuditPlan.applyPatchFrom`. The original index records what each patch entry used to read. The current plan supplies the parts to copy. Both `applyPatch` and `applyPatchFrom` return an assembly on success.

Use `previewPatch` or `previewPatchFrom` to keep editing the result. Each builds a fresh index for the changed links and IDs, audits it and returns the checked plan. In the example, the new belt slot resolves to the lamp. To restore the pouch and move the badge back, generate the reverse patch from the new index and check it against `originalChecks`. `AuditPlan.previewPatch_undo` proves that this restores the original plan when the original assembly passes those checks.

`index_partDiff`, `index_patchConflicts`, `prepareAudit_applyPatch` and `prepareAudit_applyPatchFrom` prove equality with the direct operations, including entry order and error details.

If the patch succeeded on the base, `applyPatchFrom_exact` proves that every successful replay produces exactly the same assembly. Replay wraps ordinary patch errors in `.failed`, including an invalid current assembly or a missing reference. The final audit checks duplicate IDs, occupied slots, missing children, cycles and every supplied mount requirement. Pass the original requirements when applying the reverse patch if restoration must meet them.

`applyPatch_partDiff` proves exact reconstruction when the source is valid and the target passes its audit. `partDiff_minimal` proves that no successful patch producing that target uses fewer `.put` entries. This counts complete parts, regardless of their byte sizes.

# Merge independent assembly changes
%%%
tag := "assets-merge-independent-assembly-changes"
%%%

Two designers start with the same courier. One dyes the coat blue and adds a belt pouch. The other attaches a badge at the collar. Pass the shared starting point first so the merge can tell an unchanged value from a replacement.

Import `Gamelib.Presentation.Merge`.

```lean
namespace AssetsExamples.MergeIndependentAssemblyChanges
open Gamelib

abbrev Outfit := Assembly String String String
def coat (color : String) (links : List (Mount String String)) : Part String String String :=
  ⟨⟨"coat","outerwear",color⟩,links⟩
def pouch : Part String String String := ⟨⟨"pouch","storage","tan"⟩,[]⟩
def badge : Part String String String := ⟨⟨"badge","rank","gold"⟩,[]⟩
def base : Outfit := [coat "gray" []]
def left : Outfit := [coat "blue" [⟨"belt","pouch"⟩],pouch]
def right : Outfit := [coat "gray" [⟨"collar","badge"⟩],badge]
def colorIs (c : String) (a : Asset String String) := a.content == c
def checks : List (MountSpec String String String) :=
  [⟨"coat",[],["blue"],none⟩,⟨"coat",["collar"],["gold"],none⟩]

#guard (base.mergeChanges left right colorIs checks).toOption ==
  some [coat "blue" [⟨"belt","pouch"⟩,⟨"collar","badge"⟩],pouch,badge]
private def checkResult1 : Bool :=
  match base.mergeChanges left [coat "red" []] colorIs checks with
    | .error (.conflicts [.content "coat"]) => true
    | _ => false
#guard checkResult1
end AssetsExamples.MergeIndependentAssemblyChanges
```

Use `mergeChanges` to preserve edits from both sides. Use {ref "assets-replace-parts-and-rewire-mounts"}[patch replay] to reproduce a specific target.

The merge checks the base, left and right assemblies for structural errors in that order. It compares intent, content and each slot independently on existing parts. Content counts as one value even when it contains several fields. Equal edits agree. Different edits to the same value conflict. Deleting an edited part or adding different parts under the same ID produces a `.part` conflict. The result lists all conflicts together.

For both part IDs and slots, the merge follows the right order if the left key list is unchanged. Otherwise it keeps the left order and appends right-only keys in right order. Deleted keys disappear. If one entire assembly is unchanged or both edits agree, `mergeChanges_agree` proves exact list equality for a valid base and an edited assembly that passes the audit.

Even independent edits can form a cycle or leave a link to a deleted part. The final audit returns `.rejected` for these errors or failed mount requirements. `mergeChanges_sound` proves that every successful result has valid links and meets all supplied requirements.

# Merge fields inside an asset
%%%
tag := "assets-merge-fields-inside-an-asset"
%%%

One artist changes the coat material while another changes its color. Pass `Visual.mergeFields?` to `mergeChangesWith` to keep both changes. The mount requirements check the combined appearance.

Import `Gamelib.Presentation.Merge`.

```lean
namespace AssetsExamples.MergeFieldsInsideAnAsset
open Gamelib

abbrev Look := Visual String String String
def outfit (fabric tint : String) : Assembly String String Look :=
  [⟨⟨"coat","outerwear",⟨"long",fabric,tint⟩⟩,[]⟩]
def base := outfit "wool" "gray"
def left := outfit "linen" "gray"
def right := outfit "wool" "blue"
def result := base.mergeChangesWith left right (fun _ => Visual.mergeFields?)
  VisualRule.accepts [⟨"coat",[],[.material "linen",.color "blue"],none⟩]
#guard result.toOption == some (outfit "linen" "blue")
private def checkResult1 : Bool :=
  match base.mergeChangesWith right (outfit "wool" "red")
      (fun _ => Visual.mergeFields?) VisualRule.accepts [] with
    | .error (.conflicts [.content "coat"]) => true
    | _ => false
#guard checkResult1
end AssetsExamples.MergeFieldsInsideAnAsset
```

The resolver receives the part ID followed by the base, left and right content. It runs only when both sides changed the content of an existing part differently. Return `some value` to use that value or `none` to report a content conflict. A resolver cannot override a slot conflict or skip the final audit. Choose requirements that capture any restrictions on the combined fields.

For a project record, use `Assembly.mergeField` once per independent value. Group fields that must change together. Here the atlas and frame index form one value because indices depend on the atlas.

Import `Gamelib.Presentation.Merge`.

```lean
namespace AssetsExamples.MergeFieldsInsideAnAsset2
open Gamelib

structure Sprite where
  frame : String × Nat
  opacity : Nat
  deriving DecidableEq

def mergeSprite (b l r : Sprite) : Option Sprite := do
  return ⟨← Assembly.mergeField b.frame l.frame r.frame,
    ← Assembly.mergeField b.opacity l.opacity r.opacity⟩

def base : Sprite := ⟨("idle",0),100⟩
#guard mergeSprite base ⟨("walk",0),100⟩ ⟨("idle",0),80⟩ == some ⟨("walk",0),80⟩
#guard mergeSprite base ⟨("walk",0),100⟩ ⟨("idle",1),100⟩ == none
end AssetsExamples.MergeFieldsInsideAnAsset2
```

`Visual.mergeFields?` compares geometry, material and color. {ref "audio-merge-clip-and-mix-edits"}[Audio.mergeFields?] compares clip, bus and gain. Each type’s `mergeFields_iff` theorem characterizes success by the three field results.
