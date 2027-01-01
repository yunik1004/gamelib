import Gamelib.Presentation.ContentRepair.Waivers

namespace GamelibTest.ContentRepair
open Gamelib

private abbrev Look := Visual Nat Nat Nat
private abbrev Rule := VisualRule Nat Nat Nat Nat
private def scene (tint : Nat) : Assembly Nat Nat Look :=
  [⟨⟨0,"carrier",⟨1,2,3⟩⟩,[⟨1,1⟩,⟨2,1⟩]⟩,⟨⟨1,"light",⟨4,5,tint⟩⟩,[]⟩]
private def rules : List (MountSpec Nat Nat Rule) :=
  [⟨0,[1],[.palette [1,3,4]],none⟩,⟨0,[2],[.palette [2,3,4]],some []⟩]
-- Unresolved paths disappear from the resolved rows.
private def missing : MountSpec Nat Nat Rule := ⟨0,[3],[.color 0],none⟩
#guard ((scene 0).resolvedSpecs (missing :: rules ++ rules)).map Prod.snd == rules ++ rules
#guard Assembly.rulesForAsset ((scene 0).resolvedSpecs rules) 1 == (scene 0).contentRules rules 1
private def errors {α β : Type} : Except (List α) β → List α
  | .error xs => xs
  | .ok _ => []

-- Two roots share a light. Keep repeated rules and paths, skip missing paths and other IDs.
private def shared : Assembly Nat Nat Look :=
  ⟨⟨2,"stand",⟨0,0,0⟩⟩,[⟨4,1⟩]⟩ :: scene 0
private def stand : MountSpec Nat Nat Rule := ⟨2,[4],[.material 5,.color 3,.color 3],none⟩
private def other : MountSpec Nat Nat Rule := ⟨0,[],[.color 9],none⟩
private def mixed := [stand,missing,other] ++ rules ++ [stand]

#guard shared.sharedRules mixed 1 ==
  stand.rules ++ [.palette [1,3,4],.palette [2,3,4]] ++ stand.rules
#guard shared.sharedRules mixed 0 == [.color 9]
#guard shared.sharedRules mixed 2 == []
#guard shared.sharedRules mixed 9 == []
#guard (shared.contentRules mixed 1).map Prod.fst ==
  [⟨2,[4]⟩,⟨2,[4]⟩,⟨2,[4]⟩,⟨0,[1]⟩,⟨0,[2]⟩,⟨2,[4]⟩,⟨2,[4]⟩,⟨2,[4]⟩]

-- The original passes the first color rule. Recoloring to satisfy the second
-- would break it. Both paths matter, but the material rule is irrelevant.
private def incompatible : List (MountSpec Nat Nat Rule) :=
  [⟨0,[1],[.material 5,.color 0],none⟩,⟨0,[2],[.color 2],none⟩]
private def waiveLeft : List (MountWaiver Nat Nat Rule) := [⟨1,⟨0,[1]⟩,.color 0⟩]
private def waiveRight : List (MountWaiver Nat Nat Rule) := [⟨1,⟨0,[2]⟩,.color 2⟩]
#guard (scene 0).auditWithWaivers VisualRule.accepts incompatible waiveLeft ==
  [.atPath 0 [2] (.rejected 1 (.color 2))]
#guard (scene 0).auditWithWaivers VisualRule.accepts incompatible waiveRight == []
#guard (scene 0).staleWaivers incompatible waiveRight == []
#guard (scene 0).staleWaivers rules waiveRight == waiveRight

private def swapped : Assembly Nat Nat Look :=
  [⟨⟨0,"carrier",⟨1,2,3⟩⟩,[⟨1,1⟩,⟨2,2⟩]⟩,⟨⟨1,"light",⟨4,5,0⟩⟩,[]⟩,
   ⟨⟨2,"replacement",⟨4,5,0⟩⟩,[]⟩]
#guard swapped.staleWaivers incompatible (waiveLeft ++ waiveRight) == waiveRight
#guard swapped.auditWithWaivers VisualRule.accepts incompatible waiveRight ==
  [.atPath 0 [2] (.rejected 2 (.color 2))]
#guard (scene 0).auditWithWaivers VisualRule.accepts
  [⟨0,[1],[.color 2],none⟩,⟨0,[2],[.color 2,.color 3],none⟩,⟨0,[],[],some [1]⟩] waiveRight ==
  [.atPath 0 [1] (.rejected 1 (.color 2)),.atPath 0 [2] (.rejected 1 (.color 3)),
    .atPath 0 [] (.unexpected 0 2 1)]
private def review (parts : Assembly Nat Nat Look) :=
  parts.reviewWaivers VisualRule.accepts incompatible
    (waiveLeft ++ waiveRight ++ waiveRight ++ waiveLeft)

#guard (review (scene 0)).toOption == some ⟨waiveRight,waiveLeft,[]⟩
#guard (review (scene 2)).toOption == some ⟨waiveLeft,waiveRight,[]⟩
#guard (review (scene 3)).toOption == some ⟨waiveLeft ++ waiveRight,[],[]⟩
#guard (review swapped).toOption == some ⟨[],waiveLeft,waiveRight⟩
#guard errors (review ((scene 0).take 1)) ==
  [.invalid (.missing 0 1 1),.invalid (.missing 0 2 1)]
#guard errors ((scene 0).reviewWaivers VisualRule.accepts
  (incompatible ++ [⟨0,[3],[],none⟩,⟨0,[],[],some [2]⟩]) waiveRight) ==
  [.atPath 0 [3] (.missingSlot 0 3),.atPath 0 [] (.unexpected 0 1 1)]

end GamelibTest.ContentRepair
