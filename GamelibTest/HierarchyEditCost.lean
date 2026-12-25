import Gamelib.Presentation.Hierarchy.EditCost
import Gamelib.Presentation.Hierarchy.Rebuild

open Gamelib Gamelib.AssetPlan

private def frame : Asset Nat Bool := ⟨0,"frame",false⟩
private def lens : Asset Nat Bool := ⟨1,"lens",true⟩
private def old : Hierarchy Nat Nat Bool :=
  Hierarchy.ofBindings [[],[1]] [([1],lens),([],frame)]
private def cost (p : List Nat) := if p.isEmpty then 5 else 2
private def remove (p : List Nat) := if p.isEmpty then 7 else 3
private def change := old.prepareChangeCost cost [[1],[2]]
private def edit := old.prepareEditCost cost remove [[[1],[]],[[],[2]]]

#guard change.score [([],frame),([1],lens)] == 0
#guard change.score [([],lens),([1],{lens with content := false}),([2],lens)] == 9
#guard edit.score [] == 10
#guard edit.score [([],frame),([2],lens)] == 5
#guard edit.score [([],frame),([1],lens),([3],lens)] == 2
#guard (old.prepareEditCost cost remove []).score [([],frame)] == 3

example (ps : List (List Nat)) : old.prepareChangeCost cost ps = old.changeCost cost :=
  old.prepareChangeCost_eq cost ps

example (layouts : List (List (List Nat))) :
    old.prepareEditCost cost remove layouts = old.editCost cost remove :=
  old.prepareEditCost_eq cost remove layouts

#guard (old.prepareRetention [[1]]).run [] frame
#guard !(old.prepareRetention [[1]]).run [2] lens
#guard edit.score [([],frame),([2],lens),([2],lens)] == 7

example (ps : List (List Nat)) (bs : List (List Nat × Asset Nat Bool))
    (updated : Hierarchy Nat Nat Bool) (h : updated.resolveSources ps = ([],bs)) :
    edit.score bs =
      ((old.changes ps updated).map cost).sum + ((old.removals ps).map remove).sum := by
  rw [edit,Hierarchy.prepareEditCost_eq]
  exact old.editCost_eq_of_resolved cost remove h

/-! Rebuilds with the same costs -/

private def plan : AssetPlan Nat (List Nat) Bool where
  catalog := [frame,lens]
  eligible p a := a.id == (if p.isEmpty then 0 else 1)

private def target : List (List Nat) := [[2],[]]

#guard (plan.rebuild old cost target).any fun (parts,changed,total) =>
  changed == [[2]] && total == 2 && changed == old.changes target parts &&
    total == (old.changeCost cost).score parts.bindings
#guard (plan.rebuildWithin old cost target).any fun (parts,changed,total) =>
  changed == [[2]] && total == 2 && total == (old.prepareChangeCost cost target).score parts.bindings
#guard (plan.rebuildLayouts old cost remove [target]).any fun r =>
  r.changed == [[2]] && r.removed == [[1]] && r.total == 5 &&
    r.total == (old.prepareEditCost cost remove [target]).score r.parts.bindings
#guard (plan.rebuildLayouts old cost remove [target ++ target]).isNone
