import Gamelib.Interaction.Focus.Replay

namespace GamelibTest.FocusReplay
open Gamelib

private def tile (i : Nat) : Widget Nat Nat Unit Nat where
  id := i
  frame := ⟨4*i,0,4,4⟩
  enabled s := i != 1 || s.testBit 0
  visible s := i != 2 || s.testBit 1
  handle _ _ := some i

private def menu : Panel Nat Nat Unit Nat :=
  ⟨⟨0,0,20,4⟩,(List.range 5).map tile⟩

private def plan : FocusPlan Nat Nat Nat Nat where
  moves _ := [⟨0,0,0⟩,⟨0,2,1⟩,⟨0,2,4⟩,⟨0,3,4⟩]
  inScope s i := i != 3 || s.testBit 2
  activate _ i _ := some (i+10)
  restore _ _ _ _ := 4

private def game : System Nat Nat Nat := ⟨0,fun _ a => some ⟨7,[a]⟩⟩

-- A walk goes round all widgets several times, up to the first unbound key.
#guard
  let ids := List.range 20
  let panel := {menu with viewport := ⟨0,0,80,4⟩, widgets := ids.map tile}
  let cycle : FocusPlan Nat Nat Nat Nat :=
    { moves := fun _ => ids.map fun i => ⟨i,0,(i+1)%20⟩
      activate := fun _ _ _ => none }
  match panel.replayFocus game cycle (7,12) (List.replicate 100 0 ++ [3,0]) with
  | .error e => e.index == 100 && e.key == 3 && e.before.state == (7,12) &&
      e.before.signals.isEmpty && e.issue == .unbound
  | .ok _ => false

private def actions : FocusPlan Nat Nat Nat Nat :=
  {plan with
    activate := fun _ _ k => if k == 5 then none else some k
    restore := fun _ _ _ _ => 1}

private def changeScreen : System Nat Nat Nat :=
  ⟨0,fun _ k => if k == 6 then none else some ⟨if k == 7 then 7 else 0,[k,1]⟩⟩

-- Key 7 silently changes screens and restores widget 4. The next movement
-- must use the new bindings even though the activation emitted no signals.
private def replayGame : System Nat Nat Nat :=
  ⟨0,fun s k => if k == 7 then some ⟨7,[]⟩ else
    if k > 7 then some ⟨s,[k,1]⟩ else changeScreen.step s k⟩

private def replayPlan : FocusPlan Nat Nat Nat Nat :=
  {actions with
    moves := fun s => ⟨4,0,if s == 7 then 1 else 0⟩ :: plan.moves s
    restore := fun _ _ _ s => if s == 7 then 4 else 1}

private def checkReplay (start : Nat × Nat) (keys : List Nat)
    (state : Nat × Nat) (signals : List Nat)
    (failure : Option (Nat × Nat × FocusIssue Nat) := none) : Bool :=
  letI : Hashable Nat := ⟨fun _ => 0⟩
    match menu.replayFocus replayGame replayPlan start keys,failure with
    | .ok out,none => out.state == state && out.signals == signals
    | .error e,some (index,key,issue) =>
      e.index == index && e.key == key && e.issue == issue &&
        e.before.state == state && e.before.signals == signals
    | _,_ => false

#guard checkReplay (0,1) [] (0,1) []
#guard checkReplay (0,1) [7] (0,1) [] (some (0,7,.unavailable 1))
#guard checkReplay (0,0) [0,2,7] (0,0) [] (some (1,2,.blockedMove 1))
#guard checkReplay (0,0) [7,0] (7,1) []
#guard checkReplay (0,0) [7,0,8,0,9] (7,4) [8,1,9,1]
#guard checkReplay (0,0) [7,0,8,0,9,6,5] (7,4) [8,1,9,1] (some (5,6,.rejected))
#guard checkReplay (0,0) [7,0,8,4] (7,4) [8,1] (some (3,4,.lostFocus 1))
#guard checkReplay (7,0) [2,5] (7,1) [] (some (1,5,.unbound))

end GamelibTest.FocusReplay
