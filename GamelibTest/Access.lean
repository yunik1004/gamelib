import Gamelib.Interaction.Focus.Extension
import Gamelib.Verification.Focus.Audit
import Gamelib.Verification.Focus.Repair
import Gamelib.Verification.Focus.Trap
import Gamelib.Verification.Reachability.Breach

namespace GamelibTest.Access
open Gamelib

private def menu : Panel Nat Bool Bool Nat where
  viewport := ⟨0,0,100,100⟩
  widgets := [
    { id := 0, frame := ⟨0,0,30,30⟩, handle := fun key _ => if key then some 7 else none },
    { id := 1, frame := ⟨30,0,30,30⟩, enabled := (!·), handle := fun _ _ => some 8 },
    { id := 2, frame := ⟨60,0,30,30⟩, handle := fun _ _ => some 9 },
    { id := 3, frame := ⟨0,0,30,30⟩, visible := id, enabled := fun _ => false,
      handle := fun _ _ => none }]
private def moves : Transitions Nat Bool := [⟨0,true,1⟩,⟨1,true,2⟩,⟨2,false,0⟩]
-- A blocked first binding cannot reveal a shadowed target.
private def scopedPlan : FocusPlan Nat Bool Bool Nat where
  moves _ := moves ++ [⟨0,true,2⟩]
  activate _ _ _ := none
  inScope _ i := i != 1

#guard menu.focusPlanAudit scopedPlan false 1 [true] [2] matches .error (.unavailable 1)
#guard {menu with widgets := menu.widgets ++ menu.widgets}.focusPlanAudit scopedPlan false 0 [] []
  matches .error .invalidPanel
#guard (menu.focusPlanAudit scopedPlan false 0 [true] [2]).toOption ==
  some ⟨[],[],[2],[0]⟩
#guard (menu.focusPlanAudit scopedPlan false 0 [] [0,1]).toOption ==
  some ⟨[],[1],[2],[]⟩
#guard (menu.focusPlanAudit {scopedPlan with inScope := fun _ _ => true}
    false 0 [true,true] [2]).toOption == some ⟨[(0,true)],[],[],[]⟩

private def loopPlan : FocusPlan Nat Bool Bool Nat where
  moves _ := [⟨0,true,1⟩,⟨1,true,2⟩,⟨2,true,1⟩,⟨2,false,0⟩]
  activate _ _ _ := none

private def confirmPlan : FocusPlan Nat Bool Bool Nat :=
  { loopPlan with activate := fun _ i key => if i == 1 && !key then some 7 else none }

private def extended := menu.addFocusMoves confirmPlan false [true,false]
  [⟨1,false,0⟩,⟨0,true,2⟩,⟨0,false,3⟩,⟨0,false,2⟩,⟨0,false,1⟩]

#guard (extended.moves false).step 1 false == none
#guard extended.activate false 1 false == some 7
#guard (extended.moves false).step 0 true == some 1
#guard (extended.moves false).step 0 false == some 2
#guard (extended.moves true).step 0 false == none
#guard !menu.canAddMove confirmPlan false [true] ⟨0,false,2⟩

private def trapped : FocusPlan Nat Bool Bool Nat :=
  { confirmPlan with moves := fun _ => [⟨0,true,1⟩,⟨1,true,2⟩,⟨2,true,1⟩] }

private def proposals : Transitions Nat Bool :=
  [⟨1,false,0⟩,⟨2,true,0⟩,⟨2,false,0⟩]

private def price (e : Edge Nat Bool) := if e.source == 2 && !e.action then 3 else 0

#guard menu.repairFocus? trapped false 0 [true,false] [0] proposals price 2 matches .ok none
#guard menu.repairFocus? trapped false 0 [true,false] [0] proposals price 3 matches
  .ok (some [⟨2,false,0⟩])
#guard menu.repairFocus? trapped false 0 [true] [0] proposals price 3 matches .ok none
#guard menu.repairFocus? trapped false 0 [true,false] [] proposals price 3 matches .ok none
#guard menu.repairFocus? trapped true 1 [true,false] [0] proposals price 3 matches
  .error (.unavailable 1)
#guard menu.repairFocus? loopPlan false 0 [true,false] [0] proposals price 0 matches .ok (some [])

private def blank : FocusPlan Nat Bool Bool Nat := {loopPlan with moves := fun _ => []}

-- A reserved activation is the only proposed route to widget 0.
#guard menu.repairFocus? trapped false 1 [true,false] [0]
  (⟨1,false,0⟩ :: List.replicate 40 ⟨2,false,1⟩) (fun _ => 0) 0 matches .ok none
#guard menu.repairFocus? blank false 0 [] [0] [] price 0 matches .ok (some [])
#guard menu.repairFocus? blank true 1 [] [] [] price 0 matches .error (.unavailable 1)
#guard {menu with widgets := menu.widgets ++ menu.widgets}.repairFocus?
  blank false 0 [] [] [] price 0 matches .error .invalidPanel

private def detour : Transitions Nat Bool := [⟨1,true,2⟩,⟨1,false,0⟩,⟨2,false,0⟩]

-- Reaching widget 2 creates a second obligation. The first row alone traps focus there.
private def viaTab : Transitions Nat Bool := [⟨1,true,2⟩,⟨2,false,0⟩]
#guard menu.repairFocus? blank false 1 [true,false] [0] viaTab price 2 matches .ok none
#guard menu.repairFocus? blank false 1 [true,false] [0] viaTab price 3 matches
  .ok (some [⟨1,true,2⟩,⟨2,false,0⟩])
#guard menu.repairFocus? blank false 1 [true,false] [0] detour price 3 matches
  .ok (some [⟨1,false,0⟩])
#guard menu.repairFocus? blank false 1 [true,false] [0] [⟨1,true,0⟩,⟨1,false,0⟩]
  (fun _ => 1) 1 matches .ok (some [⟨1,false,0⟩])
#guard menu.repairFocus? blank false 1 [true,false] [0] [⟨1,true,0⟩,⟨1,false,0⟩]
  (fun e => if e.action then 1 else 2) 2 matches .ok (some [⟨1,true,0⟩])

#guard menu.diagnoseFocusTrap loopPlan false 0 [true] [0] 0 matches .ok .cutoff
#guard menu.diagnoseFocusTrap loopPlan false 0 [true] [0] 1 matches .ok (.found [true] 1 [1,2])
#guard menu.diagnoseFocusTrap loopPlan false 0 [true,false] [0] 0 matches .ok .unreachable
#guard menu.diagnoseFocusTrap loopPlan false 1 [true] [0] 0 matches .ok (.found [] 1 [1,2])
#guard menu.diagnoseFocusTrap scopedPlan false 0 [true] [2] 0 matches .ok (.found [] 0 [0])
#guard menu.diagnoseFocusTrap scopedPlan false 1 [] [2] 1 matches .error (.unavailable 1)
#guard {menu with widgets := menu.widgets ++ menu.widgets}.diagnoseFocusTrap
  loopPlan false 0 [] [] 0 matches .error .invalidPanel

-- Three live widgets admit a simple path of at most two moves.
private def checkFocusAudit (n : Nat) : Bool :=
  let device := [false,true].filter fun k => n.testBit k.toNat
  let table : Transitions Nat Bool :=
    [⟨0,true,n / 16 % 4⟩,⟨0,true,2⟩,⟨1,true,n / 64 % 4⟩,
     ⟨2,false,n / 256 % 4⟩,⟨1,false,0⟩]
  let plan := {scopedPlan with
    moves := fun _ => table
    inScope := fun _ i => i == 0 || n.testBit (i+1)}
  let paths := [] :: (device.map fun k => [k]) ++ device.flatMap fun k => device.map fun j => [k,j]
  let reaches := fun i j => paths.any fun path =>
    ((menu.movement plan false i).replay path).any (·.state == j)
  let replay := fun path => (menu.movement plan false 0).replay path
  let first := paths.find? fun path => (replay path).any fun out => !reaches out.state 0
  let matchesTrap := match menu.diagnoseFocusTrap plan false 0 device [0] 2, first with
    | .ok .unreachable, none => true
    | .ok (.found path dest region), some shortest =>
      path.length == shortest.length && (replay path).any (·.state == dest) &&
        !region.contains 0 && (List.range 4).all fun i => region.contains i == reaches dest i
    | _, _ => false
  matchesTrap && match menu.focusPlanAudit plan false 0 device [2] with
  | .error _ => false
  | .ok audit => (List.range 4).all fun i =>
    audit.unreachable.contains i == ((menu.focusScope plan false).contains i && !reaches 0 i) &&
    audit.stranded.contains i == (reaches 0 i && !reaches i 2)

#guard (List.range 1024).all checkFocusAudit

end GamelibTest.Access
