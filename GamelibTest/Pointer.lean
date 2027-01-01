import Gamelib.Verification.Observation
import Gamelib.Interaction.Pointer.Cover
import Gamelib.Interaction.Pointer.Outcome

namespace GamelibTest.Pointer
open Gamelib

-- At first the overlay consumes the clicks. Only the last pixel has the second action.
private def panel : Panel Nat Nat Bool Nat := ⟨⟨10,20,4,2⟩,[
  { id := 0, frame := ⟨10,20,4,2⟩,
    handle := fun k pt => if k && pt == (13,21) then some 2 else some 0 },
  { id := 1, frame := ⟨10,20,4,2⟩, visible := (· == 0), handle := fun _ _ => some 1 }]⟩

private def game : Gamelib.System Nat Nat Nat := ⟨0,fun s a =>
  if a == s + 1 then some ⟨a,[a]⟩ else none⟩

-- Unbound and disabled overlays still block the widget underneath.
private def blocked : Panel Nat Bool Unit Nat := ⟨⟨0,0,2,1⟩,[
  { id := 0, frame := ⟨0,0,2,1⟩, handle := fun _ _ => some 0 },
  { id := 1, frame := ⟨0,0,1,1⟩, enabled := id, handle := fun _ _ => none }]⟩

-- A click can miss, stop at a disabled widget or hit a widget without a handler.
private def toggle : Gamelib.System Bool Nat Nat := ⟨false,fun s a => some ⟨!s,[a,1]⟩⟩
private def point (x : Nat) : Input Unit Unit Point2 := ⟨(),(),(x,0)⟩
#guard blocked.clickOutcome toggle Change.signals false (point 0) == .disabled 1
#guard blocked.clickOutcome toggle Change.signals true (point 0) == .unbound 1
#guard blocked.clickOutcome toggle Change.signals true (point 2) == .miss
#guard blocked.clickOutcome toggle Change.signals true (point 1) == .activate 0 0 [0,1]
#guard blocked.firstClickMismatch toggle Change.signals (fun _ =>
    [(point 1,.activate 0 0 [0,1]),(point 1,.activate 0 0 [1,0]),(point 0,.miss)]) false ==
  some ⟨point 1,.activate 0 0 [1,0],.activate 0 0 [0,1]⟩

-- The game can reject the order of a control that is hit.
private def lastPixel : Input Unit Bool Point2 := ⟨(),true,(13,21)⟩
#guard panel.clickOutcome game Change.signals 2 lastPixel == .rejected 0 2

end GamelibTest.Pointer
