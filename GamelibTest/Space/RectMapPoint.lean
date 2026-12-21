import Gamelib.Space.Rect

/-! Verify pixel mapping against cell boundaries on small rectangles. -/

namespace GamelibTest.RectMapPoint
open Gamelib

private def monitor : Rect := ⟨1920,0,3840,2160⟩
private def panel : Rect := ⟨30,40,1920,1080⟩

#guard monitor.mapPoint? panel (1920,0) == some (30,40)
#guard monitor.mapPoint? panel (1921,1) == some (30,40)
#guard monitor.mapPoint? panel (3840,1080) == some (990,580)
#guard monitor.mapPoint? panel (5759,2159) == some (1949,1119)
#guard monitor.mapPoint? panel (1919,0) == none
#guard monitor.mapPoint? panel (5760,0) == none
#guard monitor.mapPoint? panel (1920,2160) == none
#guard panel.mapPoint? monitor (1949,1119) == some (5758,2158)
#guard monitor.mapPoint? {panel with width := 0} (1920,0) == none
#guard monitor.mapPoint? {panel with height := 0} (1920,0) == none
#guard ({monitor with width := 0}).mapPoint? panel (1920,0) == none
#guard ({monitor with height := 0}).mapPoint? panel (1920,0) == none

-- Magnification maps the upper-left corner. It can skip destination cells.
#guard (Rect.mk 2 3 1 1).mapPoint? panel (2,3) == some panel.origin
#guard (Rect.mk 2 3 2 5).mapPoint? ⟨7,8,5,2⟩ (3,7) == some (9,9)
#guard (Rect.mk 0 0 (10^60) 1).mapPoint? ⟨1,2,7,3⟩ (10^60-1,0) == some (7,2)

-- Find the destination cell with integer inequalities instead of division.
private def inCell (p q src dst : Nat) :=
  q * src ≤ p * dst && p * dst < (q+1) * src

private def reference (a b : Rect) (p : Point2) : Option Point2 :=
  if a.contains p then
    b.points.find? fun q =>
      inCell (p.1-a.x) (q.1-b.x) a.width b.width &&
      inCell (p.2-a.y) (q.2-b.y) a.height b.height
  else none

private def sizes := (List.range 5).flatMap fun x => (List.range 5).map (x,·)

#guard sizes.all fun s =>
  let a := Rect.mk 1 1 s.1 s.2
  sizes.all fun d =>
    let b := Rect.mk 2 3 d.1 d.2
    (Rect.mk 0 0 6 6).points.all fun p => a.mapPoint? b p == reference a b p

example {a b : Rect} {p q : Point2} (h : a.mapPoint? b p = some q) :
    a.contains p ∧ b.mapPoint? b q = some q := by
  have inside := (Rect.mapPoint?_isSome a b p).mp (by simp [h])
  exact ⟨inside.1,Rect.mapPoint?_self (Rect.mapPoint?_contains h)⟩

end GamelibTest.RectMapPoint
