import Gamelib.Interaction.Pointer.Cover
import Gamelib.Physics.RotationSearch.Bounds
import Gamelib.Time.Routing.BookingSearch

/-! Check input, layout, rotation and caption boundaries. -/

namespace GamelibTest.InteractionBoundaries
open Gamelib

private abbrev Item := Booking Unit Nat
private def first : Item := ⟨(),1,⟨0,2,by decide⟩⟩
private def adjacent : Item := ⟨(),2,⟨2,3,by decide⟩⟩
private def overlap : Item := ⟨(),3,⟨1,3,by decide⟩⟩
private def clear (a b : Item × Bool) := a.2 != b.2 || !a.1.slot.overlap b.1.slot
private theorem apart (a b : Item × Bool) (h : a.1.slot.stop ≤ b.1.slot.start) :
    clear a b := by
  simp [clear,Window.overlap,Nat.not_lt_of_le h]
private def single (x : Item) := [(x,false)]

#guard BookingScan.separated clear [(first,false),(adjacent,false)] apart
#guard !BookingScan.separated clear [(adjacent,false),(first,false),(overlap,false)] apart
#guard (BookingSearch.place clear single [first,adjacent] apart).map (·.map Prod.snd) ==
  some [false,false]
#guard BookingSearch.placeOrConflict clear single [first,overlap] apart matches .error [_,_]
#guard (BookingSearch.conflict clear single [first,adjacent] apart).isNone

private def panel : Panel Unit Unit Bool Nat where
  viewport := ⟨0,0,1,1⟩
  widgets := []
private def click : Input Unit Bool Point2 := ⟨(),true,(0,0)⟩
example : panel.PointerCover [true] [click] := by
  apply Panel.HitCover.pointerCover
  constructor
  · simp [panel,click,Rect.contains]
  · rintro ⟨_,k,x,y⟩ key inside
    simp [panel,Rect.contains] at inside
    simp at key
    subst k
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst x y
    exact ⟨click,by simp,fun _ => ⟨rfl,rfl⟩⟩

open Motion.RotationSearch.Internal (Range)
#guard (Range.mk 0 1).reciprocal?.isNone
#guard (Range.mk 1 0).reciprocal?.isNone
#guard (Range.mk 2 1).reciprocal?.isNone
#guard ((Range.mk 2 2).reciprocal?.map fun r => (r.lo,r.hi)) == some (1/2,1/2)
#guard ((Range.mk (1/2) 4).reciprocal?.map fun r => (r.lo,r.hi)) == some (1/4,2)
#guard let r := Range.mk (-2) 3 * Range.mk (-4) 1
       (r.lo,r.hi) == (-12,8)

end GamelibTest.InteractionBoundaries
