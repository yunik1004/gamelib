import Gamelib.Interaction.DoubleTapTracks.Isolation
import Gamelib.Interaction.Layout.Scan
import Gamelib.Interaction.Layout.Search
import Gamelib.Interaction.Pointer.Cover
import Gamelib.Interaction.TapPlan
import Gamelib.Interaction.TapPlan.Spaced.Search
import Gamelib.Interaction.TimedRun
import Gamelib.Physics.RotationSearch.Bounds
import Gamelib.Presentation.CaptionLocale
import Gamelib.Presentation.CaptionSchedule.Gain
import Gamelib.Presentation.Captions
import Gamelib.Presentation.Markers.Order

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

#guard LayoutScan.separated clear [(first,false),(adjacent,false)] apart
#guard !LayoutScan.separated clear [(adjacent,false),(first,false),(overlap,false)] apart
#guard LayoutScan.issues clear (fun _ => [false]) (fun _ => true)
  [adjacent,first,overlap] [false,false,false] apart == [.incompatible 0 2,.incompatible 1 2]
#guard LayoutScan.firstIssue? clear (fun _ => [false]) (fun _ => true)
  [adjacent,first,overlap] [false,false,false] apart == some (.incompatible 0 2)
#guard !LayoutScan.check clear (fun _ => [false]) (fun _ => true) [first] [] apart
#guard (LayoutSearch.place clear single [first,adjacent] apart).map (·.map Prod.snd) ==
  some [false,false]
#guard LayoutSearch.placeOrConflict clear single [first,overlap] apart matches .error [_,_]
#guard (LayoutSearch.conflict clear single [first,adjacent] apart).isNone

private def tap (t : Nat) : InputCue Unit :=
  .press ⟨(),t,⟨t,t,Nat.le_refl _⟩,t,Nat.le_refl _,Nat.le_refl _⟩

open InputCue.TapPlan.Internal (dispatch)
#guard dispatch (fun _ => 2) (fun _ => []) [tap 1,tap 3] == some [⟨1,()⟩,⟨3,()⟩]
#guard (dispatch (fun _ => 2) (fun _ => []) [tap 3,tap 2]).isNone
#guard (dispatch (fun _ => 2) (fun _ => [⟨3,4,by decide⟩]) [tap 1,tap 3]).isNone

private def clock : Gamelib.System Nat (Timed Nat Unit) Unit :=
  ⟨0,fun s i => if s ≤ i.atTime then some ⟨i.atTime,[]⟩ else none⟩
example (t : Nat) : !(clock.runFrom t [⟨t+1,()⟩,⟨t,()⟩]).isSome := by
  have ok := clock.runFrom_timed_iff id
    (by intro s i; simp [clock])
    (by intro s i out eq; simp [clock] at eq; simp [← eq.2]) t [⟨t+1,()⟩,⟨t,()⟩]
  simp at ok
  rw [Bool.not_eq_true',← Bool.not_eq_true,ok]
  omega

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

example (rows : List (InputCue Unit)) :
    InputCue.heldConflict? (fun _ => {gap := 2}) rows = some [0,1] ↔
    InputCue.spacedConflict? (fun _ => 2) rows = some [0,1] := by
  rw [InputCue.heldConflict_gap (fun _ => 2)]
example (rows : List (InputCue Unit)) :
    InputCue.heldRepairs? (fun _ => {gap := 2}) rows = some [0,1] ↔
    InputCue.spacedRepairs? (fun _ => 2) rows = some [0,1] := by
  rw [InputCue.heldRepairs_gap (fun _ => 2)]
#guard InputCue.heldConflict? (fun _ => {gap := 2}) [tap 1,tap 2] == some [0,1]
#guard InputCue.heldRepairs? (fun _ => {gap := 2}) [tap 1,tap 2] == some [0,1]

private def track : DoubleTap.KeyTrack Unit Nat :=
  ⟨(),[⟨1,4,some 1⟩],0,fun _ => ⟨4,0⟩⟩
private def tapConfig (_ : Unit) : Hold := {delay := 5}

open DoubleTap in
example : KeyTrack.audit tapConfig (fun _ => some 1) [track] =
    (KeyTrack.combine tapConfig (fun _ => some 1) [track]).map (fun _ => none) := by
  apply KeyTrack.audit_eq_of_fits
  intro r mem
  simp [KeyTrack.trials,Group.trialsFor,track] at mem
  subst r
  decide

private def pool : VoicePool Nat := ⟨1,id⟩
private def clips : List Item := [⟨(),1,⟨1,3,by decide⟩⟩]
private def now : List (Caption Unit) := [⟨0,(),⟨1,3,by decide⟩⟩]
private def extended : List (Caption Unit) := [⟨0,(),⟨0,4,by decide⟩⟩]
private def names : Localizer Unit Unit Unit := ⟨fun _ _ => .ok [.literal "Start"]⟩

#guard (Caption.translate names (fun _ _ _ => none) () now).toOption.map (·.map Caption.content) == some ["Start"]

example {out : List (Caption String)}
    (ok : Caption.translate names (fun _ _ _ => none) () now = .ok out) :
    (Caption.audit out pool () clips (fun _ => true) 0 0).ok =
    (Caption.audit now pool () clips (fun _ => true) 0 0).ok :=
  Caption.translate_audit_ok names _ () ok _ _ _ _ _ _

private def aligned (rows : List (Caption Unit)) (lead linger : Nat) :=
  (Caption.auditGain rows pool () clips (fun _ => {}) (fun _ => 1/2) (fun _ => true) lead linger).ok

#guard aligned now 0 0
#guard aligned extended 1 1
#guard !aligned extended 0 1
#guard !aligned extended 1 0

example (ok : aligned now 0 0) : aligned extended 1 1 := by
  have fits : Caption.Panel.Retimed 1 1 now extended := by
    simp [Caption.Panel.Retimed,now,extended]
    decide
  unfold aligned at *
  exact fits.auditGain ok

example (rows : List (Caption Unit)) : ¬∃ w,
    w ∈ (Caption.timingRuns rows (pool.durations () clips)
      (·.slot.start) (fun _ => true) 0 0 0 ⟨0,3,by decide⟩).missing ∧ w.active 3 := by
  rw [Caption.missing_playing_iff]
  exact fun h => (by decide : ¬(Window.mk 0 3).active 3) h.1

example (markers : Timeline Nat Bool) :
    (((markers.flatMap fun m => [Timed.mk 2 m.event]).mergeSort Timed.noLater).filter
      (fun x => x.atTime == 2)) = markers.map (fun m => ⟨2,m.event⟩) := by
  have keep : markers.filter (fun _ => true) = markers :=
    List.filter_eq_self.mpr fun _ _ => rfl
  simpa [keep] using Timed.filter_emissions markers (fun m => [⟨2,m.event⟩]) 2 3 2 (fun _ => true)
    (by intro; simp)

end GamelibTest.InteractionBoundaries
