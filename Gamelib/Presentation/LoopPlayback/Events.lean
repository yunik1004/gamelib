import Gamelib.Presentation.LoopPlayback.Basic
import Gamelib.Presentation.Markers.Loop
import Gamelib.Time.Spacetime.Order

/-! Read markers on one playback segment in global tick order. -/

namespace Gamelib.LoopPlayback
variable {C K : Type} (play : LoopPlayback C K) [DecidableEq C] [DecidableEq K]
variable {E : Type}

/-- Read a voice's markers in global ticks [a,b). A paused clock emits nothing.
Zero gain does not suppress events while a voice holds its slot. -/
def events (key : C × K) (region : Window) (markers : Timeline Nat E)
    (a b : Nat) : Timeline Nat E :=
  let base := play.baseCursor key
  if base.paused then [] else
    let last := play.activeUntil key b
    (region.loopEvents markers (base.ticks + (a - play.since))
      (base.ticks + (last - play.since))).map fun m =>
        ⟨play.since + (m.atTime - base.ticks),m.event⟩

private theorem shifted_at (region : Window) (markers : Timeline Nat E)
    (s offset a b t : Nat) :
    ((region.loopEvents markers (offset + (a-s)) (offset + (b-s))).map
      (fun m => Timed.mk (s + (m.atTime - offset)) m.event)).filter (·.atTime == t) =
      if s ≤ t ∧ a ≤ t ∧ t < b then
        (markers.filter fun m => region.loopTick (offset + (t-s)) == m.atTime).map
          fun m => ⟨t,m.event⟩
      else [] := by
  rw [List.filter_map]
  by_cases h : s ≤ t
  · have eq := List.filter_congr (l := region.loopEvents markers (offset + (a-s)) (offset + (b-s)))
      (p := fun m => s + (m.atTime - offset) == t)
      (q := fun m => m.atTime == offset + (t-s)) (by
        intro m mem
        have := region.loopEvents_inside _ _ _ _ mem
        rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
        omega)
    simp only [Function.comp_def,eq,Window.loopEvents_at]
    split <;> split <;> first | rfl | omega | simp [Nat.add_sub_cancel_left,Nat.add_sub_of_le h]
  · rw [List.filter_eq_nil_iff.mpr (by
      intro m _
      simp only [Function.comp_apply,beq_iff_eq]
      omega)]
    simp [h]

theorem events_at (key : C × K) (region : Window) (markers : Timeline Nat E)
    (a b t : Nat) :
    (play.events key region markers a b).filter (·.atTime == t) =
      if a ≤ t ∧ t < b then
        match play.cursor? t key with
        | none => []
        | some c => if c.paused then [] else
          (markers.filter fun m => region.loopTick c.ticks == m.atTime).map fun m => ⟨t,m.event⟩
      else [] := by
  rw [events,cursor?_eq]
  cases he : play.baseCursor key with
  | mk offset paused =>
    cases paused
    · simp only [Bool.false_eq_true,ite_false,shifted_at,Cursor.advance]
      by_cases started : play.since ≤ t
      · simp only [started,true_and,play.activeUntil_iff key b started]
        split <;> split <;> (try split) <;> grind
      · simp [started]
    · simp [Cursor.advance]
      by_cases live : play.since ≤ t ∧ key ∈ play.keys t <;> simp [live]

theorem events_ordered (key : C × K) (region : Window) (markers : Timeline Nat E) (a b : Nat) :
    (play.events key region markers a b).Pairwise (fun x y => x.atTime ≤ y.atTime) := by
  simp only [events]
  split
  · exact .nil
  rw [List.pairwise_map]
  exact (region.loopEvents_ordered ..).imp fun {_ _} h =>
    Nat.add_le_add_left (Nat.sub_le_sub_right h _) _

theorem events_inside (key : C × K) (region : Window) (markers : Timeline Nat E)
    (a b : Nat) (x : Timed Nat E) (mem : x ∈ play.events key region markers a b) :
    a ≤ x.atTime ∧ x.atTime < b :=
  Timed.inside_of_at (play.events_at key region markers a b) mem

theorem events_append (key : C × K) (region : Window) (markers : Timeline Nat E)
    (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    play.events key region markers a b ++ play.events key region markers b c =
      play.events key region markers a c :=
  Timed.read_append (play.events key region markers) _ (play.events_at key region markers)
    (play.events_ordered key region markers) ab bc

end Gamelib.LoopPlayback
