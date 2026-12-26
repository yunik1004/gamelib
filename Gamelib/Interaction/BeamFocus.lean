import Gamelib.Interaction.SpatialFocus.Beam

/-! Move focus between widgets whose projected spans overlap across the direction of travel.
Use the selector `beam` with `Panel.directionalMoves` or `Panel.directionalPlan`. -/

namespace Gamelib.Panel.DirectionalTarget
open Analog

variable {I : Type} (frames : List (I × Rect)) (src : Rect) (d : Heading)

private def score (src : Rect) (d : Heading) (w : I × Rect) :=
  [d.beamGap src w.2,src.focusDistance w.2]

/-- Choose the smallest forward edge gap among the frames in the beam, then the
nearest center. Equal scores follow the order of the frames. Use content frames
before clipping, with no wrap or fallback to a different row. -/
def beam : DirectionalTarget I := fun frames src d =>
  (frames.filter fun w => d.inBeam src w.2).minOn? (score src d)

/-- A target exists exactly when a frame lies in the beam.
Minimize center distance only among frames tied for the smallest gap. -/
theorem beam_spec :
    match beam frames src d with
    | none => ∀ w ∈ frames, d.inBeam src w.2 = false
    | some w => w ∈ frames ∧ d.inBeam src w.2 ∧
      ∀ v ∈ frames, d.inBeam src v.2 →
        d.beamGap src w.2 ≤ d.beamGap src v.2 ∧
        (d.beamGap src w.2 = d.beamGap src v.2 → src.focusDistance w.2 ≤ src.focusDistance v.2) := by
  unfold beam
  have spec := minOn?_filter_spec (score src d) (fun w => d.inBeam src w.2) frames
  cases hit : (frames.filter fun w => d.inBeam src w.2).minOn? (score src d) with
  | none => rw [hit] at spec; exact spec
  | some w =>
    rw [hit] at spec
    refine ⟨spec.1,spec.2.1,fun v mv ok => ?_⟩
    have best := spec.2.2 v mv ok
    simp only [score,List.cons_le_cons_iff] at best
    omega

/-- The first eligible frame with the winning gap and distance wins the tie. -/
theorem beam_first {frames : List (I × Rect)} {src : Rect} {d : Heading} {w : I × Rect}
    (hit : beam frames src d = some w) :
    frames.find? (fun v =>
      d.inBeam src v.2 && d.beamGap src v.2 == d.beamGap src w.2 &&
      src.focusDistance v.2 == src.focusDistance w.2) = some w := by
  unfold beam at hit
  simpa [score, Bool.and_assoc, Bool.beq_eq_decide_eq] using minOn?_first hit

theorem beam_advances : (beam (I := I)).Advances := by
  intro frames src d w hit
  have spec := beam_spec frames src d
  rw [hit] at spec
  exact ⟨spec.1,Heading.inBeam_strict spec.2.1⟩

end Gamelib.Panel.DirectionalTarget
