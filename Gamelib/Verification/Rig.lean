import Gamelib.Core.Foundation.Checks
import Gamelib.Presentation.Assembly.Validation
namespace Gamelib

structure Bone where
  name : String
  parent : Option String
  deriving Repr, DecidableEq

structure KeyTrack where
  node : String
  kind : String
  timesMs : List Nat
  varying : Bool
  deriving Repr, Inhabited

structure MotionClip where
  name : String
  durationMs : Nat
  tracks : List KeyTrack
  deriving Repr

structure RigFacts where
  vertices : Nat
  triangles : Nat
  invalidWeights : Nat
  bones : List Bone
  clips : List MotionClip
  deriving Repr

/-- Distinct source times can round to the same millisecond. -/
def KeyTrack.validMotion (track : KeyTrack) (durationMs : Nat) : Bool :=
  track.varying && track.timesMs.length ≥ 2 &&
    track.timesMs.all (· ≤ durationMs) &&
    (track.timesMs.zip track.timesMs.tail).all (fun (a,b) => a ≤ b)

private def orderedFrom (previous : Nat) : List Nat → Bool
  | [] => true
  | t :: ts => previous ≤ t && orderedFrom t ts

private theorem orderedFrom_eq (t : Nat) (ts : List Nat) :
    orderedFrom t ts = ((t :: ts).zip ts).all (fun (a,b) => a ≤ b) := by
  induction ts generalizing t with
  | nil => rfl
  | cons u ts ih => simp [orderedFrom, ih, List.zip]

private def validMotionFast (track : KeyTrack) (durationMs : Nat) : Bool :=
  track.varying && track.timesMs.length ≥ 2 && track.timesMs.all (· ≤ durationMs) &&
    match track.timesMs with
    | [] => true
    | t :: ts => orderedFrom t ts

@[csimp] private theorem validMotion_fast : KeyTrack.validMotion = validMotionFast := by
  funext track durationMs
  unfold KeyTrack.validMotion validMotionFast
  cases track.timesMs <;> simp [orderedFrom_eq]

namespace RigFacts

/-- Each bone can reference one parent. Validate all links regardless of input order. -/
def validHierarchy (r : RigFacts) : Bool :=
  let links : Assembly String Unit Unit := r.bones.map fun b =>
    ⟨⟨b.name, "", ()⟩, (b.parent.map fun name => ⟨(), name⟩).toList⟩
  !links.isEmpty && links.issues.isEmpty

def geometry : Check RigFacts :=
  ⟨"expected nonempty polygon mesh",fun r => r.vertices > 0 && r.triangles > 0⟩
def skin : Check RigFacts :=
  ⟨"invalid bone hierarchy or non-normalized skin weights",fun r =>
    r.invalidWeights == 0 && r.validHierarchy⟩
def joint (name : String) (parent : Option String) : Check RigFacts :=
  ⟨s!"expected joint {name} under {repr parent}",fun r => r.bones.contains ⟨name,parent⟩⟩
/-- The only clip with this name. A repeated name gives no clip, because its rows can disagree. -/
def clip? (r : RigFacts) (name : String) : Option MotionClip :=
  match r.clips.filter (·.name == name) with
  | [c] => some c
  | _ => none

/-- Exactly one clip has the name, and it has this duration. -/
def clip (name : String) (durationMs : Nat) : Check RigFacts :=
  ⟨s!"expected clip {name} lasting {durationMs}ms",fun r => (r.clip? name).any (·.durationMs == durationMs)⟩

/-- Exactly one clip has the name. In it, exactly one track has this bone and kind, and the track has these key times. -/
def motion (clipName node kind : String) (times : List Nat) : Check RigFacts :=
  ⟨s!"expected varying {kind} keys on {node} in {clipName} at {times}ms",fun r =>
    r.bones.any (·.name == node) && (r.clip? clipName).any fun c =>
      match c.tracks.filter fun t => t.node == node && t.kind == kind with
      | [t] => t.timesMs == times && t.validMotion c.durationMs
      | _ => false⟩

end RigFacts
end Gamelib
