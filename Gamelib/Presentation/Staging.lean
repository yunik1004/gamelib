import Gamelib.Core.Decimal
import Gamelib.Space.Viewpoint
import Gamelib.Verification.DialogueText
import Gamelib.Verification.Reachability.Explore

/-! Check the cameras of a dialogue scene in 3D: the speaker of each line is in the picture, and a cut between two lines does not swap the speakers.

A `Stage` gives one shot and the places of the heads for each position of the script. The people stand still during a line. For a person who walks, give the moments to `Stage.enters?`. -/

namespace Gamelib.Dialogue
open Blockout (Vec)

/-- The pictures of a scene. `shot` and `head` read the page and the state, so a shot can depend on earlier choices. `size` is the height of a head in meters. -/
structure Stage (N S P : Type) where
  scene : Array Blockout.Scene
  shot : N × S → Viewpoint
  head : N × S → P → Vec
  size : Float := 0.25

namespace Stage
variable {N S A P K R E : Type} [BEq N] [Hashable N] [BEq S] [Hashable S] [DecidableEq A] (d : Script N S A P K R E) (g : Stage N S P)

/-- The speaker of this line in the picture. The head must fill `least` of the height of the picture and stay out of the outer tenth. -/
def lineIssues (name : P → String) (least : Float) (s : N × S) : List Viewpoint.Issue :=
  let who := (d.line s.1).1
  (g.shot s).issues g.scene [⟨name who,g.head s who,g.size,least⟩]

variable (actions : List A) (limit : Nat)

/-- Reachable lines with a fault in the picture, each text once. `none` means that `limit` inputs do not reach all positions. -/
def issues? [DecidableEq K] (name : P → String) (least : Float := 0) : Option (List (K × List Viewpoint.Issue)) :=
  let r := d.system.explore (Script.inputs actions) limit
  if !r.complete then none else some <| r.paths.toList.foldl (init := []) fun out (s,_) =>
    let k := (d.line s.1).2
    let f := g.lineIssues d name least s
    if f.isEmpty || out.any (·.1 = k) then out else out ++ [(k,f)]

/-- Cuts between two lines that follow each other and jump over the line between two people. They swap left and right for the player. Give the two people
who talk in the scene. `none` means that `limit` inputs do not reach all positions. -/
def jumps? [DecidableEq K] (a b : P) : Option (List (K × K)) :=
  let r := d.system.explore (Script.inputs actions) limit
  if !r.complete then none else some <| (r.paths.toList.flatMap fun (s,_) => (Script.inputs actions).filterMap fun i => do
    let t := (← d.system.step s i).state
    if (g.shot s).crosses (g.shot t) (g.head s a) (g.head s b) then some ((d.line s.1).2,(d.line t.1).2) else none).eraseDups

omit [BEq N] [Hashable N] [BEq S] [Hashable S] in
/-- The first of these moments at which the picture of a line shows a person who walks. Compare it with the time at which the person speaks. -/
def enters? (g : Stage N S P) (s : N × S) (walk : List (Float × Vec)) : Option Float :=
  (walk.find? fun (_,p) => (g.shot s).sees g.scene p 0.9).map (·.1)

end Stage
end Gamelib.Dialogue
