import Gamelib.Space.Blockout.Bodies
import Gamelib.Space.Blockout.Player

/-! Build a level from solid shapes that stand still, follow a path, turn or react to forces, and move a player through it step by step.
`Blockout.Solid` holds the parts of a level, `Blockout.Contact` the contacts, `Blockout.Bodies` one step of the solids and `Blockout.Player` one step of a player. -/

namespace Gamelib.Blockout

variable (g : Blockout)

/-- One step of the level without players. All runs of a search share it. -/
structure Beat where
  scene : Array Scene
  calm : World
  deriving Inhabited

/-- Beats from the start of the clock. -/
def beats (count : Nat) : Array Beat := Id.run do
  let fixed := Scene.fixed g
  let mut w := g.begin_
  let mut out := #[]
  for _ in [0:count] do
    let scene := g.scene fixed w
    w := g.stepBodies scene w
    out := out.push ⟨scene,w⟩
  return out

/-- The scene of a world whose touched solids differ from the beat. -/
def Beat.at_ (b : Beat) (w : World) : Array Scene :=
  let scene := w.touched.foldl (fun scene i => match (w.bodies[i]?).join with
    | some body => scene.modify i fun c => {c with now := body.frame,next := body.frame}
    | none => scene) b.scene
  -- Removed solids and open doors lie far below the level.
  (w.removed ++ w.open_.filter fun i => !w.removed.contains i).foldl (fun scene i => scene.modify i fun c =>
    let f := {c.now with at_ := c.now.at_ - sunken}
    {c with now := f,next := f}) scene

/-- Advance the level and one player by one step. -/
def step (beat : Beat) (w : World) (p : Player) (input : Input) : World × Player :=
  let scene := beat.at_ w
  let (p,w') := g.stepPlayer scene w p input
  (g.stepBodies scene w' (some beat.calm),p)

end Gamelib.Blockout
