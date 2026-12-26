import Gamelib.Space.Blockout.Basic

/-! A player pushes a crate. The momentum that the player loses in a step is the momentum that the crate gains, for a body that touches the crate at two
or at three heights. Then measure the heaviest crate that one player can push. -/
namespace GamelibTest.BlockoutPush
open Gamelib Blockout

/-- `under` is the grip of the ground below the player and `ahead` the grip of the ground from x = 1.9 on, below the crate. `own` is the grip of the crate. -/
private def level (runner : Runner) (kilos : Float) (under ahead own : Float := 1) : Blockout := {
  runner, solids := #[{Solid.box "ground" ⟨-14.05,0,-0.5⟩ ⟨31.9,6,1⟩ with grip := under},
    {Solid.box "crate" ⟨3,0,1⟩ ⟨2,2,2⟩ with drive := .free kilos 1000, grip := own},{Solid.box "far ground" ⟨21.9,0,-0.5⟩ ⟨40,6,1⟩ with grip := ahead}]}
/-- A body of one meter touches a tall crate at two heights, and a body of 1.6 meters at three heights. -/
private def low : Runner := {height := 1, speed := 5}
private def tall : Runner := {height := 1.6, speed := 5}

/-! ## One step -/

/-- The crate leans toward the player by five degrees, so each higher part of the body lies deeper in it. The player flies against it without an input,
so nothing else changes the horizontal speed. -/
private def leaning (runner : Runner) (kilos : Float) : Blockout := {
  runner, solids := #[{Solid.box "crate" ⟨3,0,1⟩ ⟨2,2,2⟩ with drive := .free kilos 1000, turns := [(⟨0,1,0⟩,-5)]}]}
private def flying (runner : Runner) : Player := {at_ := ⟨2.05-runner.radius,0,0.2⟩, velocity := ⟨4,0,0⟩}
/-- The depth of the crate in each of the heights at which the engine tests the body. -/
private def depths (runner : Runner) (heights : List Float) : List Float :=
  let g := leaning runner 60
  (((g.beats 1).getD 0 default).at_ g.begin_).toList.flatMap fun c => heights.filterMap fun h =>
    (c.touch c.next ((flying runner).at_ + ⟨0.1,0,h⟩) runner.radius).map (·.1)
#guard let l := depths low [0.35,0.65]; l.length == 2 && l.Pairwise (· < ·)
#guard let l := depths tall [0.35,0.8,1.25]; l.length == 3 && l.Pairwise (· < ·)
/-- The momentum along the way that the player loses in one step, and the momentum that the crate gains. -/
private def blow (runner : Runner) (kilos : Float) : Float × Float :=
  let g := leaning runner kilos
  let w := g.begin_
  let (q,w) := g.stepPlayer (((g.beats 1).getD 0 default).at_ w) w (flying runner) {}
  (runner.mass*(4-q.velocity.x),((w.bodies[0]?).join.map (·.velocity.x)).getD 0*kilos)
#guard [low,tall].all fun r => [20.0,60,250,900].all fun kilos => let (lost,gained) := blow r kilos; 10 < lost && (lost-gained).abs < 1e-6

/-! ## Steady pushes from a stand on flat ground -/

/-- How far the crate moves in some seconds. -/
private def pushed (runner : Runner) (kilos : Float) (seconds : Float) (under ahead own : Float := 1) : Float := Id.run do
  let g := level runner kilos under ahead own
  let mut w := g.begin_
  let mut p : Player := {at_ := ⟨1.6,0,0⟩}
  let beats := g.beats (parts (seconds/g.tick))
  for b in beats do
    let scene := b.at_ w
    let (q,w') := g.stepPlayer scene w p {move := ⟨1,0,0⟩}
    p := q
    w := g.stepBodies scene w' (some b.calm)
  return ((w.bodies[1]?).join.map (·.frame.at_.x)).getD 3 - 3

private def near (a b : Float) : Bool := (a-b).abs < 0.1
/-- The friction of the crate is 0.6 times the grip of its ground times its weight. The player pushes with `mass*accel` times the grip of the own ground. -/
private def limit (runner : Runner) (under ahead : Float := 1) : Float := runner.mass*runner.accel*under/(0.6*ahead*18)
#guard near (limit low) 277.8 && (level low 1).gravity == 18 && low.mass == 60 && low.accel == 50
-- The crate moves at 95 percent of the limit and stays at 125 percent. The height of the body does not matter.
#guard [low,tall,{tall with mass := 90},{tall with accel := 25}].all fun r => 1 < pushed r (limit r*0.95) 3 && pushed r (limit r*1.25) 3 < 0.02
-- Without the first of two contacts in a step, the crate stops far below the limit.
#guard [low,tall].all fun r => 20 < pushed r (limit r*0.75) 9
-- Slippery ground below the crate raises the limit. The grip of the crate itself changes nothing on still ground.
#guard near (limit tall 1 0.5) 555.6 && 0.5 < pushed tall 416 3 1 0.5 && pushed tall 416 3 < 0.02 && pushed tall 694 3 1 0.5 < 0.02
#guard 1 < pushed tall 264 3 1 1 0.5 && pushed tall 416 3 1 1 0.5 < 0.02
-- On ground with one grip for both, the lost push and the lost friction are equal, so the limit stays.
#guard limit tall 0.5 0.5 == limit tall && 1 < pushed tall 208 3 0.5 0.5 && pushed tall (limit tall*1.25) 3 0.5 0.5 < 0.02
end GamelibTest.BlockoutPush
