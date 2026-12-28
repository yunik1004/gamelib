import Gamelib.Space.FlatGround.Ways

/-! A flat ground with walls: edges, corners, sight, steps along a wall and ways through a gap. -/

namespace GamelibTest.FlatGround
open Gamelib Gamelib.FlatGround

/-- A room of 20 by 10 meters. A wall with a gap of `gap` centimeters at its upper end divides it. -/
def room (gap : Int) : FlatGround := {arena := some ⟨(0,0),(2000,1000)⟩, walls := #[⟨(900,gap),(1000,1000)⟩]}

-- A body needs its whole radius to the edges and walls.
#guard (room 200).free 100 500 100 && !(room 200).free 99 500 100
#guard (room 200).free 800 500 100 && !(room 200).free 801 500 100
-- At a corner a body counts as a square: 80 centimeters to the side are free for a radius of 80 and not for 81.
#guard (room 200).free 840 120 80 && !(room 200).free 840 120 81
-- The wall stops the view, and the gap does not. Sight goes both ways.
#guard !(room 200).sees (500,500) (1500,500) && (room 200).sees (500,100) (1500,100)
#guard !(room 200).sees (1500,500) (500,500)
-- A diagonal step against the wall keeps its part along the wall. A long step does not jump over a wall without a gap.
#guard (room 200).walk 790 500 50 50 100 == (790,550)
#guard ((room 0).walk 500 500 5000 0 100).1 ≤ 800 && ((room 0).walk 500 500 900 0 30).1 ≤ 870 && ((room 200).walk 500 100 1000 0 100) == (1500,100)
-- Without an arena nothing is closed.
#guard ({} : FlatGround).free (-100000) 100000 500 && ({} : FlatGround).sees (0,0) (100000,1)

/-! ## Ways -/

/-- A body walks for `n` ticks. The answer is its distance from the goal. -/
def left (gap : Int) (radius n : Nat) : Nat :=
  let g := room gap
  let ways : Array Way := ((Maze.build g 50 radius).map fun m => #[({maze := m, chases := false} : Way)]).getD #[]
  let goal : Point := (1500,800)
  let p := n.fold (init := ((500,800) : Point)) fun _ _ p =>
    let q := toward ways g radius p goal
    let v := scaled (q.1-p.1) (q.2-p.2) (min 40 (p.far q))
    g.walk p.1 p.2 v.1 v.2 radius
  p.far goal
-- The way through the gap is longer than the straight line. A body that is wider than the gap stays on its side.
#guard left 200 40 80 < 60 && 500 ≤ left 200 40 20
#guard 500 ≤ left 200 150 200
end GamelibTest.FlatGround
