import Gamelib.Physics.JointImpact

namespace GamelibTest.JointImpact
open Gamelib.Motion

private def actor : Body := ⟨⟨1,1⟩,(0,0)⟩
private def wall (x speed : Int) : Body × Point := (⟨⟨1,10⟩,(x,0)⟩,(speed,0))
private def floorTile : Body × Point := (⟨⟨10,1⟩,(0,-4)⟩,(0,0))
private def corner := [wall 5 0,floorTile]
private def half : Restitution := ⟨1/2,by grind⟩

#guard actor.respond (6,-4) corner .slide == .resolved (1/2) (0,0)
#guard actor.respond (6,-4) corner.reverse half == .resolved (1/2) (-3,2)
#guard actor.respond (6,-4) (corner ++ corner) .elastic == .resolved (1/2) (-6,4)
#guard actor.respond (6,-4) [wall 6 0,floorTile] half == .resolved (1/2) (6,2)
#guard actor.respond (6,1) [wall 5 0,wall 6 (-2)] half == .resolved (1/2) (-6,1)
#guard actor.respond (0,0) [wall (-4) 4,wall 4 (-4)] .slide == .conflict (1/2)
#guard actor.respond (0,0) [wall (-2) 0,wall 2 (-1)] .slide == .conflict 0
#guard actor.respond (0,0) [wall (-2) 0,wall 2 0] .slide == .clear
#guard actor.respond (0,0) [wall 1 1] .slide == .penetrating 0
#guard actor.respond (3,-2) corner .elastic == .clear
#guard actor.respond (1,2) [] .elastic == .clear
#guard Impact.joint? .slide (1,2) [] == some (1,2)

-- Adjacent floor tiles act like one wide floor, wherever their seams lie.
private def tiles (first : Int) (speed : Int := 0) : List (Body × Point) :=
  (List.range 9).map fun (i : Nat) => (⟨⟨1,1⟩,(first+2*i,-2)⟩,(speed,0))
private def wide (speed : Int := 0) : Body × Point := (⟨⟨20,1⟩,(4,-2)⟩,(speed,0))
#guard [Restitution.slide,half,.elastic].all fun e => [-6,-5,-4].all fun first => [-3,0,3].all fun speed =>
  [-6,-1,0,1,6].all fun x => [-4,-2,0,1].all fun y =>
    actor.respond (x,y) (tiles first speed) e == actor.respond (x,y) [wide speed] e
-- Tiles of a wall do the same. A lone corner and an inner corner still limit both axes.
#guard actor.respond (3,-6) ((List.range 9).map fun (i : Nat) => (⟨⟨1,1⟩,(2,2*i-8)⟩,(0,0))) .slide == .resolved 0 (0,-6)
#guard actor.respond (6,-2) [(⟨⟨1,1⟩,(2,-2)⟩,(0,0))] .slide == .resolved 0 (0,0)
#guard actor.respond (6,-2) (tiles (-6) ++ [(⟨⟨1,1⟩,(2,0)⟩,(0,0))]) .slide == .resolved 0 (0,0)

-- Both walls start flush. Sliding clamps horizontal speed to the feasible interval.
private def compare : Bool := Id.run do
  for a in [:9] do
    for b in [:9] do
      for c in [:13] do
        let left := (a : Int)-4
        let right := (b : Int)-4
        let v := (c : Int)-6
        let scene := [wall (-2) left, wall 2 right]
        let expected := if right < left then Response.conflict 0
          else if left ≤ v && v ≤ right then .clear
          else .resolved 0 (((max left (min v right) : Int) : Rat),1)
        if actor.respond (v,1) scene .slide != expected then return false
        if actor.respond (v,1) scene.reverse .slide != expected then return false
  return true

#guard compare

end GamelibTest.JointImpact
