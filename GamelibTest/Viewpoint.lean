import Gamelib.Space.Blockout.Solid
import Gamelib.Space.Viewpoint

/-! Test the picture of a 3D camera against formulas, walls, cuts and cameras that follow a target. -/

namespace Gamelib.ViewpointTest
open Gamelib Blockout Viewpoint

def close (a b : Float) (e : Float := 1e-6) : Bool := (a-b).abs ≤ e
/-- Ten meters in front of the camera, 90 degrees show 20 meters of height. -/
def v : Viewpoint := {at_ := ⟨0,0,2⟩, aim := ⟨10,0,2⟩, tall := 90, aspect := 2}

/-! ## Picture -/
#guard match v.place? ⟨10,0,2⟩ with | some (x,y) => close x 0 && close y 0 | none => false
-- The left side of the world is on the left side of the picture.
#guard match v.place? ⟨10,20,12⟩ with | some (x,y) => close x (-1) && close y 1 | none => false
#guard v.holds ⟨10,19.9,2⟩ && !v.holds ⟨10,20.1,2⟩ && !v.holds ⟨10,19.9,2⟩ 0.9
-- Nothing behind the camera is in the picture.
#guard (v.place? ⟨-10,0,2⟩).isNone && (v.place? v.at_).isNone && v.fills ⟨-10,0,2⟩ 5 == 0
#guard close (v.fills ⟨10,3,2⟩ 5) 0.25 && close (v.fills ⟨20,0,2⟩ 5) 0.125
#guard close v.wide 126.869898 1e-5
-- A camera that looks straight down still has three directions of the length one.
#guard let (r,u,f) := ({at_ := ⟨0,0,9⟩, aim := {}} : Viewpoint).axes; close r.length 1 && close u.length 1 && close (r.dot u) 0 && close (u.dot f) 0

/-! ## Up direction and lens -/
-- A camera that lies on its side shows the left side of the world above, and a turned planet shows its own up.
#guard match ({v with up := ⟨0,1,0⟩} : Viewpoint).place? ⟨10,5,2⟩ with | some (x,y) => close x 0 && close y 0.5 | none => false
#guard match ({v with up := ⟨0,0,-1⟩} : Viewpoint).place? ⟨10,0,7⟩ with | some (x,y) => close x 0 && close y (-0.5) | none => false
#guard let (r,u,f) := ({at_ := {},aim := ⟨0,5,0⟩,up := ⟨0,1,0⟩} : Viewpoint).axes; close r.length 1 && close u.length 1 && close (u.dot f) 0
def lens : Lens := {focal := 0.05,aperture := 0.025,focus := 5}
#guard close ({lens with focal := 0.012} : Lens).tall 90 && close (lens.blur 5) 0 && close (lens.blur 2.5) 0.010522 1e-5 && lens.blur 9 < lens.blur 50 && ({lens with aperture := 0} : Lens).blur 2 == 0

/-! ## Size for a person -/
def tv : Menu.Device := {name := "tv", height := 60, distance := 250, arc := 20}
-- A quarter of 60 centimeters at 250 centimeters. The tangent formula gives 206.2 minutes of arc.
#guard close (v.arcOf tv ⟨10,0,2⟩ 5) 206.2 0.01
-- Half of the screen for each player halves the size for small angles.
#guard close (v.arcOf tv ⟨10,0,2⟩ 5 (1/2)) 103.13 0.05

/-! ## Walls -/
def scene : World := {things := #[Solid.box "wall" ⟨5,0,1⟩ ⟨1,4,2⟩,Solid.box "floor" ⟨0,0,-0.5⟩ ⟨60,60,1⟩]}
def low : Viewpoint := {v with at_ := ⟨0,0,1⟩, aim := ⟨10,0,1⟩}
#guard !low.sees scene ⟨10,0,1⟩ && low.sees scene ⟨10,9,1⟩
#guard low.issues scene [⟨"face",⟨10,0,1⟩,0.3,0⟩] == [.hidden "face"]
#guard low.issues scene [⟨"back",⟨-5,0,1⟩,0.3,0⟩] == [.outside "back"]
#guard match low.issues scene [⟨"face",⟨10,9,1⟩,0.3,0.1⟩] with | [.small "face" f] => close f 0.015 | _ => false
#guard (low.issues scene [⟨"face",⟨10,9,1⟩,0.3,0.01⟩]).isEmpty
#guard ({low with at_ := ⟨5,0,1⟩} : Viewpoint).issues scene [] == [.inWall] && ({low with at_ := ⟨4.45,0,1⟩} : Viewpoint).issues scene [] == [.inWall] && ({low with at_ := ⟨4.3,0,1⟩} : Viewpoint).issues scene [] == []
-- A body that forces move hides nothing.
#guard low.sees {scene with things := scene.things.map ({· with mass := 9})} ⟨10,0,1⟩
-- The wall stands behind the target, so the camera moves in front of it. Without a wall it stays.
def behind : Viewpoint := {at_ := ⟨10,0,1⟩, aim := ⟨2,0,1⟩}
#guard let w := behind.pulled scene; 4 < w.at_.x && w.at_.x < 4.31
#guard (low.pulled {}) == low
-- A chase camera looks at a point before its target. If a wall stands there, the way to the aim leaves the target behind, and the way to the head changes nothing.
def chased (x : Float) : Viewpoint := ({back := 5, up := 0.5, ahead := 5, rise := 1.5} : Chase).at_ ⟨x,0,0⟩ 0
#guard (chased 2).sees scene ⟨2,0,1.5⟩ && !((chased 2).pulled scene).sees scene ⟨2,0,1.5⟩ && (chased 2).pulled scene (to_ := ⟨2,0,1.5⟩) == chased 2
#guard !(chased 8).sees scene ⟨8,0,1.5⟩ && let w := (chased 8).pulled scene (to_ := ⟨8,0,1.5⟩); w.sees scene ⟨8,0,1.5⟩ && w.aim == (chased 8).aim

/-! ## Cuts. Two speakers stand on the first axis. -/
def ann : Vec := ⟨0,0,1.6⟩
def bo : Vec := ⟨2,0,1.6⟩
def cam (x y : Float) : Viewpoint := {at_ := ⟨x,y,1.6⟩, aim := ⟨1,0,1.6⟩}
#guard close ((cam 1 (-3)).side ann bo) (-3)
#guard !(cam (-1) (-3)).crosses (cam 3 (-3)) ann bo
#guard (cam (-1) (-3)).crosses (cam 3 3) ann bo
-- A camera on the line belongs to no side.
#guard !(cam (-1) (-3)).crosses (cam 5 0) ann bo
#guard close ((cam 4 0).apart (cam 1 3) ⟨1,0,1.6⟩) 90
-- A small step to the side looks like an error. A bigger angle or a much bigger face does not.
#guard (cam 1 (-3)).jumps (cam 1.3 (-3)) ann && !(cam 1 (-3)).jumps (cam 4 (-1)) ann && !(cam 0 (-3)).jumps (cam 0 (-1.5)) ann

#guard strays [cam (-1) (-3),cam 3 (-3)] ann bo == [] && strays [] ann bo == []
-- A camera on the line and a camera on the other side are both wrong, also if the list begins on the line.
#guard strays [cam 5 0,cam 1 (-3),cam 1 3] ann bo == [0,2] && strays [cam 5 0] ann bo == [0]
-- Ann looks to the right, and on the other side of the line she looks to the left.
#guard ((cam 1 (-3)).looks? ann bo).any (0 < ·) && ((cam 1 3).looks? ann bo).any (· < 0) && ((cam 1 (-3)).looks? ann ⟨1,-9,1.6⟩).isNone
-- From the side the heads stand apart. From the end of the line one covers the other.
#guard !(cam 1 (-3)).overlaps ann bo 0.12 && (cam 5 0).overlaps ann bo 0.12
-- Two balls of half a meter touch at one meter, three meters away.
#guard (cam 1 (-3)).overlaps ⟨0.51,0,1.6⟩ ⟨1.49,0,1.6⟩ 0.5 && !(cam 1 (-3)).overlaps ⟨0.49,0,1.6⟩ ⟨1.51,0,1.6⟩ 0.5
/-- Somebody walks behind the wall along the second axis, one meter in a second. -/
def entry (t : Float) : Vec := ⟨10,t-6,1⟩
def still : List (Float × Viewpoint) := (List.range 13).map fun k => (k.toFloat,low)
-- The wall hides the way from -4 to 4 meters.
#guard absent scene still entry == [2,3,4,5,6,7,8,9,10] && absent {} still entry == []
#guard (absent {} still fun _ => ⟨-1,0,1⟩).length == 13
-- A head of a quarter meter, seen with 24 degrees.
#guard 0.143 ≤ ({at_ := ⟨12.1,1.3,1.6⟩, aim := ⟨11,4.6,1.55⟩, tall := 24} : Viewpoint).fills ⟨11,4.6,1.6⟩ 0.25

/-! ## Following -/
def chase : Chase := {back := 6, up := 3, ahead := 10, rise := 1}
#guard let w := chase.at_ ⟨5,5,0⟩ 90; close w.at_.y (-1) && close w.at_.x 5 && close w.at_.z 3 && close w.aim.y 15
/-- A turn of 90 degrees at once, in ten looks per second. -/
def corner : List (Float × Vec × Float) := (List.range 31).map fun k => (k.toFloat/10,{},if k < 5 then 0 else 90)
-- The camera looks down a little, so its own direction turns by 89.1 degrees.
#guard close (swing (chase.along corner)) 891.2 0.1
#guard swing ({chase with lag := 0.5}.along corner) < 170
-- The camera comes from the short side: from 350 degrees to 10 degrees it turns by 20 degrees.
#guard swing ({chase with lag := 0.5}.along [(0,{},350),(0.5,{},10)]) < 30
#guard swing [] == 0
-- After one lag the camera has made 63 percent of the turn.
#guard match ({chase with lag := 0.5}.along [(0,{},0),(0.5,{},90)]).getLast? with | some (_,w) => close ((w.aim-w.at_).y.atan2 (w.aim-w.at_).x*180/3.141592653589793) 56.89 0.01 | none => false
-- The sight line over a target of 1.5 meters meets the ground as far behind the top as the camera stands before it.
#guard match chase.blind 1.5 1 with | some x => close x 7 | none => false
#guard (chase.blind 3 1).isNone

/-! ## Warning -/
/-- The target walks along the wall and sees the point behind it only at the end. -/
def walk : List (Float × Viewpoint) := (List.range 41).map fun k => let t := k.toFloat/10; (t,{at_ := ⟨0,t*2,1⟩, aim := ⟨10,t*2,1⟩, tall := 90})
#guard let w := warning scene walk ⟨10,4,1⟩; 0.5 < w && w < 4
#guard close (warning {} walk ⟨10,4,1⟩) 4
#guard warning scene walk ⟨-10,4,1⟩ == 0 && warning scene [] {} == 0
-- An early look does not count if the point gets hidden again.
#guard warning scene walk.reverse ⟨10,0,1⟩ == 0

end Gamelib.ViewpointTest
