import Gamelib.Space.Blockout.Play
import Gamelib.Space.Road

/-! Test places on lines and arcs, rounded corners, closed roads, the nearest point, stretches inside a circle, travel time, solids and faults. -/

namespace GamelibTest.RoadTest
open Gamelib Road
open Blockout (Vec)

private def near (a b : Float) (tol : Float := 1e-6) : Bool := (a-b).abs ≤ tol
private def same (a b : Vec) (tol : Float := 1e-6) : Bool := (a-b).length ≤ tol
private def pi : Float := 3.141592653589793

-- A line of ten meters, a quarter to the left with the radius 5 and a line of ten meters that rises by two.
private def hook : Road := {start := ⟨1,2,0⟩, pieces := [go 10 4,arc 5 90 4 (bank := 20),{length := 10, width := 4, widthEnd := some 8, rise := 2, tag := "sand"}]}
private def h : Lane := hook.lane
#guard near h.length (20+2.5*pi) && hook.issues == []
#guard same (h.at_ 4).at_ ⟨5,2,0⟩ && same (h.at_ 10).at_ ⟨11,2,0⟩ && same (h.at_ (10+2.5*pi)).at_ ⟨16,7,0⟩ && same (h.at_ (15+2.5*pi)).at_ ⟨16,12,1⟩
#guard same (h.at_ (10+1.25*pi)).at_ ⟨11+5*(pi/4).sin,7-5*(pi/4).cos,0⟩ && near (h.at_ (10+1.25*pi)).heading 45
-- An open road stops at its ends.
#guard same (h.at_ (-3)).at_ ⟨1,2,0⟩ && same (h.at_ 99).at_ ⟨16,17,2⟩ && h.fit 99 == h.length
#guard near (h.at_ (15+2.5*pi)).width 6 && (h.at_ (15+2.5*pi)).tag == "sand" && near (h.at_ (15+2.5*pi)).slope 0.2 && (h.at_ 12).piece == 1
#guard h.radius? 4 == none && (h.radius? 12).any (near 5) && h.left 4 == 0 && near (h.left 11) (2.5*pi-1)
#guard near (h.turned 0 h.length) 90 && near (h.turned 0 (10+1.25*pi)) 45 && h.turned 3 3 == 0
-- Left is positive, and the bank lifts the right side. The solids agree with the points.
#guard same (h.point 4 1.5 1) ⟨5,3.5,1⟩ && (h.point 12 (-2)).z > 0.5 && (h.point 12 2).z < -0.5
#guard let s := h.solids "road" {tile := 100}
  let mid := 10+1.25*pi
  (s[1]?.any fun x => same (x.start.toWorld ⟨0,1,0.2+0.7⟩) (h.point mid 1 0.7)) && s.map (·.name) == ["road 0","road 1","road 2"]
#guard near (bend3 ⟨0,0,0⟩ ⟨5,5,0⟩ ⟨0,10,3⟩) 0.2 && near (bend3 ⟨0,10,0⟩ ⟨5,5,0⟩ ⟨0,0,0⟩) (-0.2) && bend3 {} ⟨1,0,0⟩ ⟨2,0,0⟩ == 0 && bend3 {} {} {} == 0

-- The nearest point on the line, on the arc, on the middle of the circle and after the end.
#guard let n := h.nearest ⟨5,5,0⟩; near n.s 4 && near n.side 3 && near n.gap 3
#guard let p := 10+1.25*pi; let n := h.nearest (h.point p (-1.5)); near n.s p && near n.side (-1.5*(20*pi/180).cos) 1e-3
#guard near (h.nearest ⟨16,30,2⟩).s h.length && near (h.nearest ⟨16,30,2⟩).gap 13 && near (h.nearest ⟨11,7,0⟩).gap 5
#guard ({pieces := []} : Road).lane.nearest ⟨3,4,0⟩ == {s := 0, side := 4, gap := 5}

-- The rest of the sand, and a tag that goes over the start of a closed road.
#guard near (h.tagLeft 4) (6+2.5*pi) && near (h.tagLeft (15+2.5*pi)) 5
#guard let l := ({pieces := [{length := 10, tag := "ice"},{length := 5},{length := 7, tag := "ice"}], closed := true} : Road).lane; near (l.tagLeft 16) 16 && near (l.tagLeft 3) 7 && near (l.tagLeft 11) 4

-- A figure with a bridge: the same place on the map belongs to two distances.
private def eight : Road := {pieces := [go 20 3 5,arc 10 270 3 0,go 20 3 (-5),arc 10 (-270) 3 0], closed := true}
private def e : Lane := eight.lane
#guard same eight.ending.at_ {} && eight.issues == [] && near (e.at_ (e.length+3)).at_.x 3 && near (e.fit (-1)) (e.length-1)
#guard near (e.ahead (e.length-2) 3) 5 && near (e.ahead 3 (e.length-2)) (-5) && near (h.ahead 3 10) 7
#guard near (e.turned 0 (2*e.length)) 1080 && near (e.turned (e.length-pi*5) (e.length+3)) 90 && near (e.left 25) (15*pi-5)
-- The first line passes over (10,0) at a height of 2.5. The second line crosses it at the same height, and a hint tells them apart.
#guard let cross : Vec := ⟨10,0,2.5⟩
  let other := 20+15*pi+10
  near (e.nearest cross (hint := some 8)).s 10 && near (e.nearest cross (hint := some (other+3))).s other && near (e.nearest cross).gap 0
#guard e.crossings != []
-- A real bridge has the height between the two roads.
private def bridge : Road := {pieces := [go 40 3 0,arc 20 270 3 6,go 40 3 0,arc 20 (-270) 3 (-6)], closed := true}
#guard bridge.issues == [] && bridge.lane.crossings == [] && bridge.lane.crossings (free := 7) != [] && h.crossings == []

-- Stretches inside a circle. A line of 40 meters passes a tower at a distance of 3 with a range of 5.
private def line : Lane := (through [{},⟨40,0,0⟩]).lane
#guard match line.covered ⟨20,3,9⟩ 5 with | [(a,b)] => near a 16 && near b 24 | _ => false
#guard line.covered ⟨20,6,0⟩ 5 == [] && line.covered ⟨20,3,0⟩ (-5) == [] && near (Lane.total (line.covered ⟨0,3,0⟩ 5)) 4
-- The middle of an arc sees the whole arc or nothing of it.
#guard near (Lane.total (h.covered ⟨11,7,0⟩ 5.001)) (2.5*pi) 0.5 && (h.covered ⟨11,7,0⟩ 4.999) == []
-- The exact stretches agree with a count of many samples, on lines, on arcs and on a closed road.
private def counted (l : Lane) (c : Vec) (r : Float) : Float := (((l.marks 0.01).countP fun s => ((l.at_ s).at_-c).flat.length ≤ r).toFloat)*0.01
#guard ([⟨14,5,0⟩,⟨11,7,0⟩,⟨18,9,0⟩,⟨9,3,0⟩] : List Vec).all fun c => [2.0,4,6,9].all fun r => near (Lane.total (h.covered c r)) (counted h c r) 0.05
#guard ([⟨20,10,0⟩,⟨3,2,0⟩,⟨-4,-8,0⟩,⟨28,3,0⟩] : List Vec).all fun c => [2.0,6,11,30].all fun r => near (Lane.total (e.covered c r)) (counted e c r) 0.05
-- The same test for the nearest point, on a flat road.
private def low : Lane := ({eight with pieces := eight.pieces.map fun p => {p with rise := 0}} : Road).lane
#guard ([⟨20,10,1⟩,⟨3,2,4⟩,⟨-4,-8,0⟩,⟨28,3,7⟩] : List Vec).all fun c =>
  let best := (low.marks 0.02).foldl (fun m s => min m ((low.at_ s).at_-c).length) 1e9
  (low.nearest c).gap ≤ best+1e-6 && best ≤ (low.nearest c).gap+0.02

-- Corners: sharp, rounded, too near for the radius, twice the same and closed.
private def ells : List Vec := [{},⟨10,0,0⟩,⟨10,0,0⟩,⟨10,10,4⟩]
#guard near (through ells).lane.length 20 && same (through ells).ending.at_ ⟨10,10,4⟩ && (through ells).issues (sharp := true) == [] && (through ells).issues == [.piece 1]
#guard same (rounded ells 3).ending.at_ ⟨10,10,4⟩ && (rounded ells 3).issues == [] && near (rounded ells 3).lane.length (14+1.5*pi) && ((rounded ells 3).lane.radius? 8).any (near 3)
#guard let z := rounded [{},⟨10,0,0⟩,⟨10,2,0⟩,⟨0,2,0⟩] 5; same z.ending.at_ ⟨0,2,0⟩ && z.issues == [] && (z.lane.radius? (9.5)).any (near 1)
#guard let r := rounded [{},⟨20,0,0⟩,⟨20,10,0⟩,⟨0,10,0⟩] 2 (closed := true); r.issues == [] && near r.lane.length (60-16+4*pi) && same r.start ⟨10,0,0⟩
#guard rounded [] 3 == {pieces := []} && (rounded [⟨1,1,0⟩] 3).issues == [.empty] && (rounded [⟨1,1,0⟩] 3).lane.length == 0

-- Close a road with two straights. Parallel straights, a wrong turn and a wrong height have no answer.
private def loop : Road := {pieces := [go 30 10,arc 15 90 10,go 7 10,arc 15 90 10,go 12 10,arc 15 90 10,go 20 10,arc 15 90 10]}
#guard (loop.close? 0 2).any fun t => t.closed && t.issues == [] && near (t.pieces.getD 0 default).length 12 && near (t.pieces.getD 2 default).length 20
#guard (loop.close? 0 4) == none && (loop.close? 0 1) == none && (loop.close? 0 9) == none && (({loop with pieces := loop.pieces.dropLast} : Road).close? 0 2) == none
#guard (({loop with pieces := loop.pieces.map fun p => {p with rise := 1}} : Road).close? 0 2) == none
-- The reason names what is missing. The second case needs a length below zero for the first piece.
private def why (t : Road) (i j : Nat) : Option Gap := match t.closing i j with | .ok _ => none | .error g => some g
#guard why loop 0 1 == some .piece && why loop 0 0 == some .piece && why loop 0 99 == some .piece && why loop 0 4 == some .parallel && why loop 0 2 == none
#guard match why {loop with pieces := loop.pieces.set 4 (go (-20) 10)} 0 2 with | some (.short a b) => near a (-20) && near b 20 | _ => false
#guard (match why {loop with pieces := loop.pieces.dropLast} 0 2 with | some (.turn d) => near d (-90) | _ => false) &&
  match why {loop with pieces := loop.pieces.map fun p => {p with rise := 1}} 0 2 with | some (.rise r) => near r 8 | _ => false
#guard ({loop with closed := true} : Road).issues matches [.open_ _ _]

#guard near (line.time (fun _ => 5) 0 40) 8 && near (line.time (fun s => if s < 20 then 10 else 5) 0 40) 6 && line.time (fun _ => 5) 9 9 == 0
#guard near (e.time (fun _ => 2) 0 (2*e.length)) e.length 1e-3 && !(line.time (fun _ => 0) 0 1).isFinite
#guard near (line.clear ⟨5,4,0⟩ 0.9) 2.1 && line.clear ⟨5,1,0⟩ 0.9 < 0
#guard (line.grid 0.5).size == 80 && (line.grid 0.5)[3]? == some (150,0,0) && line.marks 0 == [] && ({pieces := []} : Road).lane.grid == #[]
#guard hook.lane.solids "r" {skip := ["sand"], tile := 5} |>.all fun s => !s.name.endsWith "9"
#guard (line.solids "r" {tile := 10, rail := 1, gaps := [1]}).length == 10 && ({solids := (h.solids "r" {rail := 1}).toArray} : Blockout).issues == [] && line.solids "r" {tile := 0} == []
#guard ({pieces := [arc 1 90 4,go (-3),{length := 5, width := 0}]} : Road).issues matches [.tight 0 _,.piece 1,.width 2]

-- Two lanes with five meters between their borders touch only with rails that need three meters on each side.
#guard let u := (Road.through [{},⟨40,0,0⟩,⟨40,7,0⟩,⟨0,7,0⟩]).lane; u.crossings (apart := 20) == [] && u.crossings (apart := 20) (margin := 3) != []

-- Rails close a round course. A runner finds no way out, and the same search finds one through a single open tile.
private def ring : Road := {pieces := [go 12 5,arc 7 180 5,go 12 5,arc 7 180 5], closed := true}
private def escape (gaps : List Nat) : Blockout.Trail where
  level := {solids := (.box "yard" ⟨6,7,-0.9⟩ ⟨80,80,1⟩ :: ring.lane.solids "road" {rail := 1.5, gaps}).toArray, runner := {jump := 0.01}, tick := 0.05}
  start := ⟨6,0,0⟩
  finish := ⟨⟨6,-14,0⟩,⟨12,8,4⟩⟩
#guard ring.issues == [] && ((escape []).run? {width := 24, decisions := 30}).script?.isNone && ((escape [1]).run? {width := 24, decisions := 30}).script?.isSome

end GamelibTest.RoadTest
