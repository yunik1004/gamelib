import Gamelib.Space.AreaMap

namespace GamelibTest.AreaMap
open Gamelib Gamelib.AreaMap

private def cellar : AreaMap Nat String := {
  places := [0,1,2]
  doors := both 0 1 ++ [⟨1,2,["key"],["fire"],["seen"]⟩]
  finds := [⟨1,"key",[],[]⟩,⟨0,"fire",["key"],[]⟩] }

private def goal (s : Spot Nat String) : Bool := s.place == 2
#guard cellar.walkthrough 0 goal 3 == .found [.go 1,.take "key",.go 2]
#guard cellar.walkthrough 0 goal 2 == .cutoff
#guard cellar.walkthrough 0 goal 1 ["key"] == .cutoff
#guard cellar.walkthrough 0 goal 2 ["key"] == .found [.go 1,.go 2]
#guard cellar.walkthrough 0 goal 9 ["fire"] == .unreachable
#guard cellar.walkthrough 0 (fun s => s.held.contains "seen") 3 == .found [.go 1,.take "key",.go 2]
-- The fire closes the only way out.
#guard cellar.softlock 0 goal 9 matches .trapped [.go 1,.take "key",.go 0,.take "fire"]
#guard {cellar with finds := cellar.finds.take 1}.softlock 0 goal 9 matches .safe _

-- Pickups in either order give the same position. A second pickup and a wrong place fail.
private def pair : AreaMap Nat Nat := {places := [0], doors := [], finds := [⟨0,1,[],[]⟩,⟨0,2,[],[]⟩]}
#guard pair.step ⟨0,[1]⟩ (.take 2) == pair.step ⟨0,[2]⟩ (.take 1)
#guard pair.step ⟨0,[1]⟩ (.take 1) == none
#guard pair.step ⟨1,[]⟩ (.take 1) == none
#guard pair.step ⟨0,[]⟩ (.go 0) == none
-- Keep facts that come from another map.
#guard pair.step ⟨0,[9]⟩ (.take 2) == some ⟨0,[9,2]⟩
-- Two doors to one place act as alternatives.
private def either : AreaMap Nat Nat := {places := [0,1], doors := [⟨0,1,[1],[],[]⟩,⟨0,1,[2],[],[]⟩]}
#guard [[],[1],[2]].map (fun held => (either.step ⟨0,held⟩ (.go 1)).isSome) == [false,true,true]

#guard cellar.issues == []
#guard ({places := [0,0,1], doors := [⟨0,5,[7],[],[]⟩], finds := [⟨6,8,[],[9]⟩]} : AreaMap Nat Nat).issues [9] ==
  [.repeated 0,.unknown 5,.unknown 6,.ungranted 7]

-- Compare the trap check with a separate search on all 512 one-way graphs of three rooms.
#guard (List.range 512).all fun mask =>
  let doors : List (Door Nat Nat) := (List.range 9).filterMap fun i =>
    if mask.testBit i then some ⟨i/3,i%3,[],[],[]⟩ else none
  let next := fun (seen : List Nat) => (seen ++ (doors.filter (seen.contains ·.src)).map (·.dst)).eraseDups
  let all := fun p => next (next (next [p]))
  let safe := (all 0).all fun p => (all p).contains 2
  let m : AreaMap Nat Nat := {places := [0,1,2], doors}
  match m.softlock 0 (·.place == 2) 9 with | .safe _ => safe | .trapped _ => !safe | _ => false

end GamelibTest.AreaMap
