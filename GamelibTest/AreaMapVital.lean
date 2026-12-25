import Gamelib.Space.AreaMap.Vital

namespace GamelibTest.AreaMapVital
open Gamelib AreaMap

/-- Rooms 0 to 3 in a line. Room 2 hurts and room 1 has a vase. -/
def halls : AreaMap Nat String := {
  places := [0,1,2,3], doors := both 0 1 ++ both 1 2 ++ both 2 3 ["key"], finds := [⟨2,"key",[],[]⟩] }
def vital (most cure : Nat) : Vital Nat String where
  most := most
  cost _ a := if a = .go 2 then 1 else if a = .take "key" then 1 else 0
  cure _ a := if a = .go 1 then cure else 0
def won (s : Spot Nat String × Nat) : Bool := s.1.place == 3
def safe (v : Vital Nat String) (health := v.most) : Bool :=
  match v.softlock halls 0 health won 30 with | .safe _ => true | _ => false

#guard (vital 3 0).walkthrough halls 0 3 won 20 == .found [.go 1,.go 2,.take "key",.go 3]
#guard (vital 2 0).walkthrough halls 0 2 won 20 == .unreachable
-- The last point is not available. A lost point can end every way.
#guard !safe (vital 3 0) && safe (vital 3 3) && !safe (vital 2 2)
#guard safe (vital 3 3) 1 && !safe (vital 3 0) 9
#guard (vital 3 0).softlock halls 0 3 won 30 matches .trapped [.go 1,.go 2,.go 1]
-- A cure stops at the maximum.
#guard ((vital 4 9).step halls (⟨0,[]⟩,2) (.go 1)).map (·.2) == some 4
#guard ((vital 4 1).step halls (⟨0,[]⟩,2) (.go 1)).map (·.2) == some 3
#guard ((vital 4 0).step halls (⟨1,[]⟩,1) (.go 2)).isNone && ((vital 4 0).step halls (⟨1,[]⟩,2) (.go 3)).isNone

-- Each door between two rooms costs the same, also a door that adds another fact.
def twin : AreaMap Nat String := {places := [0,1,2], doors := [⟨0,2,[],[],[]⟩,⟨0,2,[],[],["noise"]⟩]}
#guard ((vital 4 0).step twin (⟨0,[]⟩,2) (.via 1)).map (·.2) == some 1 && ((vital 4 0).step twin (⟨0,[]⟩,1) (.via 1)).isNone

/-! Without damage the search agrees with the plain map on all 256 sets of eight doors. -/
def free : Vital Nat String := {most := 1, cost := fun _ _ => 0}
def graph (n : Nat) : AreaMap Nat String where
  places := [0,1,2]
  doors := ([(0,1),(1,0),(1,2),(2,1),(0,2),(2,0)].zipIdx.filter fun d => n.testBit d.2).map
    fun d => ⟨d.1.1,d.1.2,[],[],[]⟩
  finds := if n.testBit 6 then [⟨1,"a",[],if n.testBit 7 then ["b"] else []⟩] else []
#guard (List.range 256).all fun n =>
  let goal := fun (s : Spot Nat String) => s.place == 2
  (free.walkthrough (graph n) 0 1 (goal ·.1) 9 == (graph n).walkthrough 0 goal 9) &&
  match free.softlock (graph n) 0 1 (goal ·.1) 9, (graph n).softlock 0 goal 9 with
  | .safe _, .safe _ => true
  | .trapped a, .trapped b => a == b
  | _, _ => false
end GamelibTest.AreaMapVital
