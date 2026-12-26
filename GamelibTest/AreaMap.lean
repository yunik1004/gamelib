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

-- A second door with the same ends and another effect is a choice of its own.
private def floor (more : List (Door Nat String) := []) : AreaMap Nat String :=
  {places := [0,1,2], doors := [⟨0,1,[],[],[]⟩,⟨0,1,[],[],["collapse"]⟩,⟨1,2,[],["collapse"],[]⟩] ++ more}
#guard floor.softlock 0 goal 9 matches .trapped [.via 1]
#guard floor.walkthrough 0 (·.held.contains "collapse") 9 == .found [.via 1]
#guard (floor [⟨1,2,[],[],[]⟩]).softlock 0 goal 9 matches .safe _
#guard floor.step ⟨0,[]⟩ (.go 1) == some ⟨1,[]⟩ && floor.step ⟨0,[]⟩ (.via 1) == some ⟨1,["collapse"]⟩
#guard [0,2,3].all (fun i => floor.step ⟨0,[]⟩ (.via i) == none) && floor.step ⟨2,[]⟩ (.via 1) == none
#guard either.actions == [.go 1] && cellar.actions.all fun a => !(a matches .via _)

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

/-! More kinds of conditions -/

#guard AreaMap.combos 2 [1,2,3] == [[1,2],[1,3],[2,3]]
#guard AreaMap.combos 0 [1,2] == [[]] && AreaMap.combos 3 [1,2] == ([] : List (List Nat))
/-- Two of three clues open the vault. Fewer than two false names keep the good end. The player thinks in each room. -/
private def inquest : AreaMap Nat String where
  places := [0,1]
  doors := AreaMap.both 0 1
  finds := ["ink","rope","ash"].map (⟨0,·,[],[]⟩) ++ ["Ann","Ben"].map (⟨1,·,[],[]⟩) ++
    ((⟨0,"idea",[],[]⟩ : AreaMap.Find Nat String).needsOf 2 ["ink","rope","ash"]).flatMap (·.anywhere [0,1]) ++
    (⟨1,"good",["idea"],[]⟩ : AreaMap.Find Nat String).lacksOf 1 ["Ann","Ben"] ++ [⟨1,"bad",["Ann","Ben"],[]⟩]
private def closed := inquest.ending ["good","bad"]
private def holds (l : List String) (s : AreaMap.Spot Nat String) : Bool := l.all s.held.contains
#guard inquest.issues == [] && closed.issues == [] && inquest.finds.length == 14
#guard inquest.walkthrough 1 (holds ["idea"]) 9 ["ink"] matches .found [.go 0,.take _,.take "idea"]
#guard inquest.walkthrough 1 (holds ["idea"]) 9 ["ink","ash"] == .found [.take "idea"]
#guard {inquest with finds := inquest.finds.drop 2}.walkthrough 0 (holds ["idea"]) 9 == .unreachable
#guard inquest.walkthrough 1 (holds ["good"]) 9 ["idea","Ann"] == .found [.take "good"]
#guard inquest.walkthrough 1 (holds ["good"]) 9 ["idea","Ann","Ben"] == .unreachable
-- Without an end of the game the player can get both ends.
#guard inquest.walkthrough 0 (holds ["good","bad"]) 12 matches .found _
#guard closed.walkthrough 0 (holds ["good","bad"]) 12 == .unreachable
#guard (closed.walkthrough 0 (holds ["good"]) 12 matches .found _) && (closed.walkthrough 0 (holds ["bad"]) 12 matches .found _)
-- A door that gives a fact shuts too. A plain door stays open.
#guard ({places := [0,1,2], doors := [⟨0,1,[],[],["x"]⟩,⟨0,2,[],[],[]⟩]} : AreaMap Nat String).ending ["end"] |>.doors.map (·.without) |> (· == [["end"],[]])

end GamelibTest.AreaMap
