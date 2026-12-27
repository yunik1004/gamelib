import Gamelib.Space.Tiles

/-! Tests of `Gamelib.Space.Tiles`: gates, ledges, ice, belts, links, ways back, sight lines, persons in motion and boulders. -/

namespace GamelibTest.Tiles
open Gamelib.Tiles

/-- A yard with a wall in the middle. The gate in the wall needs the key 1, and the key lies on the left side. -/
def yard (wall : List (Block Nat)) : Sheet Nat :=
  {name := "yard", w := 7, h := 3, base := .free, blocks := wall, finds := [⟨0,2,1,[]⟩]}
def gate : World Nat := .make [yard [⟨"gate",.gate [1],3,1,1,1⟩,⟨"wall",.wall,3,0,1,3⟩]]
def at_ (w : World Nat) (n : String) (x y : Nat) : Nat := (w.cell? n x y).getD 0

#guard gate.issues == []
#guard let s := gate.reach [0] []; s.facts == [1] && s.cells[at_ gate "yard" 6 0]!
-- Without the key the right side stays closed.
#guard let s := gate.reach [0] [] false; !s.cells[at_ gate "yard" 4 1]!
#guard gate.snares "yard" == []

/-- A ledge that the hero jumps only to the east. -/
def ledge : World Nat := .make [yard [⟨"ledge",.ledge .east,3,0,1,3⟩]]
#guard (ledge.way [] (at_ ledge "yard" 2 0) (at_ ledge "yard" 4 0)).isSome
#guard (ledge.way [] (at_ ledge "yard" 4 0) (at_ ledge "yard" 2 0)).isNone
-- The right side has no way back, and the check finds it.
#guard let s := ledge.reach [0] []; !(ledge.oneWay [0] s.facts s.cells).isEmpty

/-- Ice in the middle: one step carries the hero to the other side. -/
def ice : World Nat := .make [yard [⟨"ice",.ice,1,0,5,3⟩]]
#guard ice.way [] 0 6 == some 1
-- All ways back at once agree with the single way, also over a ledge.
#guard let goal := at_ ledge "yard" 4 0; let l := ledge.returns [] [goal]; (List.range l.size).all fun c => l[c]! == ledge.way [] c goal
#guard let goal := at_ ledge "yard" 2 0; (ledge.returns [] [goal])[at_ ledge "yard" 4 0]!.isNone
/-- A belt that carries the hero to the south. -/
def belt : World Nat := .make [yard [⟨"belt",.belt .south,3,0,1,2⟩]]
#guard (belt.move (fun _ => true) (at_ belt "yard" 2 0) .east).1 == some (at_ belt "yard" 3 2)

/-- Two rooms and a door. -/
def house (tx : Nat) : World Nat := .make [
  {name := "street", w := 4, h := 2, base := .free, blocks := [], links := [⟨3,0,"room",0,1,[]⟩]},
  {name := "room", w := 3, h := 2, base := .free, blocks := [⟨"table",.wall,2,1,1,1⟩], links := [⟨0,0,"street",tx,1,[]⟩]}]
#guard (house 3).issues == []
#guard let w := house 3; w.entered (w.reach [0] []) == ["street","room"]
-- A door that ends outside of the map is an issue.
#guard (house 9).issues != []

/-- A guard in a corridor sees every step of it. In a wide yard the hero walks around. -/
def hall (h : Nat) : World Nat := .make [
  {name := "outside", w := 2, h := 1, base := .free, blocks := [], links := [⟨1,0,"hall",0,0,[]⟩]},
  {name := "hall", w := 5, h := h, base := .free, blocks := [⟨"guard",.wall,2,0,1,1⟩], links := [⟨4,h-1,"outside",0,0,[]⟩]}]
def seen (h : Nat) : List Nat := (hall h).view (at_ (hall h) "hall" 2 0) .south 1
#guard (hall 2).guards "hall" (seen 2)
#guard !(hall 3).guards "hall" (seen 3)

/-- A guard who turns away for three beats in a corridor. The hero passes in that time, and never if the guard keeps looking. -/
def turning : Habit := .turn [.north] 3
#guard (turning.poses 2 0 .south).length == 6
def alley : World Nat := .make [
  {name := "outside", w := 2, h := 1, base := .free, blocks := [], links := [⟨1,0,"alley",0,2,[]⟩]},
  {name := "alley", w := 5, h := 3, base := .free, blocks := [⟨"wall",.wall,0,0,5,1⟩,⟨"niche",.wall,2,1,1,1⟩], links := [⟨4,2,"outside",0,0,[]⟩]}]
def looks (h : Habit) : Array (List Nat) := ((h.poses 2 1 .south).map fun p => alley.view (at_ alley "alley" p.x p.y) p.look 1).toArray
#guard alley.passes "alley" (looks turning)
#guard !alley.passes "alley" (looks .still)

-- A walk along a wide room is no problem. A walk that fills a corridor or a door is one.
#guard ((Habit.pace .east 2 3).poses 1 1 .south).map (·.x) == [1,1,1,2,3,3,3,3,2,1]
#guard (hall 3).crowded "hall" [[(1,1),(2,1)]] == []
#guard (hall 3).crowded "hall" [[(1,1),(1,2)],[(1,0)]] != []
#guard (hall 3).crowded "hall" [[(3,2),(4,2)]] != []

/-- A boulder before a gap. The hero comes from the left. -/
def cave : World Nat := .make [
  {name := "outside", w := 2, h := 1, base := .free, blocks := [], links := [⟨1,0,"cave",1,1,[]⟩]},
  {name := "cave", w := 7, h := 3, base := .free, blocks := [⟨"boulder",.gate [1],3,1,1,1⟩,⟨"wall",.wall,4,0,1,1⟩,⟨"wall",.wall,4,2,1,1⟩,⟨"wall",.wall,3,0,1,1⟩], links := [⟨0,1,"outside",0,0,[]⟩], finds := [⟨6,1,2,[]⟩]}]
def rocks (rolls hollows : List (Nat × Nat)) : Rocks := ⟨[(3,1)],rolls,hollows⟩
-- It rolls through the gap, and the hero follows.
#guard (cave.heave "cave" (rocks [(4,1),(5,1),(6,1)] []) (1,1) [] [1]).missed == []
-- It cannot move, and the find stays out of reach.
#guard (cave.heave "cave" (rocks [] []) (1,1) [] [1]).missed == [(6,1)]
/-- A room with one door. The hero pushes the boulder in, walks around it and can push it back into the door. -/
def cell : World Nat := .make [
  {name := "outside", w := 2, h := 1, base := .free, blocks := [], links := [⟨1,0,"cell",1,1,[]⟩]},
  {name := "cell", w := 6, h := 3, base := .free, blocks := [⟨"boulder",.gate [1],2,1,1,1⟩,⟨"wall",.wall,0,0,3,1⟩,⟨"wall",.wall,0,2,3,1⟩], links := [⟨0,1,"outside",0,0,[]⟩]}]
#guard 0 < (cell.heave "cell" ⟨[(2,1)],[(3,1),(4,1)],[]⟩ (1,1) [] [1]).stuck
-- A hollow in the room swallows the boulder, and the door stays open.
#guard (cell.heave "cell" ⟨[(2,1)],[],[(3,1)]⟩ (1,1) [] [1]).stuck == 0

end GamelibTest.Tiles
