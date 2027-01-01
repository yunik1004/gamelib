import Gamelib.World.Map.House

/-! Houses from rooms and openings, the net of places on the ground, lengths, views, first contact and clues. -/

namespace GamelibTest.WorldMap
open Gamelib World World.Map Blockout
open Rules.Fight (Legs)

/-! ## Houses -/
def house : House := {
  rooms := [.box "hall" {} ⟨8,6,3⟩,.box "study" ⟨8,0,0⟩ ⟨6,6,3⟩,.box "attic" ⟨0,6,0⟩ ⟨8,6,3⟩,.box "yard" ⟨8,6,0⟩ ⟨6,6,3⟩]
  doors := [{at_ := ⟨8,3,0⟩},{at_ := ⟨4,6,0⟩,secret := true},{at_ := ⟨11,6,0⟩,needs := ["key"]}]
  keys := [⟨"key",⟨2,10,0⟩⟩] }
#guard house.issues == []
#guard Solid.issues (house.things []).toList == []
#guard house.links == [⟨"hall","study",[],[],[]⟩,⟨"study","hall",[],[],[]⟩,⟨"hall","attic",[],[],[]⟩,⟨"attic","hall",[],[],[]⟩,⟨"study","yard",["key"],[],[]⟩,⟨"yard","study",["key"],[],[]⟩]
#guard house.linked "hall" == ["hall","study","attic"] && house.linked "hall" ["key"] == ["hall","study","attic","yard"]
-- The key lies behind the secret door, so the yard is a secret too.
#guard house.linked "hall" [] false == ["hall","study"] && house.secrets "hall" == ["attic"]
#guard house.areaMap.finds == [⟨"attic","key",[],[]⟩]
-- The walls stop a body exactly where the links have no open door.
#guard house.reached Legs.person "hall" == ["hall","study","attic"] && house.reached Legs.person "hall" ["key"] == ["hall","study","attic","yard"]
#guard house.differs Legs.person "hall" == [] && house.differs Legs.person "hall" ["key"] == []
-- A cupboard in the door, and a body that is too tall for the doors.
#guard house.differs Legs.person "hall" [] [Solid.box "cupboard" ⟨8.5,3,1⟩ ⟨1,2,2⟩] == ["study"]
#guard house.differs {Legs.person with low := 1.3} "hall" == ["study","attic"]

def wrong (doors : List Door) : List House.Issue := {house with doors,keys := []}.issues
#guard wrong [{at_ := ⟨4,3,0⟩},{at_ := ⟨8,0.3,0⟩},{at_ := ⟨0,3,0⟩},{at_ := ⟨8,3,0⟩,height := 4}] == [.badDoor 0,.badDoor 1,.badDoor 2,.badDoor 3]
#guard wrong [{at_ := ⟨8,2,0⟩},{at_ := ⟨8,2.9,0⟩}] == [.sameHole 0 1] && wrong [{at_ := ⟨8,2,0⟩},{at_ := ⟨8,3,0⟩}] == [] && wrong [{at_ := ⟨8,2,0⟩,needs := ["gem"]}] == [.noKey "gem"]
#guard ({rooms := [.box "a" {} ⟨8,6,3⟩,.box "b" ⟨7,0,0⟩ ⟨6,6,3⟩,.box "a" ⟨20,0,0⟩ ⟨1,0.1,3⟩]} : House).issues == [.repeated "a",.badRoom "a"]
#guard ({rooms := [.box "a" {} ⟨8,6,3⟩,.box "b" ⟨7,0,0⟩ ⟨6,6,3⟩,.box "over" ⟨0,0,3⟩ ⟨8,6,3⟩]} : House).issues == [.overlap "a" "b"]
#guard ({rooms := [{name := "clock",outline := [{},⟨0,4,0⟩,⟨4,4,0⟩]}],keys := [⟨"key",⟨9,9,0⟩⟩]} : House).issues == [.badRoom "clock",.badKey "key"]

-- People look through a window and do not walk through it. A window on the floor or over a door is wrong.
def dark : House := {house with doors := house.doors.take 2,keys := [],windows := [{at_ := ⟨11,6,1⟩}]}
def eye (h : House) : Bool := Viewpoint.clear h.world ⟨11,3,1.5⟩ ⟨11,9,1.5⟩
#guard dark.issues == [] && eye dark && !eye {dark with windows := []} && dark.reached Legs.person "study" == ["hall","study","attic"]
#guard {dark with windows := [{at_ := ⟨11,6,0⟩},{at_ := ⟨11,3,1⟩},{at_ := ⟨8,3.5,1⟩}]}.issues == [.badWindow 0,.badWindow 1,.sameHole 0 4]

-- Two floors, a tower with six walls, and a pit. The stairs are things of their own. Nobody gets out of the pit.
def six (x y r : Float) : List Vec := (List.range 6).map fun k => (⟨x,y,0⟩ : Vec) + (Vec.heading (60*k.real)).scale r
def tower : House := {
  rooms := [{name := "tower",outline := six 0 0 6,tall := 6},.box "pit" ⟨-10,5.196152422706632,-2⟩ ⟨20,5,5⟩,.box "loft" ⟨-10,-10.196152422706632,3⟩ ⟨20,5,3⟩]
  doors := [{at_ := ⟨0,5.196152422706632,0⟩,width := 2},{at_ := ⟨-1.6,-5.196152422706632,3⟩}] }
def stairs : List Thing := (List.range 15).map fun k => let z := 0.2*(k.real + 1); Solid.box s!"stair {k}" ⟨2.6 - 0.3*k.real,-4.3,z/2⟩ ⟨0.3,1.6,z⟩
#guard tower.issues == [] && tower.links.length == 2 && tower.linked "tower" == ["tower","pit"]
#guard tower.reached Legs.person "tower" == ["tower","pit"] && tower.reached Legs.person "pit" == ["pit"] && tower.reached Legs.person "tower" [] stairs == ["tower","pit","loft"]

/-! ## Lengths and views -/
def plain : House := {rooms := [.box "a" {} ⟨8,6,3⟩,.box "b" ⟨8,0,0⟩ ⟨8,6,3⟩,.box "c" ⟨0,6,0⟩ ⟨8,6,3⟩],doors := [{at_ := ⟨8,3,0⟩,width := 2},{at_ := ⟨4,6,0⟩,width := 2,needs := ["key"]}]}
def net (held : List String) (more : List Thing := []) : World × Ground := let w := ready {plain.world held with things := plain.things held ++ more.toArray}; (w,ground w Legs.person [⟨4,3,0⟩])
def marks : List (String × Vec) := plain.rooms.map fun r => (r.name,r.middle)
#guard ((net ["key"]).2.lengths marks).map (fun (a,b,d) => (a,b,d.round)) == [("a","b",8),("a","c",6),("b","a",8),("b","c",12),("c","a",6),("c","b",12)]
#guard (net []).2.missing ⟨4,3,0⟩ marks == ["c"] && (net ["key"]).2.missing ⟨4,3,0⟩ marks == []
#guard match (net []).2.way ⟨4,3,0⟩ ⟨12,3,0⟩ with | some (l,d) => l.length == 9 && d == 8 | none => false
#guard ((net []).2.way ⟨4,3,0⟩ ⟨4,9,0⟩).isNone
def parts (g : Ground) : List (String × List Vec) := plain.rooms.map fun r => (r.name,g.inside (r.holds · 0.3))
def seen (x : World × Ground) : List (String × String) := x.2.views x.1 (parts x.2)
#guard (seen (net ["key"])).take 2 == [("a","b"),("a","c")] && seen (net []) == [("a","b")]
-- A high box in the door takes the view. A low box does not.
def crate (z : Float) : Thing := Solid.box "crate" ⟨8,3,z/2⟩ ⟨0.4,1.9,z⟩
#guard seen (net [] [crate 2.2]) == [] && seen (net [] [crate 1]) == []
#guard let w := ready {plain.world with things := (plain.things []).push (crate 1)}; (net []).2.views w (parts (net []).2) == [("a","b")]
-- Both sides run at 5 meters per second. They see each other through the door before they meet.
#guard match (net ["key"]).2.contact? (net ["key"]).1 [⟨1,1,0⟩] [⟨15,1,0⟩] 5 with | some (t,_,_) => 0 < t && t < 1.4 | none => false
#guard ((net []).2.contact? (net []).1 [⟨1,1,0⟩] [⟨30,1,0⟩] 5).isNone

/-! ## Clues. The table is 80 centimeters high. -/
def room : World × Ground := net [] [Solid.box "table" ⟨3,1.5,0.4⟩ ⟨1,1,0.8⟩]
def lines (p : Vec) (height : Float) (reach : Float := 2) : Float := ((room.2.clue? room.1 p height reach).map (·.1)).getD 0
#guard 100 < lines ⟨3,1.5,0.85⟩ 0.3 && lines ⟨3,1.5,0.85⟩ 0.01 < 40
-- In the table, behind the locked door, at the ceiling, and too far for short arms.
#guard [⟨3,1.5,0.4⟩,⟨4,9,1⟩,⟨4,3,9⟩].all fun p => lines p 0.3 == 0
#guard lines ⟨3,1.5,0.85⟩ 0.3 0.5 == 0

/-! ## Leaps -/
def shelves (gap : Float) : World := ready {things := #[Solid.slab "west" 0 8 0 4,Solid.slab "east" (8+gap) (16+gap) 0 4]}
def across (gap leap : Float) : Bool := ((ground (shelves gap) (Legs.person 1) [⟨2,2,0⟩] 1 leap).way ⟨2,2,0⟩ ⟨12+gap,2,0⟩).isSome
#guard !across 3 0 && across 3 5 && !across 6 5
-- A drop leads down only.
def drop : Ground := ground (ready {things := #[Solid.slab "top" 0 8 0 4,Solid.slab "low" 8 16 0 4 (-3) (-2)]}) Legs.person [⟨2,2,0⟩]
#guard (drop.way ⟨2,2,0⟩ ⟨12,2,-2⟩).isSome && (drop.way ⟨12,2,-2⟩ ⟨2,2,0⟩).isNone
#guard (drop.far [⟨2,2,0⟩]).any (fun d => 10 < d && d < 1e18) && (drop.far [⟨12,2,-2⟩]).any (· == 1e18)

end GamelibTest.WorldMap
