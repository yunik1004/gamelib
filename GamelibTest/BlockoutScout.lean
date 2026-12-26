import Gamelib.Space.Blockout.Scout

namespace GamelibTest.BlockoutScout
open Gamelib Blockout

/-- Two rooms side by side and a third one behind a door that needs a key. -/
def house : Plan Nat String := {
  rooms := [⟨0,{},⟨8,6,3⟩⟩,⟨1,⟨8,0,0⟩,⟨8,6,3⟩⟩,⟨2,⟨0,6,0⟩,⟨8,6,3⟩⟩]
  doors := [{at_ := ⟨8,3,0⟩, width := 2},{at_ := ⟨4,6,0⟩, width := 2, needs := ["key"]}] }
def level (held : List String) (more : List Solid := []) : Blockout := {solids := (house.solids held ++ more).toArray}

#guard house.issues == []
def far := house.paces (level ["key"])
-- The middles are 8 meters apart, 6 meters apart, and around the corner.
#guard far.contains (0,1,8) && far.contains (1,0,8) && far.contains (0,2,6) && far.contains (1,2,14) && far.contains (0,0,0) && far.length == 9
-- Without the key room 2 has no way to the others.
#guard house.paces (level []) |>.all fun (a,b,_) => (a == 2) == (b == 2)
-- 14 meters at one meter in a second are 14 seconds or one started minute.
#guard Plan.ticks far 1 1 1 2 == some 14 && Plan.ticks far 1 60 1 2 == some 1 && Plan.ticks far (7/5) 10 1 2 == some 1 && Plan.ticks far (7/5) 9 1 2 == some 2
#guard Plan.ticks far 1 1 0 0 == some 0 && Plan.ticks far 1 1 0 9 == none && Plan.ticks far 0 1 0 1 == none

-- Rooms with a common open door see each other. Room 1 and room 2 share no wall, but a line passes both doors or it does not: the search finds none.
def seen := house.views (level ["key"])
#guard seen.contains (0,1) && seen.contains (1,0) && seen.contains (0,2) && !seen.contains (0,0)
#guard house.views (level []) == [(0,1),(1,0)]
-- A high box in the door takes the view. A low box does not.
def box (z : Float) : Solid := .box "box" ⟨8,3,z/2⟩ ⟨0.4,1.9,z⟩
#guard house.views (level [] [box 1]) |>.isEmpty
#guard ({house with rooms := []} : Plan Nat String).views (level []) == []

-- People walk through the door and shut it behind them. A window stays.
def shut (windows : List Plan.Window) : Blockout := {solids := (({house with doors := []} : Plan Nat String).solidsWith windows).toArray}
#guard house.views (shut []) (walk := level ["key"]) == []
#guard house.views (shut [{at_ := ⟨8,3,1⟩}]) (walk := level ["key"]) == [(0,1),(1,0)]
#guard house.views (shut [{at_ := ⟨8,3,1⟩}]) == []

/-! Things. The table is 80 centimeters high. -/

def table : Solid := .box "table" ⟨3,1.5,0.4⟩ ⟨1,1,0.8⟩
def room := level [] [table]
def faults (at_ : Vec) (height : Float) (least : Float := 40) (l : Looker := {}) := clueFaults room ⟨4,3,0⟩ [⟨"ring",at_,height⟩] least l
#guard faults ⟨3,1.5,0.85⟩ 0.3 == []
-- Too small, in the table, behind the locked door, and out of reach at the ceiling.
#guard faults ⟨3,1.5,0.85⟩ 0.01 matches [.small "ring" _]
#guard faults ⟨3,1.5,0.4⟩ 0.3 == [.unseen "ring"]
#guard faults ⟨4,9,1⟩ 0.3 == [.unseen "ring"]
#guard faults ⟨4,3,9⟩ 0.3 == [.unseen "ring"]
-- A thing of 30 centimeters one meter away fills 0.3/(2 tan 30) of the height: 281 of 1080 lines.
#guard match ({reach := 1.01} : Looker).best? (nav room ⟨4,3,0⟩ 20) (Scene.blocks room) ⟨5,3,1.55⟩ 0.3 with
  | some b => 280 < b.lines && b.lines < 282 | none => false
-- Less reach and fewer lines make it worse.
#guard faults ⟨3,1.5,0.85⟩ 0.3 40 {reach := 0.5} == [.unseen "ring"]
#guard faults ⟨3,1.5,0.85⟩ 0.1 60 == [] && faults ⟨3,1.5,0.85⟩ 0.1 60 {lines := 540} matches [.small _ _]
end GamelibTest.BlockoutScout
