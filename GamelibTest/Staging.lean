import Gamelib.Presentation.Staging

namespace GamelibTest.Staging
open Gamelib Gamelib.Dialogue Blockout

/-- Ann and Bea talk. With the state `true` Bea stands behind the wall. -/
def talk : Script Nat Bool Bool String String Unit Unit where
  start := 0
  initial := false
  page
    | 0 => .line "Ann" "Stay." 1
    | 1 => .menu "Bea" "Why?" [⟨true,"Go.",2,[.update fun _ => true]⟩,⟨false,"Wait.",3,[]⟩]
    | 2 => .line "Bea" "I am gone." 3
    | _ => .ending "Ann" "Well." ()

def wall : Blockout := {solids := #[.box "wall" ⟨2,6,1⟩ ⟨8,0.2,3⟩]}
def ann : Vec := ⟨0,0,1.6⟩
def bea : Vec := ⟨4,0,1.6⟩
def side (y : Float) : Viewpoint := {at_ := ⟨2,y,1.6⟩, aim := ⟨2,0,1.6⟩, tall := 60}
def head (s : Nat × Bool) (p : String) : Vec := if p = "Ann" then ann else if s.2 then ⟨4,9,1.6⟩ else bea
def stage (shot : Nat × Bool → Viewpoint) : Stage Nat Bool String := {scene := Scene.blocks wall, shot, head}

-- Bea speaks from behind the camera.
#guard (stage fun _ => side (-4)).issues? talk [true,false] 9 id == some [("I am gone.",[.hidden "Bea"])]
#guard (stage fun _ => side 4).issues? talk [true,false] 9 id == some [("I am gone.",[.outside "Bea"])]
#guard (stage fun s => if s.1 = 2 then {at_ := ⟨2,8,1.6⟩, aim := ⟨4,9,1.6⟩} else side (-4)).issues? talk [true,false] 9 id == some []
-- A head of 25 centimeters fills a twentieth of the picture.
#guard ((stage fun _ => side (-4)).issues? talk [true,false] 9 id 0.06).map (·.map (·.1)) == some ["Stay.","Why?","I am gone.","Well."]
-- The search needs three inputs for all positions.
#guard (stage fun _ => side (-4)).issues? talk [true,false] 1 id == none

-- A cut to the other side of the two people swaps them.
#guard (stage fun _ => side (-4)).jumps? talk [true,false] 9 "Ann" "Bea" == some []
#guard (stage fun s => side (if s.1 = 1 then 4 else -4)).jumps? talk [true,false] 9 "Ann" "Bea" |>.any (·.contains ("Stay.","Why?"))
#guard (stage fun _ => side (-4)).jumps? talk [true,false] 1 "Ann" "Bea" == none

-- Somebody walks into the picture from the right.
def walk : List (Float × Vec) := (List.range 9).map fun k => (k.toFloat,⟨10-k.toFloat,0,1.6⟩)
#guard (stage fun _ => side (-4)).enters? (0,false) walk == some 5
#guard (stage fun _ => side (-4)).enters? (0,false) (walk.take 4) == none
end GamelibTest.Staging
