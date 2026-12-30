import Gamelib.Space.Sectors
import Gamelib.Tactic.Brief.Shooters

namespace GamelibTest.Sectors
open Gamelib Gamelib.Sectors
open Menu (P Shape)

def body : Body := {height := 56, radius := 16, step := 24, eye := 41}
def box (x y w h : Rat) : Shape := Shape.box x y w h
def room (name : String) (shape : Shape) (floor : Rat := 0) (ceiling : Rat := 128) : Room String := {name, shape, floor, ceiling}
def pair (a b : Room String) : Sectors String := {rooms := [a,b]}
def left : Room String := room "left" (box 0 0 100 100)

/-! ## Shapes and openings -/

-- A part of an edge is open, and the rest of it stays a wall.
#guard ((pair left (room "right" (box 100 20 100 40))).borders.filter (·.beside.isSome)).map (fun b => (b.room,(b.b-b.a).sq)) == #[(0,1600),(1,1600)]
#guard (pair left (room "right" (box 100 20 100 40))).borders.size == 10
#guard (pair left (room "right" (box 100 20 100 40))).issues body == []
-- A shared corner is no opening.
#guard (pair left (room "right" (box 100 100 100 100))).issues body == [.sealed "left",.sealed "right"]
#guard (pair left (room "right" (box 101 0 100 100))).issues body == [.sealed "left",.sealed "right"]
-- The opening needs the width of the body: 32 units are enough, and 31 are not.
#guard (pair left (room "right" (box 100 0 100 32))).issues body == []
#guard (pair left (room "right" (box 100 0 100 31))).issues body == [.narrow "left" "right",.sealed "left",.sealed "right"]
#guard (pair left (room "right" (box 99 0 100 100))).issues body == [.overlap "left" "right",.sealed "left",.sealed "right"]
#guard (pair left {left with shape := box 100 0 100 100}).issues body == [.repeated "left"]
#guard (pair left (room "right" (box 100 0 100 100) 0 55)).issues body == [.low "right",.sealed "left",.sealed "right"]
-- Corners in the direction of the clock give no valid room.
#guard ({rooms := [room "turned" [[⟨0,0⟩,⟨0,100⟩,⟨100,100⟩,⟨100,0⟩]]]} : Sectors String).issues body == [.badShape "turned"]
-- The edge between two pieces of one room is no wall.
#guard ({rooms := [room "both" (box 0 0 100 100 ++ box 100 0 100 100)]} : Sectors String).borders.size == 6
#guard ({rooms := []} : Sectors String).issues body == [] && ({rooms := [left]} : Sectors String).issues body == []
-- A slanted opening.
#guard (pair (room "a" [[⟨0,0⟩,⟨100,0⟩,⟨0,100⟩]]) (room "b" [[⟨100,0⟩,⟨100,100⟩,⟨0,100⟩]])).issues body == []

/-! ## Steps, falls, lifts and windows -/

def ends (s : Sectors String) : List (String × String) := (s.areaMap body).doors.map fun d => (d.src,d.dst)
def next (floor : Rat) (ceiling : Rat := 256) (kind : Kind := .plain) : Sectors String := pair left {room "right" (box 100 0 100 100) floor ceiling with kind}
#guard ends (next 24) == [("left","right"),("right","left")]
#guard ends (next 25) == [("right","left")]
#guard (next 25).issues body == [.sealed "right"]
#guard ends (next 72) == [("right","left")] && ends (next 73) == []
#guard ends (next 60 256 (.lift 0)) == [("left","right"),("right","left")]
#guard ends (next 0 128 .window) == [] && ((next 0 128 .window).areaMap body).places == ["left"]
#guard (next 0 128 .window).issues body == [.sealed "left"]

def locked : Sectors String := {rooms := [left,{room "door" (box 100 0 32 100) with kind := .door, needs := ["key"]},room "right" (box 132 0 100 100)]}
#guard match (locked.areaMap body [⟨"left","key",[],[]⟩]).walkthrough "left" (·.place == "right") 10 with
  | .found way .. => way == [.take "key",.go "door",.go "right"]
  | _ => false
#guard (locked.areaMap body [⟨"right","key",[],[]⟩]).walkthrough "left" (·.place == "right") 10 matches .unreachable
/-- The hero falls into the pit and stays there. -/
def pit : Sectors String := {rooms := [left,room "pit" (box 100 0 100 100) (-25),room "exit" (box (-100) 0 100 100)]}
#guard (pit.areaMap body).softlock "left" (·.place == "exit") 10 matches .trapped ..
#guard (pit.areaMap {body with step := 25}).softlock "left" (·.place == "exit") 10 matches .safe _

/-! ## Places of things -/

def bad (s : Sectors String) (p : P) : Bool := s.misplaced body [p] id (fun _ => 20) == [p]
#guard !bad (next 0) ⟨20,50⟩ && bad (next 0) ⟨19,50⟩ && bad (next 0) ⟨-50,50⟩
-- An opening is no wall for a thing, but a high step is one.
#guard !bad (next 0) ⟨100,50⟩ && !bad (next 24) ⟨90,50⟩ && bad (next 80) ⟨90,50⟩

/-! ## Eyes and ears -/

#guard locked.sees body ⟨50,50⟩ ⟨180,50⟩ 56 && !locked.sees body ⟨50,50⟩ ⟨180,50⟩ 56 ["door"]
#guard locked.sees body ⟨50,50⟩ ⟨180,50⟩ 56 [] locked.borders
#guard !locked.sees body ⟨50,50⟩ ⟨300,50⟩ 56
-- The eye at 41 looks over a wall of 40 units and not over one that hides the whole body.
def fence (h : Rat) (floor : Rat := 0) : Sectors String := {rooms := [left,room "fence" (box 100 0 20 100) h 256,room "far" (box 120 0 100 100) floor 256]}
#guard (fence 40).sees body ⟨50,50⟩ ⟨170,50⟩ 56 && !(fence 60).sees body ⟨50,50⟩ ⟨170,50⟩ 56
#guard !(fence 40 (-100)).sees body ⟨50,50⟩ ⟨170,50⟩ 56 && (fence 60 100).sees body ⟨50,50⟩ ⟨170,50⟩ 56
-- A low lintel hides a high place.
#guard !({rooms := [left,room "lintel" (box 100 0 20 100) 0 60,room "far" (box 120 0 100 100) 100 256]} : Sectors String).sees body ⟨10,50⟩ ⟨200,50⟩ 56
-- The outer corner of a bent corridor stops the eye.
def bent : Sectors String := {rooms := [room "bend" (box 0 0 300 50 ++ box 250 50 50 250)]}
#guard !bent.sees body ⟨10,25⟩ ⟨275,290⟩ 56 && bent.sees body ⟨275,10⟩ ⟨275,290⟩ 56

#guard locked.hears "left" == ["left","door","right"] && locked.hears "left" ["door"] == ["left"]
#guard locked.hears "nowhere" == []
def quiet : Sectors String := {rooms := [left,{room "store" (box 100 0 100 100) with hush := true},room "yard" (box 200 0 100 100)]}
#guard quiet.hears "left" == ["left","store"] && quiet.hears "store" == ["store","yard","left"]

/-! ## Length of a way -/

#guard locked.walk body ⟨50,50⟩ ⟨182,50⟩ ["key"] == some 132 && locked.walk body ⟨50,50⟩ ⟨182,50⟩ == none
#guard locked.walk body ⟨10,10⟩ ⟨40,50⟩ == some 50
#guard (next 25).walk body ⟨50,50⟩ ⟨150,50⟩ == none && (next 25).walk body ⟨150,50⟩ ⟨50,50⟩ == some 100

/-! ## Topics -/

open DesignDoc.Brief in
#guard [ShooterTopic.fights,ShooterTopic.tactics,ShooterTopic.levels,ShooterTopic.screens].all fun l => (l.map (·.title)).Nodup && l != []
end GamelibTest.Sectors
