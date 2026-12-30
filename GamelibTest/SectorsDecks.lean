import Gamelib.Space.Sectors.Site

/-! Bridges, upper floors, rails and jumps on a level of `Sectors`. -/

namespace GamelibTest.SectorsDecks
open Gamelib Gamelib.Sectors

def body : Body := {height := 56,radius := 16,step := 24,eye := 41}
def box (name : String) (x y w h : Rat) (floor : Rat := 0) (ceiling : Rat := 320) : Room String := {name,shape := Menu.Shape.box x y w h,floor,ceiling}
/-- Stairs lead up to a bridge that crosses the hall at the height 96. A rail stands on its north side. -/
def hall : Sectors String := {
  rooms := [box "hall" 0 0 1024 512,box "a" (-64) 0 64 128,box "b" (-64) 128 64 64 24,box "c" (-64) 192 64 64 48,box "d" (-64) 256 64 64 72,box "e" (-64) 320 64 64 96]
  decks := [{name := "bridge",shape := Menu.Shape.box 0 320 1024 64,floor := 96}]
  panels := [{a := ⟨0,384⟩,b := ⟨1024,384⟩,low := 96,high := 132}]}

/-! ## The exact level -/

#guard hall.issues body == [] && ({hall with decks := [{name := "low",shape := Menu.Shape.box 0 320 1024 64,floor := 6}]}).issues body == [.loose "low"]
#guard ({hall with decks := [{name := "far",shape := Menu.Shape.box 900 0 400 64,floor := 96}]}).issues body == [.loose "far"] && ({hall with decks := [{name := "high",shape := Menu.Shape.box 0 0 64 64,floor := 265}]}).issues body == [.low "high"]
#guard ({hall with panels := [{a := ⟨0,0⟩,b := ⟨0,0⟩,low := 0,high := 9},{a := ⟨0,0⟩,b := ⟨9,0⟩,low := 9,high := 9}]}).issues body == [.flat 0,.flat 1]
-- A panel to the ceiling stops the view, and a clear one or a low one does not.
#guard let wall (low high : Rat) (clear : Bool) : Sectors String := {rooms := [box "hall" 0 0 1024 512],panels := [{a := ⟨512,0⟩,b := ⟨512,512⟩,low,high,clear}]}
  let sees (s : Sectors String) := s.sees body ⟨100,100⟩ ⟨900,300⟩ 56
  !sees (wall 0 320 false) && sees (wall 0 320 true) && sees (wall 0 40 false) && sees (wall 50 320 false) && !sees (wall 0 60 false)
-- A deck in the height of the eyes stops the view only where the line passes through it.
#guard let deck (floor : Rat) : Sectors String := {rooms := [box "low" 0 0 512 512,box "high" 512 0 512 512 96],decks := [{name := "deck",shape := Menu.Shape.box 256 0 256 512,floor}]}
  !(deck 96).sees body ⟨300,100⟩ ⟨900,100⟩ 56 && (deck 96).sees body ⟨40,100⟩ ⟨560,100⟩ 150

/-! ## The prepared level -/

def site : Site := hall.site body id
def jumping : Site := hall.site body id 60
def open_ (_ : Nat) : Bool := false

-- Under the bridge the bridge is the ceiling, and on it it is the floor.
#guard site.feelAt ⟨500,350⟩ 16 0 56 open_ == some (0,88,0) && site.feelAt ⟨500,350⟩ 16 96 56 open_ == some (96,320,0) && site.feelAt ⟨500,350⟩ 16 60 56 open_ == some (0,88,0) && site.feelAt ⟨500,350⟩ 16 72 56 open_ == some (96,320,0)
-- The rail stops a body on the bridge and nobody under it.
#guard (site.feelAt ⟨500,375⟩ 16 96 56 open_).isNone && site.feelAt ⟨500,375⟩ 16 0 56 open_ == some (0,88,0) && (site.feelAt ⟨500,375⟩ 16 140 56 open_).isSome
#guard (site.stand ⟨500,350⟩).map (site.cells[·]!.floor) == some 0 && (site.stand ⟨500,350⟩ (some 96)).map (site.cells[·]!.floor) == some 96 && (jumping.stand ⟨500,350⟩ (some 200)).map (jumping.cells[·]!.floor) == some 96
-- The way up needs the stairs. The way down is a jump.
def cost (s : Site) (a : Spot) (za : Float) (b : Spot) (zb : Float) (climb : Float := 1e9) : Option Nat := do
  let (a,b) := (← s.stand a (some za),← s.stand b (some zb))
  (s.route a b [] (climb := climb)).map (·.1)
#guard (cost site ⟨500,100⟩ 0 ⟨500,350⟩ 96).any (100 < ·) && (cost ({hall with rooms := hall.rooms.filter (·.name != "c")}.site body id) ⟨500,100⟩ 0 ⟨500,350⟩ 96).isNone
#guard (cost jumping ⟨500,350⟩ 96 ⟨500,100⟩ 0).any (· < 60) && (cost jumping ⟨500,100⟩ 0 ⟨500,350⟩ 96).any (100 < ·)
#guard match site.stand ⟨500,100⟩,site.stand ⟨500,350⟩ (some 96) with | some a,some b => ((site.spread a []).1)[b]! = ((site.route a b []).map (·.1)).getD 0 | _,_ => false

-- An eye under the bridge sees nobody on it, and one beside it does.
#guard !site.sees ⟨500,352⟩ 41 ⟨700,352⟩ 96 152 open_ && site.sees ⟨500,100⟩ 41 ⟨700,340⟩ 96 152 open_ && site.sees ⟨500,352⟩ 41 ⟨700,352⟩ 0 56 open_
#guard !site.free ⟨500,350⟩ 40 ⟨500,350.5⟩ 200 && site.free ⟨500,300⟩ 40 ⟨500,301⟩ 200

/-! ## Jumps -/

/-- Two roofs of the height 80 with a gap, and a box of the height `box_` before the first one. -/
def roofs (gap box_ : Rat) : Sectors String := {rooms := [box "street" 0 0 200 256,box "box" 200 0 64 256 box_,box "west" 264 0 200 256 80,box "gap" 464 0 gap 256,box "east" (464+gap) 0 200 256 80]}
def over (gap box_ climb : Rat) (hero : Float := 1e9) : Bool × Bool :=
  let s := (roofs gap box_).site body id climb
  ((cost s ⟨100,128⟩ 0 ⟨360,128⟩ 80 hero).isSome,(cost s ⟨360,128⟩ 80 ⟨560+Sectors.toFloat gap,128⟩ 80 hero).isSome)
-- A jump of 60 units gets onto the box of 40 and from there onto the roof, and over a gap of 64 units.
#guard over 64 40 60 == (true,true) && over 64 0 60 == (false,true) && over 64 40 0 == (false,false) && over 256 0 60 == (false,false)
-- A hero with a weak jump does not get up on a level that others climb.
#guard over 64 40 60 30 == (false,true) && over 64 0 100 == (true,true) && over 64 0 100 60 == (false,true)
end GamelibTest.SectorsDecks
