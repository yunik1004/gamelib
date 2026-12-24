import Gamelib.Space.Blockout.Trek

/-! Clouds, water, vines and a player without a glider. -/
namespace GamelibTest.BlockoutPassages
open Gamelib Blockout

private def ground : Solid := {name := "ground", shape := .box ⟨20,4,1⟩, at_ := ⟨0,0,-0.5⟩}
private def slab (kind : Kind) (drive : Drive := .still) : Solid := {name := "slab", shape := .box ⟨4,4,0.3⟩, at_ := ⟨0,0,2⟩, kind, drive}
/-- The lowest point of the player after a script. -/
private def play (g : Blockout) (at_ : Vec) (script : List (Input × Nat)) : Player := Id.run do
  let mut w := g.begin_
  let mut p : Player := {at_}
  let inputs := script.flatMap fun (i,n) => List.replicate n i
  for beat in g.beats inputs.length, i in inputs do (w,p) := g.step beat w p i
  return p
private def up : Input := {jump := true}
private def level (s : List Solid) (pools : List Zone := []) : Blockout := {solids := (ground :: s).toArray, runner := {jump := 10}, pools}
private def near (a b : Float) : Bool := (a-b).abs < 0.05
private def jump := [(({} : Input),4),(up,1),({},80)]
-- The player jumps up through a cloud and lands on it. A block stops the head.
#guard near (play (level [slab .cloud]) {} jump).at_.z 2.15
#guard near (play (level [slab .block]) {} jump).at_.z 0
#guard near (play (level [slab .cloud]) ⟨0,0,4⟩ [({},60)]).at_.z 2.15
-- A walk through the side of a cloud meets nothing, and a rising cloud carries the player.
#guard 3 < (play (level [{slab .cloud with at_ := ⟨0,0,0.8⟩}]) ⟨-4,0,0⟩ [({move := ⟨1,0,0⟩},60)]).at_.x
#guard (play (level [{slab .cloud (.path #[{},⟨0,0,3⟩] 8) with at_ := ⟨0,0,1.5⟩}]) ⟨0,0,2⟩ [({},150)]).at_.z > 4
-- Water slows the fall and lets the player rise. On land the same input gives one jump.
private def pool : List Zone := [⟨⟨0,0,5⟩,⟨20,4,10⟩⟩]
#guard (play (level [] pool) ⟨0,0,6⟩ [({},40)]).at_.z > 4 && (play (level []) ⟨0,0,6⟩ [({},40)]).at_.z < 1
#guard (play (level [] pool) {} [(up,80)]).at_.z > 6 && (play (level []) {} [(up,80)]).at_.z < 3
private def vine (x : Float) : Solid := {name := "vine", shape := .cylinder 0.2 8, at_ := ⟨x,0,4⟩, kind := .vine}
#guard (play (level [vine 0]) {} [(up,80)]).at_.z > 6 && (play (level [vine 3]) {} [(up,80)]).at_.z < 3
-- Searches use the jump input in water. Without the pool the ledge is too high.
private def trail (pools : List Zone) : Trail := {
  level := level [{name := "ledge", shape := .box ⟨4,4,6⟩, at_ := ⟨12,0,3⟩}] pools
  start := {}, marks := [⟨9,0,6⟩], finish := ⟨⟨12,0,7⟩,⟨3,4,2⟩⟩}
#guard (trail [⟨⟨0,0,4⟩,⟨20,4,8⟩⟩]).run? |>.script?.isSome
#guard ((trail []).run? {decisions := 40}).script?.isNone
-- Without a glider the player drops at the foot of the tower.
private def trek (glider : Bool) : Trek := {glider, level := level [
  {name := "tower", shape := .box ⟨4,4,12⟩, at_ := ⟨-8,0,6⟩},{name := "far", shape := .box ⟨4,4,6⟩, at_ := ⟨14,0,3⟩}]}
private def flight : Trek.Journey := {start := ⟨-8,0,12⟩, marks := [⟨14,0,6⟩]}
#guard ((trek true).journey? flight 6 60).isSome && ((trek false).journey? flight 6 30).isNone
end GamelibTest.BlockoutPassages
