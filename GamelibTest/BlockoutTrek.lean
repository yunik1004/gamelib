import Gamelib.Space.Blockout.Trek

namespace GamelibTest.BlockoutTrek
open Gamelib Blockout
open Solid (box)

def near (a b : Float) (e : Float := 0.05) : Bool := (a-b).abs ≤ e
def field := box "field" ⟨0,0,-0.5⟩ ⟨60,60,1⟩
def land (s : List Solid) : Trek := {level := {solids := (field :: s).toArray}}
def cliff (h : Float) := box "cliff" ⟨10,0,h/2⟩ ⟨10,20,h⟩
def east : Vec := ⟨1,0,0⟩
def play (t : Trek) (at_ : Vec) (n : Nat) (a : Trek.Act) : Trek.State :=
  (t.level.beats n).foldl (fun s b => t.step b s a) (t.begin_ at_)
def onward : Trek.Act := {input := {move := east}}

/-! ## Curved ground -/
def dune := Shape.ground 2 10 10 fun x _ => x*x/20
#guard match dune with | .hills c h => c == 2 && h.size == 11 && (h[3]?.bind (·[4]?)) == some 3.2 | _ => false
-- Two meters below the surface the ground ends. A corner without a number makes a hole.
#guard (dune.gap ⟨10,5,4⟩).1 < 0 && 1e8 < (dune.gap ⟨10,5,1⟩).1
#guard 1e8 < ((Shape.ground 2 4 4 fun x _ => if x == 4 then 0/0 else 0).gap ⟨3,3,0⟩).1

/-! ## Climbing -/
-- Ten seconds at two meters per second. Then the player falls.
#guard let s := play (land [cliff 40]) ⟨4.5,0,0⟩ 390 onward; near s.player.at_.z 19.4 0.6 && near s.stamina 2.9 1.5
#guard (play (land [cliff 40]) ⟨4.5,0,0⟩ 500 onward).player.at_.z < 18
#guard let s := play (land [cliff 10]) ⟨4.5,0,0⟩ 230 onward; near s.player.at_.z 10 && s.player.ground.isSome
#guard near (play {land [cliff 10] with smooth := ["cliff"]} ⟨4.5,0,0⟩ 300 onward).player.at_.z 0
-- A climber who lets go after each step does not save stamina.
#guard let t := land [cliff 40]
  (t.level.beats 1200).foldl (fun (s,top) b =>
    let s := t.step b s {input := {move := east,jump := s.world.steps % 2 = 1}}
    (s,max top s.player.at_.z)) (t.begin_ ⟨4.5,0,0⟩,0) |>.2 < 20

/-! ## Gliding and wind -/
def fly : Trek.Act := {input := {move := east},glide := true}
#guard let s := play (land []) ⟨-20,0,10⟩ 80 fly; near s.player.at_.z 6.9 0.3 && near s.stamina 92 && -7 < s.player.at_.x
#guard (play (land []) ⟨0,0,20⟩ 90 {}).hurt == 1 && (play (land []) ⟨0,0,20⟩ 600 {glide := true}).hurt == 0
def breeze : Trek := {land [] with winds := [⟨⟨⟨0,0,20⟩,⟨4,4,40⟩⟩,5⟩]}
#guard near (play breeze ⟨0,0,3⟩ 80 {glide := true}).player.at_.z 13 0.5 && (play breeze ⟨9,0,3⟩ 60 {glide := true}).player.at_.z < 1

/-! ## Water -/
def sea : Trek := {level := {solids := #[box "bed" ⟨0,0,-10⟩ ⟨200,20,1⟩]},water := some 0}
#guard let s := play sea ⟨-50,0,-1⟩ 400 onward; near s.player.at_.z (-1) 0.1 && near s.player.at_.x (-20) 1 && !s.drowned
#guard (play sea ⟨-50,0,-1⟩ 800 onward).drowned

/-! ## Journeys -/
def climb : Trek.Journey := {start := ⟨-5,0,0⟩,marks := [⟨10,0,15⟩]}
#guard ((land [cliff 15]).journey? climb 6).isSome && ((land [cliff 30]).journey? {climb with marks := [⟨10,0,30⟩]} 6 60).isNone
#guard match (land [cliff 30]).search {climb with marks := [⟨10,0,30⟩]} 6 (decisions := 60) with
  | .stuck _ p _ => 10 < p.z | _ => false
-- Two marks in a row at different heights do not hold the search back.
#guard ((land [cliff 15]).journey? {climb with marks := [⟨2,0,0⟩,⟨10,0,15⟩]} 6).isSome
#guard ((land []).replay climb [⟨onward,20⟩]).mark == 0

/-! ## Sight and guards -/
def hut := box "hut" ⟨10,0,2⟩ ⟨2,8,4⟩
#guard (land []).level.sees ⟨0,0,1⟩ ⟨20,0,1⟩ && !(land [hut]).level.sees ⟨0,0,1⟩ ⟨20,0,1⟩ && (land [hut]).level.sees ⟨0,0,5⟩ ⟨20,0,5⟩
#guard !(land [hut]).level.sees ⟨20,0,1⟩ ⟨0,0,1⟩ && (land [hut]).level.sees ⟨0,9,1⟩ ⟨20,9,1⟩
def watch : Guard := {stops := #[{},⟨10,0,0⟩],period := 10,range := 12,cone := 45}
#guard near (watch.pose 2.5).1.x 5 && near (watch.pose 7.5).1.x 5 && near (watch.pose 7.5).2.x (-1)
def spots (t : Trek) := [⟨10,0,0⟩,⟨10,4,0⟩,⟨5,9,0⟩,⟨20,0,0⟩,⟨-3,0,0⟩].map (watch.notices t.level 1)
#guard spots (land []) == [true,true,false,false,false] && spots (land [box "wall" ⟨5,0,2⟩ ⟨1,20,4⟩]) == List.replicate 5 false
#guard !((land []).seen [watch] {start := ⟨9,0,0⟩,marks := [⟨50,0,0⟩]} [⟨{},100⟩]).isEmpty
-- A steep mountain hides what lies behind it, from every start. A tunnel and a hole in the ground do not.
def mountain (rise : Float) (start : Float := 0) : Blockout :=
  {solids := #[{name := "mountain",shape := .ground 2 40 10 fun x _ => if 20 ≤ x && x ≤ 40 then rise else 0,at_ := ⟨start,0,0⟩}]}
def through (g : Blockout) (z : Float) : List Bool := (List.range 40).map fun i => g.sees ⟨5+i.toFloat*0.1,10,z⟩ ⟨60,10,z⟩
#guard [6,10,20,30].all fun rise => (through (mountain rise) 1.5).all (!·) && (through (mountain rise) (rise+1)).all id
#guard (through (mountain 30) (-3)).all id && (through (mountain 0) 1.5).all id && !(mountain 0).sees ⟨9,9,5⟩ ⟨9,9,-5⟩
#guard let gap := {(mountain 0) with solids := #[{name := "holes",shape := .ground 2 40 10 fun x _ => if x == 20 then 0/0 else 0,at_ := {}}]}
  gap.sees ⟨20,9,5⟩ ⟨20,9,-5⟩ && !gap.sees ⟨30,9,5⟩ ⟨30,9,-5⟩
-- A line close to a wall and parallel to it is free.
#guard (List.range 6).all fun i => (land [box "wall" ⟨0,0,2⟩ ⟨40,4,4⟩]).level.sees ⟨-20,2.03+0.02*i.toFloat,2⟩ ⟨20,2.03+0.02*i.toFloat,2⟩

-- A guard who stands still looks forward. During a pause the guard keeps the last direction.
def around (w : Guard) (time : Float) : List Bool := [⟨3,0,0⟩,⟨-3,0,0⟩,⟨0,3,0⟩].map (w.notices (land []).level time)
#guard around {stops := #[{}],period := 10,range := 12} 1 == [true,false,false]
#guard around {stops := #[{}],period := 10,range := 12,facing := ⟨0,1,0⟩} 1 == [false,false,true]
#guard around {stops := #[⟨10,0,0⟩,{},{}],period := 30,range := 12} 15 == [false,true,false]
end GamelibTest.BlockoutTrek
