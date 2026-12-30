import Gamelib.Space.Blockout.Crew.Compare
import Gamelib.Space.Blockout.Crew.Timing
import Gamelib.Space.Blockout.Limits

/-! Several players in one level: heads as steps, common pushes, powers, the search for walks, replays and the comparison with a map. -/
namespace GamelibTest.BlockoutCrew
open Gamelib Blockout Blockout.Crew

private def near (a b : Float) (e : Float := 0.05) : Bool := (a-b).abs < e
private def toy : Runner := {height := 1, speed := 5}
private def ground : Solid := .box "ground" ⟨0,0,-0.5⟩ ⟨60,6,1⟩
private def crew (starts : List Vec) (more : List Solid := []) : Crew := {
  level := {solids := (ground :: more).toArray, floor := -5}, finish := ⟨⟨20,0,0.5⟩,⟨4,4,2⟩⟩
  mates := (starts.zip ["A","B","C"]).map fun (start,name) => {name, start, body := toy}}
/-- Play for some seconds. `act` gives the input of each player at each step. -/
private def play (c : Crew) (seconds : Float) (act : Nat → Nat → Act := fun _ _ => {}) : Stage × State := Id.run do
  let s := c.stage (seconds+1)
  let mut x := s.begin_
  for t in [0:parts (seconds/c.level.tick)] do x := s.step x (act t)
  return (s,x)
private def at_ (r : Stage × State) (i : Nat) : Vec := (r.2.players.getD i default).at_
private def solid (r : Stage × State) (name : String) : Vec := (r.1.place r.2 ((r.1.crew.level.index? name).getD 0)).at_
private def right : Act := {input := {move := ⟨1,0,0⟩}}

/-! ## Heads and bodies -/

private def pair : Crew := crew [⟨0,0,0⟩,⟨0,0,1⟩]
#guard let r := play pair 1; near (at_ r 0).z 0 && near (at_ r 1).z 1
-- The upper player moves along with the lower one, and falls when the lower one is gone.
#guard let r := play pair 1 fun _ i => if i = 0 then right else {}
  3 < (at_ r 0).x && near (at_ r 1).z 1 && near (at_ r 0).x (at_ r 1).x 0.4
#guard let r := play (pair.without "A") 1; near (at_ r 0).z 0
/-- The greatest height of the feet of a player who jumps once. -/
private def top (c : Crew) (who : Nat) : Float := Id.run do
  let s := c.stage 3
  let mut x := s.begin_
  let mut out := 0
  for t in [0:60] do
    x := s.step x fun i => if i = who && t = 20 then {input := {jump := true}} else {}
    out := max out (x.players.getD who default).at_.z
  return out
#guard near (top pair 1) (1 + top (pair.only 1) 0) 0.1 && top (pair.only 1) 0 < 1.4
-- A player under a low roof with another player on the head cannot jump.
#guard let c := crew [⟨0,0,0⟩,⟨0,0,1⟩] [.box "roof" ⟨0,0,2.6⟩ ⟨4,4,1⟩]; top c 0 < 0.2
-- With `firm` nobody pushes a player who stands still. Otherwise the player gives way.
#guard let c := crew [⟨0,0,0⟩,⟨2,0,0⟩]; let run := fun (c : Crew) => (at_ (play c 2 fun _ i => if i = 0 then right else {}) 1).x
  near (run {c with firm := true}) 2 && 2.3 < run c
-- A side view keeps the second coordinate.
#guard let c := {crew [⟨0,0.4,0⟩,⟨2,-0.4,0⟩] with side := true}
  let r := play c 1 fun _ _ => {input := {move := ⟨0.6,0.8,0⟩}}; near (at_ r 0).y 0.4 && near (at_ r 1).y (-0.4)
-- A friend in the air is no step. The upper toy jumps from the lower one, which jumps too, and tries again in each second step.
#guard (List.range 12).all fun wait => (fun (z : Float) => 2 < z && z < 2.3) <| Id.run do
  let s := pair.stage 4
  let mut x := s.begin_
  let mut out := 0
  for t in [0:70] do
    x := s.step x fun i => {input := {jump := t == 20 + (if i = 0 then 0 else wait) || (i = 1 && t > 21 + wait && t % 2 = 0)}}
    out := max out (x.players.getD 1 default).at_.z
  return out
-- Two friends push a third one against a wall. Nobody gets into the wall, and nobody runs faster than alone.
#guard let c := crew [⟨1.6,0,0⟩,⟨0.8,0,0⟩,⟨0,0,0⟩] [.box "wall" ⟨4,0,3⟩ ⟨0.4,6,6⟩]; (at_ (play c 3 fun _ _ => right) 0).x < 3.5
#guard let c := crew [⟨1.6,0,0⟩,⟨0.8,0,0⟩,⟨0,0,0⟩]; (at_ (play c 1 fun _ _ => right) 0).x < 1.6 + 5.05
-- The body of a player in a cloud does not get through the wall behind it. The middle of the player is next to the side of the cloud.
#guard [0.0003,-0.0003,0.01,-1].all fun (y : Float) =>
  let c := (crew [⟨2.9,y,0⟩] [.box "wall" ⟨3.5,0,4.5⟩ ⟨0.4,6,9⟩,{Solid.box "cloud" ⟨3.5,-1.25,0.8⟩ ⟨1.6,2.5,0.4⟩ with kind := .cloud}])
  let s := c.stage 3
  let b := s.begin_
  let x := {b with players := b.players.map fun p => {p with at_ := ⟨2.95,y,0⟩, velocity := ⟨0,-0.0003,0⟩, ground := some ⟨0,0,1⟩}}
  ((List.range 40).foldl (fun x _ => s.step x fun _ => right) x).players.all fun p => p.at_.x < 3

/-! ## Common pushes -/

private def box (kilos : Float) : Solid := {Solid.box "box" ⟨3,0,0.6⟩ ⟨1.2,1.2,1.2⟩ with drive := .free kilos 1000}
private def pushers (count : Nat) (kilos : Float) : Crew := {(crew [⟨0,0,0⟩,⟨0.8,0,0⟩,⟨1.6,0,0⟩] [box kilos]).only count with side := true}
private def pushed (count : Nat) (kilos : Float) : Float := (solid (play (pushers count kilos) 4 fun _ _ => right) "box").x - 3
#guard near ((pushers 3 1).pushLimit ["A"]) 277.8 0.1 && near ((pushers 3 1).pushLimit ["A","B","C"]) 833.3 0.1 && (pushers 3 1).pushLimit [] == 0 &&
  near ((pushers 3 1).pushLimit ["A"] 0.5) 555.6 0.1 && near ((pushers 3 1).pushLimit ["A"] 0.5 0.5) 277.8 0.1
-- One player pushes three quarters of the limit and not a quarter more than it. The same holds for two and three players.
#guard [1,2,3].all fun n => let most := (pushers n 1).pushLimit ["A","B","C"]; 1 < pushed n (most*0.75) && pushed n (most*1.25) < 0.3
-- Two contacts of one step on the same box both count. If one of them is lost, the players do not move a box just below the limit.
#guard [1,2,3].all fun n => 2 < pushed n ((pushers n 1).pushLimit ["A","B","C"]*0.95)
/-- The way of the box after repeated runs of some players in twenty seconds. -/
private def creep (who : List String) (box : String) (kilos : Float) (tries : List Ram := [{back := 0, forth := 1},{back := 0.1, forth := 0.3}]) : Float × Ram :=
  ((pushers 3 kilos).stage 21).creep who box ⟨1,0,0⟩ 20 tries
-- A steady push does not move a box far above the limit, but repeated runs do. So the limit alone does not make a puzzle safe.
#guard let (way,ram) := creep ["C"] "box" 450; 0.3 < way && ram == {back := 0.1, forth := 0.3} && (creep ["C"] "box" 450 [{back := 0, forth := 1}]).1 < 0.1
#guard (creep ["A","B","C"] "box" 450).1 > 5 && (creep [] "box" 450).1 < 0.01
#guard (creep ["C"] "ball" 450).1 == 0 && (creep ["C"] "box" 450 []).1 == 0
-- A run away from the box does not move it, and a longer time never gives a shorter way.
#guard ((pushers 3 100).stage 21).rammed ["C"] "box" ⟨-1,0,0⟩ 20 {back := 0, forth := 1} < 0.01
#guard let s := (pushers 3 450).stage 21; let run := fun t => s.rammed ["C"] "box" ⟨1,0,0⟩ t {back := 0.1, forth := 0.3}; run 5 ≤ run 10 && run 10 ≤ run 20
-- A belt that runs back stops this creep.
#guard let c := pushers 3 450
  let c := {c with level := {c.level with solids := c.level.solids.modify 0 fun (g : Solid) => {g with belt := ⟨-0.2,0,0⟩}}}
  ((c.stage 21).creep ["C"] "box" ⟨1,0,0⟩ 20 [{back := 0.1, forth := 0.3}]).1 < 0.1
#guard rams.length == 49 && rams.eraseDups.length == 49 && rams.all fun r => 0 < r.forth

/-! ## Powers -/

private def lift : Solid := {Solid.box "lift" ⟨3,0,0.5⟩ ⟨1,1,1⟩ with drive := .path #[{},⟨0,0,4⟩] 4}
private def stone : Solid := .box "stone" ⟨0,0,1.5⟩ ⟨1,1,1⟩
private def able (power : Power) (more : List Solid) (hidden : List String := []) : Crew :=
  let c := crew [⟨0,0,0⟩,⟨-3,0,0⟩] more
  {c with hidden, mates := c.mates.modify 0 fun m => {m with powers := [power]}}
private def pin : Crew := able {solid := "lift", effect := .pin} [lift]
/-- Use the power from one time to another one. -/
private def use (from_ to : Float) (t i : Nat) : Act := {use := i = 0 && from_ ≤ t.toFloat*0.025 && t.toFloat*0.025 < to}
#guard pin.issues == [] && near pin.level.tick 0.025
-- The lift rises two meters in each second. It stops during the use and then goes on from the same place.
#guard near (solid (play pin 1) "lift").z 2.5 0.1 && near (solid (play pin 1 (use 0.5 9)) "lift").z 1.5 0.1
#guard near (solid (play pin 1 (use 0.25 0.75)) "lift").z 1.5 0.1
#guard near (solid (play (able {solid := "lift", effect := .pin, lasts := 1} [lift]) 1.4 (use 0.5 0.55)) "lift").z 1.5 0.15
-- The other player has no power, and a short reach does nothing.
#guard near (solid (play pin 1 fun _ i => {use := i = 1}) "lift").z 2.5 0.1
#guard near (solid (play (able {solid := "lift", effect := .pin, reach := 1} [lift]) 1 (use 0 9)) "lift").z 2.5 0.1
-- A player stands still during the use, unless the power has `walks`.
private def going (walks : Bool) : Float :=
  (at_ (play (able {solid := "lift", effect := .pin, walks, reach := 9} [lift]) 0.4 fun _ i => if i = 0 then {right with use := true} else {}) 0).x
#guard near (going false) 0 && 1 < going true
-- Such a power needs a stop on the ground. In a jump or in the first steps of a halt it does nothing.
private def acts (walks : Bool) (before : Act) : Bool := Id.run do
  let c := able {solid := "lift", effect := .pin, walks, reach := 9} [lift]
  let s := c.stage 2
  let mut x := s.begin_
  for _ in [0:8] do x := s.step x fun i => if i = 0 then before else {}
  let y := s.step x fun i => if i = 0 then {use := true} else {}
  return !y.live.isEmpty
#guard acts false {} && !acts false right && !acts false {input := {jump := true}} && acts true right && acts true {input := {jump := true}}

-- A friend stops a low press at each height. It never presses the player below it through the ground, whatever this player does.
#guard let press : Solid := {Solid.box "press" ⟨-3,0,3.1⟩ ⟨3,3,3⟩ with drive := .path #[{},⟨0,0,-1.6⟩] 1.2}
  let low := able {solid := "press", effect := .pin, reach := 9} [press]
  (List.range 24).all fun k => [0,1,2].all fun (jump : Nat) => Id.run do
    let s := low.stage 2
    let mut x := s.begin_
    for t in [0:60] do
      x := s.step x fun i => if i = 0 then {use := k ≤ t && t % 24 < 20} else {input := {jump := jump != 0 && t % (4*jump) == 0}}
      if (at_ (s,x) 1).z < -0.05 then return false
    return true

private def gone (r : Stage × State) (name : String) : Bool := r.2.world.absent ((r.1.crew.level.index? name).getD 0)
private def bridge : Crew := able {solid := "stone", effect := .show_} [stone] ["stone"]
#guard bridge.issues == [] && gone (play bridge 0.2) "stone" && !gone (play bridge 0.2 (use 0 1)) "stone" && gone (play bridge 0.6 (use 0 0.2)) "stone"
private def veil : Crew := able {solid := "stone", effect := .hide} [stone]
#guard veil.issues == [] && !gone (play veil 0.2) "stone" && gone (play veil 0.2 (use 0 1)) "stone"
/-- The second player walks into the place of a hidden wall. -/
private def inside : Crew := let c := able {solid := "wall", effect := .hide, lasts := 0.2} [.box "wall" ⟨-3,0,0.5⟩ ⟨1,3,1⟩]
  {c with mates := c.mates.modify 1 fun m => {m with start := ⟨-1.6,0,0⟩}}
private def enter (t i : Nat) : Act := if i = 0 then use 0 0.5 t i else if t < 12 then {input := {move := ⟨-1,0,0⟩}} else {}
-- A solid does not come back into a player.
#guard gone (play inside 2 enter) "wall" && !gone (play (inside.without "B") 2 enter) "wall"

/-! ## Problems of a crew -/

#guard pair.issues == [] && {pair with mates := []}.issues == [.noMate]
#guard (crew [⟨0,0,0⟩,⟨0.5,0,0⟩]).issues == [.crowded "A" "B"] && (pair.shaped "A" {toy with speed := -1}).issues.contains (.badBody "A")
#guard {pair with takes := ["key"], hidden := ["fog"]}.issues == [.unknown "fog",.unknown "key",.lost "fog"]
#guard {pair with mates := pair.mates.map fun (m : Mate) => {m with name := "A"}}.issues == [.sameName "A"]
#guard (able {solid := "stone", effect := .pin} [stone]).issues == [.badPower "A" "stone"]
#guard (able {solid := "stone", effect := .show_} [stone]).issues == [.badPower "A" "stone"]
#guard (able {solid := "stone", effect := .hide} [stone] ["stone"]).issues == [.badPower "A" "stone",.lost "stone"]
#guard (bridge.without "A").issues == [.lost "stone"] && (bridge.unable "A" "stone").issues == [.lost "stone"]

/-! ## Search -/

/-- A plate keeps a door open. -/
private def gate (count : Nat := 2) : Crew := {
  level := {floor := -5, solids := #[.box "west" ⟨0,0,-0.5⟩ ⟨10,3,1⟩,.box "plate" ⟨6,0,-0.5⟩ ⟨2,3,1⟩,.box "east" ⟨13.5,0,-0.5⟩ ⟨13,3,1⟩,
    {Solid.box "door" ⟨9,0,3⟩ ⟨0.4,3,6⟩ with pressed := ["plate"], needs := ["lever"]},{Solid.box "lever" ⟨13,0,0.5⟩ ⟨0.5,3,1⟩ with kind := .item},
    .box "west wall" ⟨-5,0,3⟩ ⟨1,3,6⟩,.box "east wall" ⟨20,0,3⟩ ⟨1,3,6⟩]}
  mates := ([("A",0.0),("B",1.5)].take count).map fun (name,x) => {name, start := ⟨x,0,0⟩, body := toy}
  finish := ⟨⟨17,0,0.5⟩,⟨4,3,2⟩⟩, side := true, firm := true}
private def ask : Quest := {states := 400, spots := [.near "plate" ⟨6,0,0⟩ 0.6,.near "start" ⟨0.5,0,0⟩ 2]}
private def plan : List Order := [.go ["B"] "plate",.go ["A"] "finish",.go ["B"] "finish"]
#guard gate.issues == [] && ask.issues gate == []
#guard (solve? gate ask plan).isSome && solvable gate ask && gate.spare ask == []
-- Without B nobody holds the door, and a player who never moves cannot reach the finish.
#guard !solvable (gate 1) ask && !solvable (gate.idle "A") ask && (gate 1).spare ask == []
#guard match gate.stage.follow ask [.go ["B"] "plate",.go ["A"] "finish",.go ["C"] "finish"] with | .error (k,_) => k = 2 | .ok _ => false
#guard match gate.stage.follow ask [.go ["A"] "finish"] with | .error (k,_) => k = 0 | .ok _ => false
#guard let a := gate.stage.explore ask; !a.wins.isEmpty && a.dead == [] && !a.cut && (a.orders (a.wins.headD 0)).length == 3
#guard let a := (gate 1).stage.explore ask; a.wins == [] && a.dead.length == a.nodes.size
#guard (gate.stage.explore {ask with nodes := 2}).cut && 0 < (gate.stage.explore {ask with states := 1}).short

#guard {ask with spots := [.near "a" ⟨0,0,0⟩ 1,.near "b" ⟨1,0,0⟩ 1]}.issues gate == [.shared "a" "b"]
-- A place inside a later one is allowed, and a place inside an earlier one can never count.
#guard {ask with spots := [.near "a" ⟨0,0,0⟩ 0.5,.near "b" ⟨0,0,0⟩ 1]}.issues gate == []
#guard {ask with spots := [.near "b" ⟨0,0,0⟩ 1,.near "a" ⟨0,0,0⟩ 0.5]}.issues gate == [.shared "b" "a"]
#guard {ask with spots := [.near "a" ⟨0,0,0⟩ (solid := "ball") (item := "key")], groups := [["A","C"]]}.issues gate == [.unknown "ball",.unknown "key",.unknown "C"]
#guard {ask with waits := []}.issues gate == [.limits] && {ask with states := 0}.issues gate == [.limits] && {ask with cell := 0}.issues gate == [.limits]
#guard ({ask with groups := [["A","B"],["A"]]}.over (gate 1)).groups == [["A"]]

/-- A press over the way to the finish. Only B can stop it, and only near its top a player fits below it. -/
private def crusher : Crew := {
  level := {floor := -5, solids := #[.box "floor" ⟨7,0,-0.5⟩ ⟨26,3,1⟩,{Solid.box "press" ⟨8,0,1.5⟩ ⟨6,3,3⟩ with drive := .path #[{},⟨0,0,1.6⟩] 1.2, hurts := true, needs := ["valve"]},
    {Solid.box "valve" ⟨13,0,0.5⟩ ⟨0.5,3,1⟩ with kind := .item},.box "west wall" ⟨-5,0,3⟩ ⟨1,3,6⟩,.box "east wall" ⟨20,0,3⟩ ⟨1,3,6⟩]}
  mates := [{name := "A", start := ⟨1.5,0,0⟩, body := toy},{name := "B", start := ⟨0,0,0⟩, body := toy, powers := [{solid := "press", effect := .pin, reach := 6}]}]
  finish := ⟨⟨17,0,0.5⟩,⟨4,3,2⟩⟩, side := true}
private def waits : List Nat := (List.range 8).map (· * 6)
private def press : Quest := {states := 200, waits, spots := [.near "start" ⟨0.5,0,0⟩ 2.5]}
private def stop : List Order := [.use "B",.go ["A"] "finish",.go ["B"] "finish"]
#guard crusher.issues == [] && press.issues crusher == []
#guard crusher.unable "B" "press" |> (solvable · press) |> not
-- `fit` finds the moment of the use. Some moments work and some do not.
#guard match crusher.stage.fit press stop with
  | none => false
  | some n => crusher.stage.wins n.legs.reverse && match crusher.stage.windows press n.orders with
    | [(.use "B" _,l)] => !l.isEmpty && l.length < 8
    | _ => false
#guard (crusher.stage.fit {press with waits := []} stop).isNone

/-! ## Replays -/

#guard match solve? gate ask plan with
  | none => false
  | some legs =>
    let s := gate.stage
    let (slow,fast) := (s.replay legs,s.replay (s.tighten legs))
    slow.won && fast.won && fast.seconds < slow.seconds && fast.hits = 0 &&
      -- The one on the plate helps, and the times of each player add up to the run.
      (fast.shares[1]?).any (0.5 < ·.helps) && fast.shares.all fun a => near (a.acts+a.helps+a.waits) fast.seconds && a.longest ≤ a.waits
-- A longer slack makes the run slower. Without it, one late player breaks the run.
#guard match solve? gate ask plan with
  | none => false
  | some legs =>
    let s := gate.stage
    let (safe,quick) := (s.tighten legs 0.3,s.tighten legs 0)
    (s.slack safe 0.1 0.5).all (0.2 < ·.2) && (s.replay quick).seconds ≤ (s.replay safe).seconds && s.wins quick
-- A run that stops early does not win.
#guard match solve? gate ask plan with | none => false | some legs => !(gate.stage.replay (legs.take 2)).won
#guard !(gate.stage.replay []).won

/-! ## One player alone and the comparison with a map -/

#guard ((gate.alone "A").map fun t => (t.shut ["door"]).bars {low := ⟨-6,0,-3⟩, high := ⟨21,0,8⟩, drop := 1, cell := 1/4}) == some .proved
#guard ((gate.alone "A").map fun t => t.bars {low := ⟨-6,0,-3⟩, high := ⟨21,0,8⟩, drop := 1, cell := 1/4}) != some .proved
#guard (gate.alone "C").isNone && (bridge.alone "A").any fun t => t.level.solids.all (·.name != "stone")

private def span (a b : Float) : Zone := ⟨⟨(a+b)/2,0,3⟩,⟨b-a,4,10⟩⟩
private def reading : Crew.Reading Nat String := {rooms := [(1,span 4.8 7.2),(0,span (-5) 9),(2,span 9 20)], facts := [("lever",.gone "lever")]}
/-- Room 0 is the start, room 1 the plate and room 2 the end. The first player at the end takes the lever. -/
private def map (back : Bool := true) : AreaMap.Crew Nat String := {places := [0,1,2], ways :=
  [{src := 0, dst := 1},{src := 1, dst := 0},{src := 0, dst := 2, helps := [{place := 1}], sets := ["lever"]},{src := 1, dst := 2, helps := [{place := 1}], sets := ["lever"]},
    {src := 0, dst := 2, needs := ["lever"]},{src := 1, dst := 2, needs := ["lever"]}] ++
  if back then [{src := 2, dst := 0, needs := ["lever"]},{src := 2, dst := 1, needs := ["lever"]}] else []}
private def gaps (m : AreaMap.Crew Nat String) (r := reading) : Crew.Gaps Nat String :=
  gate.stage.compare (gate.stage.explore ask) r m [(0,0),(1,0)] [[0,1]]
#guard (gaps map).none
-- The physics shows a way that the second map forgot, a place without a room, and a state that nobody reaches.
#guard let g := gaps (map false); !g.beyond.isEmpty && g.outside.isEmpty
#guard !(gaps map {reading with rooms := reading.rooms.take 2}).outside.isEmpty
#guard !(gaps {map with places := [0,1,2,3], ways := map.ways ++ [{src := 0, dst := 3}]}).unseen.isEmpty
end GamelibTest.BlockoutCrew
