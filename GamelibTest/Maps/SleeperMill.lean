import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# Sleeper Mill | Five rooms for a sleepwalker with two strong hands

A sleepwalker in a night shirt walks through an old mill to the bed at its top. The body is soft and slow to stop. Each hand grips what it touches.
Every room has a plan, and every other idea that works is welcome. A way that needs nothing of the room is a fault.

Lengths are meters, masses kilograms and forces newtons. The first axis points along the way, the second to the left and the third up.
The numbers come from the solver of `Rig`. A game engine has other physics, so measure the body there again and test the feel with people.
-/
namespace GamelibTest.SleeperMill
open Gamelib Blockout Blockout.Rig Gamelib.DesignDoc
open Solid (slab)

/-! ## Body -/

/-- A small person of sixty kilograms. One arm is weaker than the weight, and two arms are stronger. -/
def sleeper : Puppet := {}
def gravity : Float := 10
def room : Room := {puppet := sleeper, gravity}
/-- A player who misses by five centimeters, walks up to ten degrees off and reacts up to 0.3 seconds late. -/
def drowsy : Clumsy := {aim := 0.05, stray := 10, late := 0.3}
/-- No seed of the design is above this number. The samples use other seeds. -/
def fresh : Nat := 5000

/-! ## Parts -/

/-- Hands do not hold polished stone. -/
def polished (s : Solid) : Solid := {s with grip := 0.1}
def loose (s : Solid) (mass : Float) (pen : Option Zone := none) : Solid := {s with drive := .free mass 1e9, pen}
def walls (x0 x1 z0 z1 wide : Float) : List Solid := [
  polished (slab "north" x0 x1 wide (wide+0.4) z0 z1),polished (slab "south" x0 x1 (-wide-0.4) (-wide) z0 z1),polished (slab "back" (x0-0.4) x0 (-wide) wide z0 z1)]
def area (solids : List Solid) (start : Vec) (joints : List Joint := []) (plates : List (String × Float) := []) : Rig :=
  {level := {solids := solids.toArray, gravity, tick := 0.02, floor := -4}, start, joints, plates, puppet := sleeper}
def spot (x y z : Float) (on : Option String := none) : Spot := {at_ := ⟨x,y,z⟩, on}
def ahead : Vec := ⟨1,0,0⟩
def go (name : String) (x y : Float) (within : Float := 0.3) : Act := {name, toward := some (spot x y 0), ends := .near (spot x y 0) within}

/-! ## Yard: two walls to climb -/

def step : Float := 1.2
def loft : Float := 3.2
def yard : Rig := area ([slab "ground" (-2) 9 (-2) 2 (-1) 0,slab "shelf" 2 5 (-2) 2 0 step,slab "loft" 5 9 (-2) 2 0 loft,
  loose (.box "crate" ⟨3.2,1.3,step+0.35⟩ ⟨0.7,0.7,0.7⟩) 35] ++ walls (-2) 9 0 7 2) ⟨-1,0,0⟩
def yardPlan : List Act := mount (spot 2 0 step) ahead ++ mount (spot 5 0 loft) ahead true

/-! ## Hook: a flour sack on a rope over a gap -/

def gap : Float := 4.8
def hang : Float := 2.2
def hook (sack : Bool := true) (gap : Float := gap) : Rig := area ([slab "quay" (-4) 0 (-1.5) 1.5 (-1) 0,slab "far" gap (gap+3) (-1.5) 1.5 (-1) 0] ++
    (if sack then [loose (.box "sack" ⟨hang,0,1.1⟩ ⟨0.5,0.5,0.9⟩) 60] else []) ++ walls (-4) (gap+3) (-1) 6 1.5) ⟨-3,0,0⟩
  (if sack then [{a := "sack", link := .rope ⟨hang,0,1.55⟩ ⟨hang,0,6⟩ 4.45}] else [])
def hookPlan : List Act :=
  let hold (y : Float) := some (spot (hang-0.2) y 1.5 "sack")
  let edge (y : Float) := some (spot (gap+0.06) y 0.02)
  [{name := "jump to the sack",toward := some (spot 9 0 0),face := some ahead,edge := some (spot 0 0 0,0.3),hands := .take (hold 0.15) (hold (-0.15)),ends := .holds "sack" 2,limit := 4},
   {name := "swing",hands := .hang,swing := some ahead,face := some ahead,ends := .passed ⟨gap-1.2,0,0⟩ ahead 1.5,limit := 12},
   {name := "take the edge",toward := some (spot (gap+3) 0 0),face := some ahead,hands := .take (edge 0.2) (edge (-0.2))
    ends := .either (.holds "far" 2) (.passed ⟨gap+0.4,0,0⟩ ahead),limit := 2}] ++ (mount (spot gap 0 0) ahead).drop 3

/-! ## Drawbridge: a tall gate leaf on a hinge that falls over the gap -/

def rust : Float := 300
def bridge (leaf : Bool := true) (gap : Float := 4) : Rig := area ([slab "quay" (-4) (-0.3) (-1.5) 1.5 (-1) 0,slab "sill" (-0.3) 0 (-1.5) 1.5 (-1) (-0.15),slab "far" gap (gap+3) (-1.5) 1.5 (-1) (-0.1)] ++
    (if leaf then [loose (.box "bridge" ⟨-0.17,0,2.25⟩ ⟨0.1,1.2,4.7⟩) 70] else []) ++ walls (-4) (gap+3) (-1) 6 1.5) ⟨-3,0,0⟩
  (if leaf then [{a := "bridge", link := .hinge ⟨-0.12,0,-0.1⟩ ⟨0,1,0⟩ 0 100 rust}] else [])
def bridgePlan : List Act := [
  {name := "push the leaf",toward := some (spot 3 0 0),face := some ahead,hands := .take (some (spot 2 0.2 1.6)) (some (spot 2 (-0.2) 1.6)),ends := .tipped "bridge" 25,limit := 6},
  {name := "step back",toward := some (spot (-1.6) 0 0),ends := .tipped "bridge" 88,limit := 4},go "cross" 6 0]

/-! ## Weigh house: a millstone on a lift opens the gate -/

def gateMass : Float := 100
def liftMass : Float := 20
def stoneMass : Float := 100
/-- The stone returns when it leaves the way to the shaft or gets so near to the back wall that nobody can stand behind it. -/
def track : Zone := ⟨⟨1.4,0,0⟩,⟨4,1.6,6⟩⟩
/-- A sleeper who jumps on the lift throws the gate up by as much as 1.5 meters. In a draft with the gate 2.4 meters nearer, a search then took hold of it. -/
def weigh (stone : Bool := true) (pen : Option Zone := some track) (deck : Float := -0.6) (long : Float := 1.4) (door : Float := 7.4) : Rig :=
  let low := deck - 2.4
  area ([slab "floor" (-2) 2 (-2) 2 low 0,slab "floor north" 2 (2+long) 0.7 2 low 0,slab "floor south" 2 (2+long) (-2) (-0.7) low 0,
    slab "floor east" (2+long) (door+4) (-2) 2 low 0,slab "shaft" 2 (2+long) (-0.7) 0.7 low (low+0.6),
    polished (slab "wall north" door (door+0.6) 0.75 2 0 5),polished (slab "wall south" door (door+0.6) (-2) (-0.75) 0 5),polished (slab "lintel" door (door+0.6) (-0.75) 0.75 1.9 5),
    polished (loose (.box "gate" ⟨(door-0.12),0,1.02⟩ ⟨0.14,1.9,2⟩) gateMass),loose (slab "lift" 2.05 (1.95+long) (-0.65) 0.65 (deck-0.14) deck) liftMass] ++
    (if stone then [loose (.box "stone" ⟨0.8,0,0.45⟩ ⟨0.9,0.9,0.9⟩) stoneMass pen] else []) ++ walls (-2) (door+4) 0 6 2) ⟨-1,0,0⟩
  [{a := "gate", link := .slide ⟨(door-0.12),0,1.02⟩ ⟨0,0,1⟩ 0 2},{a := "lift", link := .slide ⟨2+long/2,0,deck⟩ ⟨0,0,1⟩ (-1.6) 0},
   {a := "gate", b := some "lift", link := .pulley ⟨(door-0.12),0,2.02⟩ ⟨(door-0.12),0,5.5⟩ ⟨2+long/2,0,5.5⟩ ⟨2+long/2,0,deck⟩ (3.48+5.5-deck)}]
def weighPlan : List Act := [
  {name := "push the stone",toward := some (spot 3.4 0 0),face := some ahead,pace := 0.6,ends := .past "stone" ⟨2.04,0,0⟩ ahead},
  {name := "step back",toward := some (spot 1 0 0),ends := .moved "gate" ⟨⟨7.28,0,3⟩,⟨1,2,1.2⟩⟩},
  go "around the shaft" 1.4 1.45,go "along the shaft" 4.1 1.45,go "before the gate" 6.6 0 0.2,go "through the gate" 9.4 0]

/-! ## Scale: a sack of grain on a plate holds the door open -/

def grain : Float := 35
/-- The force on the plate that opens the door. -/
def needs : Float := 250
/-- The grain returns when it gets into the doorway. A player before a shut door needs it again. -/
def store : Zone := ⟨⟨1.3,0,1.25⟩,⟨6.6,4,3.5⟩⟩
/-- The door is so far from the plate that nobody can hold the plate down with a hand and keep a foot in the door. In a draft with half this distance a search did that. -/
def scale (sack : Bool := true) (pen : Option Zone := some store) (door : Float := 6.2) : Rig := area ([slab "floor" (-2) 10 (-2) 2 (-1) 0,slab "bench" 2.4 3.8 0.2 2 0 0.4,slab "plate" 2.5 3.7 0.4 1.8 0.4 0.45,
    polished (slab "wall north" door (door+0.4) 0.8 2 0 5),polished (slab "wall south" door (door+0.4) (-2) (-0.8) 0 5),polished (slab "lintel" door (door+0.4) (-0.8) 0.8 2 5),
    {polished (slab "door" (door+0.05) (door+0.35) (-0.79) 0.79 0.02 1.98) with pressed := ["plate"]}] ++
    (if sack then [loose (.box "grain" ⟨0.8,0,0.3⟩ ⟨0.4,0.5,0.6⟩) grain pen] else []) ++ walls (-2) 10 0 6 2) ⟨-1,0,0⟩ [] [("plate",needs)]
def scalePlan : List Act :=
  let hold (y : Float) := some (spot 0.66 y 0.56 "grain")
  let up : Grip := .keep ⟨0.6,0,0.3⟩
  [{name := "take the sack",toward := some (spot 0.4 0 0),face := some ahead,hands := .take (hold 0.2) (hold (-0.2)),ends := .held 2,limit := 5},
   {name := "lift",face := some ahead,hands := up,ends := .after 0.7},
   {go "carry" 2 1.2 0.15 with face := some ahead,hands := up},
   {name := "over the plate",toward := some (spot 2.4 1.2 0),face := some ahead,hands := .keep ⟨0.9,0,0.2⟩,ends := .after 0.8},
   {name := "let go",ends := .opened "door",limit := 2},go "around the bench" 2.4 (-0.4),go "before the door" 5.4 0 0.2,go "through the door" 8 0]

/-! ## Checks -/

/-- A room with its plan, its goal and the things that a search watches. -/
structure Stage where
  name : String
  rig : Rig
  plan : List Act
  /-- The torso is past this place and the feet are above this height. -/
  far : Float
  high : Float
  watch : List String
def stages : List Stage := [⟨"yard",yard,yardPlan,5.2,loft-0.1,["crate"]⟩,⟨"hook",hook,hookPlan,gap+0.2,-0.1,["sack"]⟩,⟨"drawbridge",bridge,bridgePlan,4.3,-0.3,["bridge"]⟩,
  ⟨"weigh house",weigh,weighPlan,8.4,-0.3,["stone"]⟩,⟨"scale",scale,scalePlan,7.2,-0.3,["grain"]⟩]
def reached (r : Rig) (far high : Float) (s : State) : Bool := s.grounded && far < (s.part r.torso).x && high < (r.feet s).z
def Stage.goal (t : Stage) : State → Bool := reached t.rig t.far t.high
/-- The plan ends at the goal, and a replay of its input ends at the same place. -/
def Stage.solved (t : Stage) : Bool :=
  let g := t.rig.ground
  let x := t.rig.play g t.plan
  x.done && t.goal x.state && t.rig.replay g x.script == x.state
/-- Drowsy runs of 40 that finish without a second try. -/
def Stage.steady (t : Stage) (seeds : Nat := fresh) : Nat := t.rig.tally t.plan drowsy 40 seeds
def probe : Probe := {rounds := 40}
/-- The search finds a way with this body. A repeated run with the same seeds gives the same answer. -/
def Stage.found (t : Stage) (p : Probe := probe) (seeds : Nat := 1) : Bool :=
  (t.rig.way? {p with watch := t.watch} t.goal (some ⟨t.far+1,0,t.high+1⟩) seeds).isSome
def one : Probe := {probe with hands := 1}
def noClimb : Probe := {probe with climb := false}
def noHands : Probe := {probe with hands := 0}
/-! How good is the search? This is the number of the 20 seeds from 7000 to 7019 that find a way: with two hands, with one hand, without a pull and without hands.

* yard: 10, 1, 0, 0
* hook: 20, 7, 4, 0
* drawbridge: 20, 20, 20, 20
* weigh house: 15, 17, 15, 17
* scale: 3, 2, 4, 0

So one search that finds nothing says little about the yard and the scale. A found way is certain in this model, because a replay repeats it. The samples below use such a
seed as a witness.

The rooms of `easy` have a way for all 20 seeds. The rooms of `bare` had none for 80 seeds in the hook and the drawbridge, 120 in the weigh house and 100 in the scale. A rare trick
can still be missing. Older drafts of the last two rooms had one: one of 80 seeds jumped on the lift and caught the gate, and one of 60 held the plate with a hand
and the door with a foot. Both rooms got a longer way, and two samples compute why the trick fails now. -/

/-- A seed that finds a way with these hands. -/
def Stage.shows (p : Probe) (l : List (String × Nat)) (stage : String → Stage) : Bool := l.all fun (n,seed) => (stage n).found {p with seed}
/-- A room without its thing. -/
def bare : List Stage := [⟨"hook",hook false,[],gap+0.2,-0.1,[]⟩,⟨"drawbridge",bridge false,[],4.3,-0.3,[]⟩,⟨"weigh house",weigh false,[],8.4,-0.3,[]⟩,⟨"scale",scale false,[],7.2,-0.3,[]⟩]
/-- The rooms of `bare` with an easier end: a gap of two meters, no gate and no door. They have a way, so they show what the search can find. -/
def easy : List Stage :=
  let open_ (r : Rig) (name : String) : Rig :=
    {r with level := {r.level with solids := r.level.solids.filter (·.name != name)}, joints := r.joints.filter fun j => j.a != name && j.b != some name}
  [⟨"hook",hook false 2,[],2.2,-0.1,[]⟩,⟨"drawbridge",bridge false 2,[],2.3,-0.3,[]⟩,⟨"weigh house",open_ (weigh false) "gate",[],8.4,-0.3,[]⟩,
   ⟨"scale",{open_ (scale false) "door" with plates := []},[],7.2,-0.3,[]⟩]
def stage (name : String) : Stage := (stages.find? (·.name == name)).getD ⟨"",yard,[],0,0,[]⟩

/-- The greatest distance between a hand that holds and a foot. -/
def span : Float := sleeper.reach + sleeper.palm + sleeper.shoulder.z + sleeper.stand
/-- The distance from the plate to the door. -/
def apart (r : Rig) : Float := (r.level.solids.find? (·.name == "door")).elim 0 fun d => d.at_.x - 0.15 - 3.7

/-- Places from which a player can still push the stone, and the space before the door, where a player can still lift the grain. -/
def stoneZones : List Zone := [⟨⟨1.4,0,0⟩,⟨4.6,2.2,6.6⟩⟩]
def grainZones : List Zone := [⟨⟨1.4,0,1.25⟩,⟨7.2,4.6,4.5⟩⟩]
/-- The shaft between the lift at its lowest place and the floor. -/
def shaft (deck : Float := -0.6) : Zone := let low := deck - 1.6; ⟨⟨2.7,0,low/2⟩,⟨1.4,1.4,-low⟩⟩
/-- Bodies that fall in after the stone, at each place where they fit. -/
def fallen (r : Rig) (zone : Zone) (seed : Nat) : Traps :=
  r.traps {rounds := 16, seed} (r.play r.ground (weighPlan.take 2)).state zone (cell := 0.6)
/-- The seconds in which the gate falls shut from its highest place when nothing stands on the lift. -/
def shuts : Float := (2*1.6*(gateMass+liftMass)/((gateMass-liftMass)*gravity)).sqrt
/-- The seconds that a sleeper needs from the edge of the shaft until a hand can touch the gate. -/
def runs (door : Float) : Float := (door - 0.19 - 3.4 - sleeper.reach - sleeper.palm)/sleeper.speed
/-- The first draft of the shaft: the deck was level with the floor, and the shaft was a little shorter. The stone jams on the far edge. -/
def draft : Rig := weigh true none (-0.01) 1.2
/-- A shaft that is 1.3 meters deeper. -/
def deep : Rig := weigh true (some {track with size := ⟨4,1.6,9⟩}) (-1.9)

/-! ## Flow. The seconds and the strain are estimates of the designer. -/

def flow : Flow := {slack := 9, beats := [
  {name := "Wake in the yard",seconds := 25,role := .story,strain := 1,reward := "the way to the mill",story := "The bed stands in the loft. The sleeper left it an hour ago.",art := ["moon","night shirt","slow breath"]},
  {name := "Shelf",seconds := 20,role := .teach,skill := "hold on with the hands",strain := 2,reward := "the first ledge",art := ["hands on stone","cloth on a wall"]},
  {name := "Loft wall",seconds := 25,role := .test,skill := "hold on with the hands",strain := 4,reward := "the view from the loft",art := ["dust on the edge","a crate that scrapes"]},
  {name := "Hook",seconds := 50,role := .twist,skill := "hold on with the hands",strain := 5,reward := "the wind of the swing",art := ["rope creak","flour dust"]},
  {name := "Loft window",seconds := 15,role := .rest,strain := 1,story := "Below, a lamp moves. Somebody looks for the sleeper.",art := ["lamp in the field","crickets"]},
  {name := "Drawbridge",seconds := 30,role := .teach,skill := "move a thing that is heavier than you",strain := 3,reward := "a loud fall",art := ["rusty hinge","boom over water"]},
  {name := "Weigh house",seconds := 60,role := .test,skill := "move a thing that is heavier than you",strain := 5,reward := "an open gate",art := ["stone on stone","chain","gate"]},
  {name := "Dark stairs",seconds := 15,role := .rest,strain := 1,story := "The steps are worn where the sleeper walks each night.",art := ["bare feet","draft"]},
  {name := "Scale",seconds := 45,role := .twist,skill := "move a thing that is heavier than you",strain := 6,reward := "the bed",art := ["grain in a sack","click of the plate","warm light"]}]}
/-- The time of the plan, and the mean time and failures of twelve drowsy players who start each room again after a failure. -/
def measure (t : Stage) (beat : String) : Flow.Measure :=
  let g := t.rig.ground
  let x := t.rig.play g t.plan
  let l := (Lab.sweep 12 fun k => t.rig.persist g t.plan drowsy (fresh+k)).filterMap id
  let n := l.length.toFloat
  {beat,best := if x.done then some (t.rig.time x.state) else none,stuck := l.isEmpty
   usual := if l.isEmpty then none else some ((l.foldl (· + ·.1) 0)/n),trouble := if l.isEmpty then none else some ((l.foldl (· + ·.2.toFloat) 0)/n)}
def measures : List Flow.Measure :=
  let yard_ := stage "yard"
  [measure {yard_ with plan := yardPlan.take 5} "Shelf",measure {yard_ with rig := {yard with start := ⟨2.6,0,step⟩}, plan := yardPlan.drop 5} "Loft wall"] ++
  ((stages.drop 1).zip ["Hook","Drawbridge","Weigh house","Scale"]).map fun (t,b) => measure t b

/-! ## Brief -/

def climbs (h : Float) : Nat := let (r,acts) := room.ledge h; r.tally acts drowsy 40 fresh
def pushes (mass : Float) : Nat := let (r,acts) := room.crate mass; r.tally acts drowsy 40 fresh
def lifts (mass : Float) (hands : Nat := 2) : Nat := let (r,acts) := room.load mass hands; r.tally acts drowsy 40 fresh
/-- The widest gap that a run with a jump crosses at all. The hands take the far edge. -/
def reach : Option Float := most [2.4,2.6,2.8,3,3.2,3.4,3.6,4] (room.gap · true)

/-- Witnesses. With one hand the crate helps in the yard. -/
def freely : List (String × Nat) := [("yard",7001),("hook",7000),("drawbridge",7000),("weigh house",7000),("scale",7009)]
def oneHanded : List (String × Nat) := [("yard",7017),("hook",7000),("drawbridge",7000),("weigh house",7000),("scale",7011)]

def brief : List (Brief Nat) := [
  ⟨1,"Rooms",[``yard,``hook,``bridge,``weigh,``scale],[
    .sample "The solids, the joints and the plates of all rooms are valid" (stages.all (·.rig.issues == []))]⟩,
  ⟨2,"Body",[``sleeper],[
    .sample "One arm is weaker than the weight, and two arms are stronger"
      (sleeper.pull < gravity*sleeper.mass && gravity*sleeper.mass < 2*sleeper.pull),
    .sample "A drowsy sleeper climbs the highest wall of the yard in at least 36 of 40 runs" (36 ≤ climbs (loft-step)),
    .sample "A wall that is 0.4 meters higher stops most drowsy sleepers" (climbs (loft-step+0.4) < 20),
    .review "Measure the body in the engine: the highest wall, the widest gap, the lift and the push. Then correct the numbers and repeat the checks."]⟩,
  ⟨3,"Joints",[``hook,``bridge,``weigh],[
    .sample "The stone opens the gate, and the sleeper at rest is too light" (gateMass < stoneMass+liftMass && sleeper.mass+liftMass < gateMass),
    .sample "The gate falls shut before a sleeper who jumped on the lift can reach it" (shuts + 0.2 < runs 7.4),
    .sample "The leaf stands still until somebody pushes it"
      (let s := (List.range 250).foldl (fun s _ => bridge.step bridge.ground s {}) bridge.begin_
       0.9999 < (s.bodies[3]!).frame.ez.z),
    .review "Build the rope, the hinge and the lift in the engine. Check that they do not shake."]⟩,
  ⟨4,"Planned way",[``yardPlan,``hookPlan,``bridgePlan,``weighPlan,``scalePlan],[
    .sample "The plan of each room ends at its goal, and a replay ends at the same place" (stages.all (·.solved)),
    .sample "A search finds a way through each room without the plan" (Stage.shows probe freely stage)]⟩,
  ⟨5,"Clumsy players",[``drowsy],[
    .sample "At least 30 of 40 drowsy sleepers finish each room at the first try" (stages.all (30 ≤ ·.steady)),
    .sample "Almost all drowsy sleepers push the stone and lift the grain" (38 ≤ pushes stoneMass && 38 ≤ lifts grain),
    .review "Let ten new players play each room. Count the tries and watch where they give up."]⟩,
  ⟨6,"Other ways",[``bare,``easy],[
    .sample "The search finds no way through a room without its thing" (bare.all (!·.found probe 2)),
    .sample "The search finds such a way when the end is easier" (easy.all (·.found probe 1)),
    .sample "The gap of the hook is wider than each jump that the hands can save" (reach.any (· + 1 < gap)),
    .sample "Nobody can hold the plate with a hand and the door with a foot" (span + 0.4 < apart scale),
    .review "Watch for ways that skip a room. Keep each way that is fun."]⟩,
  ⟨7,"One hand",[``one,``noClimb],[
    .sample "One hand is enough in each room" (Stage.shows one oneHanded stage),
    .sample "The sleeper can swing over the gap without a pull" ((stage "hook").found {noClimb with seed := 7005}),
    .sample "The search finds no way through the yard and over the gap without hands" (["yard","hook"].all fun n => !(stage n).found noHands),
    .review "Test the yard with a player who can use only one trigger. Offer a grip that stays closed without a held button."]⟩,
  ⟨8,"Lost things",[``track,``store,``stoneZones,``grainZones],[
    .sample "No way leads the stone out of its zone" (weigh.leak "stone" stoneZones == .closed),
    .sample "No way below three meters leads the grain out of its zone" (scale.leak "grain" grainZones (some 3) == .closed)]⟩,
  ⟨9,"Wedged body",[``weigh],[
    .sample "The sleeper gets out of the shaft from each tested place beside the stone"
      (let a := fallen weigh shaft fresh; 15 ≤ a.tested.length && a.stuck.isEmpty),
    .review "Fall into the shaft in the engine, beside the stone and before it. Climb out each time."]⟩,
  ⟨10,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" (flow.clashes measures == []),
    .review "Play the whole mill with a new player. Record the time, the strain and the next wish at each beat."]⟩]

/-- Worse designs that must fail. Two of them are older drafts of the shaft. The searches are too slow for the many changes of the check. -/
def broken : List (String × Bool) :=
  let bare_ (n : String) : Stage := (bare.find? (·.name == n)).getD (stage n)
  [("The plan of each room ends at its goal, and a replay ends at the same place",({stage "weigh house" with rig := draft}).solved),
   ("The gate falls shut before a sleeper who jumped on the lift can reach it",shuts + 0.2 < runs 5),
   ("A search finds a way through each room without the plan",Stage.shows probe (freely.drop 1) bare_),
   ("At least 30 of 40 drowsy sleepers finish each room at the first try",30 ≤ ({stage "weigh house" with rig := draft}).steady),
   -- A changed body can make these runs very long.
   ("A wall that is 0.4 meters higher stops most drowsy sleepers",climbs (loft-step) < 20),
   ("Almost all drowsy sleepers push the stone and lift the grain",38 ≤ pushes (3*stoneMass)),
   -- Each beat lasts one second.
   ("The simulation contradicts no time and no strain",({flow with beats := flow.beats.map fun b => {b with seconds := 1}} : Flow).clashes measures == []),
   ("The search finds no way through a room without its thing",easy.all (!·.found probe 1)),
   ("The search finds such a way when the end is easier",bare.all (·.found probe 1)),
   ("One hand is enough in each room",Stage.shows one (oneHanded.drop 1) bare_),
   ("The sleeper can swing over the gap without a pull",(bare_ "hook").found {noClimb with seed := 7005}),
   ("The search finds no way through the yard and over the gap without hands",
     !(⟨"narrow hook",hook true 2,[],2.2,-0.1,["sack"]⟩ : Stage).found noHands),
   ("No way leads the stone out of its zone",(weigh true none).leak "stone" stoneZones == .closed),
   ("No way below three meters leads the grain out of its zone",(scale true none).leak "grain" grainZones (some 3) == .closed),
   ("The sleeper gets out of the shaft from each tested place beside the stone",(fallen deep (shaft (-1.9)) fresh).stuck.isEmpty)]

/-! ## Aims. No person has played this mill yet, so no aim is confirmed. -/

/-- The version of the values that a play test depends on. -/
def version : String := Brief.version (stages.map (·.rig),stages.map (·.plan))
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Sees the way out of each room at once and wonders how to get there.",[],[]⟩,
  ⟨2,"Feels the own weight in the arms.",[
    .limit "One arm is weaker than the weight, and two arms are stronger" (.derived [``sleeper] "Two hands must beat one hand at a wall."),
    .limit "A drowsy sleeper climbs the highest wall of the yard in at least 36 of 40 runs" .seen,
    .limit "A wall that is 0.4 meters higher stops most drowsy sleepers" .seen],[]⟩,
  ⟨3,"Believes in the ropes, the hinge and the stone.",[
    .limit "The stone opens the gate, and the sleeper at rest is too light" (.derived [``weigh,``sleeper] "The heavier side of the rope goes down."),
    .limit "The gate falls shut before a sleeper who jumped on the lift can reach it" (.derived [``weigh] "The stone must be needed."),
    .limit "The leaf stands still until somebody pushes it" (.derived [``bridge] "The first push must belong to the player.")],[]⟩,
  ⟨4,"Has an idea and sees it work.",[
    .limit "A search finds a way through each room without the plan" (.derived [``stages] "A room without a way stops the game.")],[]⟩,
  ⟨5,"Laughs at a fall and tries again.",[
    .limit "At least 30 of 40 drowsy sleepers finish each room at the first try" .seen,
    .limit "Almost all drowsy sleepers push the stone and lift the grain" .seen],[]⟩,
  ⟨6,"Finds an own way and feels clever.",[
    .limit "The search finds no way through a room without its thing" (.derived [``bare] "A way that needs nothing skips the room."),
    .limit "The search finds such a way when the end is easier" (.derived [``easy] "A search that finds nothing needs a comparison."),
    .limit "The gap of the hook is wider than each jump that the hands can save" (.derived [``hook,``sleeper] "The sack must be needed."),
    .limit "Nobody can hold the plate with a hand and the door with a foot" (.derived [``scale,``sleeper] "The grain must be needed.")],[]⟩,
  ⟨7,"Can play with one hand.",[
    .limit "One hand is enough in each room" .seen,
    .limit "The sleeper can swing over the gap without a pull" .seen,
    .limit "The search finds no way through the yard and over the gap without hands" (.derived [``yard,``hook] "The hold is the skill of the first rooms.")],
    ["The ways with one hand through the yard and the scale are hard: one and two of 20 searches find them. Such a player needs help there.",
     "Only the loft wall asks for a pull with both hands, and the crate or a swing can replace it. No room tests this pull alone."]⟩,
  ⟨8,"Never has to restart because a thing is gone.",[
    .limit "No way leads the stone out of its zone" (.derived [``track] "The gate needs the stone."),
    .limit "No way below three meters leads the grain out of its zone" (.derived [``store] "The door needs the grain.")],[]⟩,
  ⟨9,"Gets out of each place alone.",[
    .limit "The sleeper gets out of the shaft from each tested place beside the stone" (.derived [``weigh] "A stuck body needs a restart.")],[]⟩,
  ⟨10,"Wants to see the bed and gets a rest after each hard room.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 10) rows
  guardBriefSamples rows ``brief (tries := 200) (broken := broken) (tools := [``measures,``measure,``climbs,``pushes,``lifts,``fresh])
  guardBriefTopics rows (Brief.MapTopic.ragdoll ++ Brief.MapTopic.direction) [("Solids",[1]),("Body",[2]),("Joints and ropes",[1,3]),("Planned way",[4]),
    ("Clumsy players",[5]),("Other ways",[6,7]),("One hand",[7]),("Lost things",[8]),("Wedged body",[9]),("Flow of play",[10])]
  guardBriefFlow aims 10 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 10)
end GamelibTest.SleeperMill
