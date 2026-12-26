import Gamelib.Space.Blockout.Limits
import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# Windrest Isle | An open island with real slopes and heights

The player wakes on the south beach. A stone needle with a tower shows the way from most places.
A tunnel crosses the hill below it. A cliff closes the western plateau until the player finds the
ledge or glides from the tower. Rising wind leads to a floating shrine, and an islet lies offshore.
A storm hides the plateau. It ends when the player has rung the bells of the tower, the shrine and the islet.

Lengths are meters. The first axis points east, the second north and the third up. The sea has
height zero.
-/
namespace GamelibTest.WindrestIsle
open Gamelib Blockout Gamelib.DesignDoc
open Solid (box)

/-! ## Land -/

/-- A smooth hill: `height` in the middle and zero from `radius` on. -/
def bump (x y radius height px py : Float) : Float :=
  let d := ((px-x)*(px-x) + (py-y)*(py-y)) / (radius*radius)
  if 1 ≤ d then 0 else height*(1-d)*(1-d)
def tunnelY : Float := 60
/-- The sea bed lies at minus six meters. The land rises to a hill of 26 meters in the east. A sand bank in the
cove, ten meters from the beach, teaches the player to swim. -/
def height (x y : Float) : Float :=
  let coast := min 1 (max 0 (2.2 - 2.2*(((x-115)/105)*((x-115)/105) + ((y-80)/70)*((y-80)/70))))
  let islet := bump 222 142 14 9 x y
  let z := -6 + 9*coast + bump 180 60 48 23 x y + bump 95 45 30 4 x y + bump 100 8 11 7 x y + islet
  -- The mouths of the tunnel have no ground.
  if (y-tunnelY).abs < 3 && 140 < x && x < 220 && 2 < z && z < 10 && 3.2 < z then 0/0 else z
def cell : Float := 4
def land : Solid := {name := "land", shape := .ground cell 60 40 height, at_ := {}}

def column (name : String) (at_ : Vec) (radius tall : Float) : Solid := {name, shape := .cylinder radius tall, at_}

/-- A tunnel of five meters by four meters through the hill. -/
def tunnel : List Solid := [
  box "tunnel floor" ⟨180,60,2.5⟩ ⟨80,8,1⟩,box "tunnel roof" ⟨180,60,7.5⟩ ⟨66,8,1⟩,
  box "north wall" ⟨180,63.25,5⟩ ⟨66,1.5,4⟩,box "south wall" ⟨180,56.75,5⟩ ⟨66,1.5,4⟩,
  -- Stone closes the cuts in the land at both mouths.
  box "west step" ⟨140.2,60,3.4⟩ ⟨0.4,8,3⟩,box "west cut north" ⟨143.5,63.75,6⟩ ⟨7,0.5,10⟩,
  box "west cut south" ⟨143.5,56.25,6⟩ ⟨7,0.5,10⟩,box "west portal" ⟨147.5,60,9.3⟩ ⟨2,8,3.6⟩,
  box "east portal" ⟨205.5,60,9.5⟩ ⟨5,8,4⟩]
/-- Places at the edge of a cut in the land where the player looks under the ground, because no stone reaches it. -/
def openCuts (stones : List Solid) : List Vec :=
  (List.range 81).flatMap fun i => [(55.9,56.2),(64.1,63.8)].filterMap fun (outside,inside) =>
    let x := 140.1+i.toFloat
    let z := height x outside - 0.2
    let hole := match land.shape with
      | .hills c h => (Shape.height? c h x inside).isNone
      | _ => false
    if hole && !stones.any (fun s => (s.shape.gap ((⟨x,inside,z⟩ : Vec) - s.at_)).1 ≤ 0) then some ⟨x,inside,z⟩ else none
def plateauTop : Float := 36
/-- The cliff is 33 meters high. A ledge halfway lets the player rest. -/
def plateau (ledge : Bool) : List Solid :=
  column "plateau" ⟨60,105,(plateauTop-6)/2⟩ 26 (plateauTop+6) ::
    if ledge then [box "ledge" ⟨60,78.5,18⟩ ⟨6,3,1⟩] else []
def needle : Solid := column "needle" ⟨180,60,33⟩ 5 24
/-- The flat top of the needle hides itself from below, so a tower stands on it. -/
def mast : Solid := column "tower" ⟨180,60,49.5⟩ 1.5 9
/-- The village has five houses, and a rock with a chest teaches the climb before the cliff. -/
def village_ : List Solid := [
  box "house 1" ⟨52,66,5⟩ ⟨7,6,5⟩,box "house 2" ⟨68,67,5⟩ ⟨6,7,5⟩,box "house 3" ⟨50,53,5⟩ ⟨6,6,5⟩,
  box "house 4" ⟨70,54,5⟩ ⟨7,6,5⟩,box "hall" ⟨60,48,6⟩ ⟨10,7,7⟩]
/-- A hut for a rest in the northeast. The raiders of the second camp hold the way to it. -/
def hut : List Solid := [box "hut" ⟨181,104,height 181 104 + 1.5⟩ ⟨6,5,5⟩,box "bench" ⟨177,104,height 177 104 + 0.2⟩ ⟨1,3,0.8⟩]
/-- Lanterns along the quiet way around the camp. The first one stands in view of the meadow. -/
def lanterns : List Solid := [(120.0,82.0),(141,83)].zipIdx.map fun ((x,y),k) => column s!"lantern {k+1}" ⟨x,y,height x y + 1.2⟩ 0.2 3
def rock : Solid := box "rock" ⟨97,50,6⟩ ⟨6,6,9⟩
/-- A storm closes the plateau until the player has rung all three bells. Nobody can climb it. -/
def bells : List String := ["tower bell","islet bell","shrine bell"]
def storm : Solid := {column "storm" ⟨60,105,35⟩ 31 100 with needs := bells}
def item (name : String) (at_ : Vec) : Solid := {name, shape := .ball 0.5, at_, kind := .item}
def gifts : List Solid := [item "tower bell" ⟨177,60,46⟩,item "islet bell" ⟨222,142,height 222 142 + 1⟩,
  item "shrine bell" ⟨128,100,40.5⟩,item "tunnel chest" ⟨180,60,4⟩,item "rock chest" ⟨97,50,11.5⟩,
  item "map" ⟨105,30,height 105 30 + 1⟩,item "cove chest" ⟨100,7,height 100 7 + 1⟩,item "raider chest" ⟨154,104,height 154 104 + 1⟩,
  item "meal" ⟨177,104,height 177 104 + 1.4⟩,item "plateau chest" ⟨60,82,plateauTop+1⟩,item "north chest" ⟨80,130,height 80 130 + 1⟩]
/-- A rope leads from the tower to the foot of the needle. Without it a player who has no glider yet
cannot come down. -/
def rope : Solid := {box "rope" ⟨183.5,60,46⟩ ⟨1,3,2⟩ with kind := .warp ⟨190,60,height 190 60 + 0.5⟩}
def shrine : Solid := box "shrine" ⟨128,100,38⟩ ⟨14,14,3⟩
def isle (ledge : Bool := true) (ropes : Bool := true) : Blockout where
  solids := (land :: needle :: mast :: shrine :: rock :: storm :: tunnel ++ hut ++ lanterns ++ plateau ledge ++ village_ ++ gifts ++ if ropes then [rope] else []).toArray
  floor := -20

def rules : Stamina := {}
/-- `calm` is the island after the third bell. The village gives the `glider`. -/
def trek (ledge : Bool := true) (wind : Float := 7) (calm glider ropes : Bool := true) : Trek where
  level := if calm then (isle ledge ropes).without bells else isle ledge ropes
  smooth := ["storm"]
  glider := glider
  stamina := rules
  water := some 0
  winds := [⟨⟨⟨114,100,24⟩,⟨8,8,48⟩⟩,wind⟩]

/-! ## Places and journeys -/
def beach : Vec := ⟨100,24,2.2⟩
def meadow : Vec := ⟨115,60,3.5⟩
def village : Vec := ⟨60,60,3⟩
def tower : Vec := ⟨177,60,45⟩
def towerTop : Vec := ⟨180,60,55.5⟩
def summit : Vec := ⟨60,90,plateauTop⟩
def hutDoor : Vec := ⟨175.5,104,height 175.5 104⟩
/-- A place to rest on the plateau before the golem. -/
def rest_ : Vec := ⟨60,85,plateauTop⟩
def go (start : Vec) (marks : List Vec) : Trek.Journey := {start,marks}
def toMeadow := go beach [meadow]
def toVillage := go meadow [⟨84,60,3⟩,village]
def toRock : Trek.Journey := {go meadow [⟨102,50,5.5⟩,⟨98,50,10.5⟩] with near := 1.6}
def toChest := go meadow [⟨142,60,3⟩,⟨180,60,3⟩]
def toTunnel := go meadow [⟨142,60,3⟩,⟨180,60,3⟩,⟨216,60,3⟩]
def toTower := go meadow [⟨172,60,26⟩,tower]
def byLedge : Trek.Journey := {start := village,marks := [⟨55.5,78,3⟩,⟨56,78.5,19.1⟩,⟨59,78.5,18.5⟩,summit],near := 1.6}
/-- Around the tower to the rope, then around the needle. -/
def ropeDown : Trek.Journey := {go tower [⟨178.5,63.4,45⟩,⟨182.4,61,45⟩,⟨190,60,23⟩,⟨181,45,20⟩,⟨150,45,height 150 45⟩,meadow] with near := 1.8}
def glideDown := go towerTop [⟨60,100,plateauTop⟩]
def toShrine := go meadow [⟨114,99,3⟩,⟨114,100,43⟩,⟨128,100,39.5⟩]
def toBank := go beach [⟨100,8,height 100 8⟩]
def toIslet := go ⟨180,110,2⟩ [⟨222,142,3⟩]
/-- Straight climbs from the four sides of the plateau. -/
def cliffs : List Trek.Journey := [(0.0,-1.0),(0,1),(-1,0),(1,0)].map fun (x,y) =>
  go ⟨60+30*x,105+30*y,3⟩ [⟨60+18*x,105+18*y,plateauTop⟩]

/-! ## Guards -/
def guards : List Guard := [{stops := #[⟨128,50,3⟩,⟨128,70,3⟩],period := 14,range := 14}]
def aroundCamp := go meadow [⟨122,84,3⟩,⟨142,80,3⟩,⟨142,60,3⟩]
def straight := go meadow [⟨142,60,3⟩]
/-- Seconds at which the guard sees the player on the way that the search finds. -/
def noticed (j : Trek.Journey) : Option (List Float) := ((trek).search j 8).script?.map (trek.seen guards j)

/-! ## Chases and fights. The camp holds the way to the tunnel. A golem waits on the plateau. -/
def hero : Fighter := {health := 100, damage := 20, reach := 2.2, windup := 0.25, recover := 0.35, speed := 6}
def raider : Fighter := {health := 60, damage := 12}
/-- The golem slams the ground every eight seconds. Fire hurts it twice as much. -/
def golemBody : Fighter := {
  health := 400, damage := 30, reach := 3, windup := 0.8, recover := 1, speed := 4
  skills := [{damage := 45,reach := 5,every := 8,first := 4}], weak := [("fire",2)]}
/-- Fire on a wet enemy doubles the damage. The rain blade makes enemies wet. -/
def reactions : List Reaction := [{first := "water", second := "fire", factor := 2}]
def torch : Skill := {damage := 40, reach := 6, every := 5, element := "fire"}
def camp : List Foe :=
  let second := guards.map fun g => {g with stops := g.stops.map fun p => p + ⟨2,-12,0⟩}
  (guards ++ second).map fun g => {patrol := g,fighter := raider}
/-- Two raiders in the northeast. The player fights there again without the space of the first camp. -/
def ambush : List Foe := [⟨146,100,3⟩,⟨150,108,3⟩].map fun p =>
  {patrol := {stops := #[p,p + ⟨6,0,0⟩],period := 8,range := 12},fighter := {raider with damage := 15},leash := 12}
def ambushStart : Vec := ⟨142,96,height 142 96⟩
/-- A villager with a wooden sword. The long windup teaches the dodge, and a hit costs little. -/
def partner : List Foe := [{patrol := {stops := #[⟨66,60,3⟩,⟨66.5,60,3⟩],period := 4,range := 10}
                            fighter := {health := 100,damage := 4,windup := 1.2,recover := 1}}]
def golem : List Foe := [{patrol := {stops := #[⟨60,112,plateauTop⟩,⟨66,112,plateauTop⟩],period := 8,range := 20},fighter := golemBody,leash := 18}]
/-- Play the way of a search while the enemies react. -/
def pass (j : Trek.Journey) (foes : List Foe) : Option Clash :=
  ((trek).search j 8).script?.map fun s => (trek).clash hero foes j.start (.follow j s)
def fight (foes : List Foe) (at_ : Vec) (dodge : Nat) : Clash := (trek).clash hero foes at_ (.attack dodge) 90

/-- Fight the golem with a dodge in one of five attacks. -/
def golemFight (h : Fighter) (allies : List Ally := []) (rules : List Reaction := []) : Clash :=
  (trek).clash h golem summit (.attack 20) 90 1 allies [] rules
def rainBlade : Fighter := {hero with element := "water", skills := [torch]}
def partners : List Ally := [{fighter := hero,start := summit},{fighter := rainBlade,start := summit}]
def dodging (rules : List Reaction) : Clash := (trek).clash rainBlade golem summit (.attack 100) 90 1 [] [] rules
def cook : Fighter := {hero with heal := some {amount := 60, uses := 4, under := 45}}

/-- An archer shoots arrows in an arc from the summit and aims ahead of a runner. -/
def archer (shot : Float := 14) : Foe := {
  patrol := {stops := #[⟨72,112,plateauTop⟩,⟨72,114,plateauTop⟩], period := 8, range := 24}, leash := 24
  fighter := {health := 90, damage := 14, reach := 14, windup := 0.7, recover := 1.2, speed := 3, shot, drop := 9, lead := true}}
def frost : Skill := {damage := 10, reach := 8, every := 6, element := "ice", first := 4}
def chill : List Reaction := reactions ++ [{first := "water", second := "ice", factor := 1, stops := 3}]
/-- The ice comes after the first hits with water. -/
def stand (rules : List Reaction) : Clash :=
  (trek).clash {rainBlade with skills := [frost]} golem summit (.attack 0) 90 1 [] [] rules
def duel (shot : Float) (dodge : Nat) : Clash := (trek).clash hero [archer shot] summit (.attack dodge) 40

/-! ## Order of the bells

Each way names what the player must have. A journey through the solids with this gear supports it. -/

inductive Region where
  | beach | bank | meadow | village | rock | tunnel | needle | hut | islet | shrine | plateau
  deriving DecidableEq, Repr, Hashable
/-- `width` is the number of runs that the search keeps at once. -/
structure Way where
  src : Region
  dst : Region
  journey : Trek.Journey
  needs : List String := []
  width : Nat := 8
def ways : List Way := [
  {src := .beach, dst := .meadow, journey := toMeadow},{src := .meadow, dst := .beach, journey := go meadow [beach]},
  {src := .beach, dst := .bank, journey := toBank},{src := .bank, dst := .beach, journey := go ⟨100,8,height 100 8⟩ [beach]},
  {src := .meadow, dst := .hut, journey := go meadow [hutDoor]},{src := .hut, dst := .meadow, journey := go hutDoor [meadow]},
  {src := .meadow, dst := .village, journey := toVillage},{src := .village, dst := .meadow, journey := go village [⟨84,60,3⟩,meadow]},
  {src := .meadow, dst := .rock, journey := toRock},{src := .rock, dst := .meadow, journey := go ⟨98,50,10.5⟩ [meadow]},
  {src := .meadow, dst := .tunnel, journey := toChest},{src := .tunnel, dst := .meadow, journey := go ⟨180,60,3⟩ [⟨142,60,3⟩,meadow]},
  {src := .meadow, dst := .needle, journey := toTower, width := 16},{src := .needle, dst := .meadow, journey := ropeDown},
  {src := .meadow, dst := .islet, journey := go meadow [⟨180,110,2⟩,⟨222,142,3⟩]},{src := .islet, dst := .meadow, journey := go ⟨222,142,height 222 142⟩ [⟨180,110,2⟩,meadow]},
  {src := .meadow, dst := .shrine, journey := toShrine, needs := ["glider"]},{src := .shrine, dst := .meadow, journey := go ⟨128,100,39.5⟩ [⟨115,75,3⟩,meadow], needs := ["glider"]},
  {src := .village, dst := .plateau, journey := byLedge, needs := bells, width := 24}]
/-- The island for a player with some gear. -/
def gear (held : List String) (ropes : Bool := true) : Trek :=
  trek true 7 (bells.all held.contains) (held.contains "glider") ropes
def regions (ropes : Bool := true) : AreaMap Region String := {
  places := (ways.map (·.src) ++ ways.map (·.dst)).eraseDups
  doors := ways.map fun w => ⟨w.src,w.dst,if w.src == .needle && !ropes then ["glider"] else w.needs,[],[]⟩
  finds := [⟨.village,"glider",[],[]⟩,⟨.rock,"rock chest",[],[]⟩,⟨.tunnel,"tunnel chest",[],[]⟩,⟨.needle,"tower bell",[],[]⟩,
    ⟨.islet,"islet bell",[],[]⟩,⟨.shrine,"shrine bell",[],[]⟩,⟨.plateau,"crown",[],[]⟩] }
def won (s : AreaMap.Spot Region String) : Bool := s.held.contains "crown"
def noTrap (m : AreaMap Region String) : Bool := match m.softlock .beach won 40 with | .safe _ => true | _ => false
/-- Points of the land, ten meters apart, without a thing to do up to `far` meters away. -/
def bare (far : Float) : List (Float × Float) :=
  let spots := [beach,meadow,village,tower,⟨97,50,10⟩,⟨222,142,3⟩,⟨114,100,3⟩,⟨142,60,3⟩,⟨128,60,3⟩,summit,hutDoor,⟨80,130,0⟩,⟨100,8,0⟩]
  (List.range 24).flatMap fun i => (List.range 16).filterMap fun k =>
    let p : Vec := ⟨10*i.toFloat,10*k.toFloat,0⟩
    if 1 < height p.x p.y && spots.all (fun q => far < (q - p).flat.length) then some (p.x,p.y) else none

/-! ## Checks -/

def time (j : Trek.Journey) : Option Float := ((trek).journey? j 8).map (·.1)
def within (j : Trek.Journey) (most : Float) : Bool := (time j).any (· < most)
/-- Seconds of a climb from the ground to the top without a rest. -/
def climbTime : Float := (plateauTop - 3) / rules.climb
def fails (t : Blockout.Trek) (j : Trek.Journey) : Bool := (t.journey? j 6 45).isNone
def visible (from_ : Vec) (g : Blockout := (isle).without bells) : Bool := g.sees (from_ + ⟨0,0,1.5⟩) towerTop

/-! ## Flow of play. The times and the strain are estimates of the designer. -/

def flow : Flow := {beats := [
  {name := "Beach", seconds := 30, role := .story, reward := "a map",
    story := "A storm covers the western plateau.",
    art := ["beach","waves","storm wall","wind"]},
  {name := "Sand bank in the cove", seconds := 12, role := .teach, skill := "swim", strain := 1, reward := "a chest",
    art := ["cove","sand bank","splash"]},
  {name := "Village", seconds := 60, role := .rest, reward := "a glider",
    story := "The village waits for the three wind bells.",
    art := ["houses","villager","glider"]},
  {name := "Sparring partner", seconds := 20, role := .teach, skill := "dodge", strain := 2,
    art := ["wooden sword","villager who trains"]},
  {name := "Rock with a chest", seconds := 20, role := .teach, skill := "climb", strain := 2, reward := "a chest",
    art := ["rock","chest","climbing sounds"]},
  {name := "Camp at the tunnel", seconds := 45, role := .teach, skill := "fight", strain := 3, reward := "the way through the tunnel",
    art := ["raiders","camp fire","sword sounds"]},
  {name := "Tunnel", seconds := 20, role := .rest, strain := 2, reward := "a chest",
    art := ["tunnel","echo"]},
  {name := "Needle", seconds := 40, role := .test, skill := "climb", strain := 5, reward := "the tower bell",
    story := "Each bell calms the storm.",
    art := ["needle","tower","bell tone","rope"]},
  {name := "Raiders in the northeast", seconds := 40, role := .test, skill := "fight", strain := 5, reward := "a chest",
    art := ["raiders","chest"]},
  {name := "Hut", seconds := 30, role := .rest, reward := "a meal",
    art := ["hut","bench","soup"]},
  {name := "Shrine in the wind", seconds := 30, role := .teach, skill := "glide", strain := 4, reward := "the shrine bell",
    art := ["rising wind","shrine","bell tone"]},
  {name := "Swim to the islet", seconds := 30, role := .test, skill := "swim", strain := 3, reward := "the islet bell",
    art := ["sea","islet","bell tone"]},
  {name := "Glide to the plateau", seconds := 20, role := .test, skill := "glide", strain := 4,
    story := "The storm is gone.",
    art := ["glider","open sky"]},
  {name := "Quiet edge of the plateau", seconds := 20, role := .rest, reward := "a chest",
    art := ["chest","quiet wind"]},
  {name := "Golem", seconds := 60, role := .test, skill := "dodge", strain := 8, reward := "the crown",
    story := "The keeper of the storm wakes up.",
    art := ["golem","ground slam","boss music"]}]}

/-- Seconds of a fight with a dodge from each attack. -/
def bout (foes : List Foe) (at_ : Vec) : Option Float := let c := fight foes at_ 100; if c.won then some c.time else none
/-- Stories and rests have no measure, because the player chooses how long to stay. -/
def measures : List Flow.Measure := [
  -- The player has no glider yet.
  {beat := "Sand bank in the cove", best := ((gear []).journey? toBank 8).map (·.1)},
  {beat := "Sparring partner", best := bout partner village},
  {beat := "Rock with a chest", best := time toRock},{beat := "Camp at the tunnel", best := bout camp meadow},
  {beat := "Tunnel", best := time toTunnel},{beat := "Needle", best := time toTower},
  {beat := "Raiders in the northeast", best := bout ambush ambushStart},
  {beat := "Shrine in the wind", best := time toShrine},{beat := "Swim to the islet", best := time toIslet},
  {beat := "Glide to the plateau", best := time glideDown},{beat := "Golem", best := bout golem summit}]

/-! Broken versions. A sample that passes for them too would test nothing. -/

/-- The island without any condition on the ways between its regions. -/
def unlocked : AreaMap Region String :=
  let m := regions
  {m with doors := m.doors.map fun d => {d with needs := [],without := []}}
def broken : List (String × Bool) := [
  ("A weak wind does not",fails trek toShrine),
  ("The tunnel hides it",!visible meadow),
  ("Nobody reaches the plateau with a silent bell",
    bells.any fun b => unlocked.walkthrough .beach (fun s => s.place == .plateau && !s.held.contains b) 40 == .unreachable),
  ("Without the glider the wind does not help",fails (gear ["glider"]) toShrine),
  -- These samples search or fight for seconds. Nobody has a glider, the ledge is missing, the hero cannot die, and the fire is cold.
  ("A glide from the tower opens it too",((trek (glider := false)).journey? glideDown 8).isSome),
  ("A rest on the ledge opens the way",((trek false).journey? byLedge 24).any (·.1 < 30)),
  ("The golem needs a player who dodges half of its attacks or more",
    ((trek).dodgeNeeded {hero with health := 100000} golem summit 5 90).any (50 ≤ ·)),
  ("A fire skill makes the golem easier",
    match (trek).dodgeNeeded hero golem summit 5 90,(trek).dodgeNeeded {hero with skills := [{torch with damage := 0}]} golem summit 5 90 with
      | some a,some b => b < a | _,_ => false),
  ("The search finds every way with the gear that it names",(ways.filter (·.dst == .shrine)).all fun w => ((gear []).journey? w.journey w.width).isSome),
  -- Each beat lasts one second.
  ("The simulation contradicts no time and no strain",(({flow with beats := flow.beats.map fun b => {b with seconds := 1}} : Flow).clashes measures).isEmpty)]

def brief : List (Brief Nat) := [
  ⟨1,"Land and buildings",[``isle,``land,``tunnel,``plateau],[
    .sample "The solids are valid" (isle.issues == []),
    .sample "Meadow, village and beach lie above the sea"
      ([meadow,village,beach].all fun p => 1 < height p.x p.y),
    .sample "Stone closes the land at both mouths of the tunnel" (openCuts tunnel == [] && openCuts (tunnel.take 4) != []),
    .review "Walk over the island for ten minutes. Note each minute without a thing to look at or to do."]⟩,
  ⟨2,"Travel rules",[``rules,``trek],[
    .sample "One climb covers twenty meters" (rules.full/rules.climbCost*rules.climb == 20),
    .review "Measure climb, glide and swim speeds in the engine. Then correct the table and repeat the journeys."]⟩,
  ⟨3,"Main journeys",[``toMeadow,``toTunnel,``toTower],[
    .sample "The beach leads to the meadow in ten seconds" (within toMeadow 10),
    .sample "The tunnel crosses the hill in twenty seconds" (within toTunnel 20),
    .sample "The player can climb the needle" (within toTower 30),
    .review "Let a new player start on the beach without a hint. Note where the player goes first."]⟩,
  ⟨4,"Closed plateau",[``byLedge,``glideDown,``cliffs],[
    .sample "The cliff needs more stamina than the player has" (rules.full < climbTime*rules.climbCost),
    .sample "Nobody climbs the plateau on foot without the ledge" ((trek false 7 true false).steep? "plateau" == some true),
    .sample "With a glider the search finds no climb from four sides either" (cliffs.all (fails (trek false))),
    .sample "A rest on the ledge opens the way" (((trek).journey? byLedge 24).any (·.1 < 30)),
    .sample "A glide from the tower opens it too" (within glideDown 30),
    .review "Watch whether a new player sees the ledge. Then try the cliff with the glider and the wind, which the proof does not cover."]⟩,
  ⟨5,"Shrine and islet",[``toShrine,``toIslet],[
    .sample "The wind lifts the player to the shrine" (within toShrine 20),
    .sample "A weak wind does not" (fails (trek true 0.5) toShrine),
    .sample "The player can cross the water to the islet" (within toIslet 20),
    .review "Watch whether a new player notices the wind and tries it."]⟩,
  ⟨6,"Landmark",[``visible,``mast],[
    .sample "The tower is in view from the beach, the meadow, the village and the plateau"
      ([beach,meadow,village,summit].all (visible ·)),
    .sample "The tunnel hides it" (!visible ⟨180,60,3⟩),
    .review "Ask a player at each place to point to the next goal."]⟩,
  ⟨7,"Guard at the tunnel",[``guards,``straight,``aroundCamp,``lanterns],[
    .sample "The guard sees a player on the straight way" ((noticed straight).any (!·.isEmpty)),
    .sample "The way around the camp stays out of sight" (noticed aroundCamp == some []),
    .sample "The first lantern of the quiet way is in view from the meadow"
      (((isle).without bells).sees (meadow + ⟨0,0,1.5⟩) ((lanterns.head?.map (·.at_)).getD {} + ⟨0,0,1.6⟩)),
    .review "Test the camp with players who start at other times of the patrol."]⟩,
  ⟨8,"Chases and fights",[``camp,``partner,``ambush,``golem,``archer,``pass,``fight],[
    .sample "The camp chases a player on the straight way and not on the way around"
      ((pass straight camp).any (!·.chased.isEmpty) && (pass aroundCamp camp).any fun c => c.won && c.chased.isEmpty),
    .sample "A new player who never dodges wins against the camp" (fight camp meadow 0).won,
    .sample "The sparring partner costs a new player little, and a player who dodges stays unhurt"
      ((fight partner village 0).health > 80 && (fight partner village 100).health == hero.health),
    .sample "The raiders in the northeast hurt a player who never dodges more than the camp does"
      ((fight ambush ambushStart 0).won && (fight ambush ambushStart 0).health < (fight camp meadow 0).health),
    .sample "The hut and the edge of the plateau are safe places to rest"
      (((trek).clash hero ambush hutDoor (.visit [(hutDoor,30)]) 40).chased == [] &&
        ((trek).clash hero golem rest_ (.visit [(rest_,30)]) 40).chased == []),
    .sample "The golem needs a player who dodges half of its attacks or more"
      (((trek).dodgeNeeded hero golem summit 5 90).any (50 ≤ ·)),
    .sample "A fire skill makes the golem easier"
      (match (trek).dodgeNeeded hero golem summit 5 90,(trek).dodgeNeeded {hero with skills := [torch]} golem summit 5 90 with
        | some a,some b => b < a | _,_ => false),
    .sample "Medicine or two partners turn a lost fight into a win"
      (!(golemFight hero).won && (golemFight cook).won && (golemFight hero partners).won),
    .sample "Fire on the wet golem ends the fight earlier"
      ((dodging reactions).won && (dodging reactions).time + 2 < (dodging []).time),
    .sample "Ice on the wet golem gives the player three more seconds or more" ((stand reactions).time + 3 ≤ (stand chill).time),
    .sample "A player can walk up to the archer and win" (duel 14 0).won,
    .review "Play each fight in the engine. Measure the hits, the medicine and the reactions there."]⟩,
  ⟨9,"Order of the bells",[``regions,``ways,``storm],[
    .sample "The search finds every way with the gear that it names" (ways.all fun w => ((gear w.needs).journey? w.journey w.width).isSome),
    .sample "The crown stays reachable after every choice" ((regions).issues == [] && noTrap (regions)),
    .sample "Nobody reaches the plateau with a silent bell"
      (bells.all fun b => (regions).walkthrough .beach (fun s => s.place == .plateau && !s.held.contains b) 40 == .unreachable),
    .sample "Nobody gets over the storm" (((gear ["glider"]).shut ["storm"]).sealed "storm" &&
      ((gear ["glider"]).ascent.any fun a => (List.range 8).all fun k => (gear ["glider"]).obeys a tower k)),
    .sample "Without the glider the wind does not help" (fails (gear []) toShrine),
    .sample "Without the rope a player without the glider stays on the needle"
      (!noTrap (regions false) && fails (gear [] false) (go tower [meadow])),
    .review "Let new players choose the order of the bells. Note who feels lost."]⟩,
  ⟨10,"Spread of places",[``bare],[
    .sample "No land lies more than forty meters from a thing to do" (bare 40 == []),
    .review "Walk to the hut in the northeast. Note each stretch without a thing to look at."]⟩,
  ⟨11,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" ((flow.clashes measures).isEmpty),
    .review "Play the whole map with a new player. Record the time, the strain and the next wish at each beat."]⟩]

/-! ## Aims. No person has played this map yet, so no aim is confirmed. -/

/-- The version of all values that a play test depends on. -/
def version : String := Brief.version (trek,camp,partner,ambush,golem,archer,hero)
def aims : List (Brief.Aim Nat) := [
  ⟨1,"The island feels like a place that somebody lived in, and the player wants to look around.",[
    .limit "The solids are valid" (.derived [``isle] "Each solid needs a positive size and a valid movement."),
    .limit "Stone closes the land at both mouths of the tunnel" (.derived [``tunnel] "The player must not look under the ground."),
    .limit "Meadow, village and beach lie above the sea" (.derived [``trek] "The sea has height zero, so one meter keeps the feet dry."),
    .play "Walk over the island for ten minutes. Note each minute without a thing to look at or to do."],
    ["The houses are plain boxes without rooms.","The island has no trees, ruins or puzzles.",
     "The plateau is a plain cylinder and the shrine is a flat box."]⟩,
  ⟨2,"The player plans a way by the stamina that is left.",[
    .limit "One climb covers twenty meters" .chosen,
    .play "Measure climb, glide and swim speeds in the engine. Then correct the table and repeat the journeys."],[]⟩,
  ⟨3,"The player sees the needle, walks there and climbs it without a hint.",[
    .limit "The beach leads to the meadow in ten seconds" .chosen,
    .limit "The tunnel crosses the hill in twenty seconds" .chosen,
    .limit "The player can climb the needle" .chosen,
    .play "Let a new player start on the beach without a hint. Note where the player goes first."],[]⟩,
  ⟨4,"The cliff refuses the player once. Then the player learns to rest on the ledge or to glide.",[
    .limit "The cliff needs more stamina than the player has" (.derived [``rules,``plateauTop] "The climb time follows from the height and the stamina table."),
    .limit "Nobody climbs the plateau on foot without the ledge" (.derived [``plateau] "The ledge must be the lesson, so other sides must stay closed."),
    .limit "With a glider the search finds no climb from four sides either" (.derived [``cliffs] "The glider must not open the cliff from below."),
    .limit "A rest on the ledge opens the way" .chosen,
    .limit "A glide from the tower opens it too" .chosen,
    .play "Watch whether a new player sees the ledge. Then try the cliff with the glider and the wind, which the proof does not cover."],
    []⟩,
  ⟨5,"The player discovers that wind carries a glider and that the sea is not a wall.",[
    .limit "The wind lifts the player to the shrine" .chosen,
    .limit "A weak wind does not" (.derived [``toShrine] "The wind must be the only way up."),
    .limit "The player can cross the water to the islet" .chosen,
    .play "Watch whether a new player notices the wind and tries it."],
    []⟩,
  ⟨6,"The player always knows where the next goal is.",[
    .limit "The tower is in view from the beach, the meadow, the village and the plateau" (.derived [``beach,``meadow,``village,``summit] "The player stops at these places."),
    .limit "The tunnel hides it" (.derived [``tunnel] "The tunnel is a short loss of direction. The view returns at its end."),
    .play "Ask a player at each place to point to the next goal."],[]⟩,
  ⟨7,"The player chooses between a fight and a longer quiet way.",[
    .limit "The guard sees a player on the straight way" (.derived [``guards] "Without a risk there is no choice."),
    .limit "The way around the camp stays out of sight" (.derived [``guards] "Without a safe way there is no choice."),
    .limit "The first lantern of the quiet way is in view from the meadow" (.derived [``lanterns] "The player must see that a quiet way exists."),
    .play "Test the camp with players who start at other times of the patrol."],[]⟩,
  ⟨8,"The camp is a warm-up. The golem asks for dodges, elements or help.",[
    .limit "The camp chases a player on the straight way and not on the way around" (.derived [``camp] "The choice of row 7 must hold after the chase starts."),
    .limit "A new player who never dodges wins against the camp" (.derived [``camp] "The first fight must not stop a player."),
    .limit "The sparring partner costs a new player little, and a player who dodges stays unhurt" (.derived [``partner] "A lesson must be safe."),
    .limit "The raiders in the northeast hurt a player who never dodges more than the camp does" (.derived [``ambush,``camp] "A test asks for more than a lesson."),
    .limit "The hut and the edge of the plateau are safe places to rest" (.derived [``hutDoor,``rest_] "A rest needs a place without a chase."),
    .limit "The golem needs a player who dodges half of its attacks or more" .seen,
    .limit "A fire skill makes the golem easier" (.derived [``golemBody] "The weak point must matter."),
    .limit "Medicine or two partners turn a lost fight into a win" .seen,
    .limit "Fire on the wet golem ends the fight earlier" .seen,
    .limit "Ice on the wet golem gives the player three more seconds or more" .seen,
    .limit "A player can walk up to the archer and win" (.derived [``archer] "A player without a bow needs an answer to arrows."),
    .play "Play each fight in the engine. Measure the hits, the medicine and the reactions there."],[]⟩,
  ⟨9,"The player chooses the order of the bells and sees the storm end.",[
    .limit "The search finds every way with the gear that it names" (.derived [``ways] "The order of the regions rests on these ways."),
    .limit "The crown stays reachable after every choice" (.derived [``regions] "A free order must not trap the player."),
    .limit "Nobody reaches the plateau with a silent bell" (.derived [``storm] "The bells are the goal of the first half."),
    .limit "Nobody gets over the storm" (.derived [``storm] "The storm is the lock of the last region."),
    .limit "Without the glider the wind does not help" (.derived [``regions] "The village must matter."),
    .limit "Without the rope a player without the glider stays on the needle" (.derived [``rope] "The rope exists for this player.")],[]⟩,
  ⟨10,"The player finds something before getting bored.",[
    .limit "No land lies more than forty meters from a thing to do" .seen],
    []⟩,
  ⟨11,"Always knows a next wish and gets a rest after each peak.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 11) rows
  guardBriefSamples rows ``brief (tries := 200) (broken := broken)
    (tools := [``noticed,``go,``measures,``noTrap])
  guardBriefTopics rows (Brief.MapTopic.expedition ++ Brief.MapTopic.openWorld ++ Brief.MapTopic.direction) [("Flow of play",[11]),("Region order",[9]),("Dead ends",[9]),("Spread of places",[10]),("Land",[1]),("Travel rules",[2]),("Journeys",[3,5]),
    ("Closed places",[4]),("Sightlines",[6]),("Guards",[7]),("Chases and fights",[8])]
  guardBriefFlow aims 11 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 11)
end GamelibTest.WindrestIsle
