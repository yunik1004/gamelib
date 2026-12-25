import Gamelib.Space.Blockout.Limits
import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# Slope Hollow | A side-view course with real slopes

The player runs over two round hills, hops over snails, takes a spring onto a cliff, slides down an
icy slope and crosses a spike pit on a ferry. Behind the goal a back hill asks for the same skills again
and ends at a pipe to a coin cellar. A small safe copy comes before the ice, the ferry and the planks.
The camera shows the first and the third axis.

Lengths are meters. The first axis points to the goal and the third up.
-/
namespace GamelibTest.SlopeHollow
open Gamelib Blockout Gamelib.DesignDoc
open Solid (box)

def side : Vec := ⟨0,1,0⟩

/-! ## Course -/

/-- One smooth hill between `a` and `b`. -/
def wave (x a b height : Float) : Float :=
  if x < a || b < x then 0 else height*(1 - (radians (360*(x-a)/(b-a))).cos)/2
def profile (x : Float) : Float := wave x 10 26 4 + wave x 30 54 6
def hills : Solid := {name := "hills", shape := .ground 1 60 4 fun x _ => profile x, at_ := ⟨0,-2,0⟩}
/-- A contact from the side hurts. A stomp throws the player up. -/
def snail (name : String) (x : Float) : Solid :=
  {name, shape := .ball 0.5, at_ := ⟨x,0,0.5⟩, drive := .path #[{},⟨4,0,0⟩] 6, launch := 9, hurts := true}
/-- The slide drops by 25 degrees and has almost no grip. -/
def slide : Solid := {box "slide" ⟨106.4,0,1.2⟩ ⟨18,4,1⟩ with turns := [(side,25)], grip := 0.05}
/-- A flat piece of ice on the cliff. Nobody can fall there. -/
def patch : Solid := {box "ice patch" ⟨89,0,6.03⟩ ⟨5,4,0.06⟩ with grip := 0.05}
/-- The pit ends at a shore that is one meter higher than the jetty. -/
def goalAt : Float := 148
def spikes : Solid := {box "spikes" ⟨(134+goalAt)/2,0,-8⟩ ⟨goalAt-134,4,1⟩ with hurts := true}
/-- The ferry waits at both ends of the pit. -/
def ferry : Solid :=
  let way := goalAt-134-6-1
  {box "ferry" ⟨137.5,0,-2.4⟩ ⟨6,4,0.4⟩ with drive := .path #[{},⟨0.2,0,0⟩,⟨way,0,0⟩,⟨way-0.2,0,0⟩] 12}
/-- The small ferry crosses a ditch with a floor. A player who misses it climbs out. -/
def skiff : Solid := {box "skiff" ⟨121.2,0,-2.4⟩ ⟨3.5,4,0.4⟩ with drive := .path #[{},⟨3.6,0,0⟩] 8}
/-- Players below this height return to the last mark. -/
def pit : Float := -4.5
def runner : Runner := {speed := 7, jump := 9, height := 1.4}

/-- The spring touches the cliff, so nobody can run past it. -/
def hollow (spring : Float := 16) (ferries dock : Bool := true) : Blockout where
  runner := runner
  -- A player on the spikes has fallen. Otherwise nobody could leave the pit.
  floor := pit
  solids := ([hills,box "start" ⟨-6,0,-2⟩ ⟨12,4,4⟩,box "hut" ⟨-10,0,1.5⟩ ⟨3,3,3⟩,snail "snail 1" 55,box "ledge" ⟨71,0,-0.5⟩ ⟨22,4,1⟩,snail "snail 2" 61.5,
    {box "spring" ⟨81,0,0.15⟩ ⟨2,4,0.3⟩ with launch := spring},box "cliff" ⟨90,0,-1⟩ ⟨16,4,14⟩,patch,slide,
    {name := "clover", shape := .ball 0.3, at_ := ⟨84.5,0,6.8⟩, kind := .item},box "ditch" ⟨123,0,-3.9⟩ ⟨10,4,1⟩,skiff,
    box "jetty" ⟨131,0,-3.2⟩ ⟨6,4,2⟩,spikes,box "goal" ⟨goalAt+5,0,-3.5⟩ ⟨10,4,5⟩] ++ (if ferries then [ferry] else []) ++
    if dock then [box "dock" ⟨116.2,0,-2.7⟩ ⟨3.6,4,1⟩] else []).toArray
/-- The dock below the slide holds the last mark. On the ice a new player would slide into the pit. -/
def trail (spring : Float := 16) (ferries : Bool := true) : Trail where
  level := hollow spring ferries
  start := ⟨2,0,0.2⟩
  marks := [⟨40,0,5⟩,⟨79,0,0⟩,⟨84,0,6⟩,⟨94.5,0,6⟩,⟨116.4,0,-2.2⟩,⟨131,0,-2.2⟩]
  finish := ⟨⟨goalAt+6,0,1⟩,⟨6,4,4⟩⟩

/-! ## Checks -/

/-- The camera is on the side, so the player moves only left and right. -/
def hunt : Hunt := {width := 24, hold := 6, angles := [0,180], decisions := 300}
def best (t : Trail) : Option Float := t.best? hunt
/-- The steepest slope of the hills in degrees, tested ten times per meter. -/
def steepest : Float := (List.range 600).foldl (init := 0) fun m k =>
  max m ((((profile ((k.toFloat+1)/10) - profile (k.toFloat/10))*10).abs).atan * 180/3.141592653589793)

/-- Bots that look ahead in 50 to 86 of 100 decisions. -/
def novices (seed : Nat := 1) : Race := (trail).race ((List.range 10).map fun i =>
  {start := ⟨2+i.toFloat/2,0,0.2⟩, skill := 50+4*i, aim := 0, patient := true}) 60 seed
/-- The players of eight races who finish within a minute. One race depends too much on chance. -/
def finishers : Nat :=
  (((List.range' 1 8).map fun seed => Task.spawn fun _ => novices seed).map fun t => t.get.finished.length).sum

/-! ## Back hill -/

/-- The way behind the goal. A steep hill, two snails that cross each other and a spring repeat the lessons. The
planks between them lie over a shallow ditch, so a player who falls through climbs out. -/
def loose (k : Nat) : Solid := {box s!"loose plank {k}" ⟨45+2*k.toFloat,0,-0.15⟩ ⟨2,4,0.3⟩ with breaks := some 0.5}
def backHill (spring : Float := 16) : Blockout where
  runner := runner
  floor := -3
  solids := ([box "porch" ⟨-6,0,-2⟩ ⟨12,4,4⟩,{name := "back hill", shape := .ground 1 45 4 fun x _ => wave x 2 30 7, at_ := ⟨0,-2,0⟩},
    snail "snail 3" 33,{(snail "snail 4" 37) with drive := .path #[{},⟨-3,0,0⟩] 4},box "ditch" ⟨48,0,-1.7⟩ ⟨8,4,1⟩,
    box "plain" ⟨57,0,-1⟩ ⟨10,4,2⟩,{box "spring" ⟨61,0,0.15⟩ ⟨2,4,0.3⟩ with launch := spring},box "pipe ledge" ⟨68,0,1.5⟩ ⟨12,4,9⟩,
    {name := "clover", shape := .ball 0.3, at_ := ⟨64,0,6.8⟩, kind := .item}] ++ (List.range 4).map loose).toArray
def back (spring : Float := 16) : Trail where
  level := backHill spring
  start := ⟨-4,0,0⟩
  marks := [⟨31,0,0⟩,⟨42.5,0,0⟩,⟨54,0,0⟩]
  finish := ⟨⟨69,0,7⟩,⟨6,4,3⟩⟩

/-! ## Coin cellar -/

/-- The pipe on the last ledge of the back hill leads to a cellar. A bridge breaks half a second after the first step,
a switch opens the gate and a leaf absorbs one touch of the thorns. -/
def coin (k : Nat) : Solid := {name := s!"coin {k}", shape := .ball 0.3, at_ := ⟨12+2*k.toFloat,30,0.8⟩, kind := .item}
def plank (k : Nat) : Solid := {box s!"plank {k}" ⟨10+2*k.toFloat,30,-0.25⟩ ⟨2,4,0.5⟩ with breaks := some 0.5}
def thorn (k : Nat) : Solid :=
  {name := s!"thorn {k}", shape := .ball 0.4, at_ := ⟨27+1.6*k.toFloat,30,3.2⟩, drive := .path #[{},⟨0,0,-2.8⟩] 1.6, hurts := true}
def leafItem : Solid := {name := "leaf", shape := .ball 0.3, at_ := ⟨25,30,0.8⟩, kind := .item 1}
/-- Without `switch` the switch hangs out of reach. -/
def cellar (leaf switch : Bool := true) : Blockout where
  runner := runner
  floor := -2
  solids := ([box "ledge" ⟨0,0,-0.5⟩ ⟨8,4,1⟩,{box "pipe" ⟨2,0,0.5⟩ ⟨1,4,1⟩ with kind := .warp ⟨6,30,0.2⟩},
    box "entry" ⟨6,30,-0.5⟩ ⟨6,4,1⟩,box "hall" ⟨30,30,-1.5⟩ ⟨26,4,3⟩,
    {box "gate" ⟨24,30,2.5⟩ ⟨1,4,5⟩ with needs := ["switch"]},
    {name := "switch", shape := .cylinder 0.4 0.3, at_ := ⟨21,30,if switch then 0.2 else 9⟩, kind := .item}] ++
    (List.range 4).map plank ++ (List.range 3).map coin ++ (List.range 5).map thorn ++
    if leaf then [leafItem] else []).toArray
def coins : List String := (List.range 3).map fun k => s!"coin {k}"
def dive (leaf switch : Bool := true) : Trail where
  level := cellar leaf switch
  start := ⟨-2,0,0⟩
  marks := [⟨1.5,0,0⟩,⟨12,30,0⟩,⟨14,30,0⟩,⟨16,30,0⟩,⟨21,30,0⟩,⟨25,30,0⟩]
  near := 0.9
  finish := ⟨⟨39,30,1⟩,⟨4,4,3⟩⟩
  takes := coins
/-! ## Flow of play. The times and the strain are estimates of the designer. -/

def flow : Flow := {beats := [
  {name := "Empty hut", seconds := 5, role := .story,
    story := "The hut is empty. Snail tracks lead over the hills, so its owner left with the coins.",
    art := ["hut","open door","snail tracks"]},
  {name := "Two round hills", seconds := 12, role := .teach, skill := "run on slopes", strain := 1,
    art := ["hills","grass","steps"]},
  {name := "Snails", seconds := 8, role := .teach, skill := "stomp", strain := 4,
    art := ["snail","stomp sound"]},
  {name := "Spring and cliff", seconds := 8, role := .teach, skill := "spring", strain := 3, reward := "a clover",
    art := ["spring","cliff","boing","clover"]},
  {name := "Ice patch", seconds := 5, role := .teach, skill := "slide on ice", strain := 1,
    art := ["ice","slide sound"]},
  {name := "Icy slide", seconds := 6, role := .test, skill := "slide on ice", strain := 4,
    art := ["ice slope","slide sound"]},
  {name := "Skiff over the ditch", seconds := 12, role := .teach, skill := "ferry", strain := 2,
    art := ["skiff","ditch"]},
  {name := "Spike pit with a ferry", seconds := 20, role := .test, skill := "ferry", strain := 7, reward := "the goal",
    art := ["spikes","ferry","goal flag"]},
  {name := "Goal porch", seconds := 10, role := .rest,
    story := "The snail tracks go on behind the goal.",
    art := ["bench","snail tracks"]},
  {name := "Steep back hill", seconds := 9, role := .test, skill := "run on slopes", strain := 2,
    art := ["steep hill","grass"]},
  {name := "Two snails that cross", seconds := 8, role := .test, skill := "stomp", strain := 5,
    art := ["snail","stomp sound"]},
  {name := "Planks over a ditch", seconds := 7, role := .teach, skill := "breaking planks", strain := 2,
    art := ["planks","crack sound"]},
  {name := "Spring to the pipe", seconds := 8, role := .test, skill := "spring", strain := 3, reward := "a clover",
    art := ["spring","pipe","clover"]},
  {name := "Coin cellar", seconds := 25, role := .test, skill := "breaking planks", strain := 4, reward := "three coins",
    art := ["pipe","coins","planks","thorns"]}]}

/-- Times and falls of the search and of bots that play each part alone. -/
def measures : List Flow.Measure :=
  let part (t : Trail) (k : Nat) (beat : String) := (t.between k (k+1)).measure beat hunt
  [part (trail) 0 "Two round hills",part (trail) 1 "Snails",part (trail) 2 "Spring and cliff",part (trail) 3 "Ice patch",
    part (trail) 4 "Icy slide",part (trail) 5 "Skiff over the ditch",part (trail) 6 "Spike pit with a ferry",
    part (back) 0 "Steep back hill",part (back) 1 "Two snails that cross",part (back) 2 "Planks over a ditch",
    part (back) 3 "Spring to the pipe",(dive).measure "Coin cellar" hunt]

def brief : List (Brief Nat) := [
  ⟨1,"Course solids",[``hollow],[
    .sample "The solids are valid" ((hollow).issues == [] && (backHill).issues == []),
    .sample "The player can walk over both hills" (steepest < runner.slope)]⟩,
  ⟨2,"Snails, spring, slide and ferry",[``snail,``patch,``slide,``skiff,``ferry,``loose,``spikes],[
    .sample "The floors of both ditches lie above the height of a fall" (-3.4 > pit && -1.2 > (backHill).floor),
    .sample "The cliff is too high for a jump and low enough for the spring"
      (runner.jump*runner.jump/36 < 6 && 6 < 16.0*16/36),
    .review "Play the slide in the engine. Check that the player keeps control before the pit."]⟩,
  ⟨3,"Player body",[``runner],[
    .sample "A jump clears a snail" (1 < runner.jump*runner.jump/36),
    .review "Measure speed and jump height in the engine. Then correct the numbers and repeat the checks."]⟩,
  ⟨4,"Complete run",[``trail,``back,``hunt],[
    .sample "The search finds a run over the back hill, and a hill without its spring stops it" ((best (back)).isSome && (best (back 0)).isNone),
    .sample "A run without a hit takes less than thirty seconds" ((best (trail)).any (· < 30)),
    .sample "Nobody gets onto the cliff without the spring" ((trail 0).barred {low := ⟨-32,0,-5⟩, high := ⟨84,0,17⟩, cell := 0.75, drop := 6}),
    .sample "Nobody crosses the pit without the ferry" ((trail 16 false).barred {low := ⟨-32,0,-5⟩, high := ⟨goalAt+8,0,24⟩, cell := 0.75, drop := 6})]⟩,
  ⟨5,"Start and landing",[``trail],[
    .sample "The start and the top of the cliff are safe" ([⟨2,0,0.2⟩,⟨84,0,6⟩,⟨94.5,0,6⟩,⟨116.4,0,-2.2⟩,⟨131,0,-2.2⟩].all ((hollow).keeps · 7)),
    .sample "Without the dock a player slides from the last mark into the pit"
      (!(hollow 16 true false).keeps ⟨113,0,-1.2⟩ 7)]⟩,
  ⟨6,"New players",[``novices],[
    .sample "At least half of the bots in eight races finish within a minute" (40 ≤ finishers),
    .sample "The spikes lie below the height of a fall" (spikes.at_.z + 0.5 < pit),
    .review "Compare the places of the falls with a test of new players."]⟩,
  ⟨7,"Coin cellar",[``cellar,``dive,``thorn],[
    .sample "The solids of the cellar are valid" ((cellar).issues == []),
    .sample "A player takes all coins and leaves in ten seconds" ((best (dive)).any (· < 10)),
    .sample "The leaf saves time at the thorns"
      (match best (dive),best (dive false) with | some a,some b => a + 0.5 < b | _,_ => false),
    .sample "Nobody passes the shut gate" (({(dive) with start := ⟨5,30,0.2⟩}.shut ["gate"]).barred {low := ⟨-12,30,-3⟩, high := ⟨26,30,9⟩, cell := 0.5}),
    .sample "A plank breaks under a player who waits" (!(cellar).keeps ⟨12,30,0⟩ 3)]⟩,
  ⟨8,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" (flow.clashes measures == []),
    .review "Play the whole map with a new player. Record the time, the strain and the next wish at each beat."]⟩]

/-! ## Aims. No person has played this map yet, so no aim is confirmed. -/

/-- The version of the values that a play test depends on. -/
def version : String := Brief.version (trail,back,dive)
/-- The result was known first. -/
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Enjoys the speed on the hills.",[
    .limit "The player can walk over both hills" (.derived [``hills,``runner] "A slope that slides back stops the course.")],[]⟩,
  ⟨2,"Understands each thing at first sight.",[
    .limit "The floors of both ditches lie above the height of a fall" (.derived [``skiff,``loose] "A mistake in a lesson must cost nothing."),
    .limit "The cliff is too high for a jump and low enough for the spring" (.derived [``runner] "The cliff must need the spring.")],[]⟩,
  ⟨3,"Trusts the jump after a few tries.",[
    .limit "A jump clears a snail" (.derived [``snail,``runner] "A snail must not close the way.")],[]⟩,
  ⟨4,"Wants to try again for a faster run.",[
    .limit "The search finds a run over the back hill, and a hill without its spring stops it" (.derived [``back] "The second spring must be needed."),
    .limit "Nobody gets onto the cliff without the spring" (.derived [``trail] "The spring must be needed."),
    .limit "Nobody crosses the pit without the ferry" (.derived [``trail] "The ferry must be needed.")],[]⟩,
  ⟨5,"Gets a fair second try.",[
    .limit "The start and the top of the cliff are safe" (.derived [``trail] "A hit at the return is not the fault of the player.")],[]⟩,
  ⟨6,"Falls a few times and still finishes.",[
    .limit "At least half of the bots in eight races finish within a minute" fit],[]⟩,
  ⟨7,"Feels clever about a secret place.",[
    .limit "Nobody passes the shut gate" (.derived [``cellar] "The switch must be needed."),
    .limit "The leaf saves time at the thorns" (.derived [``dive] "A reward must help."),
    .limit "A player takes all coins and leaves in ten seconds" fit],[]⟩,
  ⟨8,"Always knows a next wish and gets a rest after each peak.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 8) rows
  guardBriefSamples rows ``brief (tries := 200)
    (tools := [``hunt,``best,``novices,``steepest,``measures])
  guardBriefMap rows (Brief.MapTopic.blockout ++ Brief.MapTopic.direction) [("Flow of play",[8]),("Solids",[1,7]),("Moving solids",[2]),("Player body",[3]),
    ("Complete run",[4]),("Checkpoints",[5]),("Crowd and hard places",[6])]
  guardBriefFlow aims 8 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 8)
end GamelibTest.SlopeHollow
