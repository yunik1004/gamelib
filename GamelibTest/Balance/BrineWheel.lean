import Gamelib.Interaction.ControlMode
import Gamelib.Interaction.Menu
import Gamelib.Presentation.Puppet.Track
import Gamelib.Simulation.Belts
import Gamelib.Simulation.Expansion
import Gamelib.Simulation.Undo
import Gamelib.Space.AreaMap
import Gamelib.Space.Deposits
import Gamelib.Space.Zoom.Projection
import Gamelib.Tactic.Brief.Factories
import Gamelib.Tactic.Brief.Probe
import Gamelib.Time.VoiceStealing.Playback
import Gamelib.Verification.Balance.Audit
import Gamelib.Verification.Balance.Plans
import Gamelib.Verification.Balance.Stages
import Gamelib.Verification.Production

/-!
# Brine Wheel | A factory in a salt marsh

The player digs clay, reed and brine, moves them on belts and builds pages, surveys and lanterns. The goal is a lighthouse with sixty beacons. Ten ticks are a second.

The simulated players follow a list of blocks and are not people.
-/
set_option maxRecDepth 4000

namespace GamelibTest.BrineWheel
open Gamelib Gamelib.DesignDoc Gamelib.Lab
open Gamelib.Placement (Cell)

/-! ## Items and recipes -/

def itemNames : List String := ["none","clay","reed","brine","peat","brick","cord","salt","bittern","moss","tile","lantern","page","survey","amber","lens","beacon"]
def recipes : RecipeBook := #[
  ⟨"dig clay",[],[(1,1)],20,10⟩,⟨"cut reed",[],[(2,1)],20,10⟩,⟨"lift brine",[],[(3,1)],20,10⟩,⟨"dig peat",[],[(4,1)],20,0⟩,⟨"dig amber",[],[(14,1)],40,20⟩,
  ⟨"brick",[(1,2)],[(5,1)],20,30⟩,⟨"cord",[(2,1)],[(6,2)],10,10⟩,⟨"salt",[(3,3)],[(7,1),(8,1)],30,20⟩,⟨"moss",[(9,2),(8,1)],[(9,3)],40,10⟩,⟨"tile",[(5,1),(7,1)],[(10,1)],40,30⟩,
  ⟨"lantern",[(10,1),(9,1),(6,2)],[(11,1)],60,20⟩,⟨"page",[(5,1),(6,2)],[(12,1)],40,20⟩,⟨"survey",[(10,1),(6,1)],[(13,1)],60,20⟩,⟨"lens",[(14,2),(4,1)],[(15,1)],50,30⟩,
  ⟨"beacon",[(11,1),(15,1)],[(16,1)],100,20⟩,⟨"reed brick",[(1,1),(2,1)],[(5,1)],40,30⟩,⟨"spill",[(8,1)],[],10,0⟩]
def ends : List Nat := [12,13,16]
/-- Machines for a goal in items a second. Ten ticks are a second, and spilling uses the bittern that is left. -/
def machines? (goal : Nat) (rate : Rat) : Option (List (Nat × Rat)) := recipes.machinesFor? 10 (recipes.chain [goal] (known := if goal == 12 then [] else [16])) [(goal,rate)]

/-! ## Orders and layouts -/

abbrev Piece := Placement.Piece Belts.Part
/-- One action of the player: drag a belt through corners, or put one part. -/
inductive Stroke where
  | drag (corners : List Cell) (last : Nat) (pace : Nat := 5)
  | put (tool : Nat) (p : Piece)
  deriving Inhabited
def Stroke.pieces : Stroke → List Piece | .put _ p => [p] | .drag c last pace => Belts.drag c last (.belt pace)
def drag (c : List Cell) (last : Nat) : Stroke := .drag c last
/-- The belt of the start. -/
def conveyor : Belts.Part := .belt 5
def split (c : Cell) (dir : Nat) : Stroke := .put 1 ⟨.splitter 5,c,dir⟩
def cross (c : Cell) (north : Bool) : Stroke := .put 2 ⟨.bridge 5 north,c,0⟩
/-- A machine of two by two cells. Each output has an item, a cell of the machine and a side. -/
def make (r : Nat) (c : Cell) (outs : List (Nat × Cell × Nat)) : Stroke := .put (10+r) ⟨.block s!"{r}" (.machine r) 2 2 (outs.map fun (k,x,h) => (x,h,some k)),c,0⟩
def hub (wants : List Nat) (c : Cell) : Stroke := .put 3 ⟨.block "hub" (.hub (some wants)) 2 2,c,0⟩
def burner (c : Cell) : Stroke := .put 4 ⟨.block "burner" (.burner 4 100 60) 2 2,c,0⟩
/-- The ground of an order: ore patches and the free room. -/
structure Site where
  name : String
  ore : List (Nat × Cell → Bool)
  room : Nat × Nat
  strokes : List Stroke
  deriving Inhabited
def Site.pieces (s : Site) : List Piece := s.strokes.flatMap (·.pieces)
def Site.net (s : Site) : Belts := .ofLayout recipes 17 s.pieces
/-- A machine without an input is a digger. It must stand on its ore. -/
def Site.rules (s : Site) : Placement.Rules Belts.Part Belts.Slot := Belts.rules (Placement.within s.room.1 s.room.2 (0,0)) fun p c => p.lanes.all fun
  | .machine r => let x := recipes.recipe r; !x.takes.isEmpty || x.gives.all fun g => s.ore.any (· (g.1,c))
  | _ => true
def ore (k : Nat) (w h : Nat) (c : Cell) : Nat × Cell → Bool := fun (i,x) => i == k && Placement.within w h c x
/-- The exact number of items of a kind for each second in the long run. -/
def Site.rate? (s : Site) (item : Nat) : Option Rat := (s.net.rate? item).map (10*·)
def Site.size (s : Site) (kinds : List String) : Nat := s.pieces.countP fun p => kinds.contains p.kind.kind
def Site.machines (s : Site) : Nat := s.pieces.countP fun p => p.kind.lanes.any (· matches .machine _)

def clayLine : List Stroke := [make 0 (0,0) [(1,(1,0),0)],make 0 (0,2) [(1,(1,0),0)],drag [(2,0),(2,2),(3,2)] 0,make 5 (4,2) [(5,(1,0),0)]]
def reedLine : List Stroke := [make 1 (0,6) [(2,(1,0),0)],drag [(2,6),(3,6)] 0,make 6 (4,6) [(6,(1,0),0)]]
def marshOre : List (Nat × Cell → Bool) := [ore 1 3 5 (0,0),ore 2 3 4 (0,5)]
def bricks : Site := ⟨"Bricks",marshOre,(12,10),clayLine ++ [drag [(6,2),(7,2)] 0,hub [5] (8,2)]⟩
/-- Two benches between a line of bricks and a line of cords. -/
def pagesWide : Site := ⟨"Pages",marshOre,(20,10),clayLine ++ reedLine ++ [drag [(6,2),(7,2)] 0,split (8,2) 0,make 11 (8,3) [(12,(1,1),0)],drag [(9,2),(12,2)] 1,make 11 (12,3) [(12,(1,1),0)],
  drag [(6,6),(7,6)] 0,split (8,6) 0,drag [(8,5)] 3,drag [(9,6)] 0,cross (10,6) false,drag [(11,6),(12,6),(12,5)] 3,drag [(10,4),(10,5)] 1,drag [(10,7),(15,7)] 0,drag [(14,4),(14,6),(15,6)] 0,hub [12] (16,6)]⟩
/-- The kiln stands between the two benches. -/
def pagesTight : Site := {pagesWide with strokes := clayLine ++ reedLine ++ [split (6,2) 0,make 11 (6,0) [(12,(1,0),0)],make 11 (6,3) [(12,(1,1),1)],drag [(6,6),(8,6)] 3,cross (8,5) true,drag [(8,4)] 3,split (8,3) 3,drag [(8,2),(8,1)] 2,
  drag [(8,0),(9,0)] 0,drag [(7,5)] 0,drag [(9,5),(10,5),(10,2)] 3,hub [12] (10,0)]}
/-- A first try: one bench. -/
def pagesNaive : Site := {pagesWide with strokes := clayLine ++ reedLine ++ [drag [(6,2),(8,2)] 1,make 11 (8,3) [(12,(1,0),0)],drag [(6,6),(8,6),(8,5)] 3,drag [(10,3),(11,3)] 0,hub [12] (12,3)]}
/-- Bricks and cords on one belt. -/
def pagesMixed : Site := {pagesWide with strokes := clayLine ++ reedLine ++ [drag [(6,2),(8,2)] 0,drag [(6,6),(7,6),(7,3)] 3,drag [(9,2)] 0,make 11 (10,2) [(12,(1,0),0)],drag [(12,2),(13,2)] 0,hub [12] (14,2)]}
def surveyLine (drain : Bool) : List Stroke := [make 0 (0,0) [(1,(1,0),0)],drag [(2,0),(3,0)] 0,make 5 (4,0) [(5,(1,0),0)],drag [(6,0),(7,0)] 0,make 9 (8,0) [(10,(1,0),0)],
  make 2 (0,3) [(3,(1,0),0)],drag [(2,3),(3,3)] 0,make 7 (4,3) [(7,(1,0),0),(8,(0,1),1)],drag [(6,3),(8,3),(8,2)] 3] ++ (if drain then [make 16 (4,5) []] else [drag [(4,5),(4,6)] 0,hub [] (5,6)]) ++
  [make 1 (0,7) [(2,(1,0),0)],drag [(2,7),(3,7),(3,8),(6,8)] 0,make 6 (7,7) [(6,(1,0),0)],drag [(9,7),(12,7),(12,2)] 3,drag [(10,0),(11,0)] 0,make 12 (12,0) [(13,(1,0),0)],drag [(14,0)] 0,hub [13] (15,0)]
def surveys : Site := ⟨"Surveys",[ore 1 3 2 (0,0),ore 3 3 3 (0,3),ore 2 3 3 (0,7)],(20,10),surveyLine true⟩
/-- A draft without a drain. The pan fills with bittern and stops. -/
def surveysBlocked : Site := {surveys with strokes := surveyLine false}
def orders : List (Site × Nat × Rat) := [(bricks,5,1/2),(pagesWide,12,1/2),(surveys,13,1/6)]

/-- A layout for the order of bricks that a search finds: diggers, kiln and hub, then the belts. -/
def bricksFound (spots : List Cell) : Option (List Piece) := Belts.design? bricks.rules conveyor ([make 5 (0,0) [(5,(1,0),0)],hub [5] (0,0)].flatMap (·.pieces) |>.map (·.kind))
  [(0,some 1,2),(1,some 1,2),(2,some 5,3)] spots ((clayLine.take 2).flatMap (·.pieces))
/-- Two sets of spots, so that the kiln stands at two places. -/
def spotSets : List (List Cell) := [[(4,1),(9,1)],[(5,6),(9,6)]]

/-- One splitter with two ways to two hubs. The second hub takes nothing if `shut`. -/
def fork (shut : Bool) : Site := ⟨"Fork",[ore 1 2 2 (0,0)],(9,9),[make 0 (0,0) [(1,(1,0),0)],drag [(2,0),(3,0)] 0,split (4,0) 0,hub [1] (5,0),drag [(4,1),(4,3)] 1,hub (if shut then [] else [1]) (4,4)]⟩
/-- Clay at the first and at the second hub. -/
def forked (shut : Bool) (ticks : Nat := 4000) : Nat × Nat := let s := fork shut; let x := (s.net.run s.net.begin_ ticks).2
  let at_ (p : Nat) : Nat := x.home.getD (Belts.nodeOf s.pieces p*17+1) 0; (at_ 4,at_ 8)
/-- A long belt with twelve diggers at its start. -/
def packed (pace : Nat) : Site := ⟨"belt",[ore 1 99 9 (0,0)],(99,9),(List.range 12).map (fun (i : Nat) => make 0 (2*i,0) [(1,(0,1),1)]) ++ [.drag [(0,2),(25,2)] 0 pace,hub [1] (26,2)]⟩

/-! ## Power -/

/-- One peat digger feeds three burners. The digger runs on a hand wheel, so it needs no power. With `hungry` it is a draft that uses power. -/
def plant (hungry : Bool := false) : Belts := .ofLayout (if hungry then recipes.modify 3 ({· with power := 10}) else recipes) 17 ([make 3 (0,0) [(4,(1,0),0)],split (2,0) 0,drag [(3,0)] 0,split (4,0) 0,drag [(5,0),(6,0)] 1,
  burner (2,1),burner (4,1),burner (6,1)].flatMap (·.pieces))
def usualLoad : Nat := 150
def surge (t : Nat) : Nat := if 600 ≤ t && t < 1800 then 500 else usualLoad
/-- The least power in thousandths during the last thousand of 5000 ticks. -/
def lastPower (b : Belts) (load : Nat → Nat) : Nat := let start := (List.range b.nodes.size).filterMap fun i => if (b.node i).work matches .burner .. then some (i,4,3) else none
  (b.run (b.run (b.begin_ start) 4000 load).1 1000 fun t => load (4000+t)).2.power
def pagePoles : List Cell := [(3,4),(11,5)]
/-- Machines without power. A pole serves machines whose cells are at most `reach` cells away. Two poles join within `wire` cells. -/
def dark (s : Site) (poles : List Cell) (reach : Nat := 4) (wire : Nat := 9) : List Nat := s.rules.unserved s.pieces poles reach wire fun p => p.lanes.any fun | .machine r => 0 < (recipes.recipe r).power | _ => false

/-! ## Research and growth: one economy. A tick is five seconds, and stocks count sixtieths of an item. -/

/-- The recipes of the start are digging, bricks, cords and pages. -/
def atStart : List Nat := [0,1,2,3,5,6,11]
structure Tech where
  name : String
  needs : List String
  price : List (Nat × Nat)
  opens : List Nat := []
  deriving Repr, Inhabited
def techs : List Tech := [⟨"Fast belts",[],[(12,40)],[]⟩,⟨"Salt pans",[],[(12,100)],[7,16]⟩,⟨"Glazing",["Salt pans"],[(12,180)],[9,12,15]⟩,⟨"Rails",["Fast belts"],[(12,240)],[4]⟩,⟨"Moss troughs",["Glazing"],[(12,200),(13,80)],[8,10]⟩,
  ⟨"Lenses",["Rails","Glazing"],[(13,240)],[13]⟩,⟨"Beacons",["Moss troughs","Lenses"],[(13,160),(11,80)],[14]⟩]
/-- Sixty beacons end the game. -/
def lastOrder : Tech := ⟨"Lighthouse",["Beacons"],[(16,60)],[]⟩
def byHand : Nat := 12
def buildTicks : Nat := 6
/-- Finished blocks of machines: a name, items a minute in and out, a price and a tech. Items 17 to 19 are clay, reed and brine in the home patches. -/
def blocks : List (String × List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat) × List String) := [("brick block",[(17,60)],[(5,30)],[(5,20),(6,10)],[]),("cord block",[(18,30)],[(6,60)],[(5,15),(6,10)],[]),
  ("page block",[(5,15),(6,30)],[(12,15)],[(5,40),(6,40)],[]),("survey block",[(5,10),(6,10),(19,30)],[(13,10)],[(5,80),(6,60)],["Glazing"]),("lantern block",[(5,10),(6,20),(19,30)],[(11,10)],[(5,120),(6,100)],["Moss troughs"]),
  ("beacon block",[(11,4)],[(16,4)],[(5,200),(6,160)],["Beacons"])]
def patch : Nat := 12000
def economy (techs : List Tech := techs) : Expansion :=
  let number (n : String) : Nat × Nat := (blocks.length+(techs ++ [lastOrder]).findIdx (·.name == n),1)
  let times (f : Nat) (l : List (Nat × Nat)) : List (Nat × Nat) := l.map fun (k,q) => (k,f*q)
  let built : List Expansion.Offer := blocks.map fun (n,a,b,p,t) => {name := n,takes := times 5 a,gives := times 5 b,price := fun _ => times 60 p,needs := t.map number,busy := buildTicks}
  let learned : List Expansion.Offer := (techs ++ [lastOrder]).map fun t => {name := t.name,price := fun _ => times 60 t.price,needs := t.needs.map number,most := some 1}
  {items := itemNames ++ ["clay patch","reed patch","brine patch"],start := [17,18,19].map (·,60*patch),hand := [5,6].map (·,5*byHand),offers := (built ++ learned).toArray}
def game : Expansion := economy
def finalTick : Nat := 2880
/-- The player follows a list of blocks and buys the techs in their order. -/
def player (plan : List Nat) : Expansion.Rule game := .first [.follow plan (· < 6),.follow ((List.range 8).map (·+6)) (6 ≤ ·)]
def won (s : Expansion.Now game) : Bool := 0 < s.units 13
def play (plan : List Nat) : Expansion.Now game := game.run (player plan) finalTick won
/-- The second of the end. -/
def finish? (s : Expansion.Now game) : Option Nat := if won s then some (5*s.now) else none
def finish (s : Expansion.Now game) : Nat := (finish? s).getD 14400
/-- Seconds between two news. A block is news when it stands, and a tech when it is bought. -/
def gaps (s : Expansion.Now game) : List Nat := let l := (0 :: s.log.map fun (t,i) => 5*(t+(game.offer i).busy)).mergeSort; (l.zip l.tail).map fun (a,b) => b-a
/-- The second of the first purchase of a block or a tech. -/
def at_ (s : Expansion.Now game) (name : String) : Nat := (s.when? (game.offers.toList.findIdx (·.name == name))).getD finalTick*5
def steady : List Nat := [0,1,0,0,2,1,2,0,2,0,3,3,1,0,3,4,4,5,5]
def miser : List Nat := [0,1,2,3,4,5]
def greedy : List Nat := [0,0,0,0,1,1,0,0,2,2,2,1,3,3,3,4,4,4,5,5,5]
def space : PlanSpace Nat := {choices := #[0,1,2,3,4,5],least := 6,most := 26}
/-- The end of the best plan of a short search. -/
def searched (rounds : Nat := 12) : Rat := (space.climb (fun p => (finish (play p) : Rat)) rounds 8 steady (.ofSeed 0)).2
/-- The second at which a home patch is empty if the factory stays as it is at the end. -/
def empties (plan : List Nat) (item : Nat) : Nat := 100*((game.curve (player plan) item 20 288).findIdx (· < 300)+1)

/-! ## Marsh: ore, sectors and transport -/

/-- Four starter ores near the start, amber in the next ring, and far patches that get richer with the distance. -/
def marsh : Deposit.Land Nat where
  width := 320
  height := 320
  home := (160,160)
  gap := 4
  clear := 10
  rules := [1,2,3,4].map (fun k => ({kind := k,near := 14,far := 48,width := 16,height := 16,amount := fun _ => patch} : Deposit.Rule Nat)) ++ [{kind := 14,near := 60,far := 120,width := 16,height := 16,amount := fun d => patch*d/30}] ++
    [1,2,3,4,14].map fun k => ({kind := k,count := 5,near := 70,far := 300,width := 16,height := 16,amount := fun d => patch*d/30} : Deposit.Rule Nat)
/-- A draft that puts all ores anywhere. -/
def wild : Deposit.Land Nat := {marsh with rules := [1,2,3,4,14].map fun k => ({kind := k,count := 6,far := 300,width := 16,height := 16,amount := fun _ => patch} : Deposit.Rule Nat)}
def fresh : Nat := 730000
/-- Marshes out of 200 with the starter ores and the amber at the places that the marsh promises. -/
def goodMaps (m : Deposit.Land Nat) (runs : Nat := 200) : Nat := (List.range runs).countP fun k => (m.make? (fresh+k)).any fun l => ({marsh with gap := 0,clear := 0,rules := marsh.rules.take 5} : Deposit.Land Nat).faults l == []
/-- Sectors open with a tech. A causeway joins them. -/
def map : AreaMap String String where
  places := ["home","east mud","north reeds","amber shoal","rock"]
  doors := AreaMap.both "home" "east mud" ["Fast belts"] ++ AreaMap.both "home" "north reeds" ["Fast belts"] ++ AreaMap.both "east mud" "amber shoal" ["Rails"] ++ AreaMap.both "amber shoal" "rock" ["Beacons"]
  finds := [⟨"amber shoal","amber line",["Lenses"],[]⟩,⟨"rock","light",["Beacons"],[]⟩] ++ techs.map fun t => ⟨"home",t.name,t.needs ++ (if t.name == "Beacons" then ["amber line"] else []),[]⟩
/-- Cost in bricks of a way for `flow` items a minute over `far` cells during one hour. The drones also use power. -/
def ways : List (String × (Nat → Nat → Nat)) := [("belt",fun f d => (f+119)/120*d),("rail",fun f d => 240+d/4+40*((f*d+59999)/60000)),("drone",fun f d => 60+(f*d+49)/50)]
def trips : List (Nat × Nat) := [(20,60),(20,200),(120,60),(120,600),(600,60),(600,600)]
def worthOf (w : String × (Nat → Nat → Nat)) (t : Nat × Nat) : Rat := -(w.2 t.1 t.2 : Nat)
/-- The least distance from which on a rail costs no more than belts. -/
def even_ (flow : Nat) : Option Nat := (List.range 1000).find? fun d => 0 < d && (ways.getD 1 default).2 flow d ≤ (ways.getD 0 default).2 flow d
/-- Bricks that open a sector, bricks a minute that its patch adds, and the minutes until the price is back. -/
def sectors : List (String × Nat × Nat) := [("east mud",300,60),("north reeds",200,40),("amber shoal",600,40)]
def payback (s : String × Nat × Nat) : Rat := (s.2.1 : Rat)/s.2.2

/-! ## Choices -/

/-- What one brick costs if clay, reed, power or room is scarce: weights for clay, reed, energy and time. -/
def needsOf : List (String × Rat × Rat × Rat × Rat) := [("scarce clay",5,1,0,1/100),("scarce reed",1,5,0,1/100),("scarce power",1,1,1/100,0),("scarce room",1,1,0,1/5)]
def brickWorth (r : Nat) (n : String × Rat × Rat × Rat × Rat) : Rat := let c := recipes.recipe r; let (_,a,b,e,t) := n; -(a*Exchange.amount c.takes 1+b*Exchange.amount c.takes 2+e*(c.power*c.ticks : Nat)+t*c.ticks)
/-- Belts with their ticks for a cell and their price for ten cells. -/
def belts : List (Nat × Nat) := [(5,10),(2,30)]
/-- Price of a line of ten cells that carries `flow` items a second. -/
def beltWorth (b : Nat × Nat) (flow : Nat) : Rat := -(((flow*b.1+9)/10*b.2 : Nat) : Rat)

/-! ## Hands: strokes, blueprint, undo and refund -/

/-- Inputs for a layout: two for each drag and one for each corner in between, one for a part, one for each change of the tool and one for each turn or further output. -/
def inputs (l : List Stroke) : Nat := (l.foldl (fun (n,last) s => let (tool,k) := match s with | .drag c .. => (0,max 2 c.length) | .put t p => (t,1+p.turn+((p.kind.form.ports.filter (·.gives)).length-1)); (n+k+if some tool == last then 0 else 1,some tool)) (0,(none : Option Nat))).1
/-- Copy, drag over the block, paste. -/
def blueprint : Nat := 4
/-- Build a bench for bricks and take it away again. -/
def refund (back : Nat) : List (Exchange String) := [⟨[("brick",40)],[("bench",1)]⟩,⟨[("bench",1)],[("brick",back)]⟩]
def safe (back : Nat) : Bool := match Exchange.audit (refund back) (fun k => if k == "brick" then 100 else 0) 200 with | .bounded up => up "brick" ≤ 100 | _ => false
def undone (limit : Nat) : Bool := let l := pagesWide.strokes; let h := (List.range l.length).foldl (fun u i => u.record (l.take (i+1)).length) (Undo.start limit 0); ((List.range l.length).foldlM (fun (u : Undo Nat) _ => u.undo?) h).any fun u => u.current == 0
/-- Without any item the player digs by hand and makes the first digger. -/
def handBook : List (Exchange Nat) := [⟨[],[(1,1)]⟩,⟨[],[(2,1)]⟩,⟨[(1,2)],[(5,1)]⟩,⟨[(2,1)],[(6,2)]⟩,⟨[(5,2),(6,2)],[(0,1)]⟩]
def rescue (book : List (Exchange Nat)) : Bool := match Exchange.plan book (fun _ => 0) [(0,1)] 12 with | .found _ => true | _ => false

/-! ## Screen, controls, picture and sound -/

def act (n : String) : Menu.Entry := {name := n,does := .act n}
def opens (n : String) (p : String) : Menu.Entry := {name := n,does := .go p}
def nav (back : Bool := true) : Menu.Nav where
  roots := ["marsh"]
  pages := [{name := "marsh",closes := false,entries := [act "place"],keys := [(.key "build",opens "build" "build"),(.key "inspect",opens "inspect" "inspect"),(.key "research",opens "research" "research"),(.key "map",opens "map" "map"),
      (.key "turn",act "turn"),(.key "copy",act "copy"),(.key "undo",act "undo"),(.key "remove",act "remove")]},
    {name := "build",columns := 5,entries := ["belt","splitter","bridge","digger","twister","kiln","pan","bench","burner","pole"].map fun n => {name := n,does := .act s!"take {n}" 1}},
    {name := "inspect",entries := [act "change recipe",act "copy recipe"]},{name := "research",entries := techs.map fun t => act t.name,closes := back},{name := "map",entries := [act "go there"],keys := [(.key "research",{name := "research",does := .turn "research"})]}]
def desk : Menu.Pad := [(.up,"W"),(.down,"S"),(.left,"A"),(.right,"D"),(.ok,"Left click"),(.back,"Esc"),(.key "build","B"),(.key "inspect","E"),(.key "research","T"),(.key "map","M"),(.key "turn","R"),(.key "copy","C"),(.key "undo","Z"),(.key "remove","X")]
def pad : Menu.Pad := [(.up,"Up"),(.down,"Down"),(.left,"Left"),(.right,"Right"),(.ok,"A"),(.back,"B"),(.key "build","Y"),(.key "inspect","X"),(.key "research","View"),(.key "map","Menu"),(.key "turn","RB"),(.key "copy","LB"),(.key "undo","L3"),(.key "remove","R3")]
def haltsOf (s : Site) : List Belts.Halt := let n := s.net; (n.halts (n.run n.begin_ 4000).1).map (·.2)

def nearZoom : CameraRig.Zoom := {value := 64}
def farZoom : CameraRig.Zoom := {value := 12}
def boxOf (z : CameraRig.Zoom) (w h : Nat) : Rat × Rat := let b := (⟨z,(0,0)⟩ : CameraRig.Shot).projectBox ⟨0,0,w,h⟩; (b.right-b.left,b.bottom-b.top)
/-- Clips at 60 pictures a second. A tick of the rules is six pictures. -/
def cycleOf (r : Nat) (frames : Nat) : Puppet.Clip String := {name := (recipes.recipe r).name,length := frames,rate := 60,loops := true,tracks := [("arm",[⟨0,0,.soft⟩,⟨frames/2,1,.soft⟩,⟨frames,0,.soft⟩])]}
def clips : List (Nat × Puppet.Clip String) := [(5,cycleOf 5 120),(6,cycleOf 6 60),(7,cycleOf 7 180),(8,cycleOf 8 240),(9,cycleOf 9 240),(10,cycleOf 10 360),(11,cycleOf 11 240),(12,cycleOf 12 360),(13,cycleOf 13 300),(14,cycleOf 14 600)]
/-- Pixels a second of the belt picture at 64 pixels for a cell. -/
def scrolls : List (Nat × Nat) := [(5,128),(2,320)]

/-- A sound of at least one tick. -/
def knock (start ticks : Nat) : Window := ⟨start,start+max 1 ticks,by omega⟩
/-- Task 0 is a warning. Each other task is a machine that knocks once in each cycle. -/
def knocks (machines : Nat) : List (Booking Unit Nat) := (List.range' 1 machines).flatMap (fun m => (List.range 8).map fun c => ⟨(),m,knock ((m*7)%20+c*40) 10⟩) ++ [⟨(),0,knock 95 30⟩,⟨(),0,knock 210 30⟩]
def mixer (guarded : Bool) : VoicePool.Stealing Nat := {limit := 12,score := fun new old => if guarded && old.task == 0 then none else if new.task == 0 || !guarded then some 1 else none}
def warned (guarded : Bool) (machines : Nat := 60) : Bool := (mixer guarded).shortfalls () (knocks machines) (fun v => if v.task == 0 then 30 else 0) == []

/-- Machines and moving items of a factory with this many beacons a minute, if an item travels 60 cells on a belt. -/
def load (perMinute : Nat) : Option (Nat × Nat) := do
  let m ← machines? 16 ((perMinute : Rat)/60)
  let runs := m.map fun ((i,x) : Nat × Rat) => (i,x*10/(recipes.recipe i).ticks)
  return (RecipeBook.whole m,(recipes.items.map (recipes.flow runs)).sum.ceil.toNat*60*5/10)

def shapes : List (Nat × String) := [(1,"lump"),(2,"stalks"),(3,"drop"),(4,"slab"),(5,"block"),(6,"coil"),(7,"cube grains"),(8,"flask"),(9,"tuft"),(10,"square plate"),(11,"lantern"),(12,"sheet"),(13,"folded sheet"),(14,"gem"),(15,"disc"),(16,"tower")]
def style : Menu.Style := {
  colors := [⟨"clay",⟨176,98,62⟩,"clay"⟩,⟨"reed",⟨120,160,70⟩,"reed"⟩,⟨"brine",⟨90,170,200⟩,"brine"⟩,⟨"peat",⟨70,52,44⟩,"peat"⟩,⟨"brick",⟨200,80,60⟩,"brick"⟩,⟨"cord",⟨214,190,130⟩,"cord"⟩,⟨"salt",⟨240,240,245⟩,"salt"⟩,⟨"bittern",⟨190,200,80⟩,"bittern"⟩],
  faces := [⟨"panel",{size := 24},"text of a panel"⟩,⟨"count",{size := 32},"numbers"⟩]}
def pairsOf (l : List String) : List (String × String) := l.zipIdx.flatMap fun (a,i) => (l.drop (i+1)).map (a,·)
def alike (shape : List (Nat × String)) : List (String × String) :=
  let of (n : String) := shape.lookup (itemNames.idxOf n)
  ((style.confused (pairsOf (style.colors.map (·.name))) 25).map fun (a,b,_) => (a,b)).eraseDups.filter fun (a,b) => of a == of b
def monitor : Menu.Device := {name := "monitor",height := 33,distance := 65,arc := 16}
def toggled (m : ControlMode) : Bool := (m.run "pan" [.key ⟨"pan",true⟩,.key ⟨"pan",false⟩]).active

/-! ## After the end: orders without an end -/

/-- Beacons a minute after `n` orders, and the size of the next order. The player adds a beacon block for each order. -/
def capacity (n : Nat) : Nat := 8+4*n
def ask (n : Nat) : Nat := capacity n*min 30 (10+n/10)
def orderMinutes (n : Nat) : Nat := ask n/capacity n

/-! ## First session -/

def flow : Flow := {quiet := 400,push := 700,rise := 3,slack := 5,beats := [
  {name := "Landing",seconds := 30,role := .story,strain := 0,reward := "a hand wheel",story := "The old lighthouse is dark, and a ship waits outside.",art := ["marsh at dawn","dark lighthouse"]},
  {name := "First block",seconds := 90,role := .teach,skill := "digger to kiln",strain := 1,reward := "bricks without hands",art := ["digger","kiln with fire"]},
  {name := "Fast belts",seconds := 360,role := .teach,skill := "two inputs in one bench",strain := 3,reward := "a fast belt",art := ["bench","page"]},
  {name := "Salt pans",seconds := 260,role := .test,skill := "two inputs in one bench",strain := 4,reward := "salt pans",art := ["pan","steam"]},
  {name := "Letter",seconds := 20,role := .rest,strain := 0,reward := "a plan of the marsh",story := "The harbor asks for surveys.",art := ["letter"]},
  {name := "Glazing",seconds := 200,role := .test,skill := "digger to kiln",strain := 4,reward := "tiles and surveys",art := ["glazed tile"]}]}
def measuresOf (s : Expansion.Now game) : List Flow.Measure :=
  let row (n : String) (a b : Nat) : Flow.Measure := {beat := n,usual := some (b-a).toFloat}
  let first := at_ s "brick block"+5*buildTicks
  [row "First block" 0 first,row "Fast belts" first (at_ s "Fast belts"),row "Salt pans" (at_ s "Fast belts") (at_ s "Salt pans"),row "Glazing" (at_ s "Salt pans") (at_ s "Glazing")]
/-- The greatest flow of one item a second in an order. -/
def peakFlow (goal : Nat) (rate : Rat) : Option Rat := (machines? goal rate).map fun m => let runs := m.map fun ((i,x) : Nat × Rat) => (i,x/(recipes.recipe i).ticks*10); (recipes.items.map (recipes.flow runs)).foldl max 0
/-- Salt and moss from 30 brine and two plants. The audit covers each order of the recipes. -/
def loopBound (plants : Nat) : Bool := match Exchange.audit ([7,8].map fun i => (recipes.recipe i).exchange) (fun k => if k == 3 then 30 else if k == 9 then plants else 0) 400 with | .bounded up => up 9 ≤ plants+10 | _ => false

/-- No item is lost or doubled, on each site, after each tick and for each item. -/
theorem kept (s : Site) (now : Belts.Now s.net) (item : Nat) (h : item < s.net.items) :
    (s.net.step now).1.sum item + (s.net.step now).2.used.getD item 0 = now.sum item + (s.net.step now).2.made.getD item 0 := s.net.step_balance now 0 item h

def brief : List (Brief Nat) := [
  ⟨1,"Recipe book",[``recipes,``ends],[
    .sample "Only moss needs a first plant, and each item has a use" (recipes.unmade == [9] && recipes.unused ends == []),
    .sample "Digging and one moss plant lead to every item" ((List.range' 1 16).all (recipes.makeable [9]).contains)]⟩,
  ⟨2,"Exact ratios",[``machines?],[
    .sample "Half a page a second needs whole machines apart from one half twister" ((machines? 12 (1/2)).any fun m => m.lookup 6 == some (1/2) && m.lookup 11 == some 2 && RecipeBook.perfect m == 2),
    .sample "Lanterns use all bittern of their tiles" ((machines? 11 (1/6)).any fun m => m.lookup 16 == some 0)]⟩,
  ⟨3,"Moss and its loop",[``recipes],[
    .sample "One round of moss gives one moss more and uses one bittern" ((recipes.recipe 8).net 9 == 1 && (recipes.recipe 8).net 8 == -1),
    .sample "Moss cannot start without a plant" (!(recipes.makeable []).contains 9),
    .sample "The pan and the trough make a bounded store from 30 brine" (loopBound 2)]⟩,
  ⟨4,"Belts",[``packed,``belts,``conveyor],[
    .sample "The slow belt moves 2 and the fast one 5 items a second" (belts.map (fun (p,_) => (packed p).rate? 1) == [some 2,some 5]),
    .sample "No order needs more than a slow belt for one item" (orders.all fun (_,k,r) => (peakFlow k r).any (· ≤ 2))]⟩,
  ⟨5,"The factory runs as calculated",[``orders],[
    .sample "Each order runs without an end at exactly its rate" (orders.all fun (s,k,r) => s.rate? k == some r)]⟩,
  ⟨6,"Splitters",[``fork,``forked],[
    .sample "A splitter divides evenly up to one item" (let (a,b) := forked false; a ≤ b+1 && b ≤ a+1 && 90 ≤ a),
    .sample "If one way is shut, the other one gets everything apart from the items on belts" (let (a,b) := forked true; b == 0 && 190 ≤ a)]⟩,
  ⟨7,"Belts with two kinds of items",[``pagesMixed,``surveysBlocked],[
    .sample "The search for a deadlock finds none in the reference layouts" ([bricks,pagesWide,pagesTight,surveys].all (·.net.stuck? == some false)),
    .sample "The mixed belt and the pan without a drain stop for ever" ([pagesMixed,surveysBlocked].all (·.net.stuck? == some true)),
    .review "Watch if a new player finds the reason of the first blocked belt alone."]⟩,
  ⟨8,"No item gets lost",[``kept],[
    .sample "Each order opens its books for all 17 items" (orders.all fun (s,_,_) => s.net.items == itemNames.length)]⟩,
  ⟨9,"Bottleneck",[``pagesNaive],[
    .sample "In the first try for pages only the bench holds the factory back" (pagesNaive.net.bottlenecks 12 == [11])]⟩,
  ⟨10,"Placement",[``Site.rules,``Site],[
    .sample "No layout has an overlap, an open end or a digger beside its ore" ([bricks,pagesWide,pagesTight,pagesNaive,pagesMixed,surveys].all fun s => s.rules.faults s.pieces == [] && s.net.unsent == [])]⟩,
  ⟨11,"Power",[``plant,``surge],[
    .sample "Three burners carry the usual load" (lastPower plant (fun _ => usualLoad) == 1000),
    .sample "After two minutes with a load of 500 the power comes back" (lastPower plant surge == 1000)]⟩,
  ⟨12,"Poles",[``pagePoles,``dark],[
    .sample "Two poles reach each machine of the page layout" (dark pagesWide pagePoles == [])]⟩,
  ⟨13,"Research",[``techs,``economy],[
    .sample "Each tech, recipe and item of the tree can be reached" ((economy techs).closed == [] && (List.range recipes.size).all fun r => atStart.contains r || techs.any (·.opens.contains r))]⟩,
  ⟨14,"Time between news",[``techs,``blocks,``steady],[
    .sample "The reference player waits at most seven minutes for a block or a tech" ((gaps (play steady)).all (· ≤ 420)),
    .sample "The reference player ends the game in 30 to 60 minutes" ((finish? (play steady)).any fun t => 1800 ≤ t && t ≤ 3600)]⟩,
  ⟨15,"Growth",[``miser,``greedy,``searched],[
    .sample "A player who saves needs at least twice as long" (2*finish (play steady) ≤ finish (play miser)),
    .sample "Two different plans end within a tenth of the same time" (let (a,b) := (finish (play steady),finish (play greedy)); 10*a ≤ 11*b && 10*b ≤ 11*a),
    .sample "A short search finds a plan that is faster, but not by half" (let b := searched; b < finish (play steady) && finish (play steady) ≤ 2*b)]⟩,
  ⟨16,"Always a way back",[``handBook,``rescue],[
    .sample "Without any item the player can make a digger by hand" (rescue handBook)]⟩,
  ⟨17,"No best answer",[``needsOf,``belts],[
    .sample "Each way to a brick is the best one in some case, and none in each case" (dead [5,15] needsOf brickWorth == [] && dominant [5,15] needsOf brickWorth == []),
    .sample "Each belt is the best one for some flow, and none for each flow" (dead belts [1,2,3,5] beltWorth == [] && dominant belts [1,2,3,5] beltWorth == [])]⟩,
  ⟨18,"Life of the ore",[``marsh,``empties],[
    .sample "Each home patch lasts 20 minutes longer than the way to the next one is shut" (let t := at_ (play steady) "Fast belts"; [17,18,19].all fun k => t+1200 ≤ empties steady k)]⟩,
  ⟨19,"Random marshes",[``marsh],[
    .sample "In 200 of 200 marshes all starter ores are near and amber is in a next sector" (goodMaps marsh == 200),
    .sample "A far patch has at least twice the ore" ((List.range 200).all fun k => ((marsh.make? (fresh+k)).getD []).all fun d => d.steps marsh.home ≤ 48 || 2*patch ≤ d.amount)]⟩,
  ⟨20,"Sectors",[``map,``sectors],[
    .sample "A way leads to the light" (map.walkthrough "home" (·.held.contains "light") 20000 matches .found _),
    .sample "No order of steps leaves the player stuck" (map.softlock "home" (·.held.contains "light") 20000 matches .safe _),
    .sample "Each sector pays back in at most 15 minutes" (sectors.all (payback · ≤ 15))]⟩,
  ⟨21,"Belt, rail or drone",[``ways,``even_],[
    .sample "Each way is the best one for some trip" (dead [0,1,2] trips (fun k t => worthOf (ways.getD k default) t) == [] && dominant [0,1,2] trips (fun k t => worthOf (ways.getD k default) t) == [] && [0,1,2].all fun k => trips.any fun t => rivals [0,1,2] (fun k => worthOf (ways.getD k default) t) == [k]),
    .sample "For 600 items a minute a rail pays from 50 to 80 cells on" ((even_ 600).any fun d => 50 ≤ d && d ≤ 80)]⟩,
  ⟨22,"Orders",[``orders,``Site],[
    .sample "Each order needs only recipes that are open then" ((orders.zip [[],[],["Salt pans","Glazing"]]).all fun ((s,_,_),t) => s.net.recipes.all fun r => atStart.contains r || techs.any fun x => t.contains x.name && x.opens.contains r),
    .sample "Each order fits into its room" (orders.all fun (s,_,_) => (s.rules.faults s.pieces).all (!· matches .outside ..))]⟩,
  ⟨23,"More than one answer",[``pagesTight,``pagesNaive,``spotSets],[
    .sample "Two different layouts fill the order for pages, and the first try fills half" ([pagesWide,pagesTight,pagesNaive].map (·.rate? 12) == [some (1/2),some (1/2),some (1/4)]),
    .sample "The tight layout needs at least a tenth fewer belts" (10*pagesTight.size ["belt","splitter"] ≤ 9*pagesWide.size ["belt","splitter"]),
    .sample "A search finds two more layouts for bricks at the full rate" (let l := spotSets.filterMap bricksFound; l.length == 2 && l.eraseDups.length == 2 && l.all fun p => (Belts.ofLayout recipes 17 p).rate? 5 == some (1/20)),
    .review "Collect layouts of players for each order and compare them."]⟩,
  ⟨24,"Size of the orders",[``orders,``Site.machines],[
    .sample "Each order needs more machines, but at most two and a half times as many" (let l := (orders.map fun (s,_,_) => (s.machines : Rat)) ++ [(RecipeBook.whole ((machines? 11 (1/3)).getD []) : Rat)]; leaps l (5/2) == [] && (l.zip l.tail).all fun (a,b) => a < b)]⟩,
  ⟨25,"First session",[``flow],[
    .sample "Each beat has a time, a role and a strain" (flow.complete),
    .sample "The first block stands after three minutes, and the first tech is done after six" (let r := play steady; at_ r "brick block"+5*buildTicks ≤ 180 && at_ r "Fast belts" ≤ 360)]⟩,
  ⟨26,"Controls",[``desk,``pad],[
    .sample "Each command of each page has its own key on both devices" ([desk,pad].all fun p => nav.pages.all fun q => p.broken q == []),
    .review "Drag a belt through three corners with a mouse and with a stick. Compare the errors."]⟩,
  ⟨27,"Clicks",[``inputs,``blueprint],[
    .sample "The page block takes at most 60 inputs by hand" (inputs pagesWide.strokes ≤ 60),
    .sample "A blueprint saves nine of ten inputs" (10*blueprint ≤ inputs pagesWide.strokes)]⟩,
  ⟨28,"Undo and refund",[``refund,``undone],[
    .sample "Building and removing gives no brick" (safe 40),
    .sample "Undo goes back over the whole page block" (undone 50)]⟩,
  ⟨29,"Camera",[``nearZoom,``farZoom],[
    .sample "The page block fits on a screen of 1920 to 1080 at the near zoom" (let (w,h) := boxOf nearZoom pagesWide.room.1 pagesWide.room.2; w ≤ 1920 && h ≤ 1080),
    .sample "An item keeps ten pixels at the far zoom" (10 ≤ (boxOf farZoom 1 1).1)]⟩,
  ⟨30,"Panels",[``nav,``haltsOf],[
    .sample "No panel is a trap, is silent or loses anything" (nav.faults == []),
    .sample "A blocked factory names the missing and the waiting items" (let h := haltsOf surveysBlocked; h.contains (.full 8) && h.contains (.starved 7) && !h.contains .runs),
    .sample "In the page block each machine runs" ((haltsOf pagesWide).all (· == .runs))]⟩,
  ⟨31,"Animation",[``clips,``scrolls],[
    .sample "Each clip is as long as its recipe" (clips.all fun (r,c) => c.length == 6*(recipes.recipe r).ticks),
    .sample "No clip jumps at its seam" (clips.all fun (_,c) => (c.faults (fun _ => 0.01) (fun _ => 0.1)).isEmpty),
    .sample "The picture of a belt moves as fast as the items" (scrolls.all fun (p,v) => v*p == 640),
    .review "Look at a row of kilns. They should not all move at the same moment."]⟩,
  ⟨32,"Sound",[``mixer,``knocks],[
    .sample "Among 60 machines each warning plays to its end with 12 voices" (warned true),
    .review "Listen to a large factory for ten minutes. It should not tire."]⟩,
  ⟨33,"Load",[``load],[
    .sample "A factory with 60 beacons a minute has at most 150 machines and 9000 moving items" ((load 60).any fun (m,i) => m ≤ 150 && i ≤ 9000),
    .review "Measure the time of a picture on the weakest computer."]⟩,
  ⟨34,"Items without color",[``style,``shapes],[
    .sample "Items that look alike for some eyes have different outlines" (alike shapes == []),
    .sample "The text is large enough on a monitor" (monitor.small style == []),
    .sample "The tool stays in hand after a click if the player wants it" (toggled .toggle && !toggled .hold)]⟩,
  ⟨35,"Orders without an end",[``ask,``capacity],[
    .sample "Each of 1000 further orders takes 10 to 30 minutes and is larger than the one before" ((List.range 1000).all fun n => 10 ≤ orderMinutes n && orderMinutes n ≤ 30 && ask n < ask (n+1)),
    .sample "No order passes the largest exact number of a script" ((List.range 1000).all fun n => ask n < 2^53),
    .review "Let a player watch the finished factory for a minute. Ask if they want to stay."]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (recipes,techs,blocks,orders.map (·.2),belts)
def wish : Brief.Basis := .assumed "The designer wants this. No player has confirmed it."
def rule (names : List Lean.Name) (reason : String) : Brief.Basis := .derived names reason
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Never finds a thing without a use.",[.limit "Only moss needs a first plant, and each item has a use" (rule [``recipes] "A made item without a use fills the belts."),.limit "Digging and one moss plant lead to every item" (rule [``recipes] "The lighthouse needs them all.")],[]⟩,
  ⟨2,"Finds a small block in which each machine works all the time.",[.limit "Half a page a second needs whole machines apart from one half twister" wish,.limit "Lanterns use all bittern of their tiles" wish],[]⟩,
  ⟨3,"Is proud of a loop that feeds itself.",[.limit "One round of moss gives one moss more and uses one bittern" (rule [``recipes] "The loop must grow and must cost something."),.limit "Moss cannot start without a plant" (rule [``recipes] "The first plant is a find on the marsh."),.limit "The pan and the trough make a bounded store from 30 brine" (rule [``recipes] "A loop without an input would be free goods.")],[]⟩,
  ⟨4,"Knows how much a belt carries.",[.limit "The slow belt moves 2 and the fast one 5 items a second" (rule [``packed] "The ticks of a cell give the rate."),.limit "No order needs more than a slow belt for one item" wish],[]⟩,
  ⟨5,"Can trust a calculation.",[.limit "Each order runs without an end at exactly its rate" (rule [``Site.rate?] "The state comes back, so the rate holds for ever.")],[]⟩,
  ⟨6,"Sees at a glance where items go.",[.limit "A splitter divides evenly up to one item" wish,.limit "If one way is shut, the other one gets everything apart from the items on belts" wish],[]⟩,
  ⟨7,"Understands why a belt stands still.",[.limit "The search for a deadlock finds none in the reference layouts" (rule [``Site.rate?] "A round with a delivery repeats for ever."),.limit "The mixed belt and the pan without a drain stop for ever" (rule [``Site.rate?] "The state comes back without a delivery.")],[]⟩,
  ⟨8,"Never misses an item.",[.limit "Each order opens its books for all 17 items" (rule [``kept] "The proof covers the items of the books.")],[]⟩,
  ⟨9,"Knows what to build next.",[.limit "In the first try for pages only the bench holds the factory back" (rule [``pagesNaive] "One bench does half of the order.")],[]⟩,
  ⟨10,"Places each part where they mean it.",[.limit "No layout has an overlap, an open end or a digger beside its ore" (rule [``Site.rules] "The game refuses such a layout.")],[]⟩,
  ⟨11,"Gets out of each shortage.",[.limit "Three burners carry the usual load" (rule [``plant] "Three burners give 180."),.limit "After two minutes with a load of 500 the power comes back" (rule [``plant] "The peat digger needs no power.")],["A draft with a peat digger that needs power never recovered."]⟩,
  ⟨12,"Sees which machine has no power.",[.limit "Two poles reach each machine of the page layout" wish],[]⟩,
  ⟨13,"Always has a next tech.",[.limit "Each tech, recipe and item of the tree can be reached" (rule [``techs] "A tech without a way is lost work.")],[]⟩,
  ⟨14,"Gets something new again and again.",[.limit "The reference player waits at most seven minutes for a block or a tech" (.fitted "First wish: 5 minutes. Now: 7 minutes. Beacons cost less now."),.limit "The reference player ends the game in 30 to 60 minutes" wish],[]⟩,
  ⟨15,"Feels that a good plan pays.",[.limit "A player who saves needs at least twice as long" wish,.limit "Two different plans end within a tenth of the same time" wish,.limit "A short search finds a plan that is faster, but not by half" (.fitted "First and present limit: a half. The search saves about a quarter of the time.")],[]⟩,
  ⟨16,"Can never lose the factory.",[.limit "Without any item the player can make a digger by hand" (rule [``handBook] "More items never hurt, so this holds for each stock.")],[]⟩,
  ⟨17,"Has a reason for each choice.",[.limit "Each way to a brick is the best one in some case, and none in each case" wish,.limit "Each belt is the best one for some flow, and none for each flow" wish],[]⟩,
  ⟨18,"Moves on before the ore ends.",[.limit "Each home patch lasts 20 minutes longer than the way to the next one is shut" wish],[]⟩,
  ⟨19,"Gets a fair marsh each time.",[.limit "In 200 of 200 marshes all starter ores are near and amber is in a next sector" (rule [``marsh] "The generator puts them there."),.limit "A far patch has at least twice the ore" (rule [``marsh] "The generator counts the amount from the distance.")],[]⟩,
  ⟨20,"Looks forward to the next sector.",[.limit "A way leads to the light" (rule [``map] "The game must have an end."),.limit "No order of steps leaves the player stuck" (rule [``map] "Techs stay."),.limit "Each sector pays back in at most 15 minutes" wish],[]⟩,
  ⟨21,"Knows when a rail pays.",[.limit "Each way is the best one for some trip" wish,.limit "For 600 items a minute a rail pays from 50 to 80 cells on" wish],[]⟩,
  ⟨22,"Can finish each order with the parts at hand.",[.limit "Each order needs only recipes that are open then" (rule [``techs] "An order with a closed recipe is impossible."),.limit "Each order fits into its room" (rule [``Site.rules] "The room is the rule of the order.")],[]⟩,
  ⟨23,"Finds an own answer.",[.limit "Two different layouts fill the order for pages, and the first try fills half" wish,.limit "The tight layout needs at least a tenth fewer belts" wish,.limit "A search finds two more layouts for bricks at the full rate" wish],["The search for more layouts covers the bricks only. It places no splitter and no bridge, and the surveys have one layout."]⟩,
  ⟨24,"Grows with the orders.",[.limit "Each order needs more machines, but at most two and a half times as many" wish],["The lantern order has a number of machines and no layout."]⟩,
  ⟨25,"Understands one new thing at a time.",[.limit "Each beat has a time, a role and a strain" (rule [``flow] "The other checks need them."),.limit "The first block stands after three minutes, and the first tech is done after six" wish],flow.gaps ++ (flow.clashes (measuresOf (play steady))).map (·.describe)⟩,
  ⟨26,"Builds without a look at the keys.",[.limit "Each command of each page has its own key on both devices" (rule [``nav] "Two commands on one key hide one of them.")],[]⟩,
  ⟨27,"Thinks more than they click.",[.limit "The page block takes at most 60 inputs by hand" (.fitted "First limit: 60 inputs, set after the count. Now: 60 inputs."),.limit "A blueprint saves nine of ten inputs" wish],[]⟩,
  ⟨28,"Tries things without fear.",[.limit "Building and removing gives no brick" (rule [``refund] "The refund is the price."),.limit "Undo goes back over the whole page block" (rule [``undone] "The history is longer than the block.")],[]⟩,
  ⟨29,"Sees the block and the whole marsh.",[.limit "The page block fits on a screen of 1920 to 1080 at the near zoom" wish,.limit "An item keeps ten pixels at the far zoom" wish],[]⟩,
  ⟨30,"Reads the reason from the machine.",[.limit "No panel is a trap, is silent or loses anything" (rule [``nav] "Each panel must let the player out."),.limit "A blocked factory names the missing and the waiting items" wish,.limit "In the page block each machine runs" wish],[]⟩,
  ⟨31,"Sees the work of a machine.",[.limit "Each clip is as long as its recipe" (rule [``recipes] "A clip with another length slides against the work."),.limit "No clip jumps at its seam" wish,.limit "The picture of a belt moves as fast as the items" (rule [``scrolls] "A cell has 64 pixels and ten ticks are a second.")],[]⟩,
  ⟨32,"Hears a warning over the machines.",[.limit "Among 60 machines each warning plays to its end with 12 voices" wish],[]⟩,
  ⟨33,"Never waits for the computer.",[.limit "A factory with 60 beacons a minute has at most 150 machines and 9000 moving items" (.fitted "First limit: 100 machines and 5000 items. Now: 150 and 9000.")],["The numbers are counts and not times."]⟩,
  ⟨34,"Tells all items apart.",[.limit "Items that look alike for some eyes have different outlines" wish,.limit "The text is large enough on a monitor" wish,.limit "The tool stays in hand after a click if the player wants it" (rule [``ControlMode.toggle_click] "A click turns a toggle on.")],["Eight of the 16 items have a color. The outlines are names, and nobody has drawn them."]⟩,
  ⟨35,"Likes to watch the factory.",[.limit "Each of 1000 further orders takes 10 to 30 minutes and is larger than the one before" wish,.limit "No order passes the largest exact number of a script" (rule [``ask] "Larger numbers lose items.")],["No simulation can answer if watching is a joy."]⟩]

/-! ## Checks. The drafts with a fault must fail. -/

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 35) rows
  guardBriefSamples rows ``brief (broken := [
    Brief.fails "Moss cannot start without a plant" (!(RecipeBook.makeable (recipes.push ⟨"wild moss",[(3,1)],[(9,1)],20,10⟩) []).contains 9),
    Brief.fails "No order passes the largest exact number of a script" ((List.range 1000).all fun n => ask n*2^(n/10) < 2^53),
    Brief.fails "An item keeps ten pixels at the far zoom" (10 ≤ (boxOf {value := 8} 1 1).1),
    Brief.fails "The tight layout needs at least a tenth fewer belts" (10*pagesWide.size ["belt","splitter"] ≤ 9*pagesWide.size ["belt","splitter"]),
    Brief.fails "After two minutes with a load of 500 the power comes back" (lastPower (plant true) surge == 1000),
    Brief.fails "A short search finds a plan that is faster, but not by half" (searched 0 < finish (play steady)),
    Brief.fails "In 200 of 200 marshes all starter ores are near and amber is in a next sector" (goodMaps wild == 200),
    Brief.fails "Among 60 machines each warning plays to its end with 12 voices" (warned false),
    Brief.fails "Building and removing gives no brick" (safe 41),
    Brief.fails "Undo goes back over the whole page block" (undone 5),
    Brief.fails "No panel is a trap, is silent or loses anything" ((nav false).faults == []),
    Brief.fails "Without any item the player can make a digger by hand" (rescue handBook.tail)])
  guardBriefMap rows (Brief.MapTopic.factories ++ Brief.MapTopic.electricity ++ Brief.MapTopic.growing ++ Brief.MapTopic.randomLand ++ Brief.MapTopic.direction) [("Recipes",[1]),("Machines for a goal",[2]),("Loops and by-products",[3]),("Belts and splitters",[4,6]),
    ("Calculated and real rate",[5]),("Deadlock",[7]),("Bottleneck",[9]),("Placement",[10]),("More than one layout",[23]),("Reason of a halt",[30]),("Clicks for a layout",[27]),("Power and shortage",[11]),("Offers and prices",[13]),("Plans of players",[15]),
    ("Longest wait",[14]),("Offers that nobody can reach",[13]),("Way back from nothing",[16]),("After the end",[35]),("Fair random maps",[19]),("Flow of play",[25])]
  guardBriefFlow aims 25 flow (measuresOf (play steady))
  guardBriefAims rows aims version (admitted := List.range' 1 35)
end GamelibTest.BrineWheel
