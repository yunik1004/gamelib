import Gamelib.Interaction.Menu
import Gamelib.Simulation.BoardBattle.Classes
import Gamelib.Space.Viewpoint
import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe
import Gamelib.Tactic.Brief.Tactics
import Gamelib.Verification.Balance.Audit
import Gamelib.Verification.Balance.Edge
import Gamelib.Verification.Balance.Levels
import Gamelib.Verification.Balance.Luck
import Gamelib.Verification.Balance.Stages

/-!
# Peatlight Wardens | Four wardens carry lamps through a drowned land, turn by turn

The player leads a squad of four through missions on flooded peat land. In each turn every warden moves once and acts once. Then the drowned move by a rule that the player can read.
Sight, cover and a hit chance decide each attack. A warden who falls is lost for the whole campaign.

Maps are solids in meters. A cell of the board is two meters wide, and the game reads the cells, the cover and the sight from the solids.
The simulated captains follow simple rules and are not people. Each rate holds for these captains and these seeds only, and it does not predict real players. A row says so if a number is exact.
-/
namespace GamelibTest.PeatlightWardens
open Gamelib Lab BoardBattle Gamelib.DesignDoc
open Blockout (Vec)

/-! ## Classes and numbers. Distances are cells of two meters. -/

def pike : Class := {name := "Pikeward",health := 10,steps := 5,aim := 85,damage := 4,critical := 10,armor := 1}
def lamp : Class := {name := "Lampshot",health := 7,steps := 5,aim := 76,damage := 3,critical := 20,near := 5,reach := 9,clip := 3}
def fowl : Class := {name := "Fowler",health := 8,steps := 6,aim := 84,damage := 4,critical := 10,near := 2,reach := 4,clip := 2}
def mend : Class := {name := "Mender",health := 8,steps := 6,aim := 70,damage := 2,near := 4,reach := 6,clip := 4,aid := 3}
def bog : Class := {name := "Bogrunner",health := 8,steps := 8,aim := 74,damage := 3,critical := 15,near := 3,reach := 5,clip := 3,light := true}
def wardens : List Class := [pike,lamp,fowl,mend,bog]

def husk : Class := {name := "Husk",health := 6,steps := 5,aim := 75,damage := 3}
def sling : Class := {name := "Slinger",health := 5,steps := 4,aim := 70,damage := 2,near := 4,reach := 7}
def eel : Class := {name := "Eel",health := 6,steps := 7,aim := 78,damage := 3,light := true}
def reeve : Class := {name := "Drowned Reeve",health := 14,steps := 4,aim := 74,damage := 3,near := 4,reach := 6,armor := 1}
def drowned : List Class := [husk,sling,eel,reeve]

/-- All other rules of an attack stand in `Style`: 6 percent less for each cell beyond `near`, a flank gives 15 percent more critical hits, and a ready shot loses 15 percent. -/
def style : Style := {dash := 2,healReach := 2}

/-! ## Sites. All numbers are meters. A cell is two meters wide. -/

inductive Stuff where | wall | stack | bale | water | mire deriving Repr, BEq, DecidableEq
/-- The height of a solid. A warden looks over a peat stack and a reed bale. -/
def Stuff.high : Stuff → Float | .wall => 4 | .stack => 1.5 | .bale => 1 | .water | .mire => 0
/-- The steps for one cell. -/
def Stuff.steps : Stuff → Nat | .water => 2 | .mire => 3 | _ => 0
structure Piece where
  name : String
  stuff : Stuff
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  deriving Repr, BEq
def Piece.box (p : Piece) (h : Float) : Vec × Vec := (⟨(p.x0+p.x1).toFloat/2,(p.y0+p.y1).toFloat/2,h/2⟩,⟨(p.x1-p.x0).toFloat,(p.y1-p.y0).toFloat,h⟩)
def level (l : List Piece) : Blockout := {solids := #[.box "ground" ⟨16,12,-0.5⟩ ⟨34,26,1⟩] ++ ((l.filter (·.stuff.steps = 0)).map fun p => .box p.name (p.box p.stuff.high).1 (p.box p.stuff.high).2).toArray}
def grid : Board := {width := 16,height := 12}
/-- High solids give 40 percent of cover and low ones 20. -/
def layout : Board.Layout := {board := grid,cell := 2,most := 10,cover := fun h => if 1.4 ≤ h then 40 else 20}
def prepare (l : List Piece) : Board.Ground := layout.ground (level l) ((l.filter (0 < ·.stuff.steps)).map fun p => (⟨(p.box 0).1,(p.box 1).2⟩,p.stuff.steps))
def cell : Nat → Nat → Nat := grid.at_
def zone (x0 x1 y0 y1 : Nat) : List Nat := grid.area x0 x1 y0 y1
/-- An exit stays shut while a foe is within four cells of it. -/
def leave (l : List Nat) : Goal := .leave l (grid.cells.filter fun c => l.any fun q => style.far grid c q ≤ 4)
/-- A mission with its solids. -/
structure Plan extends Mission where
  pieces : List Piece
  deriving Repr
def Plan.site (p : Plan) : Site := p.toMission.on (prepare p.pieces) style

/-! ## Simulated captains -/

def steady : Captain := {name := "steady"}
def careless : Captain := {name := "careless",care := 0,pull := 8,wary := 0,flock := 0,slip := 15}
def beginner : Captain := {careless with name := "beginner",hunt := 5,slip := 40}
def camper : Captain := {careless with name := "camper",care := 6,camp := true,slip := 0}
def rusher : Captain := {careless with name := "rusher",hunt := 0,pull := 60,slip := 0}
/-- A captain who plays each of these plans twice in the head in each round. -/
def planner : List Captain := [steady,{steady with care := 12},{steady with care := 2,pull := 12},{steady with care := 20,pull := 2},{steady with hunt := 20,wary := 0},{steady with care := 30,hunt := 3,pull := 0},{steady with care := 0,hunt := 0,pull := 60}]

/-! ## Five missions -/

def west : List Nat := [cell 1 5,cell 1 6,cell 0 5,cell 0 6]

def ferry : Plan := {name := "Ferry Steps",start := west,task := {goals := [.rout],limit := 12},pieces := [
    ⟨"ferry house",.wall,12,16,0,8⟩,⟨"net shed",.wall,18,22,18,24⟩,⟨"peat stack",.stack,10,12,10,14⟩,⟨"west bale",.bale,6,8,6,10⟩,⟨"south bale",.bale,6,8,16,18⟩,
    ⟨"gate stack",.stack,18,20,8,10⟩,⟨"east bale",.bale,22,24,10,14⟩,⟨"inlet",.water,12,20,14,18⟩],foes := [
    (husk,cell 9 5,1),(husk,cell 9 8,1),(husk,cell 11 10,1),(sling,cell 14 5,2),(husk,cell 14 7,2),(sling,cell 15 8,2),(husk,cell 14 3,2),(husk,cell 12 9,2)]}
def causeway : Plan := {name := "Long Causeway",start := west,task := {goals := [leave (zone 14 15 3 8)],limit := 12},pieces := [
    ⟨"north fen",.water,4,28,0,6⟩,⟨"south fen",.mire,4,28,18,24⟩,⟨"toll house",.wall,14,18,6,10⟩,⟨"first bale",.bale,8,10,10,12⟩,⟨"second bale",.bale,12,14,14,16⟩,
    ⟨"cart",.stack,20,22,12,14⟩,⟨"last bale",.bale,24,26,8,10⟩],foes := [
    (eel,cell 9 1,1),(husk,cell 9 6,1),(sling,cell 11 4,2),(husk,cell 12 7,2),(sling,cell 14 6,3),(husk,cell 15 8,3)],waves := [
    (3,[(husk,cell 0 1),(husk,cell 0 10)]),(6,[(eel,cell 8 0),(husk,cell 0 5)])]}
def pump : Plan := {name := "Pump House",start := [cell 6 5,cell 6 6,cell 9 5,cell 9 6],task := {goals := [.hold (zone 7 8 5 6) 8],limit := 8},pieces := [
    ⟨"north wall",.wall,12,20,6,8⟩,⟨"south wall",.wall,12,20,16,18⟩,⟨"west bales",.bale,8,10,10,14⟩,⟨"east bales",.bale,22,24,10,14⟩,
    ⟨"north pool",.water,4,28,0,4⟩,⟨"south pool",.water,4,28,20,24⟩],foes := [
    (husk,cell 1 5,1),(husk,cell 14 6,1)],waves := [
    (1,[(husk,cell 0 2),(sling,cell 15 3)]),(3,[(husk,cell 0 8),(eel,cell 8 11)]),(5,[(husk,cell 15 8),(sling,cell 0 4),(eel,cell 7 0)])]}
def chapel : Plan := {name := "Sunken Chapel",start := west,task := {goals := [.touch [cell 13 2],leave (zone 0 2 3 8)],limit := 14},pieces := [
    ⟨"chapel wall",.wall,20,26,8,10⟩,⟨"chapel side",.wall,20,22,0,4⟩,⟨"bell tower",.wall,10,14,16,20⟩,⟨"grave stones",.stack,14,16,8,12⟩,⟨"fallen gate",.bale,16,18,2,4⟩,
    ⟨"yard bale",.bale,8,10,6,8⟩,⟨"yard water",.water,16,30,14,24⟩],foes := [
    (husk,cell 9 4,1),(sling,cell 9 7,1),(husk,cell 11 2,2),(sling,cell 14 3,2),(husk,cell 14 1,2)],waves := [
    (3,[(eel,cell 12 10),(husk,cell 6 0)]),(5,[(husk,cell 0 10)])]}
def sluice : Plan := {name := "Reeve's Sluice",start := west,task := {goals := [.touch [cell 12 1,cell 12 10],leave (zone 0 2 3 8)],limit := 16},pieces := [
    ⟨"wheel house",.wall,18,22,10,14⟩,⟨"north bales",.bale,16,18,4,6⟩,⟨"south bales",.bale,16,18,18,20⟩,⟨"west stack",.stack,8,10,8,10⟩,⟨"low stack",.stack,8,10,14,16⟩,
    ⟨"channel",.water,12,14,0,24⟩,⟨"mud",.mire,26,30,8,16⟩],foes := [
    (eel,cell 9 2,1),(husk,cell 9 4,1),(reeve,cell 12 5,2),(sling,cell 12 7,2),(husk,cell 10 9,3),(husk,cell 14 2,2)],waves := [
    (9,[(eel,cell 6 11),(husk,cell 6 0)])]}
def missions : List Plan := [ferry,causeway,pump,chapel,sluice]
def boards : List Site := missions.map Plan.site
def standard : List Class := [pike,lamp,fowl,mend]

/-! ## Exact numbers of one attack -/

/-- The table of an attack in this game. -/
def attack (a d : Class) (cover far : Nat) : Hit := style.blow a d cover far
/-- The mean damage of one attack at a distance with a half cover. -/
def usual (a d : Class) (r : Nat) : Rat := if a.reach < r then 0 else (attack a d (if a.reach = 1 then 0 else 20) r).mean
/-- The part of a target that a class brings down in one turn, with the turns to load. -/
def service (a d : Class) : Rat := usual a d (min a.near 3)*(if a.clip = 0 then 1 else (a.clip : Rat)/(a.clip+1))/d.health
/-- The share of its health that a class loses in one turn against a target. -/
def pain (a d : Class) : Rat := usual d a (max 1 (min d.near (if d.reach = 1 then 1 else a.near)))/a.health*(if a.near = 1 || d.reach ≠ 1 then 1 else 2/3)
def duel (a d : Class) : Chances (Nat × Nat) := exchange (attack a d 0 1) (style.back d a) a.health d.health

/-! ## Results of the simulated captains. Tuning used seeds below 100000. The checks use other seeds. -/

def fresh : Nat := 500000
def runs : Nat := 100
abbrev Games := List (Battle Soldier)
def series_ (l : List Site) (plans : List Captain) (squad : List Class) (n : Nat := runs) : List Games := l.map fun s => s.games plans squad n fresh
def won (b : Battle Soldier) : Bool := b.won == some true
def score (l : Games) : Score := (l.countP won,l.length)
def rates (l : List Games) : List Rat := l.map fun x => (score x).rate

/-! ## Campaign: ten missions, growth and permanent loss -/

/-- A veteran has survived `n` missions. The growth has no dice. `forged` is one more point of damage for the whole class. -/
def grown (k : Class) (n : Nat) (forged : Nat := 0) : Class := let n := min n 4; {k with health := k.health+n/2,aim := k.aim+2*n,damage := k.damage+forged}
/-- A mission for a place in the campaign. Tier zero has fewer foes, and tiers two and three have stronger ones. -/
def tiered (m : Mission) (t : Nat) : Mission :=
  if t = 0 then {m with foes := (m.foes.zipIdx.filter fun (_,i) => i%3 ≠ 2).map (·.1),waves := m.waves.take 1}
  else {m with foes := m.foes.map fun (k,c,g) => ({k with health := k.health+(t-1),aim := k.aim+3*(t-1)},c,g)}
/-- The mission of each stage with its tier. -/
def road : List (Nat × Nat) := [(0,0),(2,0),(3,1),(1,0),(0,2),(4,1),(2,2),(3,3),(1,2),(4,3)]
/-- The classes in the order in which the forge makes better weapons. -/
def smith : List Class := [fowl,pike,lamp,bog,mend]
structure Prices where
  start : Nat := 60
  win : Nat := 70
  consolation : Nat := 60
  recruit : Nat := 30
  /-- Food and lamp oil for each warden before a mission. -/
  upkeep : Nat := 4
  forge : Nat := 90
  /-- The campaign ends with this number of lost missions. -/
  strikes : Nat := 4
  deriving Repr, BEq
def prices : Prices := {}
def Prices.rules (r : Prices) : Roster.Rules Class :=
  {missions := road.length,strikes := r.strikes,team := 4,most := 6,shop := ⟨smith.map fun k => ⟨k.name,[r.forge],[]⟩⟩,price := fun _ _ => r.recruit,upkeep := fun _ => r.upkeep}
/-- The player keeps one of each class and then a second Fowler, and forges with five wardens or more. Recruits train two missions for each three stages. -/
def boss (r : Prices) : Roster.Boss Class := {
  hire := fun n s => let has (k : Class) := s.members.any (·.kind.name == k.name); some ⟨((wardens.find? (!has ·)).getD fowl),2*n/3,0⟩
  wish := fun _ s => if s.members.length < 5 then none else (List.range smith.length).find? (s.stock.level · = 0)
  keep := r.recruit}
def campaigns (l : List Site) (r : Prices) (q : Captain) (n : Nat) (struck : Nat → Roster.State Class → Roster.State Class := fun _ s => s) : List (Roster.State Class) :=
  let play (l : List Site) (n : Nat) (forged : List Nat) (team : List (Roster.Member Class)) (d : Dice) : Roster.Report :=
    let (place,tier) := road.getD n (0,0)
    let s := l.getD place default
    let b := {s with mission := tiered s.mission tier}.play [q] (team.map fun (m : Roster.Member Class) => grown m.kind m.served (forged.getD (smith.idxOf m.kind) 0)) d.state.toNat
    ⟨won b,if won b then r.win else r.consolation,(List.range team.length).map fun i => if (b.unit i).alive then some 0 else none⟩
  sweepWith n (fun _ => l.map Site.copy) fun l k => Roster.run r.rules (boss r) (play l) ([pike,lamp,fowl,mend].map ({kind := ·})) r.start (fresh+k) struck
def finished (l : List (Roster.State Class)) : Rat := Roster.rate prices.rules l

/-! ## The rule of the drowned -/

/-- The share of shown answers that stay true. With `early`, the game shows them before the player moves. -/
def forecastsKept (l : List Site) (n : Nat) (early : Bool := false) : Rat :=
  let rows := l.flatMap fun s => sweep n fun k => s.rules.kept s.mission.task (sides [s.captain steady,s.enemy]) (s.rounds [steady] 2 (s.mission.opening standard (.ofSeed (fresh+k)))) 1 early
  ((rows.map (·.1)).sum : Nat)/(max 1 (rows.map (·.2)).sum : Nat)
/-- Attacks of the drowned on a warden whose cell had no mark at the start of their phase, if no warden fell in it. -/
def surprises (s : Site) (n : Nat) (marks : Battle Soldier → Nat → List Nat := s.threat) : Nat :=
  (sweep n fun k => ((List.range 8).map fun r =>
    let b := s.rounds [careless] r (s.mission.opening standard (.ofSeed (fresh+k)))
    let c := (b.side 0).foldl (fun c (i,_) => s.rules.turn s.mission.task (sides [s.captain careless]) c i) b
    let d := (c.side 1).foldl (fun c (i,_) => s.rules.turn s.mission.task s.enemy c i) c
    if c.won.isSome || (d.side 0).length ≠ (c.side 0).length then 0 else
      (d.log.take (d.log.length-c.log.length)).countP fun (_,_,o) => match o.act with | .strike j => !(marks c j).contains (c.unit j).at_ | _ => false).sum).sum
def legalRuns (l : List Site) (n : Nat) : Bool :=
  l.all fun s => (sweep n fun k => (List.range 8).all fun r => !s.rules.broken (s.rounds [careless] r (s.mission.opening standard (.ofSeed (fresh+k))))).all id
def trail (s : Site) (goal : Nat) : Undo (Battle Soldier) :=
  let b := s.mission.opening standard (.ofSeed fresh)
  (s.rules.obey? b 0 ⟨goal,.wait⟩).elim (.start 8 b) (remember (.start 8 b))
def reload (s : Site) (first second : Nat) : Bool :=
  let go n := s.rounds [careless] n
  (go 3 (go 2 (s.mission.opening standard (.ofSeed first)))).fighters == (go 5 (s.mission.opening standard (.ofSeed second))).fighters

def walks (s : Site) (k : Class) (start : Nat := cell 1 3) : Nat := (Board.range s.ground.links (s.rules.cost {type := k}) start k.steps).cells.size
/-- Two cells see each other, or neither sees the other. -/
def twoWay (s : Board.Sight) : Bool := grid.cells.all fun a => (List.range a).all fun b => s.sees a b == s.sees b a

/-! ## Camera -/

/-- The camera looks at a cell from one of four sides. `zoom` is its distance in meters. -/
def cam (side : Nat) (zoom : Float) (c : Nat) : Viewpoint :=
  let a := (45+90*side.toFloat)*3.141592653589793/180
  {at_ := layout.spot c + ⟨a.cos*zoom*0.6,a.sin*zoom*0.6,zoom*0.8⟩,aim := layout.spot c,tall := 40}
def closeUp : Float := 34
def overview : Float := 60
/-- All cells within `r` cells of a warden are in the picture. -/
def frames (zoom : Float) (r : Nat) : Bool :=
  let c := cell 8 6
  (List.range 4).all fun s => (grid.cells).all fun q => r < style.far grid c q || (cam s zoom c).holds (layout.spot q 1)
/-- Cells of a board on which a warden is hidden in each of the listed views. -/
def hidden (m : Plan) (g : Board.Ground) (sides : List Nat) : Nat :=
  let scene := Blockout.Scene.blocks (level m.pieces)
  (grid.cells).countP fun c => g.open_ c && sides.all fun s => !Blockout.Scene.clear scene (cam s closeUp c).at_ (layout.spot c 1.2)

/-! ## Controls and pictures -/

def nav : Menu.Nav := {roots := ["field"],pages := [
  {name := "field",closes := false,entries := [⟨"choose the next warden",.go "warden",false,none⟩],keys := [(.key "end",⟨"end the turn",.go "end",false,none⟩),(.key "threat",⟨"show the threat",.act "threat",false,none⟩)]},
  {name := "warden",remembers := false,entries := [⟨"walk",.act "walk",false,none⟩,⟨"attack",.go "forecast",false,none⟩,⟨"stand ready",.act "ready" 1,false,none⟩,⟨"load",.act "load" 1,false,none⟩,⟨"aid",.act "aid" 1,false,none⟩],
    keys := [(.key "undo",⟨"take the walk back",.act "undo",false,none⟩)]},
  {name := "forecast",entries := [⟨"strike",.act "strike" 2,false,none⟩]},
  {name := "end",asks := true,remembers := false,entries := [⟨"go on",.act "stay" 1,false,none⟩,⟨"end the turn",.act "end" 1,true,none⟩]}]}
def pad : Menu.Pad := [(.up,"up"),(.down,"down"),(.ok,"A"),(.back,"B"),(.key "end","Start"),(.key "threat","X"),(.key "undo","Y")]
def presses (goal : List String) : Nat := ((nav.quickest (nav.start "field") goal none [.up,.down,.ok,.back,.key "end",.key "undo"]).map (·.length)).getD 1000
/-- The facts of the forecast panel. Each one belongs to a number of the rules. -/
def panel : List String := ["chance to hit","damage","chance of a critical hit","health after the attack","cover","chance of the strike back","damage of the strike back"]
def facts : List String := ["chance to hit","damage","chance of a critical hit","cover","chance of the strike back","damage of the strike back"]
def token (n : String) (c : RGB) (means : String) : Menu.Token RGB := ⟨n,c,means⟩
def look : Menu.Style := {
  colors := [token "night" ⟨14,20,28⟩ "ground of each panel",token "paper" ⟨240,236,220⟩ "text",token "squad" ⟨70,150,235⟩ "a warden",token "foe" ⟨205,55,25⟩ "a foe",
    token "path" ⟨40,90,160⟩ "a cell in the move range",token "threat" ⟨255,225,110⟩ "a cell that a foe can hit"]
  faces := [⟨"text",{size := 32},"a rule"⟩,⟨"number",{size := 54},"a chance or a damage"⟩]
  times := [⟨"step",9,"one cell of a walk"⟩,⟨"strike",42,"one attack"⟩,⟨"think",18,"a pause before a foe acts"⟩]
  sounds := [⟨"thud",14,"a hit"⟩,⟨"crack",22,"a critical hit"⟩,⟨"whiff",10,"a miss"⟩,⟨"bell",60,"new foes come next turn"⟩,⟨"gurgle",40,"a group wakes"⟩,⟨"lamp out",90,"a warden falls"⟩]}
/-- Shapes that tell the same as the colors. -/
def marksOf : List (String × String) := [("squad","round base"),("foe","base with spikes"),("path","dots"),("threat","stripes")]
def mustDiffer : List (String × String) := [("squad","foe"),("path","threat"),("foe","threat"),("squad","threat")]
def sofa : Menu.Device := {name := "television",height := 68,distance := 270,arc := 16}
def hand : Menu.Device := {name := "handheld",height := 9.5,distance := 35,arc := 16}
/-- The order of the sounds if more than two begin together. -/
def urgent : List String := ["lamp out","gurgle","bell","crack","thud","whiff"]
def heard (l : List String) : List String := (urgent.filter l.contains).take 2

/-! ## Time -/

/-- Seconds of one phase of the drowned at the normal speed, with `cells_` cells for each walk. -/
def phaseSeconds (acts : Nat) (s : Menu.Style := look) (cells_ : Nat := 4) : Rat := (acts*(s.time "think"+cells_*s.time "step"+s.time "strike") : Nat)/60
def phases (l : Games) : List Nat := l.flatMap (·.acted 1)
/-- Minutes of a mission. A player thinks `think` seconds for each warden. The number is a guess. -/
def minutes (l : Games) (percent : Nat) (think : Nat := 16) : Rat := (((quantile percent (l.map fun b => b.round*4*think + (b.acted 1).sum*2)).getD 0 : Nat) : Rat)/60

/-! ## Lessons -/

/-- New rules of the first five stages. -/
def lessons : List (List String) := [["walk","strike"],["walk","strike","cover","stand ready"],["walk","strike","cover","stand ready","wake a group","touch a thing"],
  ["walk","strike","cover","stand ready","wake a group","touch a thing","water","leave through an exit"],["walk","strike","cover","stand ready","wake a group","water","forge"]]
def threats : List (List String) := [["Husk"],["Husk","Slinger"],["Husk","Slinger"],["Husk","Slinger","Eel"],["Husk","Slinger"],["Husk","Slinger","Eel","Drowned Reeve"]]
def offers : List (List String) := [["Pikeward","Lampshot"],["cover"],["Fowler"],["Bogrunner"],[],["forge"]]
def answer (threat offer : String) : Bool := [("Husk","Pikeward"),("Slinger","cover"),("Eel","Bogrunner"),("Eel","Fowler"),("Drowned Reeve","forge")].contains (threat,offer)

def flow : Flow := {quiet := 700,push := 1200,rise := 3,slack := 5,beats := [
  {name := "Ferry at dusk",seconds := 60,role := .story,strain := 1,reward := "four names",story := "The lamps of the villages go out one after another, and four wardens cross the peat.",art := ["black water","one lantern","oars"]},
  {name := "First steps",seconds := 420,role := .teach,skill := "read a hit chance",strain := 3,reward := "lamp oil",art := ["blue dots","wooden bases"]},
  {name := "Fire side",seconds := 90,role := .rest,strain := 1,reward := "a recruit",story := "The new one asks who slept in the empty bed.",art := ["fire","five cups"]},
  {name := "Broken jetty",seconds := 420,role := .test,skill := "read a hit chance",strain := 4,reward := "a whistle",art := ["loose planks","fog"]},
  {name := "Pump house",seconds := 540,role := .teach,skill := "use cover",strain := 4,reward := "lamp oil",art := ["wet bricks","bell"]},
  {name := "Dry loft",seconds := 90,role := .rest,strain := 2,reward := "a look at the next map",art := ["hay","one candle"]},
  {name := "Chapel yard",seconds := 720,role := .test,skill := "use cover",strain := 5,reward := "a bell ringer",story := "The ringer has counted the drowned for nine days.",art := ["leaning graves","low sun"]},
  {name := "Empty bed",seconds := 120,role := .rest,strain := 2,reward := "a sharper weapon",story := "The names of the fallen stay on the wall of the hut.",art := ["names in chalk","anvil"]},
  {name := "Causeway",seconds := 780,role := .teach,skill := "move as a group",strain := 6,reward := "the east shore",art := ["long planks","eels"]},
  {name := "Hut",seconds := 120,role := .rest,strain := 2,reward := "a new order of the squad",art := ["map on a table","rain"]},
  {name := "Reeve's wheel",seconds := 900,role := .twist,skill := "move as a group",strain := 8,reward := "the water falls",story := "The reeve drowned the land to keep it.",art := ["iron wheel","green light"]}]}

/-! ## Results that several rows read -/

def standard_ : List Games := series_ boards planner standard 400
def usual_ : List Games := series_ boards [steady] standard 250
def careless_ : List Games := series_ boards [careless] standard 200
def beginner_ : List Games := series_ boards [beginner] standard 200
def camper_ : List Games := series_ boards [camper] standard 60
def rusher_ : List Games := series_ boards [rusher] standard 200
def veteran (k : Class) : List Class := [grown k 4 1]
/-- The best rate of one veteran with a better weapon in each mission. -/
def alone (n : Nat) : List Rat := (wardens.map fun k => rates (series_ boards [steady] (veteran k) n)).foldl (fun a b => if a.isEmpty then b else List.zipWith max a b) []
def squads : List (List Class) := (groups wardens 4).filter (·.length = 4)
/-- The rates of all squads of four different classes, one row for each squad. -/
def lineups (n : Nat) (l : List (List Class) := squads) : List (List Rat) := l.map fun s => rates (series_ boards [steady] s n)
def lineups_ : List (List Rat) := lineups 60
def cellOf (t : List (List Rat)) (s m : Nat) : Rat := (t.getD s []).getD m 0
/-- The number of squads that win a mission at least as often as the limit. -/
def fitSquads (t : List (List Rat)) (m : Nat) (least : Rat) : Nat := t.countP fun r => least ≤ r.getD m 0
def normal : List (Roster.State Class) := campaigns boards prices steady 60
def robbed : List (Roster.State Class) := campaigns boards prices steady 60 (Roster.rob 5 2)
def targets : List Aimed := [⟨"Ferry Steps",⟨60/100,97/100⟩,false⟩,⟨"Long Causeway",⟨40/100,80/100⟩,true⟩,⟨"Pump House",⟨60/100,97/100⟩,false⟩,⟨"Sunken Chapel",⟨60/100,97/100⟩,false⟩,⟨"Reeve's Sluice",⟨45/100,85/100⟩,true⟩]
/-- The target for the share of finished campaigns. -/
def enough : Band := ⟨1/2,95/100⟩
def health : Health := {least := 60,floor := 29}
def troubles (l : List (Roster.State Class)) : Nat := l.countP fun c => !(health.check c.history).isEmpty
def biased (l : List Forecast) (percent : Rat) : List Forecast := l.map fun x => {x with mean := x.mean+percent/100}
def wins_ (l : Games) : Games := l.filter won
def shots (l : List Games) : List Forecast := l.flatMap fun x => x.flatMap (·.forecasts)
/-- In how many of ten groups of forecasts the test finds a shown chance that is five points too high. -/
def caught (l : List Forecast) (percent : Rat) : Nat := let n := l.length/10; (List.range 10).countP fun k => !Forecast.fits (biased ((l.drop (k*n)).take n) percent)

def bands : List (Knob Class) := [⟨"health",fun k => k.health,fun k v => {k with health := v.toNat},7,10⟩,⟨"steps",fun k => k.steps,fun k v => {k with steps := v.toNat},5,8⟩,
  ⟨"aim",fun k => k.aim,fun k v => {k with aim := v.toNat},70,85⟩,⟨"damage",fun k => k.damage,fun k v => {k with damage := v.toNat},2,4⟩]
def knobs : List (Knob Prices) := [⟨"price of a recruit",fun r => r.recruit,fun r v => {r with recruit := v.toNat},20,45⟩,⟨"pay for a win",fun r => r.win,fun r v => {r with win := v.toNat},55,90⟩,
  ⟨"upkeep",fun r => r.upkeep,fun r v => {r with upkeep := v.toNat},2,6⟩]
/-- With these prices the campaign still ends well for some captains. -/
def sound (r : Prices) : Bool := 1/6 ≤ finished (campaigns boards r steady 12)
def marks : List Lab.Mark := [⟨"steady on the ferry",89/100,5/100⟩,⟨"steady at the sluice",71/100,5/100⟩,⟨"finished campaigns",80/100,8/100⟩]
def now : List (String × Rat) := [("steady on the ferry",(rates usual_).getD 0 0),("steady at the sluice",(rates usual_).getD 4 0),("finished campaigns",finished normal)]
/-- Seconds of one beat: a turn of a new player takes two minutes, and the fastest one takes 40 seconds. -/
def pace (beat : String) (place tier : Nat) (q : Captain) : Flow.Measure :=
  let l := (series_ ((boards.drop place).take 1 |>.map fun s => {s with mission := tiered s.mission tier}) [q] standard 40).flatten
  let n := ((l.map (·.round)).sum : Nat).toFloat/(max 1 l.length).toFloat
  {beat,best := some (40*n),usual := some (75*n)}
def measures : List Flow.Measure := [pace "First steps" 0 0 careless,pace "Broken jetty" 0 0 steady,pace "Pump house" 2 0 careless,pace "Chapel yard" 3 0 careless,pace "Causeway" 1 0 steady,pace "Reeve's wheel" 4 1 steady]

/-! ## The brief -/

def brief : List (Brief Nat) := [
  ⟨1,"Rules of an attack",[``style,``attack,``Style.hit,``Hit.fellsIn],[
    .sample "Each chance to hit lies between 5 and 95 percent and never grows with cover or distance"
      ((wardens ++ drowned).all fun k => [0,20,40].all fun c => (List.range 11).all fun r => let hit := style.hit k; 5 ≤ hit c r && hit c r ≤ 95 && hit (c+20) r ≤ hit c r && hit c (r+1) ≤ hit c r),
    .sample "A stack of peat halves the usual shot of a Lampshot"
      (2*style.hit lamp 40 5 ≤ style.hit lamp 0 5),
    .sample "No warden fells a fresh Husk in cover with one attack in nine of ten cases"
      (wardens.all fun k => (attack k husk 20 (min k.near 3)).fellsIn husk.health 1 ≤ 9/10),
    .sample "Each warden fells a fresh Husk in cover with four attacks in at least one of three cases"
      (wardens.all fun k => 1/3 ≤ (attack k husk 20 (min k.near 3)).fellsIn husk.health 4),
    .review "Watch whether a new player reads the panel before the first shot."]⟩,
  ⟨2,"Forecast",[``shots,``Forecast.fits],[
    .sample "The attacks of the simulation fit the shown chances"
      (Forecast.fits (shots usual_) 4),
    .sample "The same test finds a shown chance that is five points too high in nine of ten groups of attacks"
      (9 ≤ caught (shots usual_) 5)]⟩,
  ⟨3,"Strike back",[``duel],[
    .sample "A Pikeward loses at most one of ten points of health in an exchange with a Husk"
      (9*pike.health ≤ 10*(duel pike husk).mean fun x => x.1),
    .sample "A Husk that attacks a Pikeward loses more health than the Pikeward in the mean"
      ((pike.health : Rat)-(duel husk pike).mean (fun x => x.2) < (husk.health : Rat)+2-(duel husk pike).mean fun x => x.1)]⟩,
  ⟨4,"Boards",[``boards,``level],[
    .sample "The squad reaches each goal of each mission"
      (boards.all fun s => s.cutOff == []),
    .sample "No single cell cuts the squad off from a goal"
      (boards.all fun s => s.chokepoints == []),
    .sample "From each dry cell the next cover is at most nine steps away"
      (boards.all fun s => s.exposed 9 == []),
    .sample "A Bogrunner reaches more cells than a Pikeward on a board with water"
      (walks (boards.getD 1 default) pike < walks (boards.getD 1 default) bog),
    .review "Walk through each map with the camera of the game. Note each place without a name."]⟩,
  ⟨5,"Sight and cover",[``prepare,``layout,``Board.shelter],[
    .sample "Two cells see each other or neither sees the other"
      (boards.all fun s => twoWay s.ground.sight),
    .sample "A reed bale protects from the front and not from the side"
      (let s := (boards.getD 0 default).ground.sight; s.cover? (cell 5 4) (cell 2 3) == some 20 && s.cover? (cell 2 0) (cell 2 3) == some 0),
    .sample "The ferry house hides one bank from the other"
      (!(boards.getD 0 default).ground.sight.sees (cell 4 1) (cell 10 1))]⟩,
  ⟨6,"Rule of the drowned",[``Site.enemy,``Site.threat,``surprises,``forecastsKept,``legalRuns],[
    .sample "No foe hits a warden on a cell without the mark of the threat"
      (boards.all fun s => surprises s 40 = 0),
    .sample "At least three of four shown targets stay true until the foe acts"
      (3/4 ≤ forecastsKept boards 20),
    .sample "No unit of the simulation stands in a solid or on another unit"
      (legalRuns boards 20),
    .review "Ask players what a foe does next. Compare the answers with the rule."]⟩,
  ⟨7,"Groups that wake",[``Site.watchers,``Site.seenStarts],[
    .sample "No foe sees the squad at the start of a mission without a guarded place"
      ((boards.filter (·.mission.task.goals.all (· matches .rout | .touch _ | .leave ..))).all (·.seenStarts == [])),
    .sample "In the first mission no cell within six steps wakes two groups"
      ((boards.take 1).all (·.ambushes 6 == []))]⟩,
  ⟨8,"Classes",[``wardens,``bands,``service],[
    .sample "Each number of a class lies in its range"
      (wardens.all fun k => outside bands k == []),
    .sample "Each class has a foe that it handles better than the mean of all classes, and a foe that it handles worse than its best one by a third"
      (wardens.all fun a => let l := drowned.map (service a); l.any (fun x => 3*x ≤ 2*(l.foldl max 0))),
    .sample "No class is worse than one other class against every foe in damage, safety and reach at once"
      (dead (wardens.map (·.name)) (List.range 9) (fun n i => ((wardens.find? (·.name == n)).map fun k => if i < 4 then service k (drowned.getD i husk) else if i < 8 then -pain k (drowned.getD (i-4) husk) else (k.steps : Rat)*(if k.light then 2 else 1)+k.reach+k.aid).getD 0) == []),
    .review "Ask each player which class they would leave at home."]⟩,
  ⟨9,"Squads",[``squads,``lineups_],[
    .sample "No squad is the best one in every mission"
      (dominant (List.range squads.length) (List.range 5) (cellOf lineups_) == []),
    .sample "At least three squads win each mission in three of ten games or more"
      ((List.range 5).all fun m => 3 ≤ fitSquads lineups_ m (3/10)),
    .sample "One veteran alone wins at most one of ten games in each mission"
      (!(alone 30).isEmpty && (alone 30).all (· ≤ 1/10))]⟩,
  ⟨10,"Missions",[``missions,``tiered,``targets,``standard_],[
    .sample "No mission has a closed cell, a goal out of reach or an arrival without a warning"
      (boards.all fun s => s.rules.faults s.mission.task (s.mission.opening standard (.ofSeed fresh)) == []),
    .sample "The captain who thinks ahead wins each mission as often as planned"
      (offTarget targets (standard_.map score) == []),
    .sample "After each hard mission the next one is easier"
      (restless targets (rates standard_) (1/100) == []),
    .sample "Each mission of the simulation ends before or with its last turn"
      ((List.zip missions usual_).all fun (m,l) => l.all fun b => b.won.isSome && b.round ≤ m.task.limit),
    .sample "The missions have five different goals"
      ((missions.map fun m => m.task.goals.map fun | .touch l => (1,l.length) | .leave .. => (2,0) | .hold .. => (3,0) | _ => (0,0)).eraseDups.length = 5),
    .review "Note where a real player gives up."]⟩,
  ⟨11,"Skill and luck",[``planner,``steady,``careless_,``beginner_],[
    .sample "In the mean over the missions, a captain who thinks ahead wins at least fifteen points more than a careless one"
      (average (rates careless_)+15/100 ≤ average (rates standard_)),
    .sample "In the mean the careless captain wins ten points more than the beginner"
      (average (rates beginner_)+1/10 ≤ average (rates careless_)),
    .sample "In the mean over the missions, dice explain less than nine of ten parts of the results"
      (average ((List.range 5).map fun i => luckPart ([standard_,careless_,beginner_].map fun l => (rates l).getD i 0)) ≤ 9/10)]⟩,
  ⟨12,"Lazy plans",[``camper_,``rusher_],[
    .sample "A squad that stands and waits loses at least four of ten games in each mission"
      ((rates camper_).all (· ≤ 6/10)),
    .sample "In the mean over the missions, a squad that only runs to the goal wins at least fifteen points less than the captain who thinks ahead"
      (average (rates rusher_)+15/100 ≤ average (rates standard_)),
    .review "Ask good players for the laziest plan that works."]⟩,
  ⟨13,"Length",[``minutes,``phases],[
    .sample "Eight of ten won games take between five and eighteen minutes"
      ((usual_.map wins_).all fun l => 5 ≤ minutes l 10 && minutes l 90 ≤ 18),
    .sample "Nine of ten phases of the drowned take at most twelve seconds"
      (usual_.all fun l => phaseSeconds ((quantile 90 (phases l)).getD 99) ≤ 12),
    .review "Measure the time that a player thinks. Sixteen seconds for a warden is a guess."]⟩,
  ⟨14,"Growth and loss",[``grown,``enough,``normal,``robbed],[
    .sample "Clearly more than half of the campaigns reach the end, and some do not"
      (enough.judge (normal.countP (·.finished prices.rules)) normal.length == .inside),
    .sample "The loss of two veterans in the middle costs at most twenty points of the finished campaigns"
      (finished normal ≤ finished robbed+2/10),
    .sample "Half of the campaigns lose between six and sixteen wardens"
      (((quantile 50 (normal.map (·.lost.length))).any fun n => 6 ≤ n && n ≤ 16)),
    .review "Ask a player who fell and whether they remember the name."]⟩,
  ⟨15,"Lamp oil",[``prices,``Prices.rules,``boss,``normal],[
    .sample "No campaign starves, floods or runs away with money"
      (troubles normal = 0),
    .sample "Players spend at least half of the oil that they earn"
      (normal.all fun c => c.earned ≤ 2*c.stock.spent),
    .sample "No price at an end of its range breaks the campaign"
      (stress knobs prices sound == [])]⟩,
  ⟨16,"Weapons that need a load",[``Class.at_],[
    .sample "Each warden starts with a loaded weapon and shoots at least twice before a new load"
      (wardens.all fun k => (k.at_ 0).kind.clip = k.clip && (k.reach = 1 || 2 ≤ k.clip))]⟩,
  ⟨17,"Undo and save",[``trail,``remember,``Rules.rounds_add,``reload],[
    .sample "The player takes back a walk that shows nothing new"
      ((trail (boards.getD 0 default) (cell 0 4)).undo?.isSome),
    .sample "The player cannot take back a walk that wakes a group"
      ((trail (boards.getD 0 default) (cell 4 5)).undo?.isNone),
    .sample "A loaded game rolls the same dice"
      (boards.all fun s => reload s fresh fresh)]⟩,
  ⟨18,"Camera",[``cam,``frames,``hidden],[
    .sample "The close picture holds each walk of the slow classes, and the overview holds each shot"
      (frames closeUp 6 && frames overview 10),
    .sample "A wall hides at most twelve cells of a board from one side, and no cell from all four sides"
      ((List.zip missions boards).all fun (m,s) => hidden m s.ground [0] ≤ 12 && hidden m s.ground [0,1,2,3] = 0)]⟩,
  ⟨19,"Controls",[``nav,``pad],[
    .sample "The menus have no trap and no loss without a question"
      (nav.faults == []),
    .sample "Each page has a button for each command"
      (nav.pages.all fun p => pad.broken p == []),
    .sample "A walk with an attack needs at most five presses in the menus"
      (presses ["walk","strike"] ≤ 5),
    .review "Watch hands on a gamepad for one mission. The count leaves out the presses that move the cursor over the board."]⟩,
  ⟨20,"Pictures and sounds",[``look,``panel,``marksOf],[
    .sample "The panel shows each fact of the attack before the player confirms it"
      (facts.all panel.contains),
    .sample "Each color and each sound has one meaning"
      (look.faults == []),
    .sample "Players with a color vision deficiency can tell the marks apart"
      (look.confused mustDiffer 18 [.full,.red,.green,.blue] == []),
    .sample "Each color with a meaning has a shape of its own"
      (mustDiffer.all fun (a,b) => (marksOf.lookup a).isSome && (marksOf.lookup b).isSome && marksOf.lookup a != marksOf.lookup b),
    .sample "Text is large enough on a television and on a handheld"
      (sofa.small look == [] && hand.small look == []),
    .sample "Text is clear on its ground"
      ((look.look).clear "paper" "night" (9/2)),
    .sample "If a warden falls while a group wakes, the player hears both"
      (heard ["thud","crack","gurgle","lamp out"] == ["lamp out","gurgle"]),
    .review "Play with closed eyes and name each sound."]⟩,
  ⟨21,"Lessons",[``lessons,``offers],[
    .sample "No stage brings more than two new rules"
      (crowdedDebuts lessons 2 == []),
    .sample "Each new foe comes with an answer or after it"
      (unanswered threats offers answer == [])]⟩,
  ⟨22,"Flow of the first evening",[``flow],[
    .sample "Each beat has a time, a role and a strain"
      (flow.complete),
    .sample "The simulation contradicts no time and no strain"
      ((flow.clashes measures).isEmpty),
    .review "Watch the first evening of a new player."]⟩,
  ⟨23,"Saved results",[``marks,``now],[
    .sample "No result moved since the last review"
      (moved marks now == [])]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (wardens,drowned,style,missions,prices)
def fit : Brief.Basis := .fitted "The limit was set after the simulation showed the value."
def wish : Brief.Basis := .fitted "The designer wants this round number. The first simulations had shown the value before."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Reads a chance and knows what lowers it.",[.limit "Each chance to hit lies between 5 and 95 percent and never grows with cover or distance" (.derived [``Style.hit] "A chance that jumps cannot be learned."),
    .limit "A stack of peat halves the usual shot of a Lampshot" fit,
    .limit "No warden fells a fresh Husk in cover with one attack in nine of ten cases" fit,
    .limit "Each warden fells a fresh Husk in cover with four attacks in at least one of three cases" fit],[]⟩,
  ⟨2,"Trusts the shown numbers after a bad miss.",[.limit "The attacks of the simulation fit the shown chances" (.derived [``Style.blow] "The game must keep its word."),
    .limit "The same test finds a shown chance that is five points too high in nine of ten groups of attacks" (.assumed "No source and no play test supports this number.")],[]⟩,
  ⟨3,"Thinks twice before an attack with a pike.",[.limit "A Pikeward loses at most one of ten points of health in an exchange with a Husk" fit,
    .limit "A Husk that attacks a Pikeward loses more health than the Pikeward in the mean" fit],[]⟩,
  ⟨4,"Finds two ways to each goal.",[.limit "The squad reaches each goal of each mission" (.derived [``boards] "A closed goal ends the campaign."),
    .limit "No single cell cuts the squad off from a goal" fit,
    .limit "From each dry cell the next cover is at most nine steps away" fit,
    .limit "A Bogrunner reaches more cells than a Pikeward on a board with water" (.derived [``bog] "This is the reason to take the class.")],[]⟩,
  ⟨5,"Looks for the flank.",[.limit "Two cells see each other or neither sees the other" (.derived [``prepare] "A shot without an answer looks like an error."),
    .limit "A reed bale protects from the front and not from the side" (.derived [``Board.shelter] "A flank must be worth the way."),
    .limit "The ferry house hides one bank from the other" fit],[]⟩,
  ⟨6,"Can say what a foe does next.",[.limit "No foe hits a warden on a cell without the mark of the threat" (.derived [``Rules.dangers] "A hit on a safe cell breaks the promise."),
    .limit "At least three of four shown targets stay true until the foe acts" fit,
    .limit "No unit of the simulation stands in a solid or on another unit" (.derived [``Rules.broken] "The rules must hold in each state.")],[]⟩,
  ⟨7,"Wakes one group at a time.",[.limit "No foe sees the squad at the start of a mission without a guarded place" (.derived [``Site.seenStarts] "The player must act first."),
    .limit "In the first mission no cell within six steps wakes two groups" fit],["In three later missions some cells within six steps wake two groups."]⟩,
  ⟨8,"Has a use for each warden.",[.limit "Each number of a class lies in its range" (.derived [``bands] "The ranges are the plan."),
    .limit "Each class has a foe that it handles better than the mean of all classes, and a foe that it handles worse than its best one by a third" fit,
    .limit "No class is worse than one other class against every foe in damage, safety and reach at once" fit],[]⟩,
  ⟨9,"Changes the squad for a mission.",[.limit "No squad is the best one in every mission" wish,
    .limit "At least three squads win each mission in three of ten games or more" fit,
    .limit "One veteran alone wins at most one of ten games in each mission" wish],[]⟩,
  ⟨10,"Fears each mission a little and wins most of them.",[.limit "No mission has a closed cell, a goal out of reach or an arrival without a warning" (.derived [``Rules.faults] "These are errors in the data."),
    .limit "The captain who thinks ahead wins each mission as often as planned" fit,
    .limit "After each hard mission the next one is easier" wish,
    .limit "Each mission of the simulation ends before or with its last turn" (.derived [``missions] "A mission without an end is an error."),
    .limit "The missions have five different goals" fit],["Each mission of the simulation loses between one and two wardens in the mean. Nobody knows whether players accept this."]⟩,
  ⟨11,"Blames the plan and not the dice.",[.limit "In the mean over the missions, a captain who thinks ahead wins at least fifteen points more than a careless one" fit,
    .limit "In the mean the careless captain wins ten points more than the beginner" fit,
    .limit "In the mean over the missions, dice explain less than nine of ten parts of the results" fit],[]⟩,
  ⟨12,"Learns that waiting and running both fail.",[.limit "A squad that stands and waits loses at least four of ten games in each mission" fit,
    .limit "In the mean over the missions, a squad that only runs to the goal wins at least fifteen points less than the captain who thinks ahead" fit],[]⟩,
  ⟨13,"Finishes a mission in one sitting.",[.limit "Eight of ten won games take between five and eighteen minutes" fit,
    .limit "Nine of ten phases of the drowned take at most twelve seconds" fit],[]⟩,
  ⟨14,"Misses a fallen warden and goes on.",[.limit "Clearly more than half of the campaigns reach the end, and some do not" fit,
    .limit "The loss of two veterans in the middle costs at most twenty points of the finished campaigns" wish,
    .limit "Half of the campaigns lose between six and sixteen wardens" fit],["Three of ten campaigns end with fewer than four wardens.","With 400 campaigns for each case, the loss of two veterans costs about eight points of the finished campaigns."]⟩,
  ⟨15,"Chooses between a recruit and a better weapon.",[.limit "No campaign starves, floods or runs away with money" fit,
    .limit "Players spend at least half of the oil that they earn" fit,
    .limit "No price at an end of its range breaks the campaign" fit],[]⟩,
  ⟨16,"Counts the shots.",[.limit "Each warden starts with a loaded weapon and shoots at least twice before a new load" (.derived [``Class.at_] "Nobody may start without a weapon.")],[]⟩,
  ⟨17,"Tries a walk without fear.",[.limit "The player takes back a walk that shows nothing new" (.derived [``remember] "A slip of the hand is no decision."),
    .limit "The player cannot take back a walk that wakes a group" (.derived [``remember] "Undo must not scout."),
    .limit "A loaded game rolls the same dice" (.derived [``Rules.rounds_add] "A second try must need a new plan.")],[]⟩,
  ⟨18,"Sees each cell of the choice.",[.limit "The close picture holds each walk of the slow classes, and the overview holds each shot" (.derived [``cam] "The player must see each cell of a choice."),
    .limit "A wall hides at most twelve cells of a board from one side, and no cell from all four sides" fit],[]⟩,
  ⟨19,"Ends a turn without a wrong press.",[.limit "The menus have no trap and no loss without a question" (.derived [``nav] "A loss by accident is no decision."),
    .limit "Each page has a button for each command" (.derived [``pad] "A command without a button does not exist."),
    .limit "A walk with an attack needs at most five presses in the menus" fit],[]⟩,
  ⟨20,"Knows the state of the board at one look.",[.limit "The panel shows each fact of the attack before the player confirms it" (.derived [``panel] "A hidden fact makes the chance a lie."),
    .limit "Each color and each sound has one meaning" (.derived [``look] "Two meanings confuse."),
    .limit "Players with a color vision deficiency can tell the marks apart" (.assumed "No source and no play test supports this number."),
    .limit "Each color with a meaning has a shape of its own" (.derived [``marksOf] "Some players see only gray."),
    .limit "Text is large enough on a television and on a handheld" (.assumed "No source and no play test supports this number."),
    .limit "Text is clear on its ground" (.reported "WCAG 2.2, success criterion 1.4.3" "Normal text needs a contrast of at least 4.5 to 1."),
    .limit "If a warden falls while a group wakes, the player hears both" (.derived [``urgent] "The loss is the most important news.")],["Without colors, the marks of the squad and of the foes have nearly the same brightness. Only the shapes tell them apart."]⟩,
  ⟨21,"Learns one thing after another.",[.limit "No stage brings more than two new rules" wish,
    .limit "Each new foe comes with an answer or after it" wish],[]⟩,
  ⟨22,"Rests after a loss.",[.limit "Each beat has a time, a role and a strain" (.derived [``flow] "The checks need these data."),
    .limit "The simulation contradicts no time and no strain" fit],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩,
  ⟨23,"Finds the same game after an update.",[.limit "No result moved since the last review" fit],[]⟩]

/-! ## Broken versions for the slow samples -/

def few (q : Captain) (n : Nat := 20) : List Games := series_ boards [q] standard n
def at_ (l : List Piece) (m : Plan := ferry) : Site := {m with pieces := l}.site
def poor : Prices := {win := 0,consolation := 0,start := 0}
run_cmd do
  let rows := brief
  guardBrief (List.range' 1 23) rows
  guardBriefSamples rows ``brief (tries := 200) (tools := [``fresh,``runs,``grid,``twoWay]) (broken := [
    Brief.fails "The squad reaches each goal of each mission" ((at_ [⟨"dam",.wall,16,18,0,24⟩]).cutOff == []),
    Brief.fails "No single cell cuts the squad off from a goal" ((at_ [⟨"dam",.wall,16,18,0,10⟩,⟨"dam",.wall,16,18,12,24⟩]).chokepoints == []),
    Brief.fails "From each dry cell the next cover is at most nine steps away" ((at_ [⟨"one bale",.bale,0,2,0,2⟩]).exposed 9 == []),
    Brief.fails "A Bogrunner reaches more cells than a Pikeward on a board with water"
      (walks (at_ []) {pike with steps := 8} < walks (at_ []) {bog with steps := 5}),
    Brief.fails "Two cells see each other or neither sees the other"
      (let s := (prepare []).sight; twoWay {s with table := s.table.set! (5*grid.size+6) 0}),
    Brief.fails "A reed bale protects from the front and not from the side" ((prepare []).sight.cover? (cell 5 4) (cell 2 3) == some 20),
    Brief.fails "The ferry house hides one bank from the other" (!(prepare []).sight.sees (cell 4 1) (cell 10 1)),
    Brief.fails "No foe hits a warden on a cell without the mark of the threat" (boards.all fun s => surprises s 5 (fun _ _ => []) = 0),
    Brief.fails "No mission has a closed cell, a goal out of reach or an arrival without a warning"
      (let s := at_ ferry.pieces {ferry with waves := [(12,[(husk,cell 0 1)])]}; s.rules.faults s.mission.task (s.mission.opening standard (.ofSeed 1)) == []),
    Brief.fails "At least three of four shown targets stay true until the foe acts" (3/4 ≤ forecastsKept boards 20 true),
    Brief.fails "No unit of the simulation stands in a solid or on another unit" (legalRuns [at_ ferry.pieces {ferry with start := [cell 1 5,cell 1 5,cell 1 5,cell 1 5]}] 5),
    Brief.fails "No foe sees the squad at the start of a mission without a guarded place" ((at_ ferry.pieces {ferry with start := [cell 6 5]}).seenStarts == []),
    Brief.fails "In the first mission no cell within six steps wakes two groups" ((at_ [] {ferry with foes := [(husk,cell 4 5,1),(husk,cell 4 7,2)]}).ambushes 6 == []),
    Brief.fails "The player takes back a walk that shows nothing new" ((trail (at_ []) (cell 4 5)).undo?.isSome),
    Brief.fails "The player cannot take back a walk that wakes a group" ((trail (at_ []) (cell 0 4)).undo?.isNone),
    Brief.fails "A loaded game rolls the same dice" (boards.all fun s => reload s 1 2),
    Brief.fails "A wall hides at most twelve cells of a board from one side, and no cell from all four sides"
      (let m := {ferry with pieces := [⟨"long wall",.wall,2,30,10,12⟩]}; hidden m (prepare m.pieces) [0,1,2,3] = 0 && hidden m (prepare m.pieces) [0] ≤ 12),
    Brief.fails "The attacks of the simulation fit the shown chances" (Forecast.fits (biased (shots (few steady)) 5) 4),
    Brief.fails "The same test finds a shown chance that is five points too high in nine of ten groups of attacks" (9 ≤ caught (shots (few steady)) 0),
    Brief.fails "No squad is the best one in every mission" (dominant [0,1] (List.range 5) (cellOf [[1,1,1,1,1],[0,0,0,0,0]]) == []),
    Brief.fails "At least three squads win each mission in three of ten games or more" (let t := lineups 10 (List.replicate 5 [mend,mend]); (List.range 5).all fun m => 3 ≤ fitSquads t m (3/10)),
    Brief.fails "One veteran alone wins at most one of ten games in each mission" ((rates (series_ boards [steady] [{pike with health := 90,damage := 9}] 20)).all (· ≤ 1/10)),
    Brief.fails "The captain who thinks ahead wins each mission as often as planned" (offTarget targets ((few beginner 100).map score) == []),
    Brief.fails "After each hard mission the next one is easier" (restless targets [1/2,1/2,1/2,1/2,1/2] (1/100) == []),
    Brief.fails "Each mission of the simulation ends before or with its last turn" (boards.all fun s => (s.rounds [steady] 1 (s.mission.opening standard (.ofSeed fresh))).won.isSome),
    Brief.fails "In the mean over the missions, a captain who thinks ahead wins at least fifteen points more than a careless one" (let l := rates (few careless); average l+15/100 ≤ average l),
    Brief.fails "In the mean the careless captain wins ten points more than the beginner" (average (rates (few careless))+1/10 ≤ average (rates (few beginner))),
    Brief.fails "In the mean over the missions, dice explain less than nine of ten parts of the results" (luckPart [1/2,1/2,1/2] ≤ 9/10),
    Brief.fails "A squad that stands and waits loses at least four of ten games in each mission" ((rates (few steady)).all (· ≤ 6/10)),
    Brief.fails "In the mean over the missions, a squad that only runs to the goal wins at least fifteen points less than the captain who thinks ahead" (average (rates (few steady))+15/100 ≤ average (rates (few rusher))),
    Brief.fails "Eight of ten won games take between five and eighteen minutes" (((few steady).map wins_).all fun l => 5 ≤ minutes l 10 60 && minutes l 90 60 ≤ 18),
    Brief.fails "Nine of ten phases of the drowned take at most twelve seconds" ((few steady).all fun l => phaseSeconds ((quantile 90 (phases l)).getD 99) look 20 ≤ 12),
    Brief.fails "Clearly more than half of the campaigns reach the end, and some do not" (enough.judge ((campaigns boards poor steady 20).countP (·.finished poor.rules)) 20 == .inside),
    Brief.fails "The loss of two veterans in the middle costs at most twenty points of the finished campaigns"
      (finished (campaigns boards prices steady 20) ≤ finished (campaigns boards prices steady 20 fun n s => Roster.rob n 2 n s)+2/10),
    Brief.fails "Half of the campaigns lose between six and sixteen wardens" ((quantile 50 ((campaigns boards {prices with strikes := 0} beginner 20).map (·.lost.length))).any fun n => 6 ≤ n && n ≤ 16),
    Brief.fails "No campaign starves, floods or runs away with money" (troubles (campaigns boards poor steady 20) = 0),
    Brief.fails "Players spend at least half of the oil that they earn" ((campaigns boards {prices with win := 500} steady 10).all fun c => c.earned ≤ 2*c.stock.spent),
    Brief.fails "No price at an end of its range breaks the campaign" (sound poor),
    Brief.fails "No result moved since the last review" (moved marks (now.take 0) == []),
    Brief.fails "The simulation contradicts no time and no strain" ((flow.clashes [{beat := "First steps",best := some 4000}]).isEmpty)])
  guardBriefMap rows (Brief.MapTopic.balance ++ Brief.MapTopic.squads ++ Brief.MapTopic.rosters ++ Brief.MapTopic.direction) [("Rules",[1,2,3,5,6]),("Parameters",[8,15]),("Win rate target",[14]),("Choices",[8]),("Combinations",[9]),
    ("Income and prices",[15]),("Saved results",[23]),("Hit chance and damage",[1,3]),("Shown chance and real result",[2]),("Classes",[8]),("Boards",[4]),("Cover and sight",[5]),("Enemy rule that players can read",[6]),
    ("Threatened cells",[6]),("Groups that wake",[7]),("Goals and turn limit",[10]),("Reinforcements with a warning",[10]),("Win rate of each mission",[10]),("Skill against luck",[11]),("Waiting and running",[12]),
    ("Different winning squads",[9]),("Undo and reload",[17]),("Mission length",[13]),("Lasting loss",[14]),("Recruits, pay and upgrades",[15]),("Growth",[14]),("Flow of play",[22])]
  guardBriefFlow aims 22 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 23)
end GamelibTest.PeatlightWardens
