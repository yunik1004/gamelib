import Gamelib.Interaction.Buffer
import Gamelib.Interaction.Layout.Frame
import Gamelib.Interaction.Menu.Flash
import Gamelib.Presentation.Puppet.Track
import Gamelib.Simulation.TileMatch
import Gamelib.Space.AreaMap
import Gamelib.Space.CameraShake
import Gamelib.Tactic.Brief.Puzzles
import Gamelib.Tactic.Brief.Probe
import Gamelib.Time.Capacity.Peak.Basic
import Gamelib.Verification.Balance.Audit
import Gamelib.Verification.Balance.Campaign
import Gamelib.Verification.Save.Basic

/-!
# Kiln Street | A match-three puzzle in thirteen levels

The player swaps glazed tiles on the shelves of old kilns. Three equal tiles in a line fall out, the others drop, and new ones come from above. Lines of four or five and crossing lines
make tiles with powers. Each level has goals and a limit of moves: tiles of a color, soot below the tiles, crates, clamps and jugs that must reach the bottom.

The rules of the board are the default rules of `TileMatch`. The simulated players follow simple rules and are not people. Each rate holds for these players and these seeds only.
-/
set_option maxRecDepth 4000

namespace GamelibTest.KilnStreet
open Gamelib Gamelib.DesignDoc Gamelib.Lab Gamelib.TileMatch

/-! ## Levels -/

/-- A row power is a rod along its line, a column power a rod across, a burst an ember, and a prism takes a color. Soot is a layer below the tiles and a jug is a drop piece. -/
def rules : Rules := {}
def z (x y : Nat) (w h : Nat := 1) : Zone := ⟨x,y,w,h⟩
def firstFiring : Level := {name := "First Firing",height := 7,colors := 4,goals := [⟨.color 1,14⟩,⟨.color 3,14⟩],moves := 20}
def longShelf : Level := {name := "Long Shelf",width := 8,height := 7,goals := [⟨.color 1,24⟩,⟨.color 2,24⟩],moves := 18}
def splitKiln : Level := {name := "Split Kiln",holes := [z 3 3 1 2],goals := [⟨.color 3,24⟩,⟨.color 4,24⟩],moves := 19}
def hearth : Level := {name := "Sooty Hearth",under := [(z 2 3 3 3,1)],goals := [⟨.under,9⟩],moves := 11}
def crateYard : Level := {name := "Crate Yard",crates := [(z 1 5 5 1,1)],goals := [⟨.crate,5⟩,⟨.color 5,15⟩],moves := 11}
def teaBreak : Level := {name := "Tea Break",colors := 4,crates := [(z 3 4,2)],goals := [⟨.color 2,30⟩,⟨.color 4,30⟩],moves := 11}
def clampRow : Level := {name := "Iron Clamps",clamps := [(z 1 4 5 1,1)],under := [(z 1 4 5 1,1)],goals := [⟨.under,5⟩,⟨.color 1,18⟩],moves := 17}
def flue : Level := {name := "The Flue",holes := [z 3 3 1 2],under := [(z 1 5 5 3,1)],crates := [(z 2 3 1 2,2),(z 4 3 1 2,2)],goals := [⟨.under,15⟩,⟨.crate,4⟩],moves := 12}
def firstJug : Level := {name := "Two Jugs",drops := [2,4],goals := [⟨.drop,2⟩],moves := 19}
def crackedFloor : Level := {name := "Cracked Floor",holes := [z 0 3 1 2,z 6 3 1 2],crates := [(z 2 4 3 1,2)],clamps := [(z 1 6,1),(z 5 6,1)],drops := [3],goals := [⟨.drop,1⟩,⟨.crate,3⟩,⟨.color 2,20⟩],moves := 16}
def quietShelf : Level := {name := "Quiet Shelf",width := 8,colors := 4,under := [(z 3 3 2 2,2)],goals := [⟨.under,8⟩,⟨.color 1,20⟩],moves := 13}
def nightFiring : Level := {name := "Night Firing",holes := [z 0 0,z 6 0],under := [(z 1 4 5 1,1),(z 1 5 2 2,1),(z 3 5 1 2,2),(z 4 5 2 2,1),(z 1 7 5 1,1)],crates := [(z 1 3 5 1,2)],clamps := [(z 2 6,1),(z 4 6,1)],drops := [3],goals := [⟨.under,20⟩,⟨.crate,5⟩,⟨.drop,1⟩],moves := 17}
def cellar : Level := {name := "Cellar",width := 8,holes := [z 3 4 2 1],crates := [(z 0 4 3 1,2),(z 5 4 3 1,2)],clamps := [(z 3 3 2 1,1)],under := [(z 0 6 8 2,1)],goals := [⟨.under,16⟩,⟨.crate,6⟩],moves := 23}
def levels : List Level := [firstFiring,longShelf,splitKiln,hearth,crateYard,teaBreak,clampRow,flue,firstJug,crackedFloor,quietShelf,nightFiring,cellar]
def kiln (l : Level) : Engine := l.engine rules

def novice : Player := ⟨"a player who often takes any legal swap",40,0⟩
def usual : Player := ⟨"a usual player",85,0⟩
def planner : Player := ⟨"a player who looks ahead",100,4⟩

/-! ## Results. All rates read these games. The games have no limit of moves, so one game answers the question for each limit. -/

def fresh : Nat := 501000000
def games (l : Level) (p : Player) (n : Nat) : List Game := (kiln l).games p n fresh
structure Row where
  level : Level
  novice : List Game
  usual : List Game
  planner : List Game
  deriving Inhabited
def table : List Row := levels.map fun l => ⟨l,games l novice 160,games l usual 400,games l planner 80⟩
def score (r : Row) (g : List Game) : Score := scoreIn r.level.moves (g.map (·.left))
def rate (r : Row) (g : List Game) : Rat := (score r g).rate
def row (t : List Row) (l : Level) : Row := (t.find? (·.level.name == l.name)).getD default
def share (l : List Game) (ok : Game → Bool) : Rat := (l.countP ok : Nat)/(max 1 l.length : Nat)

/-- The intended rate of the usual player. -/
def targets : List Aimed := [⟨"First Firing",⟨97/100,1⟩,false⟩,⟨"Long Shelf",⟨3/4,1⟩,false⟩,⟨"Split Kiln",⟨6/10,95/100⟩,false⟩,⟨"Sooty Hearth",⟨3/4,1⟩,false⟩,⟨"Crate Yard",⟨7/10,1⟩,false⟩,
  ⟨"Tea Break",⟨85/100,1⟩,false⟩,⟨"Iron Clamps",⟨1/2,85/100⟩,false⟩,⟨"The Flue",⟨1/4,65/100⟩,true⟩,⟨"Two Jugs",⟨1/2,9/10⟩,false⟩,⟨"Cracked Floor",⟨4/10,8/10⟩,false⟩,⟨"Quiet Shelf",⟨85/100,1⟩,false⟩,
  ⟨"Night Firing",⟨1/4,65/100⟩,true⟩,⟨"Cellar",⟨2/10,65/100⟩,true⟩]
def hardOnes : List Level := [flue,nightFiring,cellar]
def rates (t : List Row) (g : Row → List Game := (·.usual)) : List Rat := t.map fun r => rate r (g r)
/-- The levels of the main road. The cellar is the last level of the list and optional. -/
def main_ (l : List α) : List α := l.dropLast

/-! ## Powers and boosters -/

def goalLevels : List Level := levels.filter fun l => l.name != firstJug.name
def meadow : Engine := kiln {name := "test shelf",width := 8,goals := [],moves := 1}
/-- Boosters with extra moves and with powers on the start board. -/
def boosters : List (String × Nat × List Nat) := [("Five moves",5,[]),("Warm start",0,[1,3]),("Prism",0,[4])]
def boosted (l : Level) (b : String × Nat × List Nat) (n : Nat) : Rat := rateIn (l.moves+b.2.1) ((sweep n fun k => ((kiln l).play usual.pick (fresh+k) 45 (·.place b.2.2 (fresh+k))).left))
def lifts (n : Nat) (shop : List (String × Nat × List Nat) := boosters) : List (String × List (Rat × Rat)) :=
  let bare := hardOnes.map (boosted · ("",0,[]) n)
  shop.map fun b => (b.1,bare.zip (hardOnes.map (boosted · b n)))
/-- The start boards from which the search finds a win. It knows the next tiles. -/
def solved (l : Level) (runs wide : Nat) : Nat := (powerOf (fun k => ((kiln l).winFrom? k wide).isSome) runs fresh).1

/-! ## The street: order, gates and stars -/

/-- Stars for the moves that are left: one for a win, two for a tenth and three for a fourth of the moves. -/
def stars (l : Level) (left : Nat) : Nat := 1+(if l.moves ≤ 10*left then 1 else 0)+(if l.moves ≤ 4*left then 1 else 0)
/-- Stars that open The Flue and Night Firing. -/
def gates : List Nat := [0,0,0,0,0,0,0,7,0,0,0,11]
/-- A win is a fact. The next level opens after it, and the cellar opens after the sixth level. -/
def street : AreaMap String String :=
  let road := main_ (levels.map (·.name))
  {places := levels.map (·.name),doors := (road.zip road.tail).flatMap (fun (a,b) => [⟨a,b,[a],[],[]⟩,⟨b,a,[],[],[]⟩]) ++ [⟨teaBreak.name,cellar.name,[teaBreak.name],[],[]⟩,⟨cellar.name,teaBreak.name,[],[],[]⟩],
    finds := levels.map fun l => ⟨l.name,l.name,[],[]⟩}
def done (s : AreaMap.Spot String String) : Bool := s.held.contains nightFiring.name

/-! ## Lives, coins and the way through the street -/

/-- Five lives. One comes back each 25 minutes. -/
def lives : Recharge := {capacity := 5,period := 1500}
/-- The price of five more moves for the first, second and later time in one try. -/
def prices : List Nat := [60,120,240]
def moveSeconds : Nat := 5
/-- A try draws one of the recorded games. The first win of a level pays 10 coins and one more for each move that is left. After two losses in a level the player buys five moves for a near loss, if the coins suffice. -/
def road (t : List Row) (g : Row → List Game) (gates : List Nat := gates) : Campaign.Road :=
  let pools := ((main_ t).map fun r => (r.level,((g r).map (·.need?)).toArray)).toArray
  {stages := pools.size,gates,lives := some lives,coins := 40,attempt := fun t d =>
    let (l,p) := pools.getD t.stage default
    let need := (p.getD (d.roll p.size).1 none).getD 1000
    let buys := l.moves < need && need ≤ l.moves+5 && 2 ≤ t.losses && prices.headD 0 ≤ t.coins
    let won := need ≤ l.moves || buys
    {won,seconds := moveSeconds*min need (l.moves+if buys then 5 else 0)+15,stars := stars l (l.moves-need),pay := if won && t.stars == 0 then 10+(l.moves-need) else 0,cost := if buys then prices.headD 0 else 0}}
/-- A player who stops for good after a loss: never after the first two, then in 3 of 100 cases. -/
def restless_ (losses : Nat) : Nat := if losses ≤ 2 then 0 else 3
def commuter : Campaign.Habit := {name := "two rides of 12 minutes",visits := 2,seconds := 720}
def evening : Campaign.Habit := {name := "one evening of 40 minutes",visits := 1,seconds := 2400}
def impatient : Campaign.Habit := {commuter with name := "two rides and little patience",stops := restless_}
def ways (t : List Row) (g : Row → List Game) (h : Campaign.Habit) : List Campaign.Journey := (road t g).travels h 60 200 fresh

/-! ## Time and feel. 60 ticks are a second. -/

/-- Ticks of each step of a cascade: the flash of the tiles, the fall and the landing. From the fourth step on the cascade runs faster, but no step takes less than 24 ticks. -/
def stepTicks (s : List Step) (fast : Nat := 2) (least : Nat := 24) : List Nat := s.zipIdx.map fun (x,k) => let n := 12+4*x.far+8; if k < 3 then n else max least (n/fast)
def swapTicks : Nat := 10
def ticks (s : List Step) (fast : Nat := 2) : Nat := swapTicks+(stepTicks s fast).sum
def cascades (t : List Row) : List (List Step) := t.flatMap fun r => r.usual.flatMap (·.steps.toList)

/-- A drag of at least `slop` pixels swaps with the neighbor in the main direction. A diagonal drag does nothing. -/
def dragTo (slop : Nat) (dx dy : Int) : Option (Int × Int) :=
  let (a,b) := (dx.natAbs,dy.natAbs)
  if max a b < slop || max a b < 2*min a b then none else if b < a then some (dx.sign,0) else some (0,dy.sign)
/-- A swap during a cascade waits for its end, but at most 20 ticks. -/
def waits (free pressed : Nat) : Option Nat := InputBuffer.firstEligible? ⟨free,free+1000,by omega⟩ pressed 20 0

/-- A screen with its width, height and pixels in a millimeter. -/
structure Phone where
  width : Nat
  height : Nat
  dense : Nat
def phones : List Phone := [⟨1080,2340,15⟩,⟨750,1334,13⟩,⟨1290,2796,18⟩]
def topBar (p : Phone) : FrameSpec := {vertical := .leading (p.height/8),margins := ⟨24,p.height/24,24,0⟩}
def tray (p : Phone) : FrameSpec := {vertical := .trailing (p.height/10),margins := ⟨24,0,24,p.height/40⟩}
def cellSize (p : Phone) (l : Level) : Nat := min ((p.width-24)/l.width) (p.height*6/10/l.height)
def shelf (p : Phone) (l : Level) : FrameSpec := {horizontal := .center (l.width*cellSize p l),vertical := .center (l.height*cellSize p l)}
/-- Every open cell is a widget, below the bar and above the tray. -/
def screen (p : Phone) (l : Level) : Panel Nat Unit Unit Nat :=
  let all : Rect := ⟨0,0,p.width,p.height⟩
  let b := ((shelf p l).place all).getD ⟨0,0,1,1⟩; let g := l.grid; let s := cellSize p l
  {viewport := all,widgets := g.cells.toList.map (fun i => {id := i,frame := ⟨b.x+(i%g.row-1)*s,b.y+(i/g.row-1)*s,s,s⟩,handle := fun _ _ => some i}) ++
    [{id := 1000,frame := ((topBar p).place all).getD ⟨0,0,1,1⟩,handle := fun _ _ => none},{id := 1001,frame := ((tray p).place all).getD ⟨0,0,1,1⟩,handle := fun _ _ => none}]}

def style : Menu.Style := {
  colors := [⟨"cobalt",⟨60,110,230⟩,"tile 1"⟩,⟨"leaf",⟨60,170,90⟩,"tile 2"⟩,⟨"ochre",⟨235,175,50⟩,"tile 3"⟩,⟨"ash",⟨225,228,232⟩,"tile 4"⟩,⟨"rose",⟨215,85,120⟩,"tile 5"⟩,⟨"kiln",⟨34,26,30⟩,"ground of the shelf"⟩,⟨"glow",⟨255,250,235⟩,"a tile that fires"⟩],
  faces := [⟨"goal",{size := 54},"numbers of goals and moves"⟩],
  sounds := (List.range 8).map fun k => ⟨s!"chime {k+1}",40-3*k,s!"step {k+1} of a cascade"⟩}
/-- The pitch of each chime in half tones above the first one: a scale of five notes. -/
def pitches : List Nat := [0,2,4,7,9,12,14,16]
def look : Menu.Look := style.look
def tileNames : List String := ["cobalt","leaf","ochre","ash","rose"]
/-- Each tile has an outline of its own. -/
def outlines : List (String × String) := [("cobalt","wave"),("leaf","leaf"),("ochre","round sun"),("ash","square"),("rose","bud with five points")]
def couples : List (String × String) := tileNames.zipIdx.flatMap fun (a,i) => (tileNames.drop (i+1)).map (a,·)
/-- Pairs that look alike for some eyes and have the same outline. -/
def alike (o : List (String × String)) : List (String × String) := ((style.confused couples 25).map fun (a,b,_) => (a,b)).eraseDups.filter fun (a,b) => o.lookup a == o.lookup b

/-- The start ticks of the steps. -/
def starts (s : List Step) (least : Nat := 24) (fast : Nat := 2) : List Nat := ((stepTicks s fast least).foldl (fun (out : List Nat) n => (out.headD 0+n) :: out) [swapTicks]).tail.reverse
/-- The colors of a cell that fires in each step, with the glow at the start of the step. -/
def blinks (s : List Step) (least fast : Nat) : List (Nat × RGB) :=
  let c (n : String) : RGB := (style.color? n).getD ⟨0,0,0⟩
  (0,c "cobalt") :: (starts s least fast).zipIdx.flatMap fun (t,k) => [(t,c "glow"),(t+min 8 (least/3),c "kiln"),(t+min 20 (2*least/3),c (if k%2 == 0 then "rose" else "cobalt"))]
def flashes (l : List (List Step)) (least : Nat := 24) (fast : Nat := 2) : Nat := (Menu.Flash.report (l.map (blinks · least fast)) 60).flashes
/-- One chime for each step. A chime lasts 40 ticks. -/
def chimes (s : List Step) (long : Nat := 39) : List (Booking Unit Nat) := (starts s).zipIdx.map fun (t,k) => ⟨(),min 8 (k+1),⟨t,t+long+1,by omega⟩⟩
def voices : Capacity Nat := {limit := 3}
/-- A step with 20 tiles or more shakes the shelf. -/
def shakes (s : List Step) : List (Booking Unit Motion.Point) := ((starts s).zip s).flatMap fun (t,x) =>
  if 20 ≤ x.cleared then CameraShake.play () t [(3,(8,0)),(3,(-6,3)),(4,(3,-2))] else []

/-- A tile lands, gets wide and flat, and comes back. -/
def landing : Puppet.Clip String := {name := "land",length := 8,rate := 60,tracks := [("width",[⟨0,1,.soft⟩,⟨3,1.15,.soft⟩,⟨8,1,.soft⟩]),("height",[⟨0,1,.soft⟩,⟨3,0.87,.soft⟩,⟨8,1,.soft⟩])]}
/-- Matched tiles move to the cell of the new power and become smaller, while the power grows from nothing. `gather` is the part of the way that the tiles have done. -/
def blend : Puppet.Clip String := {name := "blend",length := 12,rate := 60,tracks := [("gather",[⟨0,0,.soft⟩,⟨8,1,.soft⟩]),("tiles",[⟨0,1,.soft⟩,⟨8,0,.soft⟩]),("power",[⟨5,0,.soft⟩,⟨12,1,.soft⟩])]}
def shine : Puppet.Clip String := {name := "shine of a power",length := 90,rate := 60,loops := true,tracks := [("light",[⟨0,0.2,.soft⟩,⟨45,0.6,.soft⟩,⟨90,0.2,.soft⟩])]}
def keepsArea (c : Puppet.Clip String) (slack : Float) : Bool := (List.range (c.length+1)).all fun t =>
  (((c.value? "width" t.toFloat).getD 0)*((c.value? "height" t.toFloat).getD 0)-1).abs ≤ slack

/-- Save the board in the middle of a level as lists of numbers. The first list is the version of the format. -/
def codec : SaveCodec Board (List (List Nat)) := ⟨
  fun b => [[1],b.piece.toList,b.under.toList,b.crate.toList,b.clamp.toList,b.got.toList,b.hand,[b.dice.state.toNat]],
  fun | [[1],p,s,c,k,g,h,[d]] => some ⟨p.toArray,s.toArray,c.toArray,k.toArray,g.toArray,h,⟨.ofNat d⟩⟩ | _ => none⟩

/-! ## Flow of the first visit -/

def flow : Flow := {quiet := 200,push := 330,rise := 3,slack := 5,beats := [
  {name := "Door of the kiln",seconds := 15,role := .story,strain := 0,reward := "a shelf of tiles",story := "An old potter leaves you a street of cold kilns.",art := ["street at night","one lit window"]},
  {name := "First Firing",seconds := 50,role := .teach,skill := "swap to a line",strain := 1,reward := "the first warm kiln",art := ["tiles with five outlines","hand that shows a swap"]},
  {name := "Long Shelf",seconds := 90,role := .test,skill := "swap to a line",strain := 3,reward := "a rod",art := ["long shelf","rod fires along the row"]},
  {name := "Tea with the cat",seconds := 15,role := .rest,strain := 0,reward := "the second warm kiln",story := "The cat of the potter sleeps on the warm kiln.",art := ["cat","steam"]},
  {name := "Split Kiln",seconds := 100,role := .teach,skill := "make a power",strain := 4,reward := "an ember",art := ["split shelf","ember bursts"]},
  {name := "Sooty Hearth",seconds := 50,role := .test,skill := "make a power",strain := 4,reward := "a broom for the street",art := ["soot in one layer","clean shelf"]},
  {name := "Letter",seconds := 15,role := .rest,strain := 0,reward := "ten coins",story := "A letter asks for forty blue tiles before winter.",art := ["letter","seal"]},
  {name := "Crate Yard",seconds := 60,role := .teach,skill := "break a crate from the side",strain := 4,reward := "a prism to look at",art := ["crate","splinters"]},
  {name := "Tea Break",seconds := 50,role := .test,skill := "break a crate from the side",strain := 3,reward := "the shop opens",art := ["tea set","thick crate with iron"]}]}
/-- A good player needs 2 seconds for a move and a usual player 5, plus the time of the cascades. -/
def measuresOf (t : List Row) : List Flow.Measure := [firstFiring,longShelf,splitKiln,hearth,crateYard,teaBreak].map fun l =>
  let r := row t l
  let need (g : List Game) (percent : Nat) : Float := ((quantile percent (g.map fun x => x.need?.getD 45)).getD 0).toFloat
  {beat := l.name,best := some (3*need r.planner 10),usual := some (6*need r.usual 50)}

/-! ## Numbers of the design and saved results -/

def knobs : List (Knob Level) := [⟨"moves",fun l => l.moves,fun l v => {l with moves := v.toNat},8,30⟩,⟨"colors",fun l => l.colors,fun l v => {l with colors := v.toNat},4,6⟩]
def giftBy (colors n : Nat) : Rat := cascadeShare (games {splitKiln with colors} usual n)
def marks : List Mark := [⟨"The Flue",37/100,9/100⟩,⟨"Night Firing",49/100,9/100⟩,⟨"Cellar",34/100,9/100⟩]
def now (t : List Row) : List (String × Rat) := hardOnes.map fun l => (l.name,rate (row t l) (row t l).usual)

/-! ## Checks as functions, so that a faulty version runs through them too -/

/-- A claim about boards that a player with random legal swaps meets. -/
def everyBoard (ok : Engine → Board → Bool) (seeds : Nat := 6) (moves : Nat := 10) (l : List Level := levels) : Bool :=
  l.all fun x => (sweep seeds fun k => ((kiln x).walk (fresh+k) moves).all (ok (kiln x))).all id
/-- Nothing matches, and no loose tile lies above an empty cell, straight or at the side. -/
def settled (e : Engine) (b : Board) : Bool := (e.found b).isEmpty && e.grid.cells.all fun i =>
  0 < b.crate.getD i 0 || b.piece.getD i 0 != 0 || (!e.grid.ends.any (·.1 == i) && [i-e.grid.row-1,i-e.grid.row,i-e.grid.row+1].all (!b.loose ·))
/-- A swap has a result exactly if it is legal, from both sides. -/
def refuses (e : Engine) (b : Board) : Bool := e.grid.cells.all fun i => [i+1,i+e.grid.row].all fun j => (e.play? b (.swap i j)).isSome == e.legal b (.swap i j) && e.legal b (.swap i j) == e.legal b (.swap j i)
def keeps (e : Engine) (b : Board) (change : Board → Board := id) : Bool := (e.shuffle? b).any fun c => (change c).piece.toList.isPerm b.piece.toList && !(e.acts c).isEmpty
def startsWell (l : List Level) : Bool := l.all fun x => (List.range 40).all fun k => ((kiln x).start? (.ofSeed (fresh+k))).any fun b => ((kiln x).found b).isEmpty && !((kiln x).acts b).isEmpty
def skill (t : List Row) (weak good : Row → List Game) (mean : Rat) : Bool :=
  let l := t.filter (·.level.name != firstFiring.name)
  unskilled (l.map (·.level.name)) (rates l weak) (rates l good) 0 == [] && mean ≤ average (rates l good)-average (rates l weak)
def firstMeeting (l : List Level) (t : List Row) (least : Rat) : Bool := (l.zip (debuts (l.map (·.parts)))).all fun (x,p) => p.isEmpty || least ≤ rate (row t x) (row t x).usual
def limit (l : Level) (moves : Nat) (t : List Row) : List Row := t.map fun r => if r.level.name == l.name then {r with level := {r.level with moves}} else r
def tense (t : List Row) (step : Nat) : Bool := hardOnes.all fun l => let r := row t l
  let (a,b,c) := around r.level.moves step (r.usual.map (·.left))
  [(a,b),(b,c)].all fun (a,b) => a+2/100 ≤ b && b ≤ a+20/100
def helps (l : List (String × List (Rat × Rat))) : Bool := l.all fun (_,x) => x.all (fun (_,b) => b ≤ 85/100) && 5/100 ≤ average (x.map fun (a,b) => b-a)
def fits (p : Phone) (l : Level) : Bool := let s := screen p l; s.valid && s.smallTargets () (7*p.dense-p.dense/2,7*p.dense-p.dense/2) == [] && s.conflicts () == []
def hints (p : Player) (e : Engine) (b : Board) : Bool := (p.pick e b b.dice).1.any (e.legal b)
def near (t : List Row) (l : Level) : Rat := let r := row t l; nearLosses r.level.moves 2 (r.usual.map (·.left))
def noFarm (r : Campaign.Road) : Bool := (List.range r.stages).all fun s => (List.range 40).all fun k => (r.attempt ⟨s,0,1,100⟩ (.ofSeed k)).pay == 0

def brief : List (Brief Nat) := [
  ⟨1,"Board, swaps and falling tiles",[``rules,``Level,``kiln],[
    .sample "No level has a mistake in its data" (levels.all fun l => (kiln l).faults == []),
    .sample "After each move nothing matches and no loose tile lies above an empty cell" (everyBoard settled),
    .sample "A swap works exactly if it is legal, from both sides" (everyBoard refuses 2 6),
    .sample "Each start board has no ready line and at least one legal swap" (startsWell levels),
    .sample "Each cascade ends after at most 30 steps" (table.all fun r => r.usual.all fun g => g.calm && g.steps.all fun s => s.length ≤ 30)]⟩,
  ⟨2,"Powers",[``Rules.births,``Engine.powerGain],[
    .sample "Neither a rod nor an ember removes more goal items in every level" (dominant [1,3] goalLevels (fun p l => (kiln l).powerGain p 40 fresh) == []),
    .review "Ask a new player which line makes which power."]⟩,
  ⟨3,"Pairs of powers",[``Rules.pairs,``meadow],[
    .sample "Each pair of powers hits at least as many cells as each of the two alone" (meadow.weakPairs 30 fresh == [])]⟩,
  ⟨4,"Goals and the last move",[``levels,``Level.goals,``solved],[
    .sample "New tiles and lines reach each goal item of each level" (levels.all fun l => (kiln l).unreached == []),
    .sample "The search finds a win for 14 of 16 start boards of each hard level" (hardOnes.all fun l => 14 ≤ solved l 16 6)]⟩,
  ⟨5,"New parts",[``levels,``Level.parts],[
    .sample "No level has more than one new part" (crowdedDebuts (levels.map (·.parts)) == []),
    .sample "The usual player wins at least half of the games in a level with a new part" (firstMeeting levels table (1/2)),
    .sample "No new part appears in a hard level" ((debuts (levels.map (·.parts))).zip targets |>.all fun (p,l) => p.isEmpty || !l.hard)]⟩,
  ⟨6,"The street",[``street,``gates,``stars],[
    .sample "A way leads to the last level" (street.walkthrough firstFiring.name done 20000 matches .found _),
    .sample "No order of levels leaves the player stuck" (street.softlock firstFiring.name done 20000 matches .safe _),
    .sample "One star for each earlier level opens each gate of the main road" ((road table (·.usual)).shut 1 == [])]⟩,
  ⟨7,"The cellar",[``cellar,``street],[
    .sample "The street ends without the cellar" ({street with doors := street.doors.filter fun d => d.dst != cellar.name}.walkthrough firstFiring.name done 20000 matches .found _)]⟩,
  ⟨8,"Difficulty of each level",[``targets,``usual],[
    .sample "The usual player wins each level as often as intended" (offTarget targets (table.map fun r => score r r.usual) == []),
    .sample "An easier level follows each hard level of the main road" (restless (main_ targets) (rates table) (10/100) == [])]⟩,
  ⟨9,"Skill",[``novice,``planner],[
    .sample "The usual player wins no level less often than the weak player, and wins 12 points more on average" (skill table (·.novice) (·.usual) (12/100))]⟩,
  ⟨10,"Luck",[``Level.colors,``near],[
    .sample "With five colors at most half of the tiles fall by a cascade" ((table.filter (·.level.colors == 5)).all fun r => cascadeShare r.usual ≤ 1/2),
    .sample "In at least a third of the lost games of a hard level one or two goal items are left" (hardOnes.all fun l => 1/3 ≤ near table l)]⟩,
  ⟨11,"Limit of moves and colors",[``knobs,``Level.moves],[
    .sample "Two moves more or fewer change the rate of each hard level by 2 to 20 points" (tense table 2),
    .sample "Fewer colors give longer cascades" (giftBy 6 40+5/100 ≤ giftBy 5 40 && giftBy 5 40+5/100 ≤ giftBy 4 40),
    .sample "All moves and colors are inside their ranges" (levels.all fun l => outside knobs l == [])]⟩,
  ⟨12,"Board without a swap",[``Engine.shuffle?,``Engine.shuffle?_ready],[
    .sample "A shuffle keeps all tiles and gives a legal swap" (everyBoard (fun e b => keeps e b) 2 3),
    .sample "At most 15 of 100 games of a level need a shuffle, and no shuffle fails" (table.all fun r => share r.usual (0 < ·.shuffles) ≤ 15/100 && !r.usual.any (·.dead))]⟩,
  ⟨13,"Boosters",[``boosters,``boosted],[
    .sample "Each booster lifts the hard levels by five points on average and makes none a sure win" (helps (lifts 160))]⟩,
  ⟨14,"Time of a move",[``stepTicks,``cascades],[
    .sample "Nine of ten moves take at most two and a half seconds" ((quantile 90 ((cascades table).map ticks)).any (· ≤ 150)),
    .sample "Of 100 moves, 99 take less than four seconds" ((quantile 99 ((cascades table).map ticks)).any (· < 240))]⟩,
  ⟨15,"Input",[``dragTo,``waits,``hints],[
    .sample "A short or diagonal drag does nothing, and a clear one swaps" (dragTo 40 30 0 == none && dragTo 40 60 50 == none && dragTo 40 60 10 == some (1,0) && dragTo 40 5 (-80) == some (0,-1)),
    .sample "A swap waits up to a third of a second for the end of a cascade" (waits 100 85 == some 100 && waits 100 70 == none),
    .sample "The hint is always a legal swap" (everyBoard (hints ⟨"hint",100,0⟩) 4 8),
    .review "Show the hint after five seconds without input. Find out with players if it comes too early."]⟩,
  ⟨16,"Screen",[``phones,``screen],[
    .sample "On three phones each cell is at least 6.5 millimeters wide and nothing covers the shelf" (phones.all fun p => levels.all (fits p))]⟩,
  ⟨17,"Colors and outlines",[``style,``outlines],[
    .sample "Tiles that look alike for some eyes have different outlines" (alike outlines == []),
    .sample "Each tile has a contrast of 3 to 1 on the shelf" (tileNames.all fun n => look.clear n "kiln" 3),
    .sample "The style has no repeated name, meaning or value" (style.faults matches [])]⟩,
  ⟨18,"Flashes and shake",[``blinks,``shakes],[
    .sample "No cell flashes more than three times in a second" (flashes (cascades table) ≤ 3),
    .sample "The shelf never moves more than nine pixels" ((cascades table).all fun s => (CameraShake.firstExcess? () (shakes s) 9).isNone),
    .sample "With reduced motion the shelf stays still" (((cascades table).take 2000).all fun s => (CameraShake.firstExcess? () (CameraShake.withSettings (shakes s) false []) 0).isNone)]⟩,
  ⟨19,"Sound",[``chimes,``voices,``pitches],[
    .sample "At most three chimes sound at the same time" ((cascades table).all fun s => voices.peak () (chimes s) ≤ 3),
    .sample "Each chime is higher than the one before" (pitches.length == style.sounds.length && (pitches.zip pitches.tail).all fun (a,b) => a < b),
    .review "Listen to a long cascade. The last chime should sound like an end."]⟩,
  ⟨20,"Animation",[``landing,``blend,``shine],[
    .sample "A landing tile keeps its area within three percent and ends before the next step" (keepsArea landing 0.03 && landing.length < 24),
    .sample "The tiles of a new power are together before it is full, and all is over before the tiles fall" ((blend.value? "gather" 8).any (1 ≤ ·) && (blend.value? "power" 8).any (· < 1) && blend.length ≤ 12 && (blend.faults (fun _ => 0) (fun _ => 0)).isEmpty),
    .sample "The shine of a power has no jump at its seam" ((shine.faults (fun _ => 0.01) (fun _ => 0.1)).isEmpty)]⟩,
  ⟨21,"Lives",[``lives,``road],[
    .sample "At most one of 12 visits of a usual player with two rides a day ends without lives" (Campaign.blockedShare (ways table (·.usual) commuter) ≤ 1/12),
    .sample "Nine of ten usual players lose no level more than four times in a row" (Campaign.typical (ways table (·.usual) commuter) (·.worst) 90 ≤ 4)]⟩,
  ⟨22,"Coins and prices",[``prices,``road],[
    .sample "Weak players spend a fifth to two thirds of their coins on moves" (let x := Campaign.spentShare (ways table (·.novice) commuter); 1/5 ≤ x && x ≤ 2/3),
    .sample "Each further offer in one try costs more, but at most twice as much" (leaps (prices.map (· : Nat → Rat)) 2 == [] && (prices.zip prices.tail).all fun (a,b) => a < b),
    .sample "A level that is won again pays nothing" (noFarm (road table (·.usual)))]⟩,
  ⟨23,"Save in the middle of a level",[``codec],[
    .sample "A saved board comes back with its next tiles" (everyBoard (fun _ b => (codec.diagnose b).isNone) 2 4),
    .sample "A save of another version is refused" ((codec.decode ([2] :: (codec.encode default).drop 1)).isNone)]⟩,
  ⟨24,"First visit",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" (flow.clashes (measuresOf table)).isEmpty,
    .sample "The first level cannot be lost in 160 games of a weak player" (rate (row table firstFiring) (row table firstFiring).novice == 1)]⟩,
  ⟨25,"Weeks of play",[``commuter,``evening,``impatient],[
    .sample "The street lasts nine of ten weak players at most a week" (Campaign.typical (ways table (·.novice) evening) (·.lastDay) 90 ≤ 7),
    .sample "At least three of four weak players with little patience reach the end" (3/4 ≤ Campaign.finished (ways table (·.novice) impatient)),
    .review "Decide what brings the player back after the last level."]⟩,
  ⟨26,"Saved results",[``marks,``now],[
    .sample "No rate of a hard level moved since the last review" (moved marks (now table) == [])]⟩,
  ⟨27,"Joy",[``levels],[
    .review "Watch a player who loses a level with one missing item. They should want another try and not feel cheated.",
    .review "Ask if a big clear feels good without sound and with it."]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (levels,rules,usual,novice,planner,targets,boosters,prices)
def wish : Brief.Basis := .assumed "The designer wants this number. No player has confirmed it."
/-- A limit that changed or was set after a simulation. The text gives the first limit and the present one. -/
def fit (first : String) : Brief.Basis := .fitted first
def rule (names : List Lean.Name) (reason : String) : Brief.Basis := .derived names reason
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Sees after each move a full and quiet shelf.",[.limit "No level has a mistake in its data" (rule [``Engine.faults] "A level with a mistake is not the level that the designer means."),
    .limit "After each move nothing matches and no loose tile lies above an empty cell" (rule [``Engine.fall] "The rule of falling tiles says so."),
    .limit "A swap works exactly if it is legal, from both sides" (rule [``Engine.legal] "The rule of swaps says so."),
    .limit "Each start board has no ready line and at least one legal swap" (rule [``Engine.start?_ready] "The start mixes the tiles until this holds."),.limit "Each cascade ends after at most 30 steps" (fit "First limit: 30 steps, set after the simulation. Now: 30 steps.")],
    ["The checks play random moves. They do not prove that every cascade ends. The engine stops a cascade after 60 steps and says so."]⟩,
  ⟨2,"Is glad about each power.",[.limit "Neither a rod nor an ember removes more goal items in every level" wish],
    ["A prism removes the most goal items in each level with colors or soot. It is also the rarest power. It fires about six times in ten games, and the others fire about 15 to 20 times.","A rod and an ember have nearly the same worth."]⟩,
  ⟨3,"Wants to bring two powers together.",[.limit "Each pair of powers hits at least as many cells as each of the two alone" wish],[]⟩,
  ⟨4,"Never loses because a level is impossible.",[.limit "New tiles and lines reach each goal item of each level" (rule [``Engine.unreached] "A goal that nothing reaches cannot be won."),
    .limit "The search finds a win for 14 of 16 start boards of each hard level" (fit "First limit: 14 of 16 boards, set after the simulation. Now: 14 of 16 boards.")],["The search knows the next tiles. A board without a found win can still have one."]⟩,
  ⟨5,"Learns one part at a time.",[.limit "No level has more than one new part" (fit "First and present limit: one new part. The levels changed: thick crates and the gap were new in The Flue, a hard level, and moved to Tea Break and Split Kiln. Soot in two layers was new in Night Firing and moved to Quiet Shelf."),
    .limit "The usual player wins at least half of the games in a level with a new part" (fit "First wish: 60 of 100 games. Now: 50 of 100. Iron Clamps and Two Jugs lie at 60 to 69."),
    .limit "No new part appears in a hard level" wish],[]⟩,
  ⟨6,"Always has a next level.",[.limit "A way leads to the last level" (rule [``street] "The street must have an end."),.limit "No order of levels leaves the player stuck" (rule [``street] "A win stays."),
    .limit "One star for each earlier level opens each gate of the main road" (rule [``gates] "A player who wins each level once must get on.")],["The map does not count stars. The simulated players do, and they go back for stars if a gate is closed."]⟩,
  ⟨7,"Finds a hard extra level by choice.",[.limit "The street ends without the cellar" (rule [``street] "The cellar is optional.")],[]⟩,
  ⟨8,"Wins often, meets two hard levels and rests after the first.",[.limit "The usual player wins each level as often as intended" (fit "First ranges in percent, then the present ones: Split Kiln 75-100, now 60-95. Crate Yard 65-95, now 70-100. Iron Clamps 55-85, now 50-85. Two Jugs 55-85, now 50-90. Cracked Floor 50-80, now 40-80. The Flue and Night Firing 30-60, now 25-65. Cellar 30-60, now 20-65. Other ranges did not change. Night Firing also went from 19 to 17 moves."),
    .limit "An easier level follows each hard level of the main road" (fit "First wish: 15 points easier. Now: 10 points easier.")],["The usual player is a rule and no person."]⟩,
  ⟨9,"Gets better by thinking.",[.limit "The usual player wins no level less often than the weak player, and wins 12 points more on average" (fit "First wish: 10 points more in each level. Second: more in each level and 15 points on average. Now: not less in any level and 12 points on average.")],["A player who looks one whole move ahead wins about five points more than the usual player."]⟩,
  ⟨10,"Has luck now and then but wins by own moves.",[.limit "With five colors at most half of the tiles fall by a cascade" wish,.limit "In at least a third of the lost games of a hard level one or two goal items are left" (fit "First limit: 4 of 10 lost games. Now: 1 of 3. The Cellar went down to 38 of 100.")],
    ["With four colors about six of ten tiles fall by a cascade."]⟩,
  ⟨11,"Feels that each move counts.",[.limit "Two moves more or fewer change the rate of each hard level by 2 to 20 points" (fit "First limit: 4 to 28 points. Now: 2 to 20 points. The simulation showed 4 to 12 points."),.limit "Fewer colors give longer cascades" wish,.limit "All moves and colors are inside their ranges" (rule [``knobs] "The ranges belong to the design.")],[]⟩,
  ⟨12,"Seldom sees a shuffle.",[.limit "A shuffle keeps all tiles and gives a legal swap" (rule [``Engine.shuffle?_ready] "A theorem says so for each shuffle that succeeds."),.limit "At most 15 of 100 games of a level need a shuffle, and no shuffle fails" (fit "First wish: 10 of 100 games. Now: 15 of 100.")],[]⟩,
  ⟨13,"Uses a booster by choice.",[.limit "Each booster lifts the hard levels by five points on average and makes none a sure win" (fit "First wish: 5 points on average and no loss in any level. Second: 3 points on average. Now: 5 points on average, and a booster can fail to help in one level.")],[]⟩,
  ⟨14,"Never waits long.",[.limit "Nine of ten moves take at most two and a half seconds" (fit "First limit: 2.5 seconds, set after the simulation. Now: 2.5 seconds."),.limit "Of 100 moves, 99 take less than four seconds" (fit "First limit: 4 seconds, set after the simulation. Now: 4 seconds.")],["The longest cascade in the games takes more than seven seconds.","The faster steps after the third one hardly change these times."]⟩,
  ⟨15,"Moves the tile that they mean.",[.limit "A short or diagonal drag does nothing, and a clear one swaps" wish,.limit "A swap waits up to a third of a second for the end of a cascade" wish,.limit "The hint is always a legal swap" (rule [``Engine.legal] "A false hint would be a lie.")],[]⟩,
  ⟨16,"Hits each cell with a thumb.",[.limit "On three phones each cell is at least 6.5 millimeters wide and nothing covers the shelf" (fit "First wish: 7 millimeters on one phone. Now: 6.5 millimeters on three phones. The smallest phone gives 6.9 in a level with eight columns.")],["Three phones upright have a check, and no tablet and no phone on its side."]⟩,
  ⟨17,"Tells the tiles apart without color.",[.limit "Tiles that look alike for some eyes have different outlines" wish,.limit "Each tile has a contrast of 3 to 1 on the shelf" wish,.limit "The style has no repeated name, meaning or value" (rule [``style] "Two equal tokens confuse the team.")],
    ["The outlines are names. Nobody has drawn them."]⟩,
  ⟨18,"Can look at each cascade.",[.limit "No cell flashes more than three times in a second" (.reported "WCAG 2.1, criterion 2.3.1" "Not more than three flashes in one second."),.limit "The shelf never moves more than nine pixels" wish,.limit "With reduced motion the shelf stays still" (rule [``CameraShake.offset_withSettings] "The setting hides all shake.")],["The check looks at one cell that fires in each step and not at the whole picture."]⟩,
  ⟨19,"Hears the cascade rise.",[.limit "At most three chimes sound at the same time" wish,.limit "Each chime is higher than the one before" wish],[]⟩,
  ⟨20,"Feels the weight of a tile.",[.limit "A landing tile keeps its area within three percent and ends before the next step" wish,.limit "The tiles of a new power are together before it is full, and all is over before the tiles fall" wish,.limit "The shine of a power has no jump at its seam" wish],[]⟩,
  ⟨21,"Can play when they have time.",[.limit "At most one of 12 visits of a usual player with two rides a day ends without lives" (fit "First wish: 1 of 20 visits. Now: 1 of 12."),.limit "Nine of ten usual players lose no level more than four times in a row" wish],
    ["More than half of the visits of a weak player with one long evening end without lives."]⟩,
  ⟨22,"Can finish the street without money.",[.limit "Weak players spend a fifth to two thirds of their coins on moves" (fit "First limit: a quarter to two thirds. Now: a fifth to two thirds."),.limit "Each further offer in one try costs more, but at most twice as much" wish,.limit "A level that is won again pays nothing" (rule [``road] "Coins without end would make the prices useless.")],
    ["A usual player spends about a tenth of the coins. The coins need another use."]⟩,
  ⟨23,"Finds the same shelf after a phone call.",[.limit "A saved board comes back with its next tiles" (rule [``codec] "A new start must not give new tiles."),.limit "A save of another version is refused" (rule [``codec] "Old lists can mean other things.")],[]⟩,
  ⟨24,"Understands the game in eight minutes.",[.limit "Each beat has a time, a role and a strain" (rule [``flow] "The other checks need them."),.limit "The simulation contradicts no time and no strain" wish,
    .limit "The first level cannot be lost in 160 games of a weak player" (fit "First and present limit: no loss. The level changed: with 16 moves a weak player lost one game in one of the sets of seeds. It has 20 moves now.")],flow.gaps ++ (flow.clashes (measuresOf table)).map (·.describe)⟩,
  ⟨25,"Has something to do for weeks.",[.limit "The street lasts nine of ten weak players at most a week" wish,.limit "At least three of four weak players with little patience reach the end" wish],["A usual player finishes all levels in a day or two. A month needs a few hundred levels, and this design has thirteen."]⟩,
  ⟨26,"Finds the same difficulty after a repair.",[.limit "No rate of a hard level moved since the last review" (fit "First marks with their slack: The Flue 48 and 10, Night Firing 45 and 12, Cellar 42 and 10. Now: 37, 49 and 34 with a slack of 9 points each.")],[]⟩,
  ⟨27,"Wants one more try.",[],["No simulation can answer this."]⟩]

/-! ## Broken versions. Each check must fail for its version. -/

def soap : Level := {hearth with colors := 2}
def soapy : List Row := [⟨soap,[],games soap usual 10,[]⟩]
/-- Soot in a room of two by two cells. Tiles fall in, but no line fits. -/
def walled : Level := {hearth with holes := [z 1 2 4,z 1 5 4,z 1 3 1 2,z 4 3 1 2],under := [(z 2 3 2 2,1)],goals := [⟨.under,4⟩,⟨.color 1,5⟩]}
def crammed : List Row := let l : Level := {nightFiring with colors := 6,crates := [(z 1 3 5,2),(z 1 1 1 2,2),(z 5 1 1 2,2)]}; [⟨l,[],games l usual 40,[]⟩]
def deadEnd : AreaMap String String := {street with doors := street.doors.map fun d => if d.src == flue.name && d.dst == firstJug.name then {d with without := [cellar.name]} else d}
def farm : Campaign.Road := let r := road table (·.usual); {r with attempt := fun t d => {r.attempt t d with pay := 10}}

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 27) rows
  guardBriefSamples rows ``brief (broken := [
      ("After each move nothing matches and no loose tile lies above an empty cell",everyBoard (fun e b => settled e {b with piece := b.piece.setIfInBounds (e.grid.cells.getD (e.grid.cells.size-1) 0) 0}) 1 2),
      ("A swap works exactly if it is legal, from both sides",everyBoard (fun e b => e.grid.cells.all fun i => (e.play? b (.swap i (i+1))).isSome) 1 1),
      ("Each start board has no ready line and at least one legal swap",startsWell [{hearth with clamps := [(z 0 0 7 8,1)]}]),
      ("Each cascade ends after at most 30 steps",soapy.all fun r => r.usual.all fun g => g.calm && g.steps.all fun s => s.length ≤ 30),
      ("Neither a rod nor an ember removes more goal items in every level",dominant [1,4] [firstFiring,longShelf,splitKiln] (fun p l => (kiln l).powerGain p 40 fresh) == []),
      ("Each pair of powers hits at least as many cells as each of the two alone",(meadow.level.engine {pairs := [((1,1),.hit [.block 0])]}).weakPairs 30 fresh == []),
      ("New tiles and lines reach each goal item of each level",(kiln walled).unreached == []),
      ("The search finds a win for 14 of 16 start boards of each hard level",14 ≤ solved {flue with moves := 5} 16 6),
      ("The usual player wins at least half of the games in a level with a new part",firstMeeting (flue :: levels) table (1/2)),
      ("A way leads to the last level",{street with finds := street.finds.drop 1}.walkthrough firstFiring.name done 20000 matches .found _),
      ("No order of levels leaves the player stuck",deadEnd.softlock firstFiring.name done 20000 matches .safe _),
      ("One star for each earlier level opens each gate of the main road",(road table (·.usual) [0,2]).shut 1 == []),
      ("The street ends without the cellar",{street with doors := street.doors.filter fun d => d.dst != flue.name}.walkthrough firstFiring.name done 20000 matches .found _),
      ("The usual player wins each level as often as intended",offTarget targets ((limit hearth 6 table).map fun r => score r r.usual) == []),
      ("An easier level follows each hard level of the main road",restless (main_ targets) (rates (limit firstJug 8 table)) (10/100) == []),
      ("The usual player wins no level less often than the weak player, and wins 12 points more on average",skill table (·.usual) (·.planner) (12/100)),
      ("With five colors at most half of the tiles fall by a cascade",(table.filter (·.level.colors == 4)).all fun r => cascadeShare r.usual ≤ 1/2),
      ("In at least a third of the lost games of a hard level one or two goal items are left",hardOnes.all fun l => 1/3 ≤ near (limit flue 5 table) l),
      ("Two moves more or fewer change the rate of each hard level by 2 to 20 points",tense (limit flue 60 table) 2),
      ("Fewer colors give longer cascades",giftBy 5 40+5/100 ≤ giftBy 6 40),
      ("A shuffle keeps all tiles and gives a legal swap",everyBoard (fun e b => keeps e b fun c => {c with piece := c.piece.setIfInBounds (e.grid.cells.getD 0 0) 77}) 1 1),
      ("At most 15 of 100 games of a level need a shuffle, and no shuffle fails",crammed.all fun r => share r.usual (0 < ·.shuffles) ≤ 15/100 && !r.usual.any (·.dead)),
      ("Each booster lifts the hard levels by five points on average and makes none a sure win",helps (lifts 80 [("Twenty moves",20,[])])),
      ("Nine of ten moves take at most two and a half seconds",(quantile 90 ((cascades soapy).map ticks)).any (· ≤ 150)),
      ("Of 100 moves, 99 take less than four seconds",(quantile 99 ((cascades soapy).map ticks)).any (· < 240)),
      ("The hint is always a legal swap",everyBoard (fun e b => e.legal b (.swap (e.grid.cells.getD 0 0) (e.grid.cells.getD 1 0))) 1 2),
      ("On three phones each cell is at least 6.5 millimeters wide and nothing covers the shelf",phones.all fun p => fits p {hearth with width := 11}),
      ("Tiles that look alike for some eyes have different outlines",alike (outlines.map fun (a,b) => (a,if a == "rose" then "leaf" else b)) == []),
      ("The style has no repeated name, meaning or value",({style with colors := ⟨"soot",⟨34,26,30⟩,"layer below a tile"⟩ :: style.colors} : Menu.Style).faults matches []),
      ("No cell flashes more than three times in a second",flashes (cascades table) 8 4 ≤ 3),
      ("The shelf never moves more than nine pixels",(cascades table).all fun s => (CameraShake.firstExcess? () (shakes s) 7).isNone),
      ("With reduced motion the shelf stays still",(cascades table).all fun s => (CameraShake.firstExcess? () (CameraShake.withSettings (shakes s) true []) 0).isNone),
      ("At most three chimes sound at the same time",(cascades table).all fun s => voices.peak () (chimes s 119) ≤ 3),
      ("A landing tile keeps its area within three percent and ends before the next step",keepsArea {landing with tracks := [("width",[⟨0,1,.soft⟩,⟨3,1.15,.soft⟩,⟨8,1,.soft⟩]),("height",[⟨0,1,.soft⟩])]} 0.03),
      ("At most one of 12 visits of a usual player with two rides a day ends without lives",Campaign.blockedShare (ways table (·.novice) commuter) ≤ 1/12),
      ("Nine of ten usual players lose no level more than four times in a row",Campaign.typical (ways table (·.novice) commuter) (·.worst) 90 ≤ 4),
      ("Weak players spend a fifth to two thirds of their coins on moves",let x := Campaign.spentShare (ways table (·.usual) commuter); 1/5 ≤ x && x ≤ 2/3),
      ("A level that is won again pays nothing",noFarm farm),
      ("A saved board comes back with its next tiles",everyBoard (fun _ b => (({codec with encode := fun b => codec.encode {b with dice := ⟨0⟩}} : SaveCodec ..).diagnose b).isNone) 1 1),
      ("A save of another version is refused",(codec.decode (codec.encode default)).isNone),
      ("The simulation contradicts no time and no strain",(flow.clashes ((measuresOf table).map fun m => {m with usual := m.usual.map (9*·)})).isEmpty),
      ("The first level cannot be lost in 160 games of a weak player",let r := row (limit firstFiring 5 table) firstFiring; rate r r.novice == 1),
      ("The street lasts nine of ten weak players at most a week",Campaign.typical (ways (limit flue 0 table) (·.novice) evening) (·.lastDay) 90 ≤ 7),
      ("At least three of four weak players with little patience reach the end",3/4 ≤ Campaign.finished (ways table (·.novice) {impatient with stops := fun losses => if losses ≤ 2 then 0 else 25})),
      ("No rate of a hard level moved since the last review",moved marks (now (limit flue 20 table)) == [])])
    (tools := [``fresh])
  guardBriefMap rows (Brief.PuzzleTopic.tiles ++ Brief.PuzzleTopic.levels ++ Brief.PuzzleTopic.growth ++ Brief.PuzzleTopic.lives ++ Brief.MapTopic.direction) [("Tiles and controls",[1]),("Falling and cascades",[1]),("Powers and their pairs",[2,3]),
    ("Start boards and shuffles",[1,12]),("Goals within reach",[4]),("Time of a cascade",[14]),("Tiles without color",[17]),("Hint",[15]),("New parts in order",[5]),("Difficulty curve",[8]),("Rest after a hard level",[8]),
    ("Limit of moves",[11]),("Skill against luck",[9,10]),("Near losses",[10]),("Search for a win",[4]),("Saved results",[26]),("Way through the levels",[21]),("Kinds of players",[25]),("Gates and optional levels",[6,7]),
    ("Players who stop",[25]),("Save in a level",[23]),("Lives and waiting",[21]),("Coins and prices",[22]),("Boosters",[13]),("No need to pay",[22]),("Flow of play",[24])]
  guardBriefFlow aims 24 flow (measuresOf table)
  guardBriefAims rows aims version (admitted := List.range' 1 27)
end GamelibTest.KilnStreet
