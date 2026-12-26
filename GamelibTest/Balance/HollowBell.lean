import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe
import Gamelib.Simulation.DeckRun
import Gamelib.Verification.Balance.Stages

/-!
# Hollow Bell | A run through a bell tower with a deck of cards

The Ringer climbs fifteen floors and chooses the way on a branching map. Each fight uses a deck of cards and three breaths a turn, and all enemies announce their next move.
Fights give gold, a card and sometimes a relic. A lost fight ends the run. A bell or its ringer waits at the top.

The simulated players are not people. Each result holds for these players and these seeds only, unless a row says that it is proved.
-/
namespace GamelibTest.HollowBell
open Gamelib Lab CardFight Gamelib.DesignDoc
open DeckRun (Room Deal Event Player Result)

/-! ## Cards. Each card has an improved version directly after it. -/

/-- A card and its improved version at positions `2*k` and `2*k+1`. Only the first one can be in an offer. -/
def both (k : Nat) (name : String) (cost rank : Nat) (now better : List Effect) (once : Bool := false) (less : Nat := 0) : List Card :=
  [{name,cost,effects := now,once,rank,up := some (2*k+1)},{name := name ++ "+",cost := cost-less,effects := better,once,rank := 9}]

/-- Rank 9 is never in an offer. -/
def cards : Array Card := (List.flatten [
  both 0 "Knock" 1 9 [.hit 6] [.hit 9],
  both 1 "Brace" 1 9 [.block 5] [.block 8],
  both 2 "Toll" 1 9 [.hit 4,.theirs {open_ := 1}] [.hit 6,.theirs {open_ := 2}],
  both 3 "Twin Clapper" 1 0 [.hit 5 2] [.hit 7 2],
  both 4 "Low Drone" 1 0 [.theirs {rot := 6}] [.theirs {rot := 8}],
  both 5 "Stone Ear" 1 0 [.block 9] [.block 12],
  both 6 "Quick Rope" 0 0 [.hit 4] [.hit 7],
  both 7 "Wide Peal" 1 0 [.hit 10 1 true] [.hit 14 1 true],
  both 8 "Pull Down" 1 0 [.block 8,.draw 1] [.block 11,.draw 1],
  both 9 "Hush" 1 0 [.block 5,.theirs {weak := 1}] [.block 7,.theirs {weak := 2}],
  both 10 "Great Swing" 2 0 [.hit 18] [.hit 24],
  both 11 "Tuning" 1 1 [.mine {power := 2}] [.mine {power := 3}] true,
  both 12 "Bronze Skin" 1 1 [.mine {shell := 3}] [.mine {shell := 4}] true,
  both 13 "Thorn Rope" 1 1 [.mine {spikes := 3},.block 4] [.mine {spikes := 4},.block 6] true,
  both 14 "Mirror Wall" 1 1 [.block 4,.hitBy .block 1] [.block 7,.hitBy .block 1],
  both 15 "Carillon" 1 1 [.hitBy .played 5,.hit 4] [.hitBy .played 6,.hit 6],
  both 16 "Rust Chord" 2 1 [.theirs {rot := 7,weak := 1} true] [.theirs {rot := 9,weak := 1} true],
  both 17 "Second Wind" 1 1 [.block 9,.draw 2] [.block 12,.draw 2],
  both 18 "Overtone" 1 2 [.hitBy .rot 3] [.hitBy .rot 4],
  both 19 "Swelling Note" 1 2 [.mine {rage := 1}] [.mine {rage := 1,power := 1}] true,
  both 20 "Deep Breath" 0 2 [.energy 2] [.energy 2,.draw 1] true,
  both 21 "Arch" 1 2 [.mine {guard := 1},.block 4] [.mine {guard := 2},.block 4] true,
  [{name := "Soot",cost := 0,effects := [],rank := 9,playable := false}]]).toArray

def id_ (name : String) : Nat := (cards.findIdx? (·.name == name)).getD cards.size
def soot : Nat := id_ "Soot"

/-! ## Enemies. The first move and the next moves are numbers of `moves`. -/

def kinds : Array Kind := #[
  {name := "Rope Rat",low := 24,high := 28,moves := #[{damage := 9,next := [0,1]},{damage := 6,theirs := {frail := 1},next := [0]}]},
  {name := "Dust Moth",low := 28,high := 32,first := [0,1],moves := #[{damage := 9,next := [1]},{damage := 4,hits := 2,adds := [soot],next := [0,2]},{block := 6,mine := {power := 2},next := [0]}]},
  {name := "Tin Crow",low := 15,high := 18,first := [0,1],moves := #[{damage := 6,next := [1]},{damage := 4,theirs := {weak := 1},next := [0]}]},
  {name := "Cog Beetle",low := 40,high := 44,moves := #[{block := 8,mine := {shell := 2},next := [1]},{damage := 14,next := [2]},{damage := 7,hits := 2,next := [1]}]},
  {name := "Wax Monk",low := 44,high := 48,moves := #[{damage := 5,mine := {rage := 2},next := [1]},{damage := 8,next := [1]}]},
  {name := "Bell Wight",low := 70,high := 76,first := [0,1],moves := #[{damage := 14,next := [1,2]},{damage := 10,theirs := {open_ := 2},next := [0]},{damage := 5,hits := 3,next := [0]}]},
  {name := "Gutter Choir",low := 33,high := 37,first := [0,1],moves := #[{damage := 9,next := [1]},{damage := 6,mine := {power := 2},next := [0]}]},
  {name := "Iron Sexton",low := 86,high := 94,moves := #[{damage := 10,theirs := {frail := 2},next := [1]},{damage := 15,next := [2]},{damage := 7,hits := 2,block := 6,next := [0]}]},
  {name := "Thorned Saint",low := 70,high := 78,aura := {spikes := 2},moves := #[{damage := 9,mine := {power := 1},next := [1]},{damage := 6,hits := 2,next := [0]}]},
  {name := "Clapper Twin",low := 44,high := 49,first := [0,1],moves := #[{damage := 10,next := [1]},{damage := 7,adds := [soot],next := [0]}]},
  {name := "The Hollow Bell",low := 212,high := 212,moves := #[{mine := {rage := 1},theirs := {weak := 1},next := [1]},{damage := 14,next := [2]},{damage := 5,hits := 3,next := [3]},
    {damage := 8,block := 10,adds := [soot],next := [1]}]},
  {name := "The Blind Ringer",low := 234,high := 234,moves := #[{damage := 10,theirs := {open_ := 1},next := [1]},{damage := 16,next := [2]},{damage := 4,hits := 4,mine := {power := 1},next := [3]},
    {block := 10,theirs := {frail := 2},next := [0]}]}]

def relics : Array Relic := #[
  {name := "Oil Lamp",start := [.draw 2]},
  {name := "Wool Coat",start := [.block 8]},
  {name := "Whetstone",start := [.mine {power := 1}]},
  {name := "Tallow",mend := 5},
  {name := "Wet Clay",start := [.theirs {rot := 3} true]},
  {name := "Loose Bolt",every := 5,then_ := [.hit 4]},
  {name := "Beggar Bowl",gold := 30,start := [.block 3]},
  {name := "Hymn Page",every := 6,then_ := [.block 5]},
  {name := "Cracked Lens",start := [.theirs {open_ := 1} true]}]

/-- From turn 12 on each enemy gains two power a round. Without this rule some fights of a careful deck took more than thirty turns. -/
def rules : Rules := {cards,kinds,relics,hurry := 12,anger := 2}
def starter : List Nat := List.replicate 5 (id_ "Knock") ++ List.replicate 4 (id_ "Brace") ++ [id_ "Toll"]

/-! ## The map and the run -/

/-- Drawn maps have fourteen floors and one place at the top. -/
def tower : Climb.Spec Room := {
  floors := 15,width := 5,paths := 6,top := .boss,base := .fight
  rooms := [(.fight,40),(.elite,16),(.rest,12),(.shop,9),(.event,23)]
  fixed := [(0,.fight),(7,.chest),(13,.rest)]
  after := [(.elite,4),(.rest,4),(.shop,2),(.event,1)]
  apart := [.elite,.rest,.shop]}

def events : List Event := [
  {name := "Ash Font",deals := [{text := "Wash",health := 10},{text := "Drink",most := 6,health := -4},{text := "Take the coins",gold := 45,cards := [soot]}]},
  {name := "Rope Seller",deals := [{text := "Pay for a repair",gold := -40,improve := 2},{text := "Cut a knot",remove := 1,health := -5},{text := "Walk on"}]},
  {name := "Silent Statue",deals := [{text := "Pray",health := 6},{text := "Break the hand",relics := 1,health := -14},{text := "Leave"}]}]

def game : DeckRun := {
  rules,map := tower,deck := starter,health := 70,gold := 75
  fights := [(0,[[0],[1],[2,2]]),(3,[[0,2],[1,2],[4],[3]]),(8,[[5],[6,6],[3,2],[4,0]])]
  elites := [(0,[[7],[8],[9,9]])]
  bosses := [[10],[11]]
  events,ranks := [60,32,8],prices := [40,60,100],fightGold := (20,30),eliteGold := (30,40),relicPrice := 75,removePrice := 40}

/-! ## Simulated players -/
def rate (l : List (String × Int)) : List (Nat × Int) := l.flatMap fun (name,v) => [(id_ name,v),(id_ (name ++ "+"),v+10)]
def ratio (l : List (String × Int)) : List (Nat × Int) := l.map fun (name,v) => ((relics.findIdx? (·.name == name)).getD 99,v)
/-- Each plan likes the cards of its theme and the cards that help all decks. -/
def basics : List (String × Int) := [("Knock",-10),("Brace",-5),("Toll",5),("Soot",-50),("Great Swing",40),("Stone Ear",35),("Pull Down",45),("Hush",45),("Twin Clapper",35),
  ("Second Wind",30),("Deep Breath",40),("Wide Peal",30),("Quick Rope",25),("Low Drone",30),("Bronze Skin",55),("Tuning",50),("Swelling Note",55),("Arch",45),("Thorn Rope",40),("Rust Chord",35)]
def plan_ (l : List (String × Int)) : List (Nat × Int) := rate (l ++ basics.filter fun x => !l.any (·.1 == x.1))
def steady : List (Room × Int) := [(.fight,10),(.elite,15),(.rest,20),(.shop,15),(.event,16)]
def ward : List (Room × Int) := [(.fight,5),(.elite,-40),(.rest,40),(.shop,10),(.event,20)]
def usual : Player := {taste := steady,careful := ward,fear := 50,cards := plan_ [],relics := (List.range relics.size).map (·,50)}
def plans : List (String × Player) := [
  ("hammer",{usual with cards := plan_ [("Tuning",90),("Swelling Note",90),("Twin Clapper",80),("Quick Rope",60)]}),
  ("rot",{usual with cards := plan_ [("Low Drone",90),("Rust Chord",95),("Overtone",85)]}),
  ("wall",{usual with cards := plan_ [("Mirror Wall",85),("Stone Ear",70),("Arch",95),("Bronze Skin",90),("Thorn Rope",80)]}),
  ("ring",{usual with cards := plan_ [("Carillon",95),("Quick Rope",80),("Second Wind",70),("Deep Breath",80),("Pull Down",60),("Swelling Note",90),("Tuning",75)]})]

/-- A player who takes any card, buys no relic by its worth and makes a random play in one of four cases. -/
def newcomer : DeckRun.Player := {usual with cards := (List.range cards.size).map (·,30),relics := [],fight := {slip := 25}}
/-- Four ways to choose a route. These players do not change their taste when they are hurt. -/
def routes : List (String × List (Room × Int)) := [
  ("brave",[(.fight,10),(.elite,45),(.rest,20),(.shop,12),(.event,10)]),
  ("safe",[(.fight,10),(.elite,-60),(.rest,25),(.shop,12),(.event,20)]),
  ("trade",[(.fight,10),(.elite,5),(.rest,20),(.shop,45),(.event,12)]),
  ("wander",[(.fight,5),(.elite,5),(.rest,20),(.shop,10),(.event,45)])]

/-! ## Checks of the map -/

/-- The least number of rooms on every route is at most `low`, and the greatest number on some route is at least `high`. -/
def spread (m : Climb Room) (room : Room) (low high : Nat) : Bool := (m.often (· == room)).any fun (a,b) => a ≤ low && high ≤ b
/-- The game takes only maps with these properties. A player can avoid all elites or meet two of them, can visit a shop, meets an event and a rest on each route
and can find three of them. Each route has two forks or more into different rooms. -/
def fair (m : Climb Room) : Bool := m.issues.isEmpty && spread m .elite 0 2 && spread m .shop 1 1 && spread m .event 9 3 && spread m .rest 9 3 &&
  (m.often (· == .event)).any (1 ≤ ·.1) && m.choices.any (2 ≤ ·.1)
def drawn (n : Nat) (first : Nat := 1900000) : List (Climb Room) := (List.range n).map fun k => (tower.draw (.ofSeed (first+k))).1
/-- The share of maps that the rules draw and the game takes. -/
def taken : Rat := let l := drawn 300; (l.countP fair : Nat)/(l.length : Rat)

/-! ## Checks of whole runs -/

/-- Tuning and the choice of the limits used seeds below 1000000. The checks use other seeds, also for the maps.
The claims about ways and single cards need many runs. With a few hundred runs they changed with the seeds. -/
def fresh : Nat := 1500000
def runs : Nat := 4000
def results (g : DeckRun) (p : DeckRun.Player) (n : Nat := runs) (gift : Nat → DeckRun.State → DeckRun.State := fun _ s => s) : List Result :=
  plays n (fun d => g.run p fair d gift) fresh
def won (l : List Result) : Rat := share l (·.won)

def careful : List (String × List Result) := plans.map fun (name,p) => (name,results game p)
def visits : List DeckRun.Visit := (careful.flatMap (·.2)).flatMap (·.visits)
def newcomers : List Result := results game newcomer
def skilled : Band := ⟨45/100,70/100⟩
def novice : Band := ⟨10/100,30/100⟩
def judge (b : Band) (l : List Result) : Verdict := b.judge (l.countP (·.won)) l.length

/-- The share of won runs against each of the two bosses. -/
def against (l : List Result) (boss : Nat) : Rat := won (l.filter fun r => r.visits.any (·.foes == [boss]))
def plan? (name : String) (boss : Nat) : Rat := ((careful.lookup name).map (against · boss)).getD 0
def names : List String := plans.map (·.1)

/-- The win rate of each way on each map. -/
def onMaps (g : DeckRun) (maps : List (Climb Room)) (n : Nat) : List (String × Nat × Rat) :=
  routes.flatMap fun (name,taste) => maps.zipIdx.map fun (m,i) => (name,i,won (plays n (fun d => g.play {usual with taste,fear := 0} m d) fresh))
def look (rows : List (String × Nat × Rat)) (name : String) (m : Nat) : Rat := ((rows.find? fun r => r.1 == name && r.2.1 == m).map (·.2.2)).getD 0
def someMaps : List (Climb Room) := ((drawn 120).filter fair).take 20
def ways : List (String × Nat × Rat) := onMaps game someMaps 800
/-- The ways that win most often on some map, by three points or more. -/
def leaders (rows : List (String × Nat × Rat)) (count : Nat) : List String := (routes.map (·.1)).filter fun a =>
  (List.range count).any fun m => routes.all fun (b,_) => a == b || look rows b m + 3/100 ≤ look rows a m

/-! ## Checks of cards -/

def deckOf (l : List (String × Nat)) : List Nat := l.flatMap fun (name,n) => List.replicate n (id_ name)
/-- The deck of the start and a typical late deck for each plan. -/
def decks : List (String × List Nat) := [("start",starter),
  ("hammer",deckOf [("Knock",4),("Brace",4),("Toll+",1),("Tuning+",1),("Twin Clapper",3),("Quick Rope",1),("Stone Ear",1),("Pull Down",1)]),
  ("rot",deckOf [("Knock",4),("Brace",4),("Toll",1),("Low Drone+",1),("Low Drone",2),("Rust Chord+",1),("Hush",1),("Stone Ear",1),("Overtone",1)]),
  ("wall",deckOf [("Knock",4),("Brace",4),("Toll",1),("Mirror Wall+",1),("Mirror Wall",1),("Stone Ear+",1),("Stone Ear",1),("Bronze Skin",1),("Thorn Rope",1),("Pull Down",1)]),
  ("ring",deckOf [("Knock",4),("Brace",4),("Toll",1),("Carillon+",1),("Carillon",1),("Quick Rope",2),("Second Wind",1),("Deep Breath",1),("Pull Down",1)])]
/-- The mean health after a fight, and zero for a defeat. The start deck fights the first enemies, and the other decks fight an elite, a late enemy and both bosses. -/
def exam (r : Rules) (deck : List Nat) (late : Bool) (n : Nat) (sets : List (List Nat) := if late then [[7],[5],[10],[11]] else [[0],[1],[2,2],[3]]) : Rat :=
  ((sets.map fun foes => (plays n (fun d =>
    let f := CardFight.fight r usual.fight deck [] foes game.health game.health d
    if f.cleared then f.health else 0) fresh).sum).sum : Rat)/(n*sets.length : Nat)
def offered : List Nat := (List.range cards.size).filter fun c => (cards[c]?).any (·.rank < 3)
/-- Health that one more copy of a card saves in a fight, for each deck. -/
def worthOf (r : Rules) (n : Nat) (choices : List Nat) : List (String × Nat × Rat) := decks.flatMap fun (name,deck) =>
  let base := exam r deck (name != "start") n
  choices.map fun c => (name,c,exam r (c :: deck) (name != "start") n - base)
def value (rows : List (String × Nat × Rat)) (card : Nat) (deck : String) : Rat := ((rows.find? fun x => x.1 == deck && x.2.1 == card).map (·.2.2)).getD 0
def cardWorth : List (String × Nat × Rat) := worthOf rules 400 offered

/-- The first version of three cards. -/
def draftCards : Array Card := cards.map fun c => match c.name with
  | "Wide Peal" => {c with effects := [.hit 7 1 true]}
  | "Quick Rope" => {c with effects := [.hit 3,.draw 1]}
  | "Deep Breath" => {c with once := false}
  | _ => c
def draftRules : Rules := {rules with cards := draftCards}
/-- Health that a pair saves with the starting deck against two elites and a late enemy. -/
def pairGain (r : Rules) (n : Nat) (set : List Nat) : Rat := exam r (set ++ starter) true n [[7],[5],[9,9]]
def ownRelic (k : Nat) : Nat → DeckRun.State → DeckRun.State := fun floor s => if floor = 0 then {s with relics := k :: s.relics} else s
/-- The gain in the win rate for a run that starts with one more relic. -/
def relicWorth (g : DeckRun) (n : Nat) : List (String × Rat) :=
  let base := won (results g usual n)
  g.rules.relics.toList.zipIdx.map fun (x,k) => (x.name,won (results g usual n (ownRelic k)) - base)
def nameOf (c : Nat) : String := ((cards[c]?).map (·.name)).getD ""
def bossFights (r : Rules) (deck : List Nat) (n first : Nat) : List CardFight :=
  game.bosses.flatMap fun foes => plays n (fun d => CardFight.fight r usual.fight deck [] foes game.health game.health d) first
def kept (l : List CardFight) : Rat := ((l.map fun f => if f.cleared then f.health else 0).sum : Nat)/(l.length : Rat)
/-- The starting deck and up to two copies of each improved card. -/
def copies (counts : List Nat) : List Nat := starter ++ (offered.zip counts).flatMap fun (c,n) => List.replicate n (c+1)
def slots : List (Knob (List Nat)) := (List.range offered.length).map fun i => ⟨toString i,fun l => l.getD i 0,fun l v => l.set i v.toNat,0,2⟩
/-- Search for the best six improved cards against the bosses. -/
def monster (r : Rules) (rounds : Nat) : List Nat :=
  let loss (l : List Nat) : Rat := if l.sum != 6 then 1000 + ((l.sum : Rat) - 6).abs else -(kept (bossFights r (copies l) 10 0))
  copies (tune slots ((List.range offered.length).map fun i => if i < 6 then 1 else 0) loss rounds 16).1

/-- A turn starts with three breaths and five cards. The relic Oil Lamp gives two more cards in the first turn. -/
def turnStart : TurnPlay.Pool := ⟨game.rules.energy,game.rules.hand+2⟩
/-- Each card once, as it acts on the breaths and the cards of a turn. -/
def allPlays (r : Rules) : List TurnPlay := r.turnPlays [] (List.range r.cards.size)
/-- The proved limit for the plays in each turn after the first cards, for the deck and the relics at the end of a run. -/
def limitOf (r : Result) : Option Nat := (TurnPlay.bound? turnStart (rules.turnPlays r.state.relics r.state.deck)).map (·.2)
def busiest (r : Result) : Nat := (r.visits.map (·.busiest)).foldl max 0

/-! ## Checks of time, difficulty and gold -/

def everyone : List Result := careful.flatMap (·.2)
def turnsIn (room : Room) : List Nat := (visits.filter (·.room == room)).map (·.turns)
def lostIn (ok : DeckRun.Visit → Bool) : Rat := let l := visits.filter ok; ((l.map fun v => v.before - v.after).sum : Nat)/(l.length : Rat)
/-- Mean lost health: first fights, middle fights, late fights, elites and bosses. -/
def curve : List Rat := [lostIn fun v => v.room == .fight && v.floor < 3,lostIn fun v => v.room == .fight && 3 ≤ v.floor && v.floor < 8,
  lostIn fun v => v.room == .fight && 8 ≤ v.floor,lostIn (·.room == .elite),lostIn (·.room == .boss)]
def rising : List Rat → Bool | a :: b :: l => decide (a < b) && rising (b :: l) | _ => true
def deaths (l : List Result) : List (Nat × Nat) := hazard tower.floors (l.map (·.fell))
def shopVisits : List DeckRun.Visit := visits.filter (·.room == .shop)
/-- The share of shop visits without a purchase. -/
def idleShops (l : List DeckRun.Visit) : Rat := (l.countP (·.spent = 0) : Nat)/(l.length : Rat)
def worthOfRelics : List (String × Rat) := relicWorth game 1500

def scale (g : DeckRun) (percent : Nat) : DeckRun :=
  {g with rules := {g.rules with kinds := g.rules.kinds.map fun k => {k with low := k.low*percent/100,high := k.high*percent/100}}}
/-- A version with bosses that end most runs. -/
def harsh : DeckRun := {game with rules := {rules with kinds := kinds.map fun k => if 100 < k.low then {k with low := k.low*135/100,high := k.high*135/100} else k}}
/-- The health of the elites as `up/down` of the usual one. -/
def elites (up down : Nat) : DeckRun :=
  {game with rules := {rules with kinds := kinds.mapIdx fun i k => if i = 7 || i = 8 || i = 9 then {k with low := k.low*up/down,high := k.high*up/down} else k}}
/-- A version with weak elites, one with strong elites, in which the brave way always loses, and one with shops that nobody can pay. -/
def gentle : DeckRun := elites 1 5
def grim : DeckRun := elites 3 1
def poor : DeckRun := {game with prices := [900,900,900],relicPrice := 900,removePrice := 900}

def knobs : List (Knob DeckRun) := [
  ⟨"health",fun g => g.health,fun g v => {g with health := v.toNat},50,90⟩,
  ⟨"rest",fun g => g.rest,fun g v => {g with rest := v.toNat},15,45⟩,
  ⟨"enemy health",fun _ => 100,fun g v => scale g v.toNat,70,130⟩,
  ⟨"relic price",fun g => g.relicPrice,fun g v => {g with relicPrice := v.toNat},60,200⟩,
  ⟨"removal price",fun g => g.removePrice,fun g v => {g with removePrice := v.toNat},25,125⟩,
  ⟨"gold at the start",fun g => g.gold,fun g v => {g with gold := v.toNat},0,150⟩]
/-- The player should feel changes of these numbers. -/
def levers : List String := ["enemy health"]
def quick (g : DeckRun) : Rat := won (results g usual 600)

def mapNumbers : List Nat := List.range someMaps.length
def wayNames : List String := routes.map (·.1)
def deckNames : List String := decks.map (·.1)
def pairBase : Rat := pairGain rules 40 []
def pairs : List (List Nat) := (combos offered (fun s => (pairGain rules 40 s - pairBase)/game.health) 2 (5/4) (1/20)).map (·.1)
/-- At least one pair, and Overtone in each of them. -/
def strange (l : List (List Nat)) : Bool := !l.isEmpty && l.all (·.contains (id_ "Overtone"))
def found : List CardFight := bossFights rules (monster rules 40) 150 fresh

/-! ## Flow of a run. A player needs about eight seconds for a turn with a clear answer and about twenty seconds for a usual turn. -/

def flow : Flow := {quiet := 420,push := 900,slack := 6,beats := [
  {name := "Gate",seconds := 40,role := .story,strain := 1,reward := "the deck",story := "The bell rang by itself last night, and the ringer did not come down.",art := ["tower at dusk","one deep note"]},
  {name := "First floors",seconds := 150,role := .teach,skill := "answer an announced move",strain := 3,reward := "the first cards",art := ["rope rats","dust","move icons"]},
  {name := "Middle floors",seconds := 120,role := .teach,skill := "choose a way for the deck",strain := 4,reward := "a theme for the deck",art := ["map on old paper","ink line"]},
  {name := "First elite",seconds := 140,role := .test,skill := "answer an announced move",strain := 6,reward := "a relic",story := "The sexton still digs graves for the living.",art := ["iron spade","short alarm"]},
  {name := "Chest",seconds := 20,role := .rest,strain := 1,reward := "a relic",art := ["wooden lid","warm light"]},
  {name := "High floors",seconds := 240,role := .test,skill := "choose a way for the deck",strain := 6,reward := "the last cards",story := "All doors up here open from the inside only.",art := ["gutters","choir","wind"]},
  {name := "Last rest",seconds := 30,role := .rest,strain := 2,reward := "health or a better card",art := ["small fire","ropes"]},
  {name := "Bell",seconds := 300,role := .twist,skill := "answer an announced move",strain := 9,reward := "the top of the tower",story := "The bell is hollow, and somebody lives in it.",
    art := ["huge bell","crack of light","three notes"]}]}
/-- Turns for each run that arrives at these rooms. -/
def turnsPer (ok : DeckRun.Visit → Bool) : Float :=
  let l := (everyone.map fun r => r.visits.filter ok).filter (!·.isEmpty)
  ((l.flatten.map fun (v : DeckRun.Visit) => v.turns).sum).toFloat/(max 1 l.length).toFloat
def pace (beat : String) (ok : DeckRun.Visit → Bool) : Flow.Measure := let n := turnsPer ok; {beat,best := some (8*n),usual := some (20*n)}
def measures : List Flow.Measure := [
  pace "First floors" (·.floor < 3),pace "Middle floors" (fun v => v.room == .fight && 3 ≤ v.floor && v.floor < 7),
  pace "First elite" (fun v => v.room == .elite && v.floor < 7),pace "High floors" (fun v => 7 < v.floor && v.floor < 13),pace "Bell" (·.room == .boss)]

/-- The rates of the last review. A change of a number or of a rule shows up here. -/
def marks : List Mark := [⟨"newcomer",129/1000,1/50⟩,⟨"hammer",619/1000,1/50⟩,⟨"rot",594/1000,1/50⟩,⟨"wall",629/1000,1/50⟩,⟨"ring",614/1000,1/50⟩]
def now : List (String × Rat) := ("newcomer",won newcomers) :: careful.map fun (name,l) => (name,won l)

def brief : List (Brief Nat) := [
  ⟨1,"Cards and enemies",[``rules,``game],[
    .sample "No table names a missing card, enemy or price" (game.issues == []),
    .review "Read each card and each announced move to a new player. Note each question."]⟩,
  ⟨2,"Map",[``tower,``fair,``Climb.span_bounds],[
    .sample "The rules draw no broken map in 300 tries" ((drawn 300).all (·.issues == [])),
    .sample "The game takes at least a sixth of the drawn maps" (1/6 ≤ taken),
    .sample "Each taken map has a way without an elite and a way with two of them"
      (someMaps.all fun m => let l := m.routes.map (·.count .elite); l.contains 0 && l.any (2 ≤ ·)),
    .review "Show ten maps to a player. Ask which way they take and why."]⟩,
  ⟨3,"Choice of a way",[``routes,``ways],[
    .sample "Each of the four ways wins most often on some map" (leaders ways someMaps.length == wayNames),
    .sample "No way is the best on all maps, and no way always loses to one other"
      (dominant wayNames mapNumbers (look ways) == [] && dead wayNames mapNumbers (look ways) == [])]⟩,
  ⟨4,"Target for players",[``skilled,``novice,``newcomer],[
    .sample "Each of the four careful players wins between 45 and 70 percent" (careful.all fun (_,l) => judge skilled l == .inside),
    .sample "A careless player wins between 10 and 30 percent" (judge novice newcomers == .inside),
    .review "Record the runs of real players. The simulated players are only a stand-in for them."]⟩,
  ⟨5,"Four plans for the deck",[``plans,``careful],[
    .sample "No plan is the best against both bosses, and no plan loses to one other by five points against both"
      (dominant names [10,11] plan? == [] && dead names [10,11] plan? (5/100) == []),
    .sample "Each plan beats the careless player by twenty points" (careful.all fun (_,l) => won newcomers + 20/100 ≤ won l)]⟩,
  ⟨6,"Single cards",[``offered,``cardWorth],[
    .sample "Each card saves at least one health in a fight with some deck" (idle offered deckNames (value cardWorth) 1 == []),
    .sample "No card is among the best three for all decks" (staples offered deckNames (value cardWorth) 3 == []),
    .sample "This check finds the first version of Wide Peal"
      ((idle [id_ "Wide Peal"] deckNames (value (worthOf draftRules 60 [id_ "Wide Peal"])) 1).contains (id_ "Wide Peal")),
    .review "Ask players which card they never take and why."]⟩,
  ⟨7,"Cards together",[``pairs,``monster],[
    .sample "Each pair that is worth a quarter more than its parts contains Overtone"
      (strange pairs),
    .sample "The search finds no six cards that keep nine tenths of the health against the bosses" (10*kept found < 9*game.health)]⟩,
  ⟨8,"Turns without an end",[``TurnPlay.most_sound,``turnStart,``allPlays],[
    .sample "Each card that comes back costs more than it gives" (rules.loops == [] && (TurnPlay.bound? turnStart (allPlays rules)).isSome),
    .sample "The first version has cards that feed themselves" ((draftRules.loops.map fun l => l.map fun (c,_) => nameOf c).contains ["Quick Rope"]),
    .sample "Eight of these first Quick Ropes play until the simulation stops the turn"
      ((bossFights draftRules (List.replicate 8 (id_ "Quick Rope")) 10 0).all (·.busiest == rules.plays)),
    .sample "No turn of a simulated run passes the proved limit of its last deck" (everyone.all fun r => (limitOf r).any (busiest r ≤ ·))]⟩,
  ⟨9,"Length of the fights",[``turnsIn,``rules],[
    .sample "No fight goes on until the simulation stops it" (everyone.all (!·.stalled)),
    .sample "Nineteen of twenty fights take two to eight turns, two to ten for elites and five to sixteen for a boss"
      (95/100 ≤ within 2 8 (turnsIn .fight) && 95/100 ≤ within 2 10 (turnsIn .elite) && 95/100 ≤ within 5 16 (turnsIn .boss)),
    .review "Measure the seconds for a turn in the engine."]⟩,
  ⟨10,"Difficulty by floor",[``curve,``deaths],[
    .sample "Fights cost more health from the first floors to the last ones, then for elites and then for the boss" (rising curve),
    .sample "No floor ends more than two fifths of the runs that arrive" (spikes (deaths everyone) (2/5) == [] && rarely (deaths everyone) == []),
    .sample "This check finds the top floor in a version with stronger bosses" (spikes (deaths (results harsh usual)) (2/5) == [14])]⟩,
  ⟨11,"Relics",[``relics,``worthOfRelics],[
    .sample "Each relic adds four to twenty points to the win rate from the start" (worthOfRelics.all fun (_,x) => 4/100 ≤ x && x ≤ 20/100)]⟩,
  ⟨12,"Gold and shops",[``idleShops,``game],[
    .sample "At most a third of the visits to a shop end without a purchase" (idleShops shopVisits ≤ 1/3),
    .sample "Half of the winners keep less gold than a relic costs" ((quantile 50 ((everyone.filter (·.won)).map (·.state.gold))).any (· < game.relicPrice))]⟩,
  ⟨13,"Numbers and ranges",[``knobs,``levers],[
    .sample "All numbers are inside their ranges" (outside knobs game == []),
    .sample "Only the health of the enemies moves the win rate by more than five points" (misplaced knobs game quick (5/100) levers == ([],[])),
    .sample "No end of a range breaks a table or stops a fight" (stress knobs game (fun g => g.issues == [] && (results g usual 60).all (!·.stalled)) == [])]⟩,
  ⟨14,"Saved results",[``marks,``now],[
    .sample "No result moved since the last review" (moved marks now == [])]⟩,
  ⟨15,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" (flow.clashes measures).isEmpty,
    .review "Watch one whole run of a new player. Write down each moment without a decision."]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (game,plans,newcomer,routes)
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Understands each card without a manual.",[.limit "No table names a missing card, enemy or price" (.derived [``game] "A missing entry stops the game.")],[]⟩,
  ⟨2,"Sees the whole way and weighs danger against reward.",[.limit "The rules draw no broken map in 300 tries" (.derived [``fair] "A dead end stops the run."),
    .limit "The game takes at least a sixth of the drawn maps" .seen,.limit "Each taken map has a way without an elite and a way with two of them" (.derived [``fair] "The rule for taken maps says the same.")],[]⟩,
  ⟨3,"Takes another way on another map.",[.limit "Each of the four ways wins most often on some map" .chosen,
    .limit "No way is the best on all maps, and no way always loses to one other" (.derived [``routes] "A way that is always best is no choice.")],
    ["The four ways are fixed tastes. No search shows the best way on a map.",
     "On another set of 40 maps the way over the shops won most often only four times, so its worth is not certain."]⟩,
  ⟨4,"Loses the first runs and wins more often after some practice.",[.limit "Each of the four careful players wins between 45 and 70 percent" .seen,
    .limit "A careless player wins between 10 and 30 percent" .chosen],["The careful players rate cards with a fixed list. Real players look at the whole deck."]⟩,
  ⟨5,"Finds a theme and builds the deck around it.",[
    .limit "No plan is the best against both bosses, and no plan loses to one other by five points against both" .chosen,.limit "Each plan beats the careless player by twenty points" .chosen],[]⟩,
  ⟨6,"Is glad about different cards in different runs.",[.limit "Each card saves at least one health in a fight with some deck" .chosen,.limit "No card is among the best three for all decks" .chosen,
    .limit "This check finds the first version of Wide Peal" .seen],["Overtone helps only one of the five decks."]⟩,
  ⟨7,"Discovers a strong pair without the end of all decisions.",[.limit "Each pair that is worth a quarter more than its parts contains Overtone" .seen,
    .limit "The search finds no six cards that keep nine tenths of the health against the bosses" .seen],
    ["Eight improved cards without any starting card beat both bosses almost without a loss. No check shows how seldom a run reaches such a deck."]⟩,
  ⟨8,"Never waits for the end of one turn.",[.limit "Each card that comes back costs more than it gives" (.derived [``TurnPlay.most_sound] "Then each turn has a proved limit."),
    .limit "The first version has cards that feed themselves" .seen,.limit "Eight of these first Quick Ropes play until the simulation stops the turn" .seen,
    .limit "No turn of a simulated run passes the proved limit of its last deck" (.derived [``TurnPlay.most_sound] "The simulation must follow the proved rule.")],[]⟩,
  ⟨9,"Has time for a plan and never waits for a decided fight.",[.limit "No fight goes on until the simulation stops it" (.derived [``rules] "Such a fight has no winner."),
    .limit "Nineteen of twenty fights take two to eight turns, two to ten for elites and five to sixteen for a boss" .seen],[]⟩,
  ⟨10,"Feels that the tower gets harder and never hits a wall.",[.limit "Fights cost more health from the first floors to the last ones, then for elites and then for the boss" .chosen,
    .limit "No floor ends more than two fifths of the runs that arrive" .seen,.limit "This check finds the top floor in a version with stronger bosses" .seen],
    ["More than nine of ten lost runs of the careful players end at the boss. The floors before it cost health but seldom a run."]⟩,
  ⟨11,"Is glad about each relic.",[.limit "Each relic adds four to twenty points to the win rate from the start" .seen],["The check gives each relic at the start only and not after an elite."]⟩,
  ⟨12,"Buys something in most shops.",[.limit "At most a third of the visits to a shop end without a purchase" .chosen,.limit "Half of the winners keep less gold than a relic costs" .chosen],[]⟩,
  ⟨13,"Feels a patch only where the designer wants it.",[.limit "All numbers are inside their ranges" (.derived [``knobs] "The ranges belong to the design."),
    .limit "Only the health of the enemies moves the win rate by more than five points" .seen,.limit "No end of a range breaks a table or stops a fight" (.derived [``rules] "Such a version cannot ship.")],[]⟩,
  ⟨14,"Finds the game as it was after a repair.",[.limit "No result moved since the last review" .seen],[]⟩,
  ⟨15,"Learns the enemies first and the map second.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 15) rows
  -- The checks below play thousands of runs. Each one gets a broken version of the game in place of many small changes.
  guardBriefSamples rows ``brief (broken := [
      ("The rules draw no broken map in 300 tries",(drawn 20).all fun m => ({m with floors := m.floors.dropLast} : Climb Room).issues == []),
      ("Each of the four ways wins most often on some map",leaders (onMaps gentle someMaps 60) someMaps.length == wayNames),
      ("No way is the best on all maps, and no way always loses to one other",dead wayNames mapNumbers (look (onMaps grim someMaps 60)) == []),
      ("Each of the four careful players wins between 45 and 70 percent",judge skilled (results harsh usual) == .inside),
      ("A careless player wins between 10 and 30 percent",judge novice (results harsh newcomer) == .inside),
      ("No plan is the best against both bosses, and no plan loses to one other by five points against both",
        dead ["hammer","none"] [10,11] (fun name boss => if name == "none" then against (results game {usual with cards := []}) boss else plan? name boss) (5/100) == []),
      ("Each plan beats the careless player by twenty points",won newcomers + 20/100 ≤ won (results game {usual with cards := []})),
      ("Each card saves at least one health in a fight with some deck",idle [id_ "Wide Peal"] deckNames (value (worthOf draftRules 60 [id_ "Wide Peal"])) 1 == []),
      ("No card is among the best three for all decks",
        staples [id_ "Hush",id_ "Soot"] deckNames (value (worthOf {rules with cards := cards.modify (id_ "Hush") ({· with cost := 0})} 40 [id_ "Hush",id_ "Soot"])) 1 == []),
      ("This check finds the first version of Wide Peal",(idle offered deckNames (value cardWorth) 1).contains (id_ "Wide Peal")),
      ("Each pair that is worth a quarter more than its parts contains Overtone",
        strange (pairs ++ [[id_ "Low Drone",id_ "Quick Rope"]])),
      ("The search finds no six cards that keep nine tenths of the health against the bosses",
        10*kept (bossFights rules (["Stone Ear+","Stone Ear+","Pull Down+","Hush+","Thorn Rope+","Mirror Wall+","Deep Breath+","Arch+"].map id_) 40 fresh) < 9*game.health),
      ("Eight of these first Quick Ropes play until the simulation stops the turn",(bossFights rules (List.replicate 8 (id_ "Quick Rope")) 10 0).all (·.busiest == rules.plays)),
      ("No turn of a simulated run passes the proved limit of its last deck",
        (results game usual 100).all fun r => ((TurnPlay.bound? ⟨1,1⟩ (rules.turnPlays [] r.state.deck)).map (·.2)).any (busiest r ≤ ·)),
      ("No fight goes on until the simulation stops it",(results {game with rules := {rules with turns := 6}} usual 100).all (!·.stalled)),
      ("Nineteen of twenty fights take two to eight turns, two to ten for elites and five to sixteen for a boss",
        95/100 ≤ within 5 16 ((((results {game with rules := {rules with kinds := kinds.map fun k => {k with low := k.low/2,high := k.high/2}}} usual 200).flatMap (·.visits)).filter (·.room == .boss)).map (·.turns))),
      ("Fights cost more health from the first floors to the last ones, then for elites and then for the boss",rising (curve.set 3 0)),
      ("No floor ends more than two fifths of the runs that arrive",spikes (deaths (results harsh usual)) (2/5) == []),
      ("This check finds the top floor in a version with stronger bosses",spikes (deaths everyone) (2/5) == [14]),
      ("Each relic adds four to twenty points to the win rate from the start",
        (relicWorth {game with rules := {rules with relics := relics.modify 2 ({· with start := [.mine {power := 5}]})}} 300).all fun (_,x) => 4/100 ≤ x && x ≤ 20/100),
      ("Each card that comes back costs more than it gives",draftRules.loops == [] && (TurnPlay.bound? turnStart (allPlays draftRules)).isSome),
      ("At most a third of the visits to a shop end without a purchase",idleShops (((results poor usual 200).flatMap (·.visits)).filter (·.room == .shop)) ≤ 1/3),
      ("Half of the winners keep less gold than a relic costs",
        (quantile 50 (((results poor usual 400).filter (·.won)).map (·.state.gold))).any (· < game.relicPrice)),
      ("Only the health of the enemies moves the win rate by more than five points",misplaced knobs game quick (5/100) ["rest"] == ([],[])),
      ("No end of a range breaks a table or stops a fight",stress knobs {game with rules := {rules with turns := 6}} (fun g => (results g usual 60).all (!·.stalled)) == []),
      ("No result moved since the last review",moved marks [("newcomer",won (results harsh newcomer))] == []),
      ("The simulation contradicts no time and no strain",(({flow with slack := 1} : Flow).clashes measures).isEmpty)])
    (tools := [``runs,``fresh])
  guardBriefTopics rows (Brief.MapTopic.deckRun ++ Brief.MapTopic.direction) [("Cards and enemies",[1]),("Map",[2]),("Every route",[2]),("Choice of routes",[3]),
    ("Win rate target",[4]),("Plans",[5]),("Dead and forced cards",[6]),("Combinations",[7]),("Endless turns",[8]),("Fight length",[9]),("Difficulty by floor",[10]),
    ("Relics",[11]),("Gold and shops",[12]),("Parameters",[13]),("Saved results",[14]),("Flow of play",[15])]
  guardBriefFlow aims 15 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 15)
end GamelibTest.HollowBell
