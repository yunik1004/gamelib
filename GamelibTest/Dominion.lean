import Gamelib.Simulation.Dominion

/-! Small worlds for the rules of `Dominion`: steps, watched cells, supply, fights, towns, treaties, vassals, successions, the fog and the data checks. -/

namespace GamelibTest.Dominion
open Gamelib Gamelib.Dominion

def tiny : Dominion := {
  rules := {
    terrains := [{name := "plain", gain := {food := 2, work := 1}}, {name := "wood", gain := {food := 1, work := 2}, cost := 2, guard := 50},
      {name := "sea", water := true, tech := "boats", home := false}]
    resources := [{name := "gold", gain := {coin := 3}, joy := 2, on := ["plain"], near := 1}]
    buildings := [{name := "wall", cost := 10, guard := 5}, {name := "mill", cost := 10, gain := {work := 2}, place := some .river, tech := "wheel"},
      {name := "palace", cost := 20, joy := 2, after := "wall", one := true}, {name := "colossus", cost := 10, joy := 1, wonder := true}]
    techs := [{name := "wheel", cost := 10}, {name := "boats", cost := 20, needs := ["wheel"]}, {name := "drill", cost := 20, needs := ["wheel"], might := 50}]
    troops := [{name := "settler", cost := 10, settles := true}, {name := "guard", tag := "foot", cost := 10, attack := 10, guard := 10},
      {name := "archer", tag := "bow", cost := 10, attack := 10, guard := 4, reach := 2}, {name := "scout", cost := 5, moves := 4, roams := true}]
    traits := [{name := "stern", might := 10}, {name := "kind", charm := 10}]
    war := {luck := (100,100)}
    kit := ["guard"]}
  shape := {
    width := 12, height := 8, rough := 300, rivers := 2, length := 3, spread := 40, apart := 4
    base := fun x _ => 100*x, ground := fun high wet => if 850 < high then "sea" else if 800 < wet then "wood" else "plain"}
  seats := 2, limit := 30, goals := [{name := "towns", holds := 2, progress := fun _ w i => 25*w.townCount i}], score := fun _ w i => w.people i}
def g : Game := game tiny
def b : Book := g.book
#guard issues tiny == []

/-! ## Data checks -/
#guard issues {tiny with rules := {tiny.rules with techs := [{name := "wheel", cost := 10, needs := ["boats"]}, {name := "boats", cost := 10, needs := ["wheel"]}, {name := "drill", cost := 5}]}} ==
  [.blocked "wheel",.blocked "boats",.empty "drill"]
#guard issues {tiny with rules := {tiny.rules with kit := ["wizard"]}, seats := 1} == [.unknown "kit" "wizard",.range "seats"]
#guard issues {tiny with goals := []} == [.range "goals"]

/-! ## The map -/
-- A row of 12 cells: the first cell has two neighbors in even rows, and a cell in the middle has six.
#guard (b.near 0).toList.countP (· < 96) == 2 && (b.near 14).toList.countP (· < 96) == 6
#guard (b.near 14).all fun c => 96 ≤ c || (b.near c).contains 14
#guard b.far 0 11 == 11 && b.far 0 24 == 2 && (b.disc 2 40).size == 19 && (b.disc 2 40).all (b.far 40 · ≤ 2)
def land : Land := (tiny.shape.first? b 1).getD default
#guard land.mouths.size == 2 && land.starts.size == 2 && 4 ≤ b.far (land.starts.getD 0 0) (land.starts.getD 1 0)
-- A river has the same bank from both sides, and each mouth lies at the sea.
#guard (List.range 96).all fun c => (List.range 6).all fun d => let e := (b.near c).getD d 96; let w := g.start land (.ofSeed 1); !w.river c d || (e < 96 && w.river e ((d+3)%6))
#guard land.mouths.all fun c => (b.near c).any fun e => land.terrain.getD e 0 = 2
#guard (tiny.shape.make? b 1000).all fun l => some l == tiny.shape.make? b 1000
-- No start fits if the starts must lie farther apart than the map is wide.
#guard {tiny.shape with apart := 40}.failing b 0 3 == [0,1,2]

/-! ## A flat field without a river: the seats own the towns 0 and 23 -/
def field : Land := {terrain := .replicate 96 0, find_ := .replicate 96 0, river := .replicate 96 0, mouths := #[], starts := #[13,82]}
def flat : World := g.start field (.ofSeed 1)
def met (w : World) : World := {w with powers := w.powers.map fun p => {p with met := .replicate 2 true}}
def war : World := declare b (met flat) 0 1
/-- Put a troop on a cell. The number of the troop is the number of troops before. -/
def add (w : World) (i kind c : Nat) (health : Nat := 100) (moves : Nat := 2) : World :=
  let a := w.armies.size
  {w with armies := w.armies.push {owner := i, kind, cell := c, health, moves}, at_ := w.at_.setIfInBounds c (a+1)}
#guard flat.armies.size == 2 && flat.townCount 0 == 1 && (flat.town 0).cells == 7
#guard (flat.bond 0 1).war == false && (war.bond 0 1).war && (war.bond 1 0).war && (war.bond 1 0).opinion < 0

-- Two steps on plain ground. A troop beside an enemy stops.
def walked (w : World) (a c : Nat) : Option Nat := (obey b w (w.army a).owner (.go a c)).map fun w => (w.army a).cell
#guard walked (add war 0 1 40) 2 42 == some 42
#guard walked (add (add war 0 1 40) 1 1 30) 2 42 == some 41
#guard walked (add war 0 1 40) 2 45 == some 42
-- Nobody walks into the borders of a power in peace, apart from a scout.
#guard walked (add (met flat) 0 1 93 (moves := 6)) 2 81 == some 93 && walked (add (met flat) 0 3 93 (moves := 6)) 2 81 == some 81
-- An even attack takes 30 points on both sides. Archers get nothing back, and the ground helps the defender.
#guard b.attack? (add (add war 0 1 40) 1 1 41) 2 41 == some (30,30)
#guard b.attack? (add (add war 0 2 40) 1 1 42) 2 42 == some (30,0)
#guard b.attack? (add (add {war with land := {field with terrain := field.terrain.set! 41 1}} 0 1 40) 1 1 41) 2 41 == some (20,45)
#guard b.attack? (add (add (met flat) 0 1 40) 1 1 41) 2 41 == none
-- The winner walks into the cell of a beaten troop. The points of the war go to the winner.
def beaten : World := strike b (add (add war 0 1 40) 1 1 41 20) 2 41
#guard (beaten.army 2).cell == 41 && (beaten.army 3).gone && (beaten.bond 0 1).points == b.r.parley.kill && (beaten.bond 1 0).points == -b.r.parley.kill

/-! ## Supply -/
#guard (supplied b war 0).getD 15 false && !(supplied b war 0).getD 22 false
-- Enemies on both sides of the way cut the supply.
#guard (supplied b war 0).getD 17 false && !(supplied b (add (add war 1 1 4) 1 1 28) 0).getD 17 false

/-! ## Towns -/
-- A town with one point of health falls to a troop that walks in, and its power is out.
def open_ : World := {war with towns := war.towns.modify 23 fun t => {t with health := 1}, at_ := war.at_.set! 82 0, armies := war.armies.modify 1 fun a => {a with gone := true}}
def fallen : World := strike b (add open_ 0 1 81) 2 82
#guard (fallen.town 23).owner == 0 && !fallen.alive 1 && fallen.log.falls == #[(1,1)] && !(fallen.bond 0 1).war
-- Archers alone never take a town.
#guard (strike b (add open_ 0 2 81) 2 82).alive 1
-- The town of a power that is out can go home.
#guard (hand b fallen 23 1 0).alive 1 && (hand b fallen 23 1 0).log.returns == #[(1,1)]
#guard b.site? flat 0 40 && !b.site? flat 0 15 && !b.site? flat 0 81
-- A line: work, a finished building, and a second palace that the rules refuse.
def built : World := (tend b (flat.onTown 0 fun t => {t with line := [(.build 0,1)]}) 0).1
#guard (built.town 0).has == #[true,false,false,false] && (built.town 0).line == []
#guard !b.allowed flat 0 (.build 2) && b.allowed built 0 (.build 2) && !b.allowed built 0 (.build 0) && !b.allowed built 0 (.build 1)
#guard ((obey b built 0 (.make 0 (.build 0))).isNone) && ((obey b built 0 (.make 23 (.build 0))).isNone)
-- Coin buys the rest of the first item.
def bought : Option World := (obey b (flat.onPower 0 fun p => {p with coin := 100}) 0 (.make 0 (.build 0))).bind (obey b · 0 (.buy 0))
#guard bought.map (fun w => ((w.town 0).line,(w.power 0).coin)) == some ([(.build 0,0)],70)
#guard (game tiny fun i => if i = 0 then ["wall"] else []).book.allowed flat 0 (.build 0) == false

/-! ## Research -/
#guard b.open_ flat 0 0 && !b.open_ flat 0 1 && b.open_ (learn b flat 0 0) 0 1 && !b.open_ (learn b flat 0 0) 0 0
#guard b.might (learn b (flat.onPower 0 fun p => {p with ruler := {age := 30}}) 0 2) 0 == 50
-- Each known power with a technology makes it cheaper for the others.
#guard b.techCost (met (learn b flat 1 1)) 0 1 == 18 && b.techCost (met flat) 0 1 == 20

/-! ## Treaties -/
def deal (w : World) (d : Deal) : Option World := (obey b w 0 (.offer 1 d)).bind (obey b · 1 (.answer 0 d true))
#guard (deal (met flat) .trade).any fun w => (w.bond 0 1).trade && (w.bond 1 0).trade
#guard (deal flat .trade).isNone && (deal war .trade).isNone
#guard (deal (met flat) .league).any fun w => (obey b w 0 (.war 1)).isNone
-- Nobody accepts an offer that does not exist.
#guard (obey b (met flat) 1 (.answer 0 .trade true)).isNone
-- A vow ends the war, and the vassal pays.
def vow : Option World := deal war (.peace {loser := 1, kneel := true})
#guard vow.any fun w => (w.power 1).lord == some 0 && !(w.bond 0 1).war && (w.bond 0 1).truce == 11 && (obey b w 0 (.war 1)).isNone
#guard ((begin_ b ((vow.getD flat).onPower 1 fun p => {p with gain := {coin := 8}}) 1).power 0).coin == (flat.power 0).coin+2
-- The capital cannot be a price.
#guard (deal war (.peace {loser := 1, towns := [23]})).isNone
-- A claim halves the points of a town.
#guard b.price war 0 {loser := 1, towns := [23]} == 12 && b.price (war.onBond 0 1 fun x => {x with claims := [23]}) 0 {loser := 1, towns := [23]} == 6

-- The record of a war tells what it was good for.
#guard ((deal war (.peace {loser := 1, coin := 5})).map fun w => w.log.wars.toList.map fun x => (x.coin,x.taken,x.vow,x.stop)) == some [(5,0,false,some 1)]
#guard vow.map (fun w => w.log.wars.toList.map (·.vow)) == some [true]
/-- The winner may ask for more than the chest holds and gets what is there. A loser cannot promise more than it has. -/
def poor : World := war.onPower 1 fun p => {p with coin := 3}
#guard ((deal poor (.peace {loser := 1, coin := 50})).map fun w => ((w.power 1).coin,(w.power 0).coin,w.log.wars.toList.map (·.coin))) == some (0,(poor.power 0).coin+3,[3])
#guard ((obey b (poor.onPower 0 fun p => {p with coin := 3}) 0 (.offer 1 (.peace {loser := 0, coin := 50}))).isNone)
-- Only wars that the attacker declared count, and a war with a gain on neither side is hollow.
#guard let t (l : List WarNote) : List Tale := [{(default : Tale) with log := {wars := l.toArray}}]
  let w : WarNote := {attacker := 0, target := 1, start := 1, stop := some 9}
  Tale.purpose (t [w,{w with coin := 5},{w with taken := 1, called := true}]) == 50 && Tale.hollow (t [w,{w with coin := 5},{w with stop := none},{w with coin := -2},{w with vow := true}]) == 25

-- A troop with eyes sees farther, but never more than three cells.
def keen (n : Nat) : Book := {b with troops := b.troops.map fun t => {t with eyes := n}}
#guard (keen 0).sight 1 == b.r.war.sight && (keen 1).sight 1 == min 3 (b.r.war.sight+1) && (keen 9).sight 1 == 3
-- The first look at a river mouth gives its reward, and the second look gives nothing.
#guard let c := {b with r := {b.r with sighting := {lore := 7}}}
  let w := {met flat with land := {field with mouths := #[40]}}
  let one := look c w 0 41 1; ((one.power 0).lore-(w.power 0).lore,((look c one 0 41 1).power 0).lore-(one.power 0).lore) == (7,0)

/-! ## Rulers -/
def heirs (w : World) (l : Array Person) (named : Option Nat := none) : World := w.onPower 0 fun p => {p with heirs := l, named}
#guard ((succeed b (heirs flat #[{age := 20},{age := 30},{age := 3}]) 0).power 0).ruler.age == 30
#guard ((succeed b (heirs flat #[{age := 20},{age := 30},{age := 3}] (some 0)) 0).power 0).ruler.age == 20
-- The older brother leaves the line, and the younger one stays.
#guard ((succeed b (heirs flat #[{age := 20},{age := 30},{age := 3}] (some 0)) 0).power 0).heirs.map (·.age) == #[3]
-- Five points of weariness add one percent to the chance of a crisis.
#guard let r (weary : Int) : Rite := {age := 30, passed := 0, named := true, cousin := false, towns := 5, vassals := 0, calm := 0, weary}; b.r.court.crisis (r 50) == b.r.court.crisis (r 0)+10
/-- In this court each succession is a crisis, and each town falls away. -/
def wild : Book := {b with r := {b.r with court := {b.r.court with crisis := fun _ => 100, revolt := 100}}}
def torn : World := succeed wild (heirs (found b flat 0 40) #[{age := 30}]) 0
#guard (torn.power 0).turmoil == 5 && (torn.town 0).owner == 0 && (torn.town 8).owner == 2 && torn.hostile 0 2

/-! ## The fog -/
def hidden (f : World → World) (w : World := met flat) : Bool :=
  let show_ (w : World) := let v := (g.view 0 w).world; (v.armies,v.towns,v.powers,v.bonds,v.at_,v.owner,v.site,v.land)
  show_ w == show_ (f w)
#guard hidden fun w => w.onPower 1 fun p => {p with coin := 999, lore := 50, study := some 1, heirs := p.heirs}
#guard hidden fun w => add w 1 1 60
#guard hidden fun w => {w with dice := .ofSeed 77, land := {w.land with terrain := w.land.terrain.set! 95 1}}
#guard !hidden fun w => add w 1 1 15
-- New towns and troops far away change no number, also not the numbers of towns and troops that come later.
def busy (w : World) : World := found b (found b (((raise? b w 1 1 82).bind (raise? b · 1 1 82)).getD w) 1 90) 1 86
def later (w : World) : World := found b (((raise? b w 0 1 13).bind (raise? b · 0 1 13)).getD w) 0 28
#guard (busy (met flat)).townCount 1 == 3 && ((busy (met flat)).armiesOf 1).length == 3 && ((later (met flat)).armiesOf 0) == [0,2,4]
#guard hidden busy
#guard let v (w : World) := (g.view 0 (later w)).world; let (x,y) := (v (met flat),v (busy (met flat))); x.towns == y.towns && x.armies == y.armies && x.at_ == y.at_
-- A troop in sight has the same number, no matter how many others its power has.
#guard let v (w : World) := (g.view 0 (add w 1 1 15)).world; (v (met flat)).armies == (v (busy (met flat))).armies && (v (busy (met flat))).armies.size == 2
-- Nobody knows the capital of a power before the first look at it.
#guard ((g.view 0 (met flat)).world.town ((g.view 0 (met flat)).world.power 1).capital).gone
#guard (g.view 0 (met flat)).world.dice == ⟨0⟩ && (g.view 0 (met flat)).world.log == {}

/-! ## Whole games -/
def farmer : Plan := {name := "farmer", towns := 4}
def raider : Plan := {name := "raider", army := 3, war := 100, from_ := 5, towns := 3}
def l : List Tale := tales (fun _ => game tiny) (fun g => #[farmer.player g.book,raider.player g.book {slip := 20}]) (turnabout 2 2) 24
#guard l.length == 24 && l.all fun t => t.turns ≤ 30 && t.who.size == 2
-- The same seeds give the same games.
#guard l.map (·.scores) == (tales (fun _ => game tiny) (fun g => #[farmer.player g.book,raider.player g.book {slip := 20}]) (turnabout 2 2) 24 (tasks := 3)).map (·.scores)
#guard Tale.wins l 0+Tale.wins l 1 == 100 && Tale.seatWins l 0+Tale.seatWins l 1 == 100
/-- A player without orders loses to both. -/
def still : List Tale := tales (fun _ => game tiny) (fun g => #[farmer.player g.book,{choose := fun _ m => (some [],m)}]) (turnabout 2 2) 12
#guard 90 ≤ Tale.wins still 0
/-- Records that somebody wrote by hand: the leader of the first third loses one game of two. -/
def told (winner : Nat) : Tale := {
  who := #[0,1], winner, goal := none, turns := 6, scores := #[1,2], known := #[], towns := #[]
  log := {
    course := #[#[1,1],#[1,1],#[5,1],#[1,2],#[1,2],#[1,2]]
    falls := #[(0,2)], returns := #[(0,5)], decisions := #[#[1,1,1,1,3,3],#[1,1,1,1,3,3]]}}
#guard Tale.runaway [told 0,told 1] == 50 && Tale.waits [told 0] == [3] && Tale.busy [told 0] 67 100 == 3 && Tale.decisions [told 0] == 10

end GamelibTest.Dominion
