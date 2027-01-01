import Gamelib.Simulation.Warfront

/-! Four different kinds of games on the core of `Warfront`, each with small rules of its own: an economy with workers, bases and studies, a shop with rounds, lanes with a hand of cards, and lanes with waves and heroes.
Test their acts, their ends, their mistakes in the data and computer players of three skills. -/

namespace GamelibTest.WarfrontGames
open Gamelib Warfront

/-! ## Workers, buildings and studies -/

namespace Mine
open Realm
def drudge : Kind := {name := "drudge", health := 40, speed := 22, radius := 25, worth := 50, ghost := true, attacks := [{damage := 4, every := 12, range := 30}], sight := 600}
def pike : Kind := {name := "pike", health := 70, speed := 20, worth := 60, attacks := [{damage := 9, every := 10, wind := 2, range := 60}]}
def ram : Kind := {name := "ram", health := 220, speed := 16, plate := 3, worth := 190, radius := 60, attacks := [{damage := 30, every := 16, wind := 4, range := 60, splash := 90, edge := 60}]}
def hall : Kind := {name := "hall", health := 900, radius := 150, worth := 300, firm := true, sight := 900}
def hut : Kind := {name := "hut", health := 250, radius := 70, worth := 80, firm := true, sight := 500}
def yard : Kind := {name := "yard", health := 500, radius := 110, worth := 120, firm := true, sight := 600}
def rules : Rules := {kinds := #[drudge,pike,ram,hall,hut,yard]}
def economy : Economy := {
  items := ["ore","gas"]
  trades := #[⟨"drudge",.unit "drudge" 1,[("ore",50)],"hall",80,[],none⟩,⟨"pike",.unit "pike" 1,[("ore",60)],"yard",90,[],none⟩,⟨"ram",.unit "ram" 1,[("ore",120),("gas",40)],"yard",150,["steel"],none⟩,
    ⟨"hall",.building "hall",[("ore",300)],"drudge",400,[],none⟩,⟨"hut",.building "hut",[("ore",80)],"drudge",150,[],none⟩,⟨"yard",.building "yard",[("ore",120)],"drudge",200,[],some 3⟩,⟨"steel",.study ["pike","ram"] {deals := 120},[("ore",100)],"yard",200,[],none⟩]
  diggers := [{kind := "drudge", load := 10, dig := 20}], stores := ["hall"], keeps := ["hall"]
  uses := [("drudge",1),("pike",1),("ram",3)], gives := [("hall",10),("hut",8)], most := 40, bell := some 6000}
def ground : Ground := {wide := 5000, deep := 3000, rocks := [(2400,1000,200,1000)]}
def deposits : List Deposit :=
  let l := (List.range 5).map (fun (i : Nat) => ({item := "ore", at_ := (250,1300+(i : Int)*160), stock := 900, seats := 1} : Deposit)) ++ [{item := "gas", at_ := (500,900), stock := 500},{item := "ore", at_ := (900,2700), stock := 900}]
  l ++ l.map fun d => {d with at_ := ground.turned d.at_}
def home (p : Spot) (s : Int) : List (String × Spot) := ("hall",p) :: (List.range 5).map fun (i : Nat) => ("drudge",(p.1-s*200,p.2+60*(i : Int)-120))
def realm : Realm := {ground, deposits := deposits.toArray, starts := #[home (700,1500) 1,home (4300,1500) (-1)], purse := [("ore",50)]}
def game : Game := realm.with_ rules economy
def start : State := game.begin_
def rich : State := {start with camps := start.camps.map ({· with purse := #[1000,1000]})}
def mine (s : State) : Camp := s.camps.getD 0 default
def number (s : State) (k : String) (side : Nat := 0) : Nat := s.world.bodies.countP fun b => b.side = side && game.war.nameOf b == k

#guard game.issues == []
#guard start.world.bodies.size == 12 && game.room start 0 == 10 && game.used start 0 == 5 && game.over start == none
-- A worker brings ten units for each trip, and the deposit loses them. Nothing comes without a command.
#guard let s := game.run 300 (game.obey start 0 (.dig 1 2)); (mine s).gained > 0 && (mine s).gained%10 == 0 && 900-s.stocks[2]! - (mine s).gained ≤ 10 && (mine s).purse[0]! == 50+(mine s).gained && (mine (game.run 300 start)).gained == 0
-- One seat lets one worker dig at a time, so the third worker at one deposit adds little.
#guard let gain (n : Nat) := (mine (game.run 1200 ((List.range n).foldl (fun s i => game.obey s 0 (.dig (i+1) 2)) start))).gained
  gain 1 < gain 2 && 3*(gain 4-gain 2) < 2*gain 2 && gain 4 == gain 5
-- A new unit needs a building, goods, room and time.
#guard let s := game.obey start 0 (.make 0); (mine s).jobs.length == 1 && (mine s).purse[0]! == 0 && number (game.run 79 s) "drudge" == 5 && number (game.run 80 s) "drudge" == 6 && game.used s 0 == 6
#guard (mine (game.obey (game.obey start 0 (.make 0)) 0 (.make 0))).jobs.length == 1 && (mine (game.obey rich 0 (.make 1))).jobs == [] && (mine (game.obey (game.obey rich 0 (.make 0)) 0 (.make 0))).jobs.length == 1
#guard let full := {rich with world := (List.range 5).foldl (fun w _ => (game.war.add w 0 0 (700,2400)).1) rich.world}; (mine (game.obey full 0 (.make 0))).jobs == []
-- At the end of a walk a fighter guards the place and a worker holds it. A worker who digs keeps its order.
#guard let s := game.obey start 0 (.dig 1 2)
  let (w,pike) := game.war.add s.world 1 0 (1500,2400) (.go (1540,2400))
  let s := {s with world := w.modify 2 ({· with order := .go (700,1500)}) |>.modify 3 fun b => {b with order := .go b.at_}}
  let order (id : Nat) := ((game.arrive s).world.body? id).map (·.order)
  (pike.bind order) == some (.push (1540,2400)) && order 3 == some .hold && order 1 == (s.world.body? 1).map (·.order) && ((game.arrive s 30).world.body? (pike.getD 0)).map (·.order) == some (.go (1540,2400))
-- A builder walks, works and is free again. Its death ends the work.
def built : State := game.obey rich 0 (.build 5 (1200,1500) (some 1))
#guard (mine built).works.length == 1 && (mine built).purse[0]! == 880 && number (game.run 150 built) "yard" == 0 && number (game.run 260 built) "yard" == 1 && (mine (game.run 260 built)).works == []
#guard number (game.run 260 {built with world := built.world.modify 1 ({· with health := 0})}) "yard" == 0
#guard let bad (p : Spot) := (mine (game.obey rich 0 (.build 5 p))).works == []; bad (750,1500) && bad (260,1460) && bad (2500,1500) && bad (-50,100) && !bad (1200,2000)
-- Both sides build at one place. One building comes, and the other side gets its goods back.
#guard let near := {rich with world := (rich.world.modify 1 ({· with at_ := (2000,2400)})).modify 7 ({· with at_ := (2000,2500)})}
  let s := game.run 260 (game.obey (game.obey near 0 (.build 5 (2000,2450) (some 1))) 1 (.build 5 (2000,2450) (some 7)))
  number s "yard"+number s "yard" 1 == 1 && s.camps.all (·.works.isEmpty) && (s.camps.toList.map (·.purse[0]!)).mergeSort == [880,1000]
-- A study needs its building, opens a trade and makes the units stronger.
#guard let s := game.run 260 built; let t := game.run 200 (game.obey s 0 (.make 6)); (mine t).done == ["steel"] && (mine (game.obey s 0 (.make 2))).jobs == [] && (mine (game.obey t 0 (.make 2))).jobs.length == 1 && (mine (game.obey t 0 (.make 6))).jobs == [] &&
  ((game.run 90 (game.obey t 0 (.make 1))).world.bodies.toList.filter fun b => game.war.nameOf b == "pike").map (·.boost.deals) == [120]
-- A side without a hall has lost. After the bell the greater worth wins, and equal ones draw.
#guard let w := start.world; let gone (l : List Nat) : State := {start with world := {w with bodies := w.bodies.filter fun b => !l.contains b.id}}
  game.over (gone [0]) == some [1] && game.over (gone [6]) == some [0] && game.over (gone [0,6]) == some [] && game.over {start with world := {w with time := 6000}} == some [] && game.over {gone [3] with world := {(gone [3]).world with time := 6000}} == some [1]
-- Fog: the foe is hidden, and a scout remembers what it saw.
#guard (game.view 0 start).foes.isEmpty && let s := game.remember {start with world := start.world.modify 1 ({· with at_ := (3700,1500)})}
  !(game.view 0 s).foes.isEmpty && !(mine s).sights.isEmpty && !(mine (game.remember {s with world := s.world.modify 1 ({· with at_ := (700,1500)})})).sights.isEmpty
-- Mistakes in the data.
#guard let e (e : Economy) := (realm.with_ rules e).issues
  e {economy with trades := economy.trades.push ⟨"tank",.unit "tank" 1,[("tin",5)],"hall",0,["lab"],none⟩} == [.unknown "tank" "tank",.unknown "tank" "lab",.unknown "tank" "tin",.closed "tank"] && e {economy with diggers := [{kind := "drudge", load := 10, dig := 20, items := ["ore"]}]} == [.noSource "gas"] &&
  (e {economy with stores := []}).contains (.start 0 "store") && e {economy with most := 2} == [.room "ram"]
#guard ({realm with ground := {ground with rocks := [(2400,0,200,3000)]}}.with_ rules economy).issues.contains (.cut (4300,1500))
-- Players with a plan. A better player acts more often and studies the foe.
def plan : Plan := {name := "steady", worker := "drudge", workers := 12, crew := 3, steps := [("drudge",7),("yard",1),("pike",3),("yard",2),("steel",1)], mix := [("pike",2),("ram",1)], share := [("ore",4),("gas",1)], house := some "hut", attack := 500}
def play (a b : Plan) (seed : Nat) : Report := let g := realm.with_ rules economy; (g.contest.play #[a.player g,b.player g] (g.begin_ (.ofSeed seed)) (.ofSeed seed) 700).2
-- A step for a trade that the game does not have must not stop the plan. The same match follows.
#guard let lost := {plan with steps := ("ghost",1) :: plan.steps}; (play lost plan 5).won == (play plan plan 5).won && (play lost plan 5).ticks == (play plan plan 5).ticks
#guard let r := play plan {plan with slack := 90} 1; r.result == some true && !r.stopped && 0 < r.uses 0 "steel" && 0 < r.damage 0 "pike" && r.lost 1 > r.lost 0 && 1 < r.trade 0 && (r.strikes 0).isSome && r == play plan {plan with slack := 90} 1
-- Many pairs in one row give the same reports as one pair after the other.
#guard let (a,b) := ({plan with slack := 20},{plan with slack := 95}); pairings [(play,a,b),(play,b,a),(play,b,b)] 3 7 == [matches_ play a b 3 7,matches_ play b a 3 7,matches_ play b b 3 7] && pairings [(play,a,b)] 0 == [[]]
#guard let l := matches_ play {plan with slack := 20} {plan with slack := 95} 4; Lab.rate l == 1 && (l.map (·.swapped)) == [false,true,false,true]
end Mine

/-! ## A shop and rounds -/

namespace Stall
def unit (name : String) (health damage range : Nat) (tags : List String) (powers : Array Power := #[]) : Kind :=
  {name, health, speed := 16, sight := 2500, attacks := [{damage, every := 10, range, wind := 2, flies := if range < 100 then 0 else 60}], tags, powers, tank := {most := 60, strike := 10, hurt := 4}}
def rules : Rules := {kinds := #[unit "warden" 620 44 40 ["stone"],unit "slinger" 420 45 420 ["stone"],unit "lancer" 560 56 40 ["river"],unit "tide" 460 40 420 ["river"] #[{name := "wave", acts := [.hurt 120 "" (.burst 150)], range := 500, fuel := 60}],
  unit "owl" 450 55 420 ["wood"],unit "bear" 800 60 40 ["wood"] #[{name := "roar", acts := [.taunt 20 (.foes 250),.heal 250 .self], range := 200, fuel := 60}]]}
def shop : Shop := {
  pieces := #[⟨"warden",0,1,18⟩,⟨"slinger",0,1,18⟩,⟨"lancer",0,1,18⟩,⟨"tide",1,2,12⟩,⟨"owl",0,1,18⟩,⟨"bear",1,2,12⟩]
  traits := [⟨"stone",[(2,{plate := 8})],false⟩,⟨"river",[(2,{pace := 125})],false⟩,⟨"wood",[(2,{health := 120})],true⟩]
  odds := #[[100,0],[75,25],[60,40],[50,50]], needs := [2,6,10], stars := #[{health := 180, deals := 180},{health := 320, deals := 320}], health := 30}
def war : War := rules.on {wide := 1400, deep := 1000}
#guard shop.issues rules == []
-- Three equal pieces join, and the new piece keeps the place on the board. Nine of them give two stars.
#guard shop.join #[{piece := 0},{piece := 1},{piece := 0},{piece := 0, cell := some 3}] == #[{piece := 1},{piece := 0, star := 1, cell := some 3}] && shop.join (.replicate 9 {piece := 2}) == #[{piece := 2, star := 2}] && shop.join (.replicate 2 {piece := 2}) == .replicate 2 {piece := 2} && (shop.join (.replicate 27 {piece := 2})).size == 3
#guard shop.refund {piece := 3, star := 1} == 6 && shop.traitsOf rules #[{piece := 0},{piece := 0}] == [] && (shop.traitsOf rules #[{piece := 0},{piece := 1}]).map (·.2) == [(2,{plate := 8})] && shop.boost rules (shop.traitsOf rules #[{piece := 4},{piece := 5}]) {piece := 0} == {health := 120}
-- The first round pays nothing. Later wages count interest and streaks. A full bench and a poor player buy nothing.
def fresh : Shop.State := shop.deal (shop.begin_ 2 (.ofSeed 4)) 0
def seat (g : Shop.State) : Shop.Seat := g.seats.getD 0 default
#guard (seat fresh).offers.size == 5 && (seat fresh).offers.all (·.isSome) && let g := shop.obey fresh 0 (.buy 0); (seat g).gold == 4 && (seat g).own.size == 1 && (seat (shop.obey g 0 (.buy 0))).own.size == 1 && (seat (shop.obey g 0 (.sell 0))).gold == 5
#guard let poor : Shop.State := {fresh with seats := fresh.seats.map ({· with gold := 0})}; [.buy 0,.roll,.learn].all fun m => shop.obey poor 0 m == poor
#guard let full : Shop.State := {fresh with seats := fresh.seats.map ({· with own := (Array.range 8).map fun i => {piece := i%4+2}})}; shop.obey full 0 (.buy 0) == full || (seat (shop.obey full 0 (.buy 0))).own.size < 9
-- The level limits the board, and two pieces can change places.
#guard let g := shop.obey (shop.obey fresh 0 (.buy 0)) 0 (.buy 1); let g := shop.obey g 0 (.place 0 2); let h := shop.obey g 0 (.place 1 5); let k := shop.obey g 0 (.place 1 2)
  g == h && ((seat k).own.map (·.cell)) == #[none,some 2] && shop.obey g 0 (.place 0 99) == g
-- No act loses or makes a copy of a piece, up to the end of the game.
def crew : Array Shop.Buyer := #[({name := "good", save := 0, levels := [2,4,6]} : Shop.Style).buyer,({name := "wood", loves := ["wood"], save := 10, noise := 60, levels := [2,4,7]} : Shop.Style).buyer,({name := "chance", noise := 2000, pairs := 0, order := false, levels := [6]} : Shop.Style).buyer]
def end_ (seed : Nat) : Shop.State := shop.play war crew (.ofSeed seed)
#guard (List.range 6).all fun i => shop.total fresh i == (shop.piece i).stock && shop.total (end_ 1) i == (shop.piece i).stock
#guard let g := end_ 2; g == end_ 2 && (g.seats.countP (·.out.isNone)) ≤ 1 && (shop.places g).contains 0 && g.round < shop.rounds
-- With three players, one fights a copy, and the owner of the copy loses nothing. One player alone fights nobody.
#guard (Shop.pairs #[4,5,6] (.ofSeed 1)).1.length == 2 && (Shop.pairs #[4,5,6] (.ofSeed 1)).1.map (·.2.2) == [false,true] && (Shop.pairs #[4] (.ofSeed 1)).1 == []
-- More stars win, and a trait can turn an even fight.
#guard let fight (a b : List Shop.Own) := let (x,y,_) := shop.battle war a.toArray b.toArray (.ofSeed 1); (x,y)
  fight [{piece := 0, cell := some 3}] [{piece := 0, cell := some 3}] == (0,0) && fight [{piece := 0, star := 1, cell := some 3}] [{piece := 0, cell := some 3}, {piece := 0, cell := some 4}] == (1,0) && fight [{piece := 2, cell := some 3},{piece := 3, cell := some 17}] [{piece := 2, cell := some 3},{piece := 4, cell := some 17}] != (0,0)
#guard let l := (List.range 6).map fun s => shop.table crew (end_ s); (Lab.meanPlace l "good").all fun a => (Lab.meanPlace l "chance").all (a < ·)
#guard {shop with needs := [2]}.issues rules == [] && {shop with odds := #[[100]]}.issues rules == [.hidden "tide",.hidden "bear"] && {shop with needs := [], traits := []}.issues rules == [] && {shop with needs := []}.issues rules == [.trait "stone" 2,.trait "river" 2,.trait "wood" 2] && {shop with rows := 1, columns := 2}.issues rules == [.board] && {shop with health := 0}.issues rules == [.endless] &&
  {shop with pieces := shop.pieces.push ⟨"cat",0,1,3⟩}.issues rules == [.unknown "pieces" "cat",.plain "cat",.stars "cat"]
end Stall

/-! ## Lanes with a hand of cards -/

namespace Bridge
def both := ["ground","air"]
def bolt : Attack := {damage := 22, every := 12, range := 600, layers := both, flies := 80}
def rules : Rules := {kinds := #[
  {name := "gate", health := 700, radius := 120, firm := true, sight := 800, attacks := [bolt], tags := ["wall"]},{name := "keep", health := 1200, radius := 160, firm := true, sight := 700, attacks := [bolt], tags := ["wall"]},
  {name := "brute", health := 700, speed := 9, radius := 60, worth := 5, attacks := [{damage := 45, every := 15, range := 40}], prefers := ["wall"], only := true, sight := 900},{name := "guard", health := 330, speed := 13, worth := 3, attacks := [{damage := 32, every := 12, range := 40}]},
  {name := "archer", health := 90, speed := 13, radius := 35, worth := 1, attacks := [{damage := 11, every := 9, range := 500, flies := 80, layers := both}], sight := 750},{name := "imp", health := 40, speed := 20, radius := 25, worth := 1, attacks := [{damage := 9, every := 10, range := 30}]},
  {name := "wyrm", health := 380, speed := 14, radius := 50, worth := 4, layer := "air", attacks := [{damage := 24, every := 15, range := 250, splash := 120, layers := both}]},
  {name := "blast", health := 1, life := 2, layer := "spell", ghost := true, firm := true, powers := #[{name := "blast", moment := .always, cool := 9, acts := [.hurt 110 "" (.foes 250)]}]}]}
def ground : Ground := {wide := 3200, deep := 1800, rocks := [(1500,650,200,500)], lanes := #[#[(300,450),(1600,450),(2700,450),(3000,900)],#[(300,1350),(1600,1350),(2700,1350),(3000,900)]]}
def table : Cards := {
  cards := #[⟨"brute",5,[("brute",1)],10,false⟩,⟨"guard",3,[("guard",1)],10,false⟩,⟨"archers",2,[("archer",2)],10,false⟩,⟨"imps",3,[("imp",6)],10,false⟩,⟨"wyrm",4,[("wyrm",1)],10,false⟩,⟨"blast",3,[("blast",1)],8,true⟩]
  starts := [("gate",(600,450)),("gate",(600,1350)),("keep",(250,900))], reach := 1450, cores := ["keep"], towers := ["gate","keep"], rushes := [(1200,14)]}
def deck := ["brute","guard","archers","imps","wyrm","blast"]
def game : Cards.Game := table.on rules ground
def start : Cards.State := game.begin_ #[deck,deck] (.ofSeed 1)
def hand (s : Cards.State) : Cards.Hand := s.hands.getD 0 default
#guard game.issues [deck] == []
#guard start.world.bodies.size == 6 && (hand start).points == 5 && (hand (game.run 27 start)).points == 5 && (hand (game.run 28 start)).points == 6 && (hand (game.run 200 start)).points == 10 && 0 < (hand (game.run 200 start)).wasted
-- A played card costs points, goes to the end of the deck and comes to the field after its delay. The slot gets the next card.
def rich : Cards.State := {start with hands := start.hands.map ({· with points := 10})}
#guard let s := game.obey rich 0 ⟨1,(1000,450)⟩; let c := (hand rich).deck[1]!
  (hand s).points == 10-(game.card c).price && (hand s).deck[1]? == (hand rich).deck[4]? && (hand s).deck.back? == some c && (hand s).deck.size == 6 && (hand s).played == [((game.card c).name,1)] && (game.run 8 s).world.bodies.size == 6 && (game.run 11 s).world.bodies.size > 5+((game.card c).puts.map (·.2)).sum-(if c = 5 then 1 else 0)
-- Closed places, slots without a card and missing points change nothing.
#guard [⟨4,(1000,450)⟩,⟨9,(1000,450)⟩].all fun m => (game.obey rich 0 m).coming.isEmpty
#guard let c : Card := table.cards[0]!; !game.allows 0 c (1600,450) && !game.allows 1 c (1000,450) && game.allows 1 c (2200,450) && !game.allows 0 c (-1,450) && game.allows 0 table.cards[5]! (2500,450) && !{game with cards := {table with reach := 1700}}.allows 0 c (1600,900)
-- The end: a keep falls, the bell counts towers, and extra time ends with the health.
#guard let gone (l : List Nat) (t : Nat) := game.over {start with world := {start.world with time := t, bodies := start.world.bodies.filter fun b => !l.contains b.id}}
  gone [] 0 == none && gone [4] 0 == some [1] && gone [5] 0 == some [0] && gone [4,5] 0 == some [] && gone [1] 0 == none && gone [1] 1800 == some [0] && gone [] 1800 == none && gone [] 2400 == some [] && game.over {start with world := {start.world with time := 2400, bodies := start.world.bodies.modify 0 ({· with health := 5})}} == some [1]
#guard game.lane (900,300) == 0 && game.lane (900,1700) == 1 && Cards.Dealer.edge game.war 3 1 5 6 < 500 && Cards.Dealer.edge game.war 6 1 5 6 > 500 && Cards.Dealer.edge game.war 3 1 6 1 == 0 && (Cards.Dealer.spell? game (game.card 5)).map (·.1) == some 250 && Cards.Dealer.spell? game (game.card 1) == none
def play (a b : Cards.Dealer) (seed : Nat) : Report := let g := table.on rules ground; (g.contest.play #[a.player g,b.player g] (g.begin_ #[deck,deck] (.ofSeed seed)) (.ofSeed seed) 600).2
def good : Cards.Dealer := {name := "good", noise := 20}
def weak : Cards.Dealer := {name := "weak", noise := 400, slack := 85, patience := 10, wise := false}
#guard let l := matches_ play good weak 12; Lab.rate l > 7/10 && l.all (!·.stopped) && l.all fun r => 0 < r.uses 0 "guard"+r.uses 0 "wyrm"
#guard {table with cores := []}.on rules ground |>.issues [deck] |>.contains .core
#guard ({table with most := 4}.on rules ground).issues [deck] == [.price "brute"] && game.issues [["brute","guard","archers","imps","wyrm"],["brute","guard"]] == [.small 1,.unused "blast"] && game.issues [deck,"cat" :: deck] == [.unknown "deck" "cat"] && ({table with every := 0}.on rules ground).issues [deck] == [.dry]
end Bridge

/-! ## Waves and heroes -/

namespace Path
def bolt (damage : Nat) : Attack := {damage, every := 10, range := 600, flies := 90}
def rules : Rules := {kinds := #[{name := "minion", health := 220, speed := 14, radius := 30, worth := 20, attacks := [{damage := 11, every := 10, wind := 3, range := 40}]},{name := "tower", health := 900, plate := 2, radius := 90, firm := true, sight := 800, attacks := [bolt 40]},{name := "heart", health := 1200, plate := 2, radius := 150, firm := true, sight := 800, attacks := [bolt 40]},
  {name := "blade", health := 620, plate := 2, speed := 17, heals := some (10,2), attacks := [{damage := 46, every := 9, wind := 2, range := 50}], powers := #[{name := "leap", acts := [.leap 500,.hurt 90 "" .focus], moment := .order, range := 500, cool := 90},{name := "spin", acts := [.hurt 150 "" (.foes 220)], moment := .order, range := 200, cool := 300}]},
  {name := "spark", health := 470, speed := 16, heals := some (10,2), attacks := [{damage := 40, every := 11, wind := 2, range := 520, flies := 70}], powers := #[{name := "bolt", acts := [.hurt 120 "" .focus,.give "slow" 25 .focus], moment := .order, range := 650, cool := 80}]}], moods := #[{name := "slow", speed := 50}]}
def ground : Ground := {wide := 5000, deep := 1500, lanes := #[#[(700,750),(4300,750)]]}
def lanes : Lanes := {
  heroes := #[⟨"blade",{health := 109, deals := 107},[1,3]⟩,⟨"spark",{health := 107, deals := 108},[]⟩]
  items := #[⟨"edge",300,{deals := 120},[]⟩,⟨"cloak",300,{health := 125},[]⟩,⟨"sun edge",400,{deals := 150},["edge"]⟩]
  bounties := [⟨"minion",20,40,false⟩,⟨"tower",150,100,true⟩], wave := [("minion",4)], starts := [("tower",(1500,750)),("heart",(500,750))], cores := ["heart"], spawn := (200,300), levels := [150,220,300,400], bell := some 6000}
def game : Lanes.Game := lanes.on rules ground
def start : Lanes.State := game.begin_ #[[0,1],[0,1]] 300
def lead (s : Lanes.State) (side hero : Nat) : Lanes.Lead := (s.leads.getD side #[]).getD hero default
#guard game.issues == []
-- The first wave has four bodies for each side. A power stays closed until its level.
#guard (game.run 99 start).world.bodies.size == 8 && (game.run 100 start).world.bodies.size == 16 && ((start.world.bodies[4]?).map (·.cools)) == some #[0,10^9]
-- An item needs money, a home and its parts. The parts go away.
#guard let s := game.obey start 0 (.buy 0 0); (lead s 0 0).items == [0] && (lead s 0 0).gold == 0 && ((s.world.bodies[4]?).map (·.boost.deals)) == some 120 && (game.obey s 0 (.buy 0 1)).leads == s.leads
#guard let s : Lanes.State := {start with leads := start.leads.map fun r => r.map ({· with gold := 1000})}; let t := game.obey s 0 (.buy 0 2); (lead t 0 0).items == [] && (lead (game.obey (game.obey s 0 (.buy 0 0)) 0 (.buy 0 2)) 0 0).items == [2] &&
  (lead (game.obey {s with world := s.world.modify 4 ({· with at_ := (2500,750)})} 0 (.buy 0 0)) 0 0).items == []
-- A fallen hero pays the one who struck last, waits and returns with its level. Near heroes learn.
#guard let w := start.world; let near := {start with world := (w.modify 4 fun b => {b with at_ := (2500,750), order := .hold}).modify 6 fun b => {b with at_ := (2580,750), order := .hold, health := 10}}
  let s := game.run 3 near
  (lead s 0 0).kills == 1 && (lead s 0 0).gold == 470 && (lead s 0 0).level == 2 && (lead s 1 0).deaths == 1 && (lead s 1 0).body == none && (lead (game.run 90 s) 1 0).body == none && (lead (game.run 110 s) 1 0).body != none
-- The home heals, and a power on command needs its level.
#guard let hurt := {start with world := start.world.modify 4 ({· with health := 100})}; ((game.run 10 hurt).world.bodies[4]?).any (100+49 ≤ ·.health)
#guard (game.obey start 0 (.cast 0 1 none (200,300))).world.bodies.map (·.cools) == start.world.bodies.map (·.cools) && (game.obey start 0 (.cast 0 0 none (300,300))).world.bodies.map (·.cools) != start.world.bodies.map (·.cools)
def play (a b : Lanes.Captain) (seed : Nat) : Report := let g := lanes.on rules ground; (g.contest.play #[a.player g,b.player g] (g.begin_ #[[0,1],[0,1]] 0 (.ofSeed seed)) (.ofSeed seed) 1300).2
def good : Lanes.Captain := {name := "good", wants := ["edge","cloak","sun edge"], ways := [0,0]}
def weak : Lanes.Captain := {name := "weak", last := 0, slack := 90, flee := 0, brave := false, ways := [0,0]}
#guard let l := matches_ play good weak 4; Lab.rate l == 1 && l.all fun r => 3 < r.uses 0 "blade level" && r.uses 1 "blade kills"+r.uses 1 "spark kills" ≤ r.uses 0 "blade kills"+r.uses 0 "spark kills"
#guard ({lanes with levels := [5]}.on rules ground).issues == [.closed "blade" 1] && ({lanes with bounties := []}.on rules ground).issues == [.unpaid "minion"] && ({lanes with items := #[⟨"edge",0,{},["x"]⟩]}.on rules ground).issues == [.unknown "items" "x",.empty "edge"] && ({lanes with starts := []}.on rules ground).issues == [.missing "core"] && (lanes.on rules {ground with lanes := #[]}).issues == [.missing "lanes"]
end Path

/-! ## More than two sides -/

-- Four players of one mine: three seats stay empty, so the first player beats the others only after the bell.
#guard let r := Mine.realm; let s := (List.range 3).map fun i => ("hall",((700+i*1700 : Nat),(2300 : Nat))) |> fun x : String × Nat × Nat => [(x.1,((x.2.1 : Int),(x.2.2 : Int)))]
  let g := ({r with starts := (Mine.home (700,1500) 1 :: s).toArray} : Realm).with_ Mine.rules {Mine.economy with bell := some 400}
  let (_,x) := g.contest.play #[Mine.plan.player g] g.begin_ (.ofSeed 1) 100
  x.won == some [0] && x.course.all (·.size == 4) && x.ticks == 400

end GamelibTest.WarfrontGames
