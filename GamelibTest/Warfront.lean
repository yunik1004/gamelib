import Gamelib.Simulation.Warfront
import Gamelib.Tactic.Brief.Wars

/-! Test the core of `Warfront`: places, attacks, armor, shots, splashes, moods, powers, orders, rocks, lanes, teams, fog, reports, counters and mistakes in the data. The four kinds of games on this core are in `WarfrontGames`. -/

namespace GamelibTest.WarfrontTest
open Gamelib Warfront

-- Steps round alike in both directions, and no step goes beyond its goal.
#guard Spot.toward (0,0) (100,0) 30 == (30,0) && Spot.toward (0,0) (20,0) 30 == (20,0) && Spot.toward (0,0) (3,4) 0 == (0,0) && Spot.away (0,0) (0,0) 9 == (0,0) && Spot.away (10,0) (0,0) 5 == (15,0)
#guard ([(7,3),(-5,11),(100,-41)] : List Spot).all fun p => let q := Spot.toward (0,0) p 3; Spot.toward (0,0) (-p.1,-p.2) 3 == (-q.1,-q.2)
#guard Boost.also {health := 150} {health := 200, range := 5} == {health := 300, range := 5} && Boost.also {} {deals := 7} == {deals := 7}

/-! ## Attacks -/

def man : Kind := {name := "man", health := 100, speed := 10, worth := 10, attacks := [{damage := 10, every := 10}]}
def rules (l : List Kind) (moods : List Condition := []) : Rules := {kinds := l.toArray, moods := moods.toArray, passes := fun h o => if h == "fire" then (if o == "ice" then 200 else if o == "stone" then 0 else 100) else 100}
def ground : Ground := {wide := 2000, deep := 1000}
/-- Two bodies, one for each side, `gap` centimeters from middle to middle. -/
def two (r : Rules) (a b : String) (gap : Int) (oa : Order := .hold) (ob : Order := .hold) (g : Ground := ground) : War × World :=
  let w := r.on g
  let x := (w.add (w.empty 2) (r.kind a) 0 (500,500) oa).1
  (w,(w.add x (r.kind b) 1 (500+gap,500) ob).1)
def after (n : Nat) (x : War × World) : World := x.1.run n x.2
def healths (w : World) : List Nat := w.bodies.toList.map (·.health)
-- The first strike comes in the first tick, and the next one after ten ticks. Both sides hit in the same tick, so both fall together.
#guard healths (after 1 (two (rules [man]) "man" "man" 80)) == [90,90] && healths (after 10 (two (rules [man]) "man" "man" 80)) == [90,90] && healths (after 11 (two (rules [man]) "man" "man" 80)) == [80,80]
#guard let w := after 91 (two (rules [man]) "man" "man" 80); w.bodies.isEmpty && w.falls.size == 2 && w.falls.all (fun f => f.by_.isSome && f.time == 91) && w.first == #[some 1,some 1] && w.dealt == #[100,100]
-- The range counts from edge to edge. A body that holds does not walk, and one that pushes does.
#guard healths (after 50 (two (rules [man]) "man" "man" 81)) == [100,100] && (after 5 (two (rules [man]) "man" "man" 300 (.push (900,500)))).bodies[0]?.map (·.at_) == some (550,500)
-- An attack with a least range needs a gap.
#guard let k := {man with name := "far", attacks := [{damage := 10, every := 10, range := 200, least := 100}]}; [150,181,280,281].map (fun d => healths (after 1 (two (rules [k,man]) "far" "man" d))) == [[100,100],[100,90],[100,90],[100,100]]
-- The wind delays the damage. A body that falls in this time does not strike.
#guard let k := {man with name := "slow", attacks := [{damage := 100, every := 20, wind := 5}]}
  let x := two (rules [k,man]) "slow" "man" 80
  healths (after 5 x) == [90,100] && healths (after 6 x) == [90] && healths (after 9 (two (rules [k,{man with attacks := [{damage := 100, every := 9}]}]) "slow" "man" 80)) == [100]
-- A shot needs its time and follows the target. A shot that does not follow hits only the place.
def shooter (homes : Bool) : Kind := {man with name := "shooter", attacks := [{damage := 10, every := 100, range := 800, flies := 50, homes, splash := if homes then 0 else 30}]}
#guard let x (h : Bool) (o : Order) := two (rules [shooter h,{man with speed := 40, attacks := []}]) "shooter" "man" 500 .hold o
  healths (after 10 (x true .hold)) == [100,100] && healths (after 11 (x true .hold)) == [100,90] && healths (after 11 (x true (.go (1900,900)))) == [100,90] && healths (after 11 (x false .hold)) == [100,90] && healths (after 11 (x false (.go (1900,900)))) == [100,100]
-- Harm and hide, plate, and at least one point for each hit that passes.
def hit (harm hide : String) (plate damage : Nat) : List Nat := (healths (after 1 (two (rules [{man with attacks := [{damage, harm, every := 10}]},{man with name := "o", hide, plate, attacks := []}]) "man" "o" 80))).drop 1
#guard hit "" "ice" 0 10 == [90] && hit "fire" "ice" 0 10 == [80] && hit "fire" "ice" 5 10 == [85] && hit "" "" 50 10 == [99] && hit "fire" "stone" 0 10 == [100]
-- A layer that the attack does not know is safe, and nobody walks to it.
#guard let w := after 60 (two (rules [man,{man with name := "bird", layer := "air", attacks := [{damage := 10, every := 10, range := 300}]}]) "man" "bird" 300 (.push (500,500))); healths w == [40,100]
-- A splash hits the neighbors for a part, and `count` hits several targets for the whole.
def crowd (a : Attack) : List Nat := let w := (rules [{man with name := "a", attacks := [a]},{man with attacks := []}]).on ground
  let x := (w.add (w.empty 2) 0 0 (500,500) .hold).1
  (healths (w.tick ([(600,500),(700,500),(600,600),(1200,500)].foldl (fun x p => (w.add x 1 1 p .hold).1) x))).drop 1
#guard crowd {damage := 10, range := 100} == [90,100,100,100] && crowd {damage := 10, range := 100, splash := 60, edge := 50} == [90,95,95,100] && crowd {damage := 10, range := 130, count := 2} == [90,100,90,100] && crowd {damage := 10, range := 130, count := 9} == [90,90,90,100]
-- A chance to miss uses the dice, and the same dice give the same battle.
#guard let r := rules [{man with attacks := [{damage := 1, every := 1, luck := 50}]}]
  let play (s : Nat) := let (g,w) := two r "man" "man" 80; healths (g.run 40 {w with dice := .ofSeed s})
  play 3 == play 3 && (List.range 20).any (play · != play 0) && (List.range 20).all fun s => (play s).all fun h => 65 ≤ h && h ≤ 95
-- A shield takes damage first and comes back after a rest. A striker with `drains` gets health.
#guard let r := rules [{man with name := "a", attacks := [{damage := 30, every := 100, drains := 50}]},{man with shield := some {points := 20, wait := 10, gain := 1}, attacks := []}]
  let (g,w) := two r "a" "man" 80
  let w := {w with bodies := w.bodies.modify 0 ({· with health := 50})}
  let s (n : Nat) := (g.run n w).bodies.toList.map fun b => (b.health,b.shield)
  s 1 == [(55,0),(90,0)] && s 10 == [(55,0),(90,0)] && s 15 == [(55,0),(90,5)] && (g.run 1 w).healed == #[5,0,0,0]
-- The aim and the wishes choose the target. With `only`, nothing else is a target.
def target (k : Kind) : List (Option Nat) := let r := rules [{k with name := "a", attacks := [{damage := 1, every := 9, range := 900}]},{man with name := "x", attacks := []},{man with name := "gate", health := 300, attacks := [], tags := ["wall"]}]
  let w := r.on ground
  let x := (w.add (w.empty 2) 0 0 (100,500) .hold).1
  let x := [((1 : Nat),((300,500) : Spot)),(1,(500,500)),(2,(700,500))].foldl (fun x (n,p) => (w.add x n 1 p .hold).1) x
  let x := x.modify 2 ({· with health := 40})
  ((w.tick x).bodies.toList.take 1).map (·.target)
#guard target man == [some 1] && target {man with aim := .weak} == [some 2] && target {man with aim := .strong} == [some 3] && target {man with prefers := ["wall"]} == [some 3] && target {man with prefers := ["tent"]} == [some 1] && target {man with prefers := ["tent"], only := true} == [none]

/-! ## Moods and powers -/

def stun : Condition := {name := "stun", holds := true}
def poison : Condition := {name := "poison", pulse := -3, every := 2, speed := 50, deals := 50, takes := 200, pace := 50}
def powered (acts : List Act) (moment : Moment := .always) (cool := 100) (tank : Tank := {}) (fuel := 0) (range := 500) : Kind := {man with name := "mage", attacks := [], tank, powers := #[{name := "p", acts, moment, range, cool, fuel}]}
def cast (k : Kind) (n : Nat) (gap : Int := 200) (foe : Kind := {man with attacks := []}) : World := after n (two (rules [k,foe] [stun,poison]) "mage" "man" gap)
#guard healths (cast (powered [.hurt 30 "" (.foes 200)]) 199) == [100,70] && healths (cast (powered [.hurt 30 "" (.foes 100)] (cool := 5)) 20) == [100,100] && healths (cast (powered [.hurt 30 "fire" (.foes 200)]) 101) == [100,70]
-- `always` rests before the first use too. Poison works on even ticks and doubles the damage that its bearer takes.
#guard healths (cast (powered [.give "poison" 10 (.foes 300)] (cool := 1)) 7) == [100,91]
#guard let k := powered [.give "stun" 20 (.foes 300)] (cool := 1000); let foe := {man with attacks := [{damage := 10, every := 10, range := 300}]}; healths (cast k 41 (foe := foe)) == [50,100] && healths (cast {k with powers := k.powers.map ({· with moment := .crowd 1 300, cool := 0})} 41 (foe := foe)) == [90,100]
-- Fuel comes from ticks, from hits and from strikes. `target` needs a target in range.
#guard let k := {powered [.hurt 30 "" .focus] .target 0 {most := 10, every := 2} 10 with attacks := [{damage := 0, every := 50, range := 500}]}; healths (cast k 19) == [100,100] && healths (cast k 20) == [100,70] && healths (cast k 60 (gap := 900)) == [100,100]
#guard let k := {powered [.heal 30 .self] (.hurt 50) 100 with health := 100}; (cast k 45 (foe := {man with attacks := [{damage := 15, every := 10, range := 200}]})).healed == #[30,0,0,0]
-- Bodies move by powers: a leap stops beside the target, a push goes away from the body, and a rock keeps its place empty.
#guard let k := {powered [.leap 400] .target with attacks := [{damage := 1, every := 9, range := 500}]}; ((cast k 1 (gap := 400)).bodies.toList.map (·.at_)) == [(820,500),(900,500)]
#guard ((cast (powered [.shove 50 (.foes 300)] (.crowd 1 300)) 1).bodies.toList.map (·.at_)) == [(500,500),(750,500)] && ((cast (powered [.shove 50 (.foes 300)] (.crowd 1 300)) 1 (foe := {man with attacks := [], firm := true})).bodies.toList.map (·.at_)) == [(500,500),(700,500)]
-- A call brings bodies, a death can hurt, and a short life ends without a killer.
#guard (cast (powered [.call "man" 3] (.crowd 1 300)) 1).bodies.size == 5 && healths (cast {powered [.hurt 40 "" (.foes 300)] .death with life := 5} 6) == [60] && (cast {powered [] with life := 5} 5).falls.map (·.by_) == #[none]
-- A taunt changes the target, and a function of the design can do everything else.
#guard let r := rules [{man with name := "bait", attacks := [], powers := #[{name := "t", acts := [.taunt 10 (.foes 900)], moment := .crowd 1 900, cool := 99}]},{man with attacks := []},{man with name := "bow", attacks := [{damage := 10, every := 5, range := 900}]}]
  let w := r.on ground
  let x := [((0 : Nat),0,((100,500) : Spot)),(1,0,(600,500)),(2,1,(800,500))].foldl (fun x (k,s,p) => (w.add x k s p .hold).1) (w.empty 2)
  healths (w.run 16 x) == [70,90,100]
#guard let r := {rules [powered [.own "rain"]] with own := fun word w b _ => if word == "rain" then w.modify b.id ({· with health := 7}) else w}; healths (after 100 (two r "mage" "mage" 200)) == [7,7]

/-! ## Orders, ground and teams -/

def yard : Ground := {wide := 2000, deep := 1000, rocks := [(900,0,200,700)], lanes := #[#[(100,100),(1000,900),(1900,100)]]}
def walker : War := (rules [man,{man with name := "bird", layer := "air"}]).on yard
def walk (kind n : Nat) (o : Order) (p : Spot := (100,100)) (side : Nat := 0) : Option Spot := ((walker.run n (walker.add (walker.empty 2) kind side p o).1).bodies[0]?).map (·.at_)
-- A walker goes around the rock and never stands in it. A bird flies over it.
def there (p : Option Spot) (q : Spot) : Bool := p.any (·.within q 10)
#guard there (walk 1 180 (.go (1900,100))) (1900,100) && !there (walk 0 180 (.go (1900,100))) (1900,100) && there (walk 0 300 (.go (1900,100))) (1900,100) && (List.range 30).all fun n => (walk 0 (10*n) (.go (1900,100))).all walker.open_
-- A goal in a rock leads to its side.
#guard (walk 0 200 (.go (950,300))).any fun (p : Spot) => walker.open_ p && p.within (950,300) 150
#guard there (walk 0 300 (.lane 0 false)) (1900,100) && there (walk 0 300 (.lane 0 true) (1900,100) 1) (100,100) && yard.leg 0 false (100,100) == 1 && yard.leg 0 false (1500,500) == 2 && yard.leg 0 true (1500,500) == 1 && yard.leg 9 true (0,0) == 0
-- `hunt` leaves other foes alone, `go` strikes nobody, and `follow` keeps a gap.
#guard let (g,w) := two (rules [man]) "man" "man" 300 (.hunt 2) .hold
  let w := (g.add w 0 1 (1200,500) .hold).1
  let l := healths (g.run 80 w)
  l[2]? != some 100 && l[1]? == some 100
#guard let l := (after 30 (two (rules [man,{man with name := "far", attacks := [{damage := 10, every := 10, range := 200}]}]) "man" "far" 200 (.go (900,500)))).dealt; l.extract 0 4 == #[0,0,0,0] && l[6]? == some 30
#guard let w := (rules [man]).on ground; let x := (w.add (w.add (w.empty 2) 0 0 (100,500) (.follow 1 200)).1 0 0 (900,500) .hold).1; ((w.run 200 x).bodies[0]?.map (·.at_)).any fun p => p.within (900,500) 200 && !p.within (900,500) 180
-- Overlapping bodies move apart, both by the same way and a little to the side. A firm body stays, a ghost does not matter, and other layers do not touch.
#guard (after 1 (two (rules [{man with attacks := []}]) "man" "man" 40)).bodies.toList.map (·.at_) == [(480,510),(560,490)] && (after 1 (two (rules [{man with attacks := []},{man with name := "o", attacks := [], firm := true}]) "man" "o" 40)).bodies.toList.map (·.at_) == [(460,520),(540,500)] &&
  (after 1 (two (rules [{man with attacks := []},{man with name := "o", attacks := [], ghost := true}]) "man" "o" 40)).bodies.toList.map (·.at_) == [(500,500),(540,500)]
-- Three sides, two of them in one team.
#guard let w := (rules [man]).on ground; let x := [0,1,2].foldl (fun x s => (w.add x 0 s (500+80*(s : Int),500) .hold).1) (w.empty 3 (teams := #[0,0,1])); healths (w.run 11 x) == [100,80,80]
-- Fog: a body sees up to its sight, and a veil needs a short distance or a body that finds.
#guard let see (k o : Kind) (gap : Int) := let (g,w) := two (rules [k,{o with name := "o"}]) "man" "o" gap; (g.seen w 0).size == 2
  see man man 780 && !see man man 781 && !see man {man with veil := 100} 400 && see man {man with veil := 100} 180 && see {man with finds := true} {man with veil := 100} 400
-- Commands: a foreign body, a body that is gone and a target in the fog do nothing.
#guard let (g,w) := two (rules [powered [.hurt 30 "" .focus] .order,man]) "mage" "man" 300
  let ok (s : Nat) (c : War.Command) := (g.obey w s c).2
  ok 0 (.order 0 (.go (0,0))) && !ok 1 (.order 0 (.go (0,0))) && !ok 0 (.order 7 .hold) && ok 0 (.cast 0 0 (some 1) (0,0)) && !ok 0 (.cast 0 1 (some 1) (0,0)) && !ok 1 (.cast 0 0 (some 1) (0,0)) && healths (g.tick (g.obey w 0 (.cast 0 0 (some 1) (0,0))).1) == [100,70]
#guard let (g,w) := two (rules [{powered [.hurt 30 "" .focus] .order with powers := #[{name := "p", acts := [], moment := .order, range := 5000}]},man]) "mage" "man" 900; !(g.obey w 0 (.cast 0 0 (some 1) (0,0))).2
-- A study changes bodies on the field and new ones, and `equip` only one body.
#guard let (g,w) := two (rules [man]) "man" "man" 500
  let w := g.raise {w with bodies := w.bodies.modify 0 ({· with health := 50})} 0 (fun _ => true) {health := 200, deals := 150}
  let w := (g.add w 0 0 (100,100)).1
  w.bodies.toList.map (fun b => (b.health,b.full,b.boost.deals)) == [(100,200,150),(100,100,100),(200,200,150)] && (g.equip w 1 {health := 150}).bodies.toList.map (·.health) == [100,150,200]
-- Pauses do not matter.
#guard let (g,w) := two (rules [man]) "man" "man" 500 (.push (900,500)); healths (g.run 30 (g.run 40 w)) == healths (g.run 70 w)
example (g : War) (w : World) : g.run 70 w = g.run 30 (g.run 40 w) := g.run_append 40 30 w

/-! ## Armies -/

def pike : Kind := {name := "pike", health := 100, speed := 12, worth := 50, hide := "foot", attacks := [{damage := 9, harm := "point", every := 10, range := 60}]}
def bow : Kind := {name := "bow", health := 45, speed := 12, worth := 50, hide := "foot", attacks := [{damage := 9, harm := "shot", every := 9, range := 500, flies := 60}]}
def rider : Kind := {name := "rider", health := 170, speed := 26, worth := 100, hide := "horse", attacks := [{damage := 20, harm := "blade", every := 10, range := 20}]}
def three : Rules := {kinds := #[pike,bow,rider], passes := fun h o => match h,o with | "point","horse" => 200 | "shot","horse" => 60 | "shot","foot" => 140 | _,_ => 100}
-- Equal armies end even on both sides of the field.
#guard ["pike","bow","rider"].all fun k => let c := (three.on ground).clash [{kind := k, count := 7}] [{kind := k, count := 7}]; c.score == 0 && c.before.1 == c.before.2
#guard let a : List Group := [{kind := "pike", count := 6},{kind := "bow", count := 5}]; let b : List Group := [{kind := "rider", count := 5}]; ((three.on ground).clash a b).score == -((three.on ground).clash b a).score
-- Pikes stop riders, riders catch bows, and bows stop pikes. So nobody rules.
def counters : Counters := three.counters ["pike","bow","rider"] 400
#guard counters.rulers == [] && counters.victims == [] && counters.open_ == [] && counters.answers == [("pike","bow"),("bow","rider"),("rider","pike")] && counters.look "rider" "pike" == -counters.look "pike" "rider"
#guard Lab.uncountered counters.kinds counters.rate (1/2) == [] && Lab.cycles counters.kinds counters.rate != []
-- Without the hides, one kind rules. Two kinds that cannot hurt each other leave the pair open.
#guard ({three with passes := fun _ _ => 100}.counters ["pike","bow","rider"] 400).rulers != []
#guard (rules [man,{man with name := "bird", layer := "air"}] |>.counters ["man","bird"] 40 (limit := 60)).open_ == [("man","bird")]

/-! ## Mistakes -/

#guard three.issues == [] && (rules [man]).issues == []
#guard (rules [man,man,{man with name := "z", health := 0}]).issues == [.twice "man",.health "z"]
#guard (rules [{man with attacks := [{damage := 0, every := 0}]}]).issues.contains (.attack "man") && (rules [{man with attacks := [{damage := 1, layers := ["sea"]}]}]).issues == [.harmless "man",.untouched "man"]
#guard (rules [{man with attacks := [{damage := 1, gives := [("fear",3)]}]}] [stun]).issues == [.unknown "man" "fear",.unused "stun"] && (rules [{man with sight := 5, attacks := [{damage := 1, range := 6}]}]).issues == [.blind "man"]
#guard (rules [{powered [.call "mage" 1] with attacks := man.attacks}]).issues == [.breeds "mage"] && (rules [{powered [.call "cat" 1] (fuel := 5) with attacks := man.attacks}]).issues == [.unknown "mage" "cat",.idle "mage" "p"]
#guard yard.issues == [] && {yard with lanes := #[#[(100,100),(1000,100)]]}.issues == [.lane 0 1] && {yard with rocks := [(900,0,200,1000)], lanes := #[#[(100,100),(1900,100)]]}.issues == [.lane 0 1]

/-! ## Topics -/

open DesignDoc.Brief.WarTopic in
#guard [armies,economies,shops,hands,heroes].all fun l => !l.isEmpty && l.all fun t => (armies ++ economies ++ shops ++ hands ++ heroes).countP (·.title == t.title) == 1

/-! ## A field with real sizes -/

def field : Ground := {wide := 4000, deep := 2000, rocks := [(1900,300,200,1700)]}
-- The rock leaves a gap of 3 meters in the north. A walker with a radius of 1 meter passes it, and one of 2 meters does not.
#guard field.even && !{field with rocks := [(1000,300,200,1700)]}.even && ({field with rocks := [(1000,0,200,900),(2800,1100,200,900)]} : Ground).even
#guard (field.walk (500,1500) (3500,1500) 100).any (3000 < ·) && field.walk (500,1500) (3500,1500) 200 == none && field.walk (500,1500) (1900,1500) == none
-- Without a rock in the way, 30 meters take 15 seconds at 2 meters in a second.
#guard field.walk (500,150) (3500,150) == some 3000 && field.seconds {name := "w", health := 1, speed := 20} (500,150) (3500,150) == some 15
#guard field.free (1000,1000) 100 && !field.free (1850,1000) 100 && field.free (1800,1000) 100 && !field.free (50,1000) 100
-- The solids have real sizes in meters.
#guard let l := field.level [("hall",(500,1000),150)]; l.issues == [] && l.solids.size == 3

end GamelibTest.WarfrontTest
