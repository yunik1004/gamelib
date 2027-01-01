import Gamelib.World.Rules.PeopleLand
import Gamelib.World.Rules.PeopleArmies
import Gamelib.World.Rules.Walk

/-! Tests of a large land inside of the world: the ground, water, woods, zones, regions, places and roads of a small island, a person who stands and walks on it, and a troop that marches over the
roads. -/

open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.People Gamelib.World.Rules.People.Land
open Blockout (Vec)

/-- An island of 2400 by 1600 meters with a wall, a river and two roads that cross. -/
private def island : Continent where
  land := {
    wide := 2400,deep := 1600,
    forms := [.raise (.area [(200,200),(2000,200),(2000,1400),(200,1400)]) 20 5 10,.raise (.line [(1200,0,100),(1200,1600,100)]) 150,.level (.line [(1000,400,10),(1400,400,10)]) 0 50 60,
      .carve (.line [(1700,1500,4),(1700,100,0)]) 40 0 30 (some 25)],
    covers := [{name := "grass"},{name := "road",walk := 125},{name := "wood",walk := 50}],
    paints := [{cover := "wood",on := some (.ball 600 1000 150)}],
    roads := [{name := "South",points := [(400,400),(1900,400)]},{name := "West",points := [(600,300),(600,1200)]}],
    zones := [{name := "gate",on := .ball 1200 400 100,opens := ["key"]}]}
  regions := [⟨"West",(600,800),1,""⟩,⟨"East Side",(1800,800),4,""⟩]
  places := [{name := "harbor",kind := "town",at_ := (400,440),grants := ["key"]},{name := "tower",kind := "tower",at_ := (1800,1000),tall := 30},
    {name := "house",kind := "house",at_ := (1860,440),gains := [("coin",5)]}]
  start := "harbor"
private def land : Continent.World := island.build
private def g : Continent.Ground := land.ground
private def base : World := world land
private def find (w : World) (name : String) : Id := (w.things.findIdx? (·.name == name)).getD 9999
private def person (at_ : Vec) (walk_ : Float := 5) : Thing where
  name := "p"
  side := "a"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4,grip := 0}]
  frame := {at_ := at_ + ⟨0,0,1.1⟩}
  stats := [("walk",walk_),("troop",1)]

/-! ## Things and areas -/

#guard island.land.issues == [] && land.issues == [] && (tiles g).size == 4 && (tiles g (window g ⟨100,100,0⟩ 50)).size == 1 && window g ⟨-5000,0,0⟩ 10 == {x := 0,y := 0,wide := 0,deep := 32}
-- Each cell with water lies in exactly one box, and no other one does.
private def count (l : Array Area) (x y : Nat) : Nat := l.countP fun a => (40*x.real + 20 - a.at_.x).abs < a.size.x/2 && (40*y.real + 20 - a.at_.y).abs < a.size.y/2
#guard let l := waters g; l.size < 200 && (List.range g.size).all fun i => count l (i%60) (i/60) == if g.depth i == 0 || g.made[i]! == 2 then 0 else 1
#guard let l := grounds? g ["wood"]; 0 < l.size && l.all (·.kind == "wood") && count l 17 25 == 1 && count l 30 30 == 0 && (grounds? g ["ice"]).isEmpty
#guard count (shutters land) 30 10 == 1 && (shutters land ["key"]).isEmpty
#guard let w := {base with areas := realms land}; realm? w ⟨500,900,10⟩ == some "West" && realm? w ⟨1800,900,10⟩ == some "East Side" && realm? w ⟨20,20,0⟩ == none
-- The roads meet at one point with both names, and the harbor knows the way.
#guard let (n,p) := crossings island.land.roads; n.size == 5 && p.size == 4 && n.any fun (x,y,l) => x == 600 && y == 400 && l == ["South","West"]
#guard (crossings [{name := "a",points := [(0,0),(100,0)]},{name := "b",points := [(0,500),(100,500)]}]).2.size == 2
#guard (base.things.getD (find base "house") default).goods == [("coin",5)] && (route base (find base "harbor") (find base "house")).any (2 < ·.length) &&
  (route base (find base "harbor") (find base "tower")).isNone

/-! ## People on the land -/

private def stands (x y : Float) : Bool :=
  let w := {base with things := base.things.push (person (surface g x y)),tick := 0.05}
  let t := (World.run walk w 60).things.getD base.things.size default
  ((t.at_.z - (surface g x y).z) - 1.1).abs < 0.3 && t.support.isSome
#guard [(500,500),(620,980),(1000,400),(1500,700)].all fun (x,y) => stands x y
private def trip (from_ : Vec) (to_ : String) (ticks : Nat) : World :=
  let w := {base with things := base.things.push (person from_ 12),tick := 0.1}
  let me := base.things.size
  World.run (marches 3 ++ walk ++ Rule.of "start" fun w => if w.steps == 1 then #[.order {who := me,verb := "march",target := some (find base to_)}] else #[]) w ticks
-- Over the road the troop passes the gap in the wall and the bridge, and arrives.
#guard let w := trip (surface g 420 600) "house" 1600; let (p,q) := ((w.things.getD base.things.size default).at_,(w.things.getD (find base "house") default).at_); (p - q).length < 8
