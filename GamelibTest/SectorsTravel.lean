import Gamelib.Space.Sectors.Fight.Check

/-! The plane, things that heroes drive and the play of a team in `Sectors.Fight`. -/

namespace GamelibTest.SectorsTravel
open Gamelib Gamelib.Sectors Gamelib.Sectors.Fight Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice sweep)

def body : Body := {height := 56,radius := 16,step := 24,eye := 41}
def cart : Body := {height := 56,radius := 40,step := 24,eye := 41}
def box (name : String) (x y w h : Rat) : Room String := {name,shape := Menu.Shape.box x y w h,floor := 0,ceiling := 320}
/-- A field with a wall in its middle. The way past it is at the north end. -/
def field : Sectors String := {rooms := [box "west" 0 0 2000 2048,box "gate" 2000 1500 100 548,box "east" 2100 0 2000 2048]}
def site : Site := field.site body id
def roads : Site := field.site cart id
def rifle : Gun := {name := "rifle",strike := {times := 10,sides := 1,reach := .line 0,frames := #[(5,1)]}}
def pack : Pack := {health := 100,ammo := #[],guns := #[true]}
def idle : Pack := {pack with guns := #[false]}
def stone : Pack := {idle with effects := [{effect := {name := "stone",holds := true}}]}
def player : Player := {react := 4,aim := 0.02,dodge := 80,turn := 0.3}
def wagon : Foe := {name := "wagon",kin := "wagon",health := 300,stride := 0,beat := 0,radius := 40,height := 56,pain := 0,flinch := 0,ride := some {speed := 24,push := 1,seats := 2,rams := 40},burst := 30}
def zone (x y : Float) : Goal := .control #[{name := "far",at_ := ⟨x,y⟩,reach := 100,take := 30}] 10
def rules : Rules := {fresh := idle,versus := true,teams := #[1,1,2],kits := #[idle,idle,stone],goal := some (zone 3800 200),friendly := 0,passes := true}
def game (r : Rules := rules) (posts : Array Post := #[{foe := wagon,at_ := ⟨300,300⟩}]) (roads : Option Site := some roads) : Game :=
  {site,start := ⟨64,256⟩,exit := ⟨64,64⟩,posts,loot := #[],guns := #[rifle],players := Array.replicate r.teams.size player,rules := r,push := (0.8,0.7),roads}
def world (g : Game) (l : List Spot) : World :=
  let w := (land g (start g ((Array.range g.players.size).map g.rules.packOf) (.ofSeed 1))).2
  {w with heroes := w.heroes.mapIdx fun i m => {m with at_ := l.getD i m.at_}}
def run (g : Game) (n : Nat) (w : World) : World := n.fold (fun _ _ w => if w.over.isSome then w else (tick g w).2) w
def places : List Spot := [⟨100,200⟩,⟨100,300⟩,⟨4000,1900⟩]

/-! ## Things that heroes drive -/

-- Two friends drive around the wall and get to the zone sooner than on foot.
def won (g : Game) : Nat := let w := run g 3000 (world g places); if w.victor = 1 then w.now else 0
#guard 0 < won (game) && 0 < won (game rules #[]) && 3*won (game) < 2*won (game rules #[])
#guard let w := run (game) 260 (world (game) places); w.heroes[0]!.rides == some 0 && w.heroes[1]!.rides == some 0 && w.heroes[0]!.drives != w.heroes[1]!.drives && w.heroes[0]!.at_.far w.units[0]!.at_ < 40
#guard let w := run (game) 3000 (world (game) places); w.heroes.all (·.rides.isNone) && 100 < w.heroes[0]!.total && 0 < w.units[0]!.health
-- Nobody drives without `roads`, to a near goal or in a broken thing.
#guard won (game rules (roads := none)) = won (game rules #[{foe := {wagon with ride := none},at_ := ⟨300,300⟩}])
#guard let g := game {rules with goal := some (zone 900 200)}; (run g 400 (world g places)).heroes.all (·.total = 0)
#guard let w := world (game) places; (run (game) 300 {w with units := w.units.modify 0 ({· with health := 100})}).heroes.all (·.total = 0)
/-- Two heroes sit in the wagon. -/
def seated : World := let w := world (game) places; {w with heroes := w.heroes.mapIdx fun i m => if i < 2 then {m with rides := some 0,drives := i = 0,at_ := ⟨300,300⟩} else m}
-- The wagon takes the damage for them. Its end throws them out and hurts them.
#guard let w := ((do hurt (game) 1 50 3; hurt (game) 0 50 3).run seated).2; w.heroes[0]!.pack.health = 100 && w.units[0]!.health = 250
#guard let w := ((do hurt (game) 0 500 3; explode (game)).run seated).2; w.heroes[0]!.rides.isNone && w.heroes[1]!.rides.isNone && w.heroes[0]!.pack.health = 70
#guard let w := ((alight (game) 1).run seated).2; w.heroes[1]!.rides.isNone && (56 : Float) ≤ wide w.heroes[1]!.at_ ⟨300,300⟩ && w.heroes[0]!.rides == some 0
/-- The two heroes in the wagon, and a third friend. `driver` has the wheel. `late` gets in after the other one. -/
def crewed (driver late : Nat) : World := {seated with heroes := seated.heroes.mapIdx fun i m => {m with rides := some 0,drives := i = driver,seat := if i = late then 2 else if i = driver then 0 else 1}}
-- The gun goes to the last one who gets in, and never to the driver beside another rider, also if the driver has the higher number.
#guard gunner (crewed 0 1) [0,1,2] = some 1 && gunner (crewed 0 2) [0,1,2] = some 2 && gunner (crewed 2 0) [0,1,2] = some 0 && gunner (crewed 1 2) [0,1] = some 0
#guard gunner (crewed 0 1) [0] = some 0 && gunner (crewed 0 1) [] = none
-- A rival beside the wagon ends the ride, and a wagon at full speed hurts one in its way.
#guard let g := game; let w := world g places; let w := {w with heroes := w.heroes.modify 2 ({· with at_ := ⟨700,300⟩})}; (run g 400 w).heroes.all (·.total < 200)
def rammed (speed : Float) : Nat :=
  let g := {game with players := Array.replicate 3 {player with react := 1000}}
  let way := (List.range 40).toArray.map fun k => (roads.stand ⟨310+16*k.toFloat,300⟩).getD 0
  let heroes := (seated.heroes.modify 2 ({· with at_ := ⟨400,300⟩})).modify 0 ({· with way, plan := 1000, face := ⟨1,0⟩, rode := 500})
  let w := {seated with heroes, now := 7, units := seated.units.modify 0 ({· with v := ⟨speed,0⟩})}
  100-(run g 2 w).heroes[2]!.pack.health
#guard 30 ≤ rammed 24 && rammed 6 < rammed 24

-- The rules need a level for the wagon, and a plane needs landings.
#guard (game).issues.all (· matches .unarmed _) && (game rules (roads := none)).issues.contains (.parked "wagon") && (game {rules with flight := some {height := 900,speed := 9,glide := 9,sink := 9}}).issues.contains .plane

/-! ## The plane -/

def flight : Flight := {height := 1600,speed := 30,glide := 15,sink := 12}
def air : Rules := {rules with goal := none,lands := true,flight := some flight,starts := #[⟨300,300⟩,⟨1500,1500⟩,⟨3000,500⟩,⟨3900,1900⟩]}
def flying (seed : Nat) : World := let g := game air #[]; (land g (start g ((Array.range 3).map g.rules.packOf) (.ofSeed seed))).2
-- All start in the plane. Nobody sees them there. They jump out at different ticks and come down beside the start of their team.
#guard let g := game air #[]; let w := flying 1; w.heroes.all (fun m => m.z == 1600 && 0 < m.aboard && m.chute.isSome) && !living g w (lead g) && rivals g w 0 == []
#guard (List.range 12).all fun seed =>
  let g := game air #[]; let w := run g 700 (flying seed)
  w.heroes.all (fun m => m.aboard = 0 && m.chute.isNone && 0 < m.landed) && (List.range 3).all fun h => let m := (flying seed).heroes[h]!; (m.chute.any fun (p,_) => p.far air.starts[m.start]! ≤ 121) && (g.site.roomAt w.heroes[h]!.at_).isSome
#guard ((List.range 12).map fun seed => (run (game air #[]) 700 (flying seed)).heroes[0]!.landed).eraseDups.length > 6
-- A hero falls no faster than its parachute.
#guard let g := game air #[]; let w := flying 1; let l := (List.range 600).foldl (fun (l,w) _ => let v := run g 1 w; (((v.heroes[0]!.z-w.heroes[0]!.z,v.heroes[0]!.at_.far w.heroes[0]!.at_)) :: l,v)) ([],w); l.1.all fun (z,d) => -12.01 ≤ z && d ≤ 30.01

/-! ## A team -/

def yard : Site := ({rooms := [box "yard" 0 0 1600 640]} : Sectors String).site body id
def fight (n : Nat) (goal : Option Goal) (own other : Bool) (seed : Nat) : Match :=
  let team : List Nat := List.replicate n 1 ++ List.replicate n 2
  let starts (x : Float) := (List.range n).map fun i => (⟨x,100+440*(i.toFloat/(n-1).toFloat)⟩ : Spot)
  let rules : Rules := {
    fresh := pack, versus := true, teams := team.toArray, friendly := 0, passes := true, goal, back := goal.map fun _ => 210
    starts := (starts 100 ++ starts 1500).toArray, homes := team.toArray.map fun t => {team := t}}
  playCrew {site := yard,start := ⟨64,256⟩,exit := ⟨64,64⟩,posts := #[],loot := #[]} #[rifle] rules
    ((List.replicate n {player with plans := own} ++ List.replicate n {player with plans := other}).toArray) (.ofSeed seed) 5000
/-- The wins of a team with a plan against one without, from both sides. -/
def gain (n runs : Nat) (goal : Option Goal) : Nat := (sweep runs fun s => if s%2 = 0 then if (fight n goal true false s).victor = 1 then 1 else 0 else if (fight n goal false true s).victor = 2 then 1 else 0).sum
-- Without a goal, a team that shoots at one rival together wins clearly more than half.
#guard 55*200 < 100*gain 4 200 none
end GamelibTest.SectorsTravel
