import Gamelib.Space.Sectors.Fight.Check

/-! Water, ropes, boats, guns on things, traps, waves and the tactics of a team in `Sectors.Fight`. -/

namespace GamelibTest.SectorsWays
open Gamelib Gamelib.Sectors Gamelib.Sectors.Fight Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice sweep)

def body : Body := {height := 56,radius := 16,step := 24,eye := 41}
def hull : Body := {height := 56,radius := 40,step := 24,eye := 41}
def box (name : String) (x y w h : Rat) (floor : Rat := 0) (kind : Kind := .plain) : Room String := {name,shape := Menu.Shape.box x y w h,floor,ceiling := 640,kind}
def rifle : Gun := {name := "rifle",strike := {times := 10,sides := 1,reach := .line 0,frames := #[(5,1)]}}
def pack : Pack := {health := 100,ammo := #[],guns := #[true]}
def idle : Pack := {pack with guns := #[false]}
def stone : Pack := {idle with effects := [{effect := {name := "stone",holds := true}}]}
def player : Player := {react := 4,aim := 0.02,dodge := 80,turn := 0.3}
def zone (x y : Float) (high : Option Float := none) : Goal := .control #[{name := "far",at_ := ⟨x,y⟩,reach := 100,take := 30,high}] 10
def rules (goal : Goal) : Rules := {fresh := idle,versus := true,teams := #[1,2],kits := #[idle,stone],goal := some goal,friendly := 0,passes := true}
def game (l : Sectors String) (goal : Goal) (posts : Array Post := #[]) (roads : Option Site := none) : Game :=
  {site := l.site body id,start := ⟨64,256⟩,exit := ⟨64,64⟩,posts,loot := #[],guns := #[rifle],players := #[player,player],rules := rules goal,push := (0.8,0.7),roads}
def world (g : Game) (l : List Spot) : World :=
  let w := (land g (start g ((Array.range g.players.size).map g.rules.packOf) (.ofSeed 1))).2
  {w with heroes := w.heroes.mapIdx fun i m => {m with at_ := l.getD i m.at_}}
def run (g : Game) (n : Nat) (w : World) : World := n.fold (fun _ _ w => if w.over.isSome then w else (tick g w).2) w

/-! ## Water -/

def lake (depth : Rat) : Sectors String := {rooms := [box "west" 0 0 600 600,box "lake" 600 0 1200 600 0 (.water depth),box "east" 1800 0 600 600]}
def deep : Game := game (lake 128) (zone 2100 300)
/-- The tick at which the first hero wins, or zero, and its ticks in water. -/
def crosses (g : Game) : Nat × Nat := let w := run g 2000 (world g [⟨100,300⟩,⟨2350,60⟩]); (if w.victor = 1 then w.now else 0,w.heroes[0]!.swam)
-- Deep water slows a hero, and shallow water does not.
#guard (lake 128).issues body == [] && let (a,b) := (crosses (game (lake 16) (zone 2100 300)),crosses deep); 0 < a.1 && a.2 = 0 && a.1 + 100 < b.1 && 200 < b.2
#guard let w := world deep [⟨1000,300⟩,⟨1300,300⟩]; wet deep w 0 && heightOf deep w (lead deep) == 16 && !wet (game (lake 40) (zone 2100 300)) w 0
-- Only an armed swimmer shoots.
def afloat (g : Game) : World := let w := world g [⟨1000,300⟩,⟨1300,300⟩]; {w with heroes := w.heroes.modify 0 ({· with pack})}
#guard (run deep 120 (afloat deep)).heroes[0]!.fired[0]! = 0 && let g := {deep with swim := {armed := true}}; let w := run g 120 (afloat g); 0 < w.heroes[0]!.fired[0]! && w.heroes[1]!.pack.health < 100
/-- A hero swims in the view of a rival with a rifle on the shore. -/
def hunted (breath : Nat) (depth : Rat := 128) (n : Nat := 100) : World :=
  let g := {game (lake depth) (zone 2100 300) with swim := {breath}}
  let w := world g [⟨900,300⟩,⟨500,300⟩]
  run g n {w with heroes := w.heroes.modify 1 ({· with pack})}
-- A hero with breath dives in deep water. Nobody hits it there, and it comes up again.
#guard (hunted 0).heroes[0]!.pack.health < 100 && (hunted 105).heroes[0]!.pack.health = 100 && (hunted 105).heroes[0]!.under && (hunted 105 48).heroes[0]!.pack.health < 100
#guard !(hunted 105 128 125).heroes[0]!.under
-- Water makes a fall soft.
#guard let g := {deep with air := some {gravity := 0.5,jump := 6,hurts := some (40,1)}}
  let fall (x : Float) := (run g 60 (let w := world g [⟨x,300⟩,⟨2350,60⟩]; {w with heroes := w.heroes.modify 0 fun m => {m with z := 300,pack := {m.pack with effects := stone.effects}}})).heroes[0]!.pack.health
  fall 300 < 20 && fall 1000 = 100

/-! ## Ladders and cables -/

def tower : Sectors String := {rooms := [box "yard" 0 0 1200 600,box "tower" 1200 200 200 200 400],ropes := [{name := "ladder",a := ⟨1170,300⟩,b := ⟨1240,300⟩,low := 0,high := 400,speed := 4}]}
def climb (l : Sectors String := tower) : Game := game l (zone 1300 300 (some 400))
-- A hero climbs a ladder to a tower that has no other way. Without the ladder the checks find the tower.
#guard let g := climb; let w := run g 2000 (world g [⟨100,300⟩,⟨2350,60⟩]); w.victor = 1 && w.heroes[0]!.z == 400 && 100 ≤ w.heroes[0]!.roped
#guard tower.issues body == [] && ({tower with ropes := []} : Sectors String).issues body == [.sealed "tower"] && (climb {tower with ropes := []}).issues.contains (.cut 1 "far")
#guard ({tower with ropes := tower.ropes.map ({· with b := ⟨1600,300⟩})} : Sectors String).issues body == [.sealed "tower",.hanging "ladder"]
#guard let up (s : Sectors String) := (s.areaMap body).walkthrough "yard" (·.place == "tower") 3; (up tower matches .found _) && !(up {tower with ropes := []} matches .found _)
def hill (back free : Bool) : Sectors String := {rooms := [box "low" 0 0 1400 600,box "rock" 1400 0 200 600 500,box "high" 1600 0 800 600],ropes := [{name := "cable",a := ⟨200,300⟩,b := ⟨2200,300⟩,low := 0,high := 0,speed := 20,back,free}]}
def over (back : Bool) (from_ to : Float) : Bool := let g := game (hill back true) (zone to 300); (run g 1000 (world g [⟨from_,300⟩,⟨700,2000⟩])).victor = 1
#guard over true 100 2300 && over true 2300 100 && over false 100 2300 && !over false 2300 100
-- The two searches agree about a level with a cable in both directions.
#guard [true,false].all fun back => let s := (hill back true).site body id
  let (a,b) := ((s.stand ⟨60,60⟩).getD 0,(s.stand ⟨2350,540⟩).getD 0)
  [(a,b),(b,a)].all fun (a,b) => ((s.route a b []).map (·.1)).getD 1000000000 = (s.spread a []).1[b]!
-- A search with `aims` ends at the nearest one of several places, and its costs up to this place are the ones of the complete search. No way costs less than `atLeast`.
#guard [true,false].all fun back => let s := (hill back true).site body id
  let at_ (x y : Float) := (s.stand ⟨x,y⟩).getD 0
  let (a,l) := (at_ 60 60,[at_ 700 300,at_ 2350 540,at_ 300 60])
  let whole := (s.spread a []).1
  let aims (limit : Nat) := l.foldl (fun (t : Table) k => t.set k limit) (Table.filled s.cells.size 0)
  let early := s.spread a [] (aims := some (aims 1000000))
  l.all (fun k => s.atLeast a k ≤ whole[k]!) && early.1[l[2]!]! = whole[l[2]!]! && 0 < whole[l[2]!]! && (Site.path early.2 l[2]!).back? == some l[2]! && whole[l[1]!]! < early.1[l[1]!]! &&
    l.all fun k => (s.spread a [] (aims := some (aims 10))).1[k]! = whole[k]!
/-- A hero at the west end sees a rival. The team needs the hero at a goal. -/
def onTheWay (rival goal : Float) : Bool :=
  let g := game {rooms := [box "field" 0 0 4000 600]} (zone goal 300)
  passesBy g (world g [⟨100,300⟩,⟨rival,300⟩]) 0 1
-- Only a hero with a far goal and a far rival goes on.
#guard onTheWay 2000 3500 && !onTheWay 500 3500 && !onTheWay 2000 600
-- A stunned hero falls, and one with free hands shoots from the cable.
#guard let g := climb; let w := world g [⟨100,300⟩,⟨2350,60⟩]
  let w := (run g 1 {w with heroes := w.heroes.modify 0 fun m => {m with rope := some (0,true,200),z := 200,at_ := ⟨1190,300⟩,pack := stone}}).heroes[0]!; w.rope.isNone && w.z == 0
def shoots (free : Bool) : Nat := let g := game (hill true free) (zone 2300 300); let w := world g [⟨400,300⟩,⟨700,300⟩]
  (run g 40 {w with heroes := w.heroes.modify 0 ({· with pack,rope := some (0,true,200)})}).heroes[0]!.fired[0]!
#guard 0 < shoots true && shoots false = 0

/-! ## Boats, and guns on things -/

def boat : Foe := {name := "boat",kin := "boat",health := 300,stride := 0,beat := 0,radius := 40,height := 56,pain := 0,flinch := 0,ride := some {speed := 20,push := 1,seats := 2,sails := true}}
def wagon (turret : Option Nat := none) : Foe := {boat with name := "wagon",ride := some {speed := 20,push := 1,seats := 2,turret}}
def coast (kind : Kind) : Sectors String := {rooms := [box "west" 0 0 600 600,box "middle" 600 0 3000 600 0 kind,box "east" 3600 0 600 600]}
def bay (posts : Array Post) (kind : Kind := .water 128) : Game := game (coast kind) (zone 3800 300) posts (some ((coast kind).site hull id))
/-- The tick of the win, the ticks in a thing, and the ticks in water. -/
def sail (g : Game) : Nat × Nat × Nat := let w := run g 3000 (world g [⟨300,300⟩,⟨4150,60⟩]); (if w.victor = 1 then w.now else 0,w.heroes[0]!.total,w.heroes[0]!.swam)
-- A boat crosses the water much faster than a swimmer. Nobody sails over dry ground.
#guard let (a,b) := (sail (bay #[{foe := boat,at_ := ⟨680,300⟩}]),sail (bay #[])); 0 < a.1 && 2*a.1 < b.1 && 0 < a.2.1 && a.2.2 < 60
#guard (sail (bay #[{foe := boat,at_ := ⟨680,300⟩}] .plain)).2.1 = 0
-- A wagon does not get over the water, so the hero leaves it soon and swims.
#guard let (n,r,_) := sail (bay #[{foe := wagon,at_ := ⟨500,300⟩}]); 0 < n && r < 10
#guard (bay #[{foe := boat,at_ := ⟨500,300⟩}]).issues.contains (.dry "boat") && (bay #[{foe := wagon (some 3),at_ := ⟨500,300⟩}]).issues.contains (.mount "wagon") && !(bay #[{foe := boat,at_ := ⟨680,300⟩}]).issues.contains (.dry "boat")
/-- A hero drives past a rival with a gun on the wagon or without one: the ticks of the ride and the damage. -/
def raid (turret : Option Nat) : Nat × Nat := let g := bay #[{foe := wagon turret,at_ := ⟨500,300⟩}] .plain; let w := run g 160 (world g [⟨400,300⟩,⟨2000,60⟩]); (w.heroes[0]!.total,100-w.heroes[1]!.pack.health)
#guard (raid none).2 = 0 && 0 < (raid (some 0)).2 && (raid none).1 < (raid (some 0)).1

/-! ## Traps -/

def snare : Foe := {name := "snare",kin := "snare",health := 5,stride := 0,beat := 0,radius := 8,height := 8,pain := 0,flinch := 0,thin := true,trips := some 60,veiled := some 120,burst := 90}
def setter : Pack := {idle with powers := #[{name := "snare",acts := [.build "snare" 40 none],moment := .guard 200,cool := 100}]}
def field : Game := {game {rooms := [box "yard" 0 0 1600 600]} (zone 800 300) #[{foe := snare,at_ := ⟨64,64⟩,reserve := true}] with rules := {rules (zone 800 300) with kits := #[setter,pack]}}
-- A hero sets its trap at the place that it guards.
#guard let w := run field 200 (world field [⟨700,300⟩,⟨5000,300⟩]); w.units[0]!.mode != .dead && w.units[0]!.side == some 0 && w.units[0]!.at_.far ⟨800,300⟩ < 200
def armed_ (side : Nat) (x : Float) : World := let w := world field [⟨5000,300⟩,⟨5000,300⟩]
  {w with heroes := w.heroes.modify side ({· with at_ := ⟨x,300⟩}),units := w.units.modify 0 ({· with mode := .chase,side := some 0,at_ := ⟨800,300⟩})}
-- It bursts under a rival, not under its builder, and not at a distance.
#guard let after (side : Nat) (x : Float) := (tick field (armed_ side x)).2; (after 1 850).heroes[1]!.pack.health < 60 && (after 1 850).units[0]!.mode == .dead && (after 0 850).units[0]!.mode != .dead && (after 1 900).units[0]!.mode != .dead
#guard look field (armed_ 1 5000) ⟨700,300⟩ 41 0 && !look field (armed_ 1 5000) ⟨600,300⟩ 41 0

/-! ## A team -/

/-- The first ticks of the new lives of three heroes who died one after the other. -/
def births (waves : Option Nat) : List Nat :=
  let g : Game := {field with players := Array.replicate 4 player,rules := {field.rules with teams := #[1,1,1,2],kits := #[idle,idle,idle,idle],back := some 50,waves,starts := #[⟨100,100⟩,⟨100,300⟩,⟨100,500⟩,⟨5000,0⟩]}}
  let w := world g [⟨100,100⟩,⟨100,300⟩,⟨100,500⟩,⟨5000,300⟩]
  ((run g 260 {w with heroes := w.heroes.mapIdx fun i m => if i < 3 then {m with alive := false,falls := [{tick := 20*i,born := 0,start := i}]} else m}).heroes.toList.take 3).map (·.born)
#guard births none == [50,70,90] && births (some 100) == [100,100,100]
/-- Three heroes on their way to a zone in which three rivals stand, with a wall between them. -/
def siege : Game :=
  let rooms := [box "home" 0 0 600 1200,box "north" 600 1000 1000 200,box "south" 600 0 1000 200,box "place" 1600 0 800 1200]
  {game {rooms} (zone 2000 600) with players := Array.replicate 6 player,rules := {rules (zone 2000 600) with teams := #[1,1,1,2,2,2],kits := Array.replicate 6 pack}}
def before : World := let w := world siege [⟨300,300⟩,⟨60,150⟩,⟨60,60⟩,⟨2000,500⟩,⟨2000,600⟩,⟨2000,700⟩]
  {w with now := 100,holds := w.holds.map ({· with owner := 2}),heroes := w.heroes.mapIdx fun i m => if i = 0 then {m with last := m.last.mapIdx fun k n => if 3 ≤ k then 90 else n,at_ := ⟨800,100⟩} else m}
-- One hero alone waits for its friends behind it. It does not wait beside them, without an enemy at the place, or with the rule off.
#guard let g := siege; gathers g before 0 && !gathers g {before with heroes := before.heroes.map fun m => {m with last := m.last.map fun _ => 0}} 0 &&
  !gathers g {before with heroes := before.heroes.mapIdx fun i m => if i = 1 || i = 2 then {m with at_ := ⟨700,100⟩} else m} 0 && !gathers {g with players := g.players.map ({· with groups := false})} before 0
#guard !gathers siege {before with heroes := before.heroes.modify 0 ({· with waited := 280})} 0
-- The second of three heroes takes the other way.
def side (rounds : Bool) (h : Nat) : Bool :=
  let g := {siege with players := siege.players.map ({· with rounds,groups := false})}
  let w := world g [⟨300,300⟩,⟨300,340⟩,⟨300,260⟩,⟨5000,500⟩,⟨5000,600⟩,⟨5000,700⟩]
  (((plan g h g.players[h]!).run w).2.heroes[h]!.way.any fun c => 1000 < (g.site.spotOf c).y)
#guard !side true 0 && side true 1 && !side true 2 && !side false 1
/-! ## Currents -/

/-- A lake with a current from the west to the east, or in another direction. -/
def stream (x y : Rat) : Sectors String := {rooms := [box "west" 0 0 600 600,box "lake" 600 0 1200 600 0 (.water 128 ⟨x,y⟩),box "east" 1800 0 600 600]}
/-- The ticks of the first hero from one bank to the other one, or zero. -/
def swims (x y : Rat) (back : Bool := false) : Nat :=
  let (a,b) : Float × Float := if back then (2300,100) else (100,2300)
  let w := run (game (stream x y) (zone b 300)) 3000 (world (game (stream x y) (zone b 300)) [⟨a,300⟩,⟨1200,3000⟩])
  if w.victor = 1 then w.now else 0
/-- The place of a stunned swimmer after 100 ticks. -/
def carried (x y : Rat) : Spot := let g := game (stream x y) (zone 2300 300); (run g 100 (world g [⟨2300,300⟩,⟨1000,300⟩])).heroes[1]!.at_
-- A current helps in its direction, and it slows a hero that swims against it or across it. Nobody swims against a strong one.
#guard let l := [swims 0 0,swims 1 0,swims 1 0 true,swims 0 1]; l.all (0 < ·) && l.getD 1 0 + 30 < l.getD 0 0 && l.getD 0 0 + 50 < l.getD 2 0 && l.getD 0 0 < l.getD 3 0
#guard 0 < swims 4 0 && swims 4 0 true = 0
#guard ((carried 0 0).x,(carried 2 0).y,(carried 0 1).x) == (1000,300,1000) && 1050 < (carried 2 0).x && 320 < (carried 0 1).y
/-- The cost of the way over the lake in both directions. -/
def toll (x y : Rat) : Nat × Nat := let s := (stream x y).site body id
  let at_ (x : Float) := (s.stand ⟨x,300⟩).getD 0
  (((s.route (at_ 500) (at_ 1900) []).map (·.1)).getD 0,((s.route (at_ 1900) (at_ 500) []).map (·.1)).getD 0)
#guard let (a,b) := toll 1 0; let (c,d) := toll 0 0; c = d && a < c && c < b && (toll 4 0).2 = 0 && 0 < (toll 4 0).1
-- A search in both ways gives the same cost with a current.
#guard [(1,0),(0,1),(-2,1),(4,0)].all fun ((x,y) : Rat × Rat) => let s := (stream x y).site body id
  let (a,b) := ((s.stand ⟨500,300⟩).getD 0,(s.stand ⟨1900,100⟩).getD 0)
  [(a,b),(b,a)].all fun (a,b) => ((s.route a b []).map (·.1)).getD 1000000000 = (s.spread a []).1[b]!
-- A boat with a friend goes with the current, and an empty one stays.
def ferried (x : Rat) : Nat := (sail (bay #[{foe := boat,at_ := ⟨680,300⟩}] (.water 128 ⟨x,0⟩))).1
#guard 0 < ferried 3 && ferried 3 + 10 < ferried 0

/-! ## Things to stand on -/

def crate : Foe := {name := "crate",kin := "crate",health := 200,stride := 0,beat := 0,radius := 24,height := 48,pain := 0,flinch := 0,carries := true}
def porter : Pack := {idle with powers := #[{name := "crate",acts := [.build "crate" 0 none],moment := .ledge,cool := 100}]}
/-- A loft 100 units high. One jump is 60 high. The rival waits in a cell and sees nobody. -/
def loft : Sectors String := {rooms := [box "yard" 0 0 1200 600,box "cell" 2000 0 300 600],decks := [{name := "loft",shape := Menu.Shape.box 700 0 200 600,floor := 100}]}
def lofty (kit : Pack) (own : Foe := crate) : Game := {game loft (zone 800 300 (some 100)) #[{foe := own,at_ := ⟨64,64⟩,reserve := true}] with
  site := loft.site body id 120,air := some {gravity := 0.5,jump := 7.75,control := 0.3},rules := {rules (zone 800 300 (some 100)) with kits := #[kit,stone]}}
def up (kit : Pack) (own : Foe := crate) (x : Float := 100) : Bool := let g := lofty kit own; let w := run g 1000 (world g [⟨x,300⟩,⟨2100,60⟩]); w.victor = 1 && w.heroes[0]!.z == 100
-- With a crate the hero gets up from each side. Without it, or with a crate that is too low or carries nobody, it stays below.
#guard [100,300,1100].all (up porter crate ·) && !up idle && !up porter {crate with height := 20} && !up porter {crate with carries := false}
#guard let bad := {(lofty porter) with air := none}; bad.issues.contains (.grounded "crate") && (lofty porter {crate with carries := false}).issues.contains (.crate "crate") && !(lofty porter).issues.contains (.crate "crate") &&
  (lofty porter {crate with thin := true}).issues.contains (.crate "crate") && {(lofty porter) with site := loft.site body id 60}.issues.any (· matches .climb ..)
/-- A crate stands in the yard, and the first hero is at a height over it. The answer tells its height after some ticks. -/
def rests (alive : Bool) (n : Nat) (z : Float := 90) : Float := let g := lofty idle
  let w := world g [⟨300,300⟩,⟨1100,60⟩]
  let w := {w with units := w.units.modify 0 ({· with at_ := ⟨300,300⟩,mode := if alive then .chase else .dead}),heroes := w.heroes.modify 0 fun m => {m with z,pack := stone}}
  (run g n w).heroes[0]!.z
-- The crate stops a fall, and a hero falls if somebody breaks it.
#guard rests true 60 == 48 && rests false 60 == 0

/-- The way of a hero in a fight, two seconds after it built something at its side. -/
def fights (own : Option Foe) : List (Float × Float) :=
  let kit := {pack with health := 1000,most := 1000}
  let g := game {rooms := [box "field" 0 0 1600 1000]} (zone 1500 900) #[{foe := own.getD crate,at_ := ⟨64,64⟩,reserve := true}]
  let g := {g with rules := {g.rules with kits := #[kit,kit]}}
  let w := world g [⟨300,500⟩,⟨900,500⟩]
  let w := {w with units := w.units.modify 0 fun u => if own.isSome then {u with at_ := ⟨380,700⟩,mode := .chase,side := some 0,health := 500} else u}
  ((List.range 7).foldl (fun (l,w) _ => let w := run g 10 w; (l ++ [(w.heroes[0]!.at_.x,w.heroes[0]!.at_.y)],w)) ([],w)).1
def screen (height : Float) : Foe := {name := "screen",kin := "screen",health := 500,stride := 0,beat := 1,radius := 40,height,pain := 0,flinch := 0,thin := true}
-- A hero goes behind its own screen in a fight, but a thing below its eyes is no cover.
#guard fights (some (screen 10)) == fights none && fights (some (screen 90)) != fights none

end GamelibTest.SectorsWays
