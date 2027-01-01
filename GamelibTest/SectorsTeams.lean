import Gamelib.Space.Sectors.Fight.Check

/-! Teams in `Sectors.Fight`: friends, healing, zones, a load, flags, a ring, help on the floor, powers with a charge, hidden heroes, things that heroes build, and views on a large level. -/

namespace GamelibTest.SectorsTeams
open Gamelib Gamelib.Sectors Gamelib.Sectors.Fight Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice sweep)

def body : Body := {height := 56,radius := 16,step := 24,eye := 41}
def box (name : String) (x y w h : Rat) : Room String := {name,shape := Menu.Shape.box x y w h,floor := 0,ceiling := 200}
def hall : Site := ({rooms := [box "hall" 0 0 2048 512]} : Sectors String).site body id
def rifle : Gun := {name := "rifle",strike := {times := 10,sides := 1,reach := .line 0,frames := #[(5,1)]}}
def beam : Gun := {name := "beam",strike := {times := 5,sides := 1,reach := .touch 400,frames := #[(5,1)],mends := true}}
def fist : Gun := {name := "fist",strike := {times := 10,sides := 1,reach := .touch 64,frames := #[(5,1)]}}
def guns := #[rifle,beam,fist]
def pack (l : List Nat) (powers : Array Power := #[]) : Pack := {health := 100,ammo := #[],guns := (Array.range 3).map l.contains,powers}
def soldier := pack [0]
def medic := pack [1]
/-- A hero that does nothing by itself. -/
def idle := pack []
def stone := {idle with effects := [{effect := {name := "stone",holds := true}}]}
def player : Player := {react := 4,aim := 0,dodge := 100,turn := 0.5}
def zone : Zone := {name := "middle",at_ := ⟨1024,256⟩,reach := 200,take := 60,most := 2}
/-- Two teams of two in one hall. -/
def two : Rules := {fresh := soldier,versus := true,friendly := 0,passes := true,teams := #[1,1,2,2]}
def game (r : Rules) (guns := guns) (posts : Array Post := #[]) : Game := {site := hall,start := ⟨64,256⟩,exit := ⟨64,64⟩,posts,loot := #[],guns,players := Array.replicate r.teams.size player,rules := r}
/-- The world with the heroes at these places. -/
def world (g : Game) (l : List Spot) : World :=
  let w := (land g (start g ((Array.range g.players.size).map g.rules.packOf) (.ofSeed 1))).2
  {w with heroes := w.heroes.mapIdx fun i m => {m with at_ := l.getD i m.at_}}
def run (g : Game) (n : Nat) (w : World) : World := n.fold (fun _ _ w => if w.over.isSome then w else (tick g w).2) w
def shot (g : Game) (src : Nat) (dir : Spot) (n : Nat) (w : World) (strike : Option Strike := none) : World := ((shoot g src dir n (strike := strike)).run w).2
def change (w : World) (h : Nat) (f : Hero → Hero) : World := {w with heroes := w.heroes.modify h f}
def hp (w : World) (h : Nat) : Nat := w.heroes[h]!.pack.health
def apart : List Spot := [⟨100,256⟩,⟨100,400⟩,⟨1900,256⟩,⟨1900,400⟩]

/-! ## Friends -/

#guard two.mates 0 1 && !two.mates 1 2 && two.mates 2 2 && !({two with teams := #[]} : Rules).mates 0 1 && !({two with teams := #[0,0]} : Rules).mates 0 1 && ({two with versus := false} : Rules).mates 0 3
/-- Hero 0 shoots along the x axis. A friend and a rival stand in the line. -/
def line (r : Rules) : World := let g := game r; shot g 0 ⟨1,0⟩ 40 (world g [⟨100,256⟩,⟨200,256⟩,⟨300,256⟩,⟨1900,400⟩])
-- With `passes` the shot goes through the friend. Without it, the friend stops the shot and takes the part `friendly`.
#guard (hp (line two) 1,hp (line two) 2) == (100,60) && (let w := line {two with passes := false}; (hp w 1,hp w 2)) == (100,100) && (let w := line {two with passes := false,friendly := 0.5}; (hp w 1,hp w 2)) == (80,100)
#guard (line two).heroes[0]!.dealt = 40 && (line two).heroes[0]!.energy = 40 && (line {two with passes := false,friendly := 1}).heroes[0]!.dealt = 0

/-! ## Guns -/

def once (s : Strike) (heads : Nat := 0) (face : Spot := ⟨-1,0⟩) (at_ : Float := 700) : Nat :=
  let g := {game two with players := Array.replicate 4 {player with heads}}
  hp (shot g 0 ⟨1,0⟩ 20 (change (world g [⟨100,256⟩,⟨100,400⟩,⟨at_,256⟩]) 2 ({· with face})) (some s)) 2
#guard once rifle.strike = 80 && once {rifle.strike with fades := some (200,1000,0.5)} = 85 && once {rifle.strike with fades := some (200,1000,0.5)} (at_ := 1500) = 90 && once {rifle.strike with fades := some (800,1000,0.5)} = 80
#guard once {rifle.strike with crit := 2} 100 = 60 && once {rifle.strike with crit := 2} 0 = 80 && once {rifle.strike with behind := 3} = 80 && once {rifle.strike with behind := 3} 0 ⟨1,0⟩ = 40
-- A wide body is easier to hit.
#guard let g := game {two with kits := #[soldier,soldier,{soldier with width := 2}]}
  let miss (g : Game) := hp (shot g 0 ⟨1,0⟩ 20 (world g [⟨100,256⟩,⟨100,400⟩,⟨700,280⟩])) 2
  miss g = 80 && miss (game two) = 100
-- Without rest, a kick makes a long burst miss at a distance.
#guard let hurt (k : Option Kick) (calms : Bool) := let g := {game {two with kits := #[soldier,idle,stone,stone]} (#[{rifle with kick := k}] ++ guns.drop 1) with players := Array.replicate 4 {player with calms}}
         (run g 60 (change (world g [⟨100,256⟩,⟨100,450⟩,⟨1300,256⟩,⟨1900,30⟩]) 2 fun m => {m with pack := {m.pack with health := 100000}})).heroes[0]!.dealt
  2*hurt (some ⟨0.02,0.3,20⟩) false < hurt none false && 0 < hurt (some ⟨0.02,0.3,20⟩) true

/-! ## Healing and powers -/

def ward (r : Rules) : World := let g := game r; run g 60 (change (world g [⟨100,256⟩,⟨250,256⟩,⟨1900,60⟩,⟨1900,500⟩]) 1 fun m => {m with pack := {m.pack with health := 30}})
def care : Rules := {two with kits := #[medic,idle,idle,idle]}
#guard 60 ≤ hp (ward care) 1 && (ward care).heroes[0]!.healed = hp (ward care) 1 - 30 && (ward care).heroes[0]!.energy = (ward care).heroes[0]!.healed && hp (ward {care with kits := #[idle,idle,idle,idle]}) 1 = 30
-- A healer cannot hurt a rival with its beam.
#guard let g := game care; let w := run g 60 (world g [⟨100,256⟩,⟨100,100⟩,⟨300,256⟩,⟨300,400⟩]); hp w 2 = 100 && hp w 3 = 100
def shield : Effect := {name := "shield",takes := 0}
def wave : Power := {name := "wave",acts := [.share 300 shield 100,.aid 300 20],moment := .wounded 1 300,cool := 0,charge := some 50}
-- A power with a charge waits for its points, reaches friends within the distance and costs all points.
def waves (energy : Nat) (x : Float) : World := let g := game {two with kits := #[pack [] #[wave],idle,idle,idle]}
  run g 8 (change (change (world g [⟨100,256⟩,⟨x,256⟩,⟨1900,60⟩,⟨1900,500⟩]) 1 fun m => {m with pack := {m.pack with health := 30}}) 0 ({· with energy}))
#guard hp (waves 50 250) 1 = 50 && (waves 50 250).heroes[1]!.pack.has "shield" && (waves 50 250).heroes[0]!.used == #[1] && (waves 50 250).heroes[0]!.energy = 20 && hp (waves 49 250) 1 = 30 && hp (waves 50 700) 1 = 30
#guard let g := (game {two with charge := 7,kits := #[pack [] #[wave],idle,idle,idle]}); (run g 65 (world g apart)).heroes[0]!.energy = 21
def lift : Power := {name := "lift",acts := [.raise 200],moment := .fallen 200,cool := 100}
def fall (w : World) (h src : Nat) : World := change w h fun m => {m with fell := some src,pack := {m.pack with health := 0}}
#guard let g := game {two with kits := #[pack [] #[lift],idle,idle,idle]}
  let w := run g 12 (fall (world g [⟨100,256⟩,⟨250,256⟩,⟨1900,60⟩,⟨1900,500⟩]) 1 2)
  w.heroes[1]!.alive && hp w 1 = 100 && w.heroes[0]!.helped = 1 && w.heroes[2]!.frags = 1 && w.heroes[1]!.falls.length = 1
-- A jammed hero uses no power.
def mute : Effect := {name := "mute",mutes := true}
#guard let g := game {two with kits := #[{pack [] #[wave] with effects := [{effect := mute}]},idle,idle,idle]}
  hp (run g 20 (change (change (world g apart) 1 fun m => {m with pack := {m.pack with health := 30}}) 0 ({· with energy := 99}))) 1 = 30

/-! ## Hidden heroes -/

def cloak : Effect := {name := "cloak",hides := some 100,breaks := true}
def hidden (x : Float) (r : Rules) : World := let g := game r; run g 12 (change (world g [⟨100,256⟩,⟨100,400⟩,⟨x,256⟩,⟨1900,30⟩]) 2 fun m => {m with pack := m.pack.gain cloak})
#guard (hidden 400 {two with kits := #[soldier,idle,idle,idle]}).heroes[0]!.target.all (· = 3) && (hidden 170 {two with kits := #[soldier,idle,idle,idle]}).heroes[0]!.target == some 2 && (line two).heroes[2]!.pack.effects.length = 0
-- The own attack ends the effect.
#guard let g := game {two with kits := #[idle,idle,pack [2],idle]}
  let w := run g 90 (change (world g [⟨100,256⟩,⟨100,30⟩,⟨260,256⟩,⟨1900,30⟩]) 2 fun m => {m with pack := m.pack.gain cloak})
  0 < w.heroes[2]!.dealt && !w.heroes[2]!.pack.has "cloak"

/-! ## Things that heroes build -/

def wall : Foe := {name := "wall",kin := "wall",health := 50,stride := 0,beat := 1,radius := 60,height := 90,pain := 0,flinch := 0,thin := true}
def turret : Foe := {name := "turret",kin := "turret",health := 30,stride := 0,beat := 6,radius := 16,height := 40,pain := 0,flinch := 0,stands := true,far := some rifle.strike,urge := fun _ => 256}
def waiting (f : Foe) : Post := {foe := f,at_ := ⟨0,0⟩,reserve := true}
def build (kin : String) (ticks : Option Nat := none) : Power := {name := kin,acts := [.build kin 80 ticks],moment := .near 2000,cool := 1000}
def builder (kin : String) (ticks : Option Nat := none) : Game := game {two with kits := #[{pack [2] #[build kin ticks] with health := 1000,most := 1000},idle,idle,idle]} (posts := #[waiting wall,waiting turret])
def made (kin : String) (n : Nat) (ticks : Option Nat := none) : World := let g := builder kin ticks; run g n (world g [⟨100,256⟩,⟨100,40⟩,⟨240,256⟩,⟨1900,30⟩])
-- The wall stops the shots of rivals and lets friends shoot and walk through it.
#guard let g := builder "wall"
  let w := made "wall" 12
  let u := w.units[0]!.at_
  let w := change (change w 2 ({· with at_ := ⟨u.x+300,u.y⟩})) 0 ({· with at_ := ⟨u.x-70,u.y⟩})
  let back := shot g 4 ⟨-1,0⟩ 20 w
  let own := shot g 2 ⟨1,0⟩ 20 w
  living g w 0 && w.units[0]!.side == some 0 && back.units[0]!.health = 30 && hp back 0 = hp w 0 && own.units[0]!.health = 50 && hp own 2 = hp w 2 - 20
#guard living (builder "wall") (made "wall" 12 (some 30)) 0 && !living (builder "wall") (made "wall" 60 (some 30)) 0
-- The turret shoots at rivals only, and its hits count for the builder.
#guard let w := made "turret" 40; hp w 2 < 100 && hp w 1 = 100 && 30 ≤ w.heroes[0]!.dealt

/-! ## Zones -/

#guard (Hold.next {} zone #[0,1,0]).1.done = 1 && (Hold.next {} zone #[0,3,0]).1.done = 2 && (Hold.next {done := 9,by_ := 1} zone #[0,1,1]).1.done = 9 && (Hold.next {done := 9,by_ := 1} zone #[0,0,1]).1.done = 8 && (Hold.next {done := 9,by_ := 1} zone #[0,0,0]).1.done = 8
#guard (let (s,new) := Hold.next {done := 59,by_ := 1,owner := 2} zone #[0,1,0]; new && s.owner = 1 && s.done = 0) && !(Hold.next {done := 59,by_ := 1} zone #[0,1,0] (· = 2)).2
def still (goal : Goal) (l : List Spot) (n : Nat) (more : Rules → Rules := id) : World := let g := {game (more {two with kits := Array.replicate 4 stone,goal := some goal}) with players := Array.replicate 4 player}; run g n (world g l)
def far : List Spot := [⟨1024,256⟩,⟨100,400⟩,⟨1900,256⟩,⟨1900,400⟩]
def both : List Spot := [⟨1024,256⟩,⟨100,400⟩,⟨1100,256⟩,⟨1900,400⟩]
#guard (still (.control #[zone] 100) far 100).points == #[0,41,0] && (let w := still (.control #[zone] 100) far 300; w.victor = 1 && w.over == some .won && w.now = 159) && (still (.control #[zone] 100) both 300).victor = 0
-- A rival in the zone holds the end of the match back.
#guard let g := game {two with kits := Array.replicate 4 stone,goal := some (.control #[zone] 100)}
  let w := run g 100 (world g far)
  let w := run g 300 (change w 2 ({· with at_ := ⟨1100,256⟩}))
  w.over.isNone && w.points[1]! = 100 && (run g 1 (change w 2 ({· with at_ := ⟨1900,256⟩}))).victor = 1
def lines : Goal := .assault #[{zone with at_ := ⟨1024,256⟩},{zone with at_ := ⟨1100,256⟩}] 100 40
#guard (let w := still lines far 300; w.victor = 1 && w.stage = 2 && w.now = 120) && (let w := still lines [⟨100,256⟩,⟨100,400⟩,⟨1024,256⟩] 300; w.victor = 2 && w.now = 101) && (still lines both 300).over.isNone
-- The ticks of both zones, and the part of the first zone that the attackers had when the time ended or a defender came.
#guard (still lines far 300).steps.size = 2 && (still lines far 300).steps.back? = some 119 && (still lines far 300).near = 0
#guard let w := still lines far 30; w.steps == #[] && 0 < w.near && w.near < zone.take && (still lines both 300).near = 0

/-! ## A load on a path, and flags -/

def path : Array Spot := #[⟨100,256⟩,⟨500,256⟩,⟨500,100⟩]
#guard length path == 556 && (along path 100).x == 200 && (along path 456).y == 200 && (along path 9999).y == 100
def cart (gates : List Float := []) : Goal := .escort path 100 2 1 3 gates 60 30
def beside : List Spot := [⟨110,256⟩,⟨100,400⟩,⟨1900,256⟩,⟨1900,400⟩]
#guard (still (cart) beside 10).load == 20 && (still (cart) [⟨110,256⟩,⟨110,256⟩,⟨1900,256⟩,⟨1900,400⟩] 10).load == 30 && (still (cart) [⟨110,256⟩,⟨100,400⟩,⟨120,256⟩,⟨1900,400⟩] 10).load == 0
-- Defenders push the load back up to the last gate.
#guard let g := game {two with kits := Array.replicate 4 stone,goal := some (cart [40])}
  let w := run g 25 (world g beside)
  let back := run g 20 (change (change w 0 ({· with at_ := ⟨1900,60⟩})) 2 ({· with at_ := ⟨140,256⟩}))
  w.load == 50 && w.stage = 1 && w.ends = 90 && back.load == 40
#guard let w := still (cart) [⟨1000,256⟩,⟨100,400⟩,⟨1900,256⟩,⟨1900,400⟩] 100; w.victor = 2 && w.now = 61
def banners : Goal := .flags #[(1,⟨100,256⟩),(2,⟨1900,256⟩)] 1 50
#guard let g := game {two with kits := Array.replicate 4 stone,goal := some banners}
  let w := run g 2 (world g [⟨1900,256⟩,⟨300,400⟩,⟨1000,60⟩,⟨1000,500⟩])
  let home := run g 2 (change w 0 ({· with at_ := ⟨100,256⟩}))
  -- The own flag is away, so the point must wait.
  let away := run g 2 (change {w with flags := w.flags.set! 0 {at_ := ⟨900,256⟩,carrier := some 2}} 0 ({· with at_ := ⟨100,256⟩}))
  let lost := run g 2 (fall w 0 2)
  w.flags[1]!.carrier == some 0 && home.victor = 1 && away.over.isNone && lost.flags[1]!.lies.isSome && (run g 60 lost).flags[1]!.lies.isNone && (run g 60 lost).flags[1]!.at_.x == 1900
-- Computer players bring a flag home against heroes that do nothing.
#guard let g := game {two with kits := #[soldier,soldier,idle,idle],goal := some banners,back := some 100}; (run g 3000 (world g apart)).victor = 1

/-! ## The floor, the ring and calls -/

def floor : Rules := {two with kits := Array.replicate 4 idle,down := some {health := 20,bleeds := 5,help := 30,back := 25}}
#guard let g := game floor
  let w := run g 1 (fall (world g [⟨100,256⟩,⟨900,400⟩,⟨1900,60⟩,⟨1900,500⟩]) 0 2)
  let near := change w 1 ({· with at_ := ⟨130,256⟩})
  w.heroes[0]!.down && hp w 0 = 20 && w.heroes[2]!.frags = 0 && (let u := run g 70 near; !u.heroes[0]!.down && 25 ≤ hp u 0 && u.heroes[1]!.helped = 1)
    -- Without help the hero dies, and the rival who brought it down gets the frag.
    && (let u := run {g with rules := {floor with kits := #[idle,stone,idle,idle]}} 130 (change w 1 fun m => {m with pack := m.pack.gain {name := "stone",holds := true}}); !u.heroes[0]!.alive && u.heroes[2]!.frags = 1)
-- Nobody stays on the floor after the last friend has fallen.
#guard let g := game floor
  let w := run g 4 (fall (fall (world g apart) 0 2) 1 3)
  !w.heroes[0]!.alive && !w.heroes[1]!.alive && w.victor = 2 && w.over == some .won
def storms : Rules := {two with kits := Array.replicate 4 idle,rings := #[⟨50,100,300,3,10⟩,⟨50,100,0,9,10⟩]}
#guard let g := game storms
  let w := world g apart
  let mid := run g 100 w
  let small := run g 151 w
  w.circle.size == 300 && mid.circle.radius < w.circle.radius && 300 < mid.circle.radius && small.circle.radius == 300 && small.circle.to.far small.circle.at_ ≤ 300
-- Computer players run into the ring, and in the end the ring takes everybody.
#guard let g := game storms; (run g 160 (world g apart)).heroes.all (·.alive) && (sweep 6 fun s => let m := playCrew g.toStage guns storms g.players (.ofSeed s) 3000; m.ending != .late && m.ticks < 900 && m.heroes.all fun h => h.frags = 0).all id
def calling : Rules := {two with kits := #[idle,idle,stone,stone],calls := (#[⟨600,256⟩],40)}
#guard let g := game calling
  let w := run g 1 (fall (world g apart) 1 2)
  let u := run g 400 w
  !w.heroes[1]!.alive && u.heroes[1]!.alive && u.called == #[true] && !(run g 400 (fall u 1 2)).heroes[1]!.alive

/-! ## Starts -/

def homes : Rules := {two with starts := #[⟨100,100⟩,⟨100,300⟩,⟨1900,100⟩,⟨1900,300⟩,⟨1000,100⟩],homes := #[{team := 1,last := 0},{team := 1,last := 0},{team := 2},{team := 2},{team := 1,first := 1}],back := some 5}
#guard let g := game homes
  let w := world g []
  let u := run g 10 (fall w 1 2)
  let v := run g 10 {fall w 1 2 with stage := 1}
  w.heroes.map (·.start) == #[0,1,2,3] && u.heroes[1]!.start < 2 && v.heroes[1]!.start = 4
#guard let g := game {homes with homes := #[],lands := true,teams := #[1,1,2,2]}
  (List.range 8).all fun s => let w := (land g (start g ((Array.range 4).map g.rules.packOf) (.ofSeed s))).2
    w.heroes[0]!.start = w.heroes[1]!.start && w.heroes[2]!.start = w.heroes[3]!.start && w.heroes[0]!.start != w.heroes[2]!.start && (32 : Float) ≤ (wide w.heroes[0]!.at_ w.heroes[1]!.at_)

/-! ## Mistakes in the rules -/

#guard (game two).issues == [] && (game {two with goal := some banners}).issues == [] && (game homes).issues == [] && (game calling).issues == [.unarmed 0,.unarmed 1,.unarmed 2,.unarmed 3] && (game storms).issues.length = 4
#guard {game two with players := Array.replicate 3 player}.issues == [.count "teams" 4 3] && (game {two with kits := #[soldier]}).issues == [.count "kits" 1 4] && (game {two with fresh := {soldier with guns := #[true]}}).issues.contains (.count "guns of hero 0" 1 3)
#guard (game {two with versus := false,goal := some banners}).issues == [.together "teams",.together "goal"] && (game two #[rifle,{beam with strike := {beam.strike with reach := .line 0}},fist]).issues == [.reach "beam"]
#guard (game {two with fresh := {soldier with powers := #[build "wall"]}}).issues == [.missing "wall" "wall"] && (game {two with fresh := {soldier with powers := #[{lift with cool := 0}]}}).issues == [.free "lift"]
#guard (game {two with starts := #[⟨100,100⟩,⟨5000,100⟩]}).issues == [.wall "start 1"] && (game {two with calls := (#[⟨0,9000⟩],9)}).issues == [.wall "call 0"] && (game {two with goal := some (.control #[{zone with at_ := ⟨-500,0⟩}] 9)}).issues == [.wall "middle"]
#guard (game {homes with homes := Array.replicate 5 {team := 1}}).issues == [.homeless 2] && (game {homes with homes := #[{team := 1},{team := 2},{team := 2},{team := 2},{team := 2}]}).issues == [.cramped 1] && (game {homes with homes := #[{team := 1}]}).issues.contains (.count "homes" 1 5)
#guard (game {two with teams := #[1,1,3,3],goal := some lines}).issues == [.absent 2] && (game {two with rings := #[⟨1,1,50,1,1⟩,⟨1,1,60,1,1⟩]}).issues == [.grows 1]
def salve : Drop := {name := "salve",keep := 2,slow := 20,heals := true,use := fun p => if p.health < p.most then some {p with health := p.health+10} else none}
#guard {game two with loot := #[(salve,⟨200,200⟩)]}.issues == [.lost "salve"] && {game {two with carries := [salve]} with loot := #[(salve,⟨200,200⟩)]}.issues == []
#guard let split : Site := ({rooms := [box "west" 0 0 400 512,box "east" 600 0 400 512]} : Sectors String).site body id
  {game {two with goal := some (.control #[{zone with name := "east",at_ := ⟨800,256⟩}] 9)} with site := split}.issues == [.cut 1 "east",.cut 2 "east"]

/-! ## The bag -/

-- A hero keeps two of an item and leaves the third one. It uses one in a quiet moment after its time, and a hit stops it.
#guard (salve.take soldier).any (·.count "salve" = 1) && (salve.take (soldier.store "salve" 2)).isNone && ((soldier.store "salve" 2).store "salve" 0).spare.isEmpty
def bagged (rules : Rules := two) : Game := game {rules with kits := #[idle,idle,stone,stone],carries := [salve]}
def hurtOne : World := let g := bagged; change (world g apart) 0 fun m => {m with pack := {m.pack.store "salve" 2 with health := 50}}
#guard let w := run (bagged) 15 hurtOne; hp w 0 = 50 && w.heroes[0]!.using_.isSome && (let u := run (bagged) 20 w; hp u 0 = 60 && u.heroes[0]!.pack.count "salve" ≤ 2) && (let u := run (bagged) 1 (change w 0 ({· with hurtAt := w.now+1})); u.heroes[0]!.using_.isNone && u.heroes[0]!.pack.count "salve" = 2)
-- A hero without the pack for a fight does not follow a shot that it hears.
#guard let near (hunts : Bool) := let g := game {two with kits := #[soldier,idle,stone,stone],hunts := fun _ => hunts}
    let w := world g [⟨100,256⟩,⟨100,400⟩,⟨1900,256⟩,⟨1900,400⟩]
    ((search g 0).run (change (change w 2 ({· with noise := 1})) 0 ({· with pack := soldier}))).1.map (g.site.spotOf ·) |>.any (·.far ⟨1900,256⟩ < 60)
  near true && !near false

/-! ## Whole matches -/

def full (r : Rules) (l : Array Player) (n : Nat) : List Match := sweep n fun s => playCrew (game r).toStage guns {r with starts := apart.toArray,homes := #[{team := 1},{team := 1},{team := 2},{team := 2}],back := some 100} l (.ofSeed s) 4000
def better := {player with react := 2}
def worse : Player := {react := 20,aim := 0.2,dodge := 10,turn := 0.1}
#guard let l := full {two with goal := some (.control #[zone] 600)} #[better,better,worse,worse] 12; 10 ≤ l.countP (·.victor = 1)
#guard let l := full {two with frags := some 6} #[worse,worse,better,better] 12; 10 ≤ l.countP (·.victor = 2) && l.all fun m => m.points[m.victor]! = 6
-- At the end of the time the team with more frags wins.
#guard (full two #[better,better,worse,worse] 6).all fun m => m.ending == .late && m.victor = 1

/-! ## Views on a large level -/

/-- Forty blocks with a house on each: more than 48 edges for each step of a view. -/
def town : Site := ({rooms := (List.range 40).flatMap fun k =>
  let (x,y) : Rat × Rat := (((k%8 : Nat) : Rat)*512,((k/8 : Nat) : Rat)*512)
  let n := toString k
  [box ("w"++n) x y 128 512,box ("e"++n) (x+384) y 128 512,box ("s"++n) (x+128) y 256 128,box ("n"++n) (x+128) (y+384) 256 128,box ("h"++n) (x+144) (y+144) 224 224,box ("d"++n) (x+128) (y+208) 16 96]} : Sectors String).site body id
#guard 48*2 < town.edges.size && Id.run do
  let mut dice := Dice.ofSeed 3
  let mut seen := 0
  for _ in [0:3000] do
    let (x,a) := dice.roll 4096
    let (y,b) := a.roll 2560
    let (u,c) := b.roll 900
    let (v,d) := c.roll 900
    dice := d
    let (p,q) : Spot × Spot := (⟨x.toFloat,y.toFloat⟩,⟨x.toFloat+u.toFloat-450,y.toFloat+v.toFloat-450⟩)
    let f := town.sees p 41 q 0 56 fun _ => false
    if f then seen := seen+1
    if f != town.seesAll p 41 q 0 56 fun _ => false then return false
  return 300 < seen && seen < 2700
-- A search that stops early finds the same costs up to its limit, and a search for one goal finds the same cost.
#guard match town.stand ⟨60,60⟩ with
  | some a =>
    let all := (town.spread a []).1
    let some_ := (town.spread a [] (enough := some 60)).1
    (List.range town.cells.size).all (fun k => all[k]! = some_[k]! || 60 < all[k]!) && (List.range 60).all fun k =>
      let goal := (town.stand ⟨(k%10).toFloat*400+70,(k/10).toFloat*420+60⟩).getD a
      match town.route a goal [] with | some (n,way) => n = all[goal]! && (goal = a || way.back? == some goal) | none => false
  | none => false
#guard town.route 0 1 [] == none

end GamelibTest.SectorsTeams
