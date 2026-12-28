import Gamelib.Simulation.Horde
import Gamelib.Tactic.Brief.Hordes

/-! Five small games for `Horde` with quite different rules, and the parts of the engine at their limits. -/

namespace GamelibTest.Horde
open Gamelib
open Gamelib.Horde

def second : Nat := 20
def px : Nat := 100

/-! ## A run in a garden: weapons fire by themselves, and each level offers upgrades -/

namespace Garden
def seed : Weapon := {name := "seed", every := 14, spread := 90, shot := {damage := 12, speed := 12*px, life := 30, radius := 4*px}}
def bees : Weapon := {name := "bees", every := 50, count := 2, spread := 1800, aim := .random, shot := {damage := 9, speed := 7*px, life := 60, radius := 5*px, motion := .homing 200, pierce := 2}}
def pollen : Weapon := {name := "pollen", every := 40, aim := .fixed 0, shot := {damage := 5, motion := .carried, life := 40, pulse := 10, radius := 60*px, ghost := true}}
def swarm : Weapon := {bees with name := "swarm", every := 30, count := 6, spread := 600}
def upgrades : Array Upgrade := #[
  {name := "bees", family := "weapon", most := 3, apply := fun r k => if r = 1 then k.arm bees else k.tune "bees" fun w => {w with every := w.every*7/10}},
  {name := "pollen", family := "weapon", most := 3, apply := fun r k => if r = 1 then k.arm pollen else k.tune "pollen" fun w => {w with shot := {w.shot with damage := w.shot.damage+4}}},
  {name := "sun", family := "gift", most := 3, apply := fun _ k => {k with might := k.might+25}},
  {name := "rain", family := "gift", most := 3, apply := fun _ k => {k with pace := k.pace+20}},
  -- The last form takes the place of the first one.
  {name := "swarm", needs := [[("bees",3)],[("sun",1),("rain",1)]], apply := fun _ k => (k.drop "bees").arm swarm}]
def ant : Foe := {name := "ant", health := 14, radius := 8*px, speed := 170, touch := 8, drops := [("dew",1000)]}
def wasp : Foe := {name := "wasp", health := 20, radius := 8*px, speed := 200, touch := 10, gait := .charge (120*px) 12 (9*px) 14 15, drops := [("dew",2000),("honey",60)]}
def slug : Foe := {name := "slug", health := 90, radius := 14*px, speed := 90, touch := 14, light := 30, drops := [("dew",3000)], births := some ("ant",3)}
def field : Stage := {
  name := "garden", goal := .survive (75*second), power := fun t => 100+t/12
  spawns := [{foe := "ant", until_ := 75*second, every := 20, count := 3, place := .around (330*px), cap := some 90}, {foe := "wasp", from_ := 20*second, until_ := 75*second, every := 60, count := 2, place := .around (330*px)},
             {foe := "slug", from_ := 35*second, until_ := 75*second, every := 80, count := 2, place := .around (330*px)}, {foe := "ant", from_ := 45*second, until_ := 75*second, every := 15*second, count := 24, place := .ring (300*px)}]}
def game : Horde := {
  foes := #[ant,wasp,slug], pickups := #[{name := "dew", gifts := [.wit 1]},{name := "honey", gifts := [.mend 20]}], upgrades, stages := #[field]
  rules := {levels := fun n => 3+3*n, room := [("weapon",2)], view := (320*px,200*px), leash := some (420*px), pull := 10*px, grab := 10*px}}
def kit : Kit := {health := 80, speed := 280, radius := 7*px, magnet := 45*px, weapons := #[seed]}
end Garden

/-! ## A screen full of patterns: slow steps, bombs, lives and a boss with phases -/

namespace Screen
def second : Nat := 60
def box : Box := {low := (0,0), high := (384*px,448*px)}
def bullet (speed : Nat) (radius : Nat := 4*px) : Shot := {damage := 1, speed, radius, life := 600}
def ray : Weapon := {name := "ray", every := 5, count := 2, spread := 30, aim := .fixed 2700, shot := {damage := 10, speed := 14*px, radius := 5*px, life := 40}}
def bomb : Weapon := {name := "bomb", every := second, hand := .power, stock := some 2, moment := .danger, aim := .fixed 0, acts := [.clear 1000000,.safe second], shot := {damage := 12, pulse := 6, life := 60, radius := 400*px, motion := .carried, ghost := true}}
def kite : Foe := {name := "kite", health := 60, radius := 12*px, touch := 1, gait := .drift (60,180), leaves := some 400, flies := true, weapons := #[{name := "aimed", every := 70, first := 30, count := 3, spread := 200, shot := bullet (2*px)}]}
def moon : Foe := {name := "moon", health := 5200, radius := 24*px, touch := 1, speed := 150, gait := .path #[(192*px,90*px),(120*px,110*px),(264*px,110*px)], flies := true, light := 0
                   weapons := #[{name := "ring", every := 60, first := 90, count := 20, spread := 180, spin := 90, aim := .fixed 0, shot := bullet 190}]
                   phases := [{below := 60, gait := .path #[(192*px,110*px)], speed := 200, safe := 60, weapons := #[{name := "spiral", every := 8, first := 70, count := 5, spread := 720, spin := 97, aim := .fixed 0, shot := bullet 170}]},
                              {below := 25, gait := .still, speed := 0, safe := 60, weapons := #[{name := "rain", every := 9, first := 70, count := 4, spread := 300, jitter := 200, aim := .fixed 900, shot := {bullet 100 with accel := 2}}, {name := "fan", every := 90, first := 70, count := 5, spread := 150, shot := bullet 230}]}]}
def stage : Stage := {
  name := "sky", arena := some box, starts := #[(192*px,380*px)], goal := .slay "moon", late := 120*second
  spawns := [{foe := "kite", from_ := 30, until_ := 420, every := 130, count := 3, place := .at_ (40*px,-20*px) (70*px,-20*px)}, {foe := "moon", from_ := 700, place := .at_ (192*px,-40*px)}]}
def game : Horde := {foes := #[kite,moon], stages := #[stage], rules := {graze := (14*px,1), fresh := [.safe 120,.clear 1000000]}}
def kit : Kit := {health := 1, speed := 420, focus := 45, radius := 250, lives := 2, weapons := #[ray,bomb], fuel := 1000}
def style : Style := {focus := true, home := some (192*px,370*px), shy := 0}
end Screen

/-! ## Rooms with walls: an aimed bow, a dash with safe time and one reward after each room -/

namespace Rooms
def bow : Weapon := {name := "bow", every := 9, hand := .held, aim := .hand, shot := {damage := 14, speed := 13*px, radius := 4*px, life := 40, bounce := 0}}
def dash : Weapon := {name := "dash", every := 24, count := 0, hand := .power, moment := .danger, acts := [.dash (11*px) 6,.safe 8]}
def box (w h : Int) : Box := {low := (0,0), high := (w*px,h*px)}
def block (x y w h : Int) : Box := {low := (x*px,y*px), high := ((x+w)*px,(y+h)*px)}
def bat : Foe := {name := "bat", health := 30, radius := 8*px, speed := 240, touch := 10, flies := true}
def ogre : Foe := {name := "ogre", health := 130, radius := 16*px, speed := 130, touch := 15, light := 20, gait := .charge (110*px) 14 (9*px) 12 24}
def imp : Foe := {name := "imp", health := 45, radius := 9*px, speed := 160, touch := 6, gait := .keep (150*px), weapons := #[{name := "spark", every := 45, first := 20, count := 3, spread := 150, shot := {damage := 10, speed := 550, radius := 5*px, life := 80, bounce := 1}}]}
def king : Foe := {name := "king", health := 1200, radius := 26*px, speed := 120, touch := 18, light := 0, weapons := #[{name := "crown", every := 50, first := 30, count := 12, spread := 300, spin := 150, aim := .fixed 0, shot := {damage := 12, speed := 450, radius := 6*px, life := 90}}]
                   phases := [{below := 45, gait := .charge (160*px) 12 (12*px) 14 20, speed := 170, weapons := #[{name := "stomp", every := 60, first := 20, drops := true, shot := {life := 16, blast := 45*px, blastDamage := 14}}]}]}
def upgrades : Array Upgrade := #[
  {name := "split arrow", most := 2, apply := fun _ k => k.tune "bow" fun w => {w with count := w.count+1, spread := 110}}, {name := "long arrow", most := 2, apply := fun _ k => k.tune "bow" fun w => {w with shot := {w.shot with pierce := w.shot.pierce+1, damage := w.shot.damage+3}}},
  {name := "ricochet", apply := fun _ k => k.tune "bow" fun w => {w with shot := {w.shot with chain := 2, leap := 120*px}}}, {name := "blink", apply := fun _ k => k.tune "dash" fun w => {w with every := w.every/2}},
  {name := "heart", most := 3, apply := fun _ k => {k with health := k.health+30}}, {name := "blood", most := 2, apply := fun _ k => {k with leech := k.leech+15}}]
def room (name : String) (spawns : List Spawn) (walls : Array Box := #[]) : Stage := {name, arena := some (box 480 320), walls, starts := #[(60*px,160*px),(60*px,200*px)], spawns, goal := .clear, offers := 1, late := 120*second}
def pillars : Array Box := #[block 150 80 40 40,block 150 200 40 40,block 290 80 40 40,block 290 200 40 40]
def stages : Array Stage := #[
  room "gate" [{foe := "bat", count := 4, place := .inside (150*px)}, {foe := "bat", from_ := 60, count := 4, place := .inside (120*px)}],
  room "hall" [{foe := "imp", count := 3, place := .inside (200*px)}, {foe := "ogre", from_ := 40, count := 2, place := .inside (180*px)}] pillars,
  room "nest" [{foe := "bat", until_ := 120, every := 30, count := 3, place := .inside (140*px)}, {foe := "imp", from_ := 60, count := 3, place := .inside (180*px)}, {foe := "ogre", from_ := 100, count := 2, place := .inside (180*px)}] pillars,
  {room "throne" [{foe := "king", place := .at_ (400*px,160*px)}, {foe := "bat", from_ := 150, until_ := 900, every := 150, count := 3, place := .inside (140*px), cap := some 6}] #[block 210 130 60 60] with goal := .slay "king"}]
def game : Horde := {foes := #[bat,ogre,imp,king], upgrades, stages, rules := {offer := 3}}
def kit : Kit := {health := 100, speed := 340, radius := 7*px, mercy := 12, weapons := #[bow,dash]}
def style : Style := {near := 220*px, shy := 60}
end Rooms

/-! ## A hunt for gear: skills with a price, elements that work together and items that change the build -/

namespace Hunt
def frost : Condition := {name := "frost", ticks := 40, most := 3, speed := 80}
def blaze : Condition := {name := "blaze", ticks := 40, pulse := -2, every := 5}
def strike : Weapon := {name := "strike", marks := ["steel"], every := 12, range := 48*px, shot := {damage := 14, motion := .carried, life := 1, pulse := 1, radius := 48*px, arc := 1200, kind := "steel"}}
def nova : Weapon := {name := "nova", marks := ["cold"], every := 60, cost := 20, hand := .power, moment := .crowd 3 (80*px), aim := .fixed 0, shot := {damage := 20, motion := .carried, life := 1, pulse := 1, radius := 90*px, kind := "cold", status := some frost}}
def bolt : Weapon := {name := "fire bolt", marks := ["fire"], every := 24, cost := 8, hand := .power, moment := .target (200*px), shot := {damage := 30, speed := 9*px, radius := 6*px, life := 40, blast := 30*px, blastDamage := 12, kind := "fire", status := some blaze}}
def wolf : Foe := {name := "wolf", health := 60, radius := 9*px, speed := 230, touch := 9, drops := [("chest",60),("flask",60)]}
def shade : Foe := {name := "shade", health := 90, radius := 10*px, speed := 150, gait := .keep (140*px), taken := [("steel",50),("fire",150)], drops := [("chest",120),("vial",150)], weapons := #[{name := "dart", every := 50, first := 20, shot := {damage := 8, speed := 6*px, radius := 5*px, life := 50}}]}
def warden : Foe := {name := "warden", health := 1100, radius := 22*px, speed := 170, touch := 22, light := 0, armor := 4, drops := [("chest",3000)], weapons := #[{name := "slam", every := 70, first := 30, drops := true, shot := {life := 18, blast := 50*px, blastDamage := 18}}]}
def swords : Array Base := #[{name := "sword", slot := "hand", weight := 3, rolls := 2, apply := fun k => k.tune "strike" fun w => {w with shot := {w.shot with damage := w.shot.damage+6}}}, {name := "staff", slot := "hand", weight := 3, rolls := 2, apply := fun k => {k with fuel := k.fuel+30, boosts := ("fire",40) :: ("cold",40) :: k.boosts}},
                             {name := "coat", slot := "body", weight := 4, rolls := 2, apply := fun k => {k with armor := k.armor+3}}]
def affixes : Array Affix := #[
  {name := "health", weight := 3, low := 10, high := 40, slots := ["body"], apply := fun n k => {k with health := k.health+n}}, {name := "might", weight := 3, low := 5, high := 30, apply := fun n k => {k with might := k.might+n}},
  {name := "pace", weight := 2, low := 5, high := 25, slots := ["hand"], apply := fun n k => {k with pace := k.pace+n}}, {name := "of embers", low := 1, high := 1, slots := ["hand"], apply := fun _ k => k.tune "strike" fun w => {w with shot := {w.shot with status := some blaze}}},
  {name := "of the storm", low := 1, high := 1, slots := ["hand"], apply := fun _ k => k.tune "fire bolt" fun w => {w with count := w.count+2, spread := 200}}]
def camp (name : String) (n : Nat) : Stage := {
  name, arena := some {low := (0,0), high := (700*px,500*px)}, starts := #[(100*px,250*px)], goal := .clear, late := 180*second, power := fun _ => 70+30*n, rage := fun _ => 85+15*n
  spawns := [{foe := "wolf", until_ := 200, every := 50, count := 4, place := .inside (220*px)}, {foe := "shade", from_ := 80, until_ := 240, every := 80, count := 2, place := .inside (220*px)}]}
def game : Horde := {
  foes := #[wolf,shade,warden], pickups := #[{name := "chest", gifts := [.item,.gold 5]},{name := "flask", gifts := [.mend 30]},{name := "vial", gifts := [.fuel 25]}], bases := swords, affixes
  stages := #[camp "ford" 1,camp "mill" 2,camp "keep" 3,{camp "tower" 3 with spawns := [{foe := "warden", place := .at_ (550*px,250*px)},{foe := "wolf", from_ := 100, until_ := 600, every := 100, count := 3, place := .inside (200*px), cap := some 6}], goal := .slay "warden"}]
  -- Fire does twice its damage to a body with frost.
  rules := {pull := 10*px, grab := 12*px, harm := fun h => let n := h.damage*h.foe.takes h.kind/100*(if h.kind == "fire" && h.statuses.any (·.status.name == "frost") then 2 else 1); if h.damage = 0 then 0 else max 1 (n-h.foe.armor)}}
def kit : Kit := {health := 120, speed := 310, radius := 8*px, magnet := 40*px, fuel := 60, refuel := 5, mercy := 12, weapons := #[strike,nova,bolt]}
def style : Style := {near := 40*px, shy := 30, eager := 160}
end Hunt

/-! ## Two heroes in the rooms: more health for the enemies, and help for a hero who lies on the ground -/

namespace Pair
def game : Horde := {Rooms.game with rules := {Rooms.game.rules with party := 60, raise := some (30*px,40)}}
end Pair


/-! ## The parts at their limits -/

/-- A body that stands and does nothing. -/
def post : Foe := {name := "post", health := 1000, radius := 500, gait := .still}
def yard (places : List Point) : Stage := {name := "yard", spawns := places.map fun p => {foe := "post", place := .at_ p}, goal := .survive 100000}
def lab (places : List Point) (foe : Foe := post) (rules : Rules := {crowds := false}) : Horde := {foes := #[{foe with name := "post"}], stages := #[yard places], rules}
def walker (w : List Weapon) : Kit := {health := 100, speed := 300, radius := 500, weapons := w.toArray}
def once (shot : Shot) (aim : Aim := .fixed 0) (count spread : Nat := 1) : Weapon := {name := "test", every := 100000, aim, count, spread, shot}
def bullet : Shot := {damage := 10, speed := 1000, life := 30}
/-- The world after `n` ticks with the same orders. -/
def after (g : Horde) (k : Kit) (n : Nat) (o : Order := {}) : World := n.fold (init := begin_ g #[k] (.ofSeed 1)) fun _ _ w => step g w #[o]
def lost (w : World) : List Nat := w.foes.toList.map fun e => e.full-e.health
def row : List Point := [(2000,0),(4000,0),(6000,0)]
def hits (s : Shot) (places : List Point := row) (n : Nat := 40) (aim : Aim := .fixed 0) (count spread : Nat := 1) (foe : Foe := post) : List Nat := lost (after (lab places foe) (walker [once s aim count spread]) n)

-- Whole numbers of a turn. Every tenth degree gives the angle back with an error of at most one part.
#guard sin 900 = 10000 && sin 300 = 5000 && cos 1800 = -10000 && sin (-900) = -10000
#guard (List.range 3600).all fun a => (swing a (angle (cos a) (sin a))).natAbs ≤ 1
#guard angle 0 0 = 0 && angle 0 (-5) = 2700 && swing 3500 100 = 200 && swing 0 1800 = -1800 && veer 0 1000 300 = 300 && veer 100 3500 50 = 50
#guard root 0 = 0 && root 99 = 9 && root 100 = 10 && scaled 0 0 50 = (0,0) && scaled 30 40 100 = (60,80)
-- A line passes a disk: at its middle, at its end, and one unit too far away.
#guard touches 500 100 1000 0 100 && !touches 500 101 1000 0 100 && touches 1100 0 1000 0 100 && !touches 1101 0 1000 0 100

-- Statuses add up to their limit, start their time again and end.
def slow : Condition := {name := "slow", ticks := 3, most := 2, speed := 50}
#guard (Condition.add (Condition.add (Condition.add [] slow ()) slow ()) slow ()).map (·.stacks) == [2]
#guard Condition.over (Condition.add (Condition.add [] slow ()) slow ()) (·.speed) 100 = 25
#guard Condition.next (Condition.next (Condition.next (Condition.add [] slow ()))) == []

-- A bullet hits one body, passes one with `pierce`, and jumps with `chain` only as far as it can leap.
#guard hits bullet == [10,0,0]
#guard hits {bullet with pierce := 1} == [10,10,0]
#guard hits {bullet with chain := 2, leap := 2500} == [10,10,10] && hits {bullet with chain := 2, leap := 1500} == [10,0,0]
-- A fast shot cannot jump over a body.
#guard hits {bullet with speed := 7000} [(3500,0)] == [10]
-- An aura hits each fifth tick and reaches the edge of a body. A blade has an angle. A beam ends.
#guard hits {damage := 10, motion := .carried, life := 10, pulse := 5, radius := 3500} == [20,20,0]
#guard hits {damage := 10, motion := .carried, life := 1, pulse := 1, radius := 3000, arc := 900} [(2000,0),(-2000,0),(0,2000),(1500,1400)] == [10,0,0,10]
#guard hits {damage := 10, life := 1, pulse := 1, length := 4000} [(2000,0),(4500,0),(4501,0),(2000,501)] == [10,10,0,0]
-- A mine waits, and its blast reaches all bodies near it.
#guard hits {damage := 10, life := 9, arms := 10, radius := 5000, pulse := 1} == [0,0,0]
#guard hits {life := 3, blast := 2500, blastDamage := 7} [(3000,0),(0,-3000),(3001,0)] == [7,7,0]
-- The end of a shot makes new shots.
#guard hits {speed := 1000, life := 2, splits := some {count := 3, spread := 900, shard := {damage := 5, speed := 1000, life := 5}}} [(2000,3000),(2000,-3000),(6000,0),(-2000,0)] == [5,5,5,0]
-- A homing shot turns around. An orbit passes on both sides. A blade that comes back hits each body once.
#guard hits {bullet with motion := .homing 300} [(6000,0)] 60 (.fixed 1800) == [10] && hits bullet [(6000,0)] 60 (.fixed 1800) == [0]
#guard hits {damage := 3, motion := .orbit 2000 450, life := 8, radius := 100} [(0,2000),(-2000,0)] 20 == [3,0] && hits {damage := 3, motion := .orbit 2000 450, life := 8, radius := 100, pierce := 1} [(0,2000),(-2000,0)] 20 == [3,3]
#guard hits {bullet with motion := .returns, pierce := 9, life := 10} == [10,10,0]
-- A ring of four shots has its middle between two of them. A fan of three has one shot in its middle.
#guard hits bullet [(2000,2000),(-2000,2000),(-2000,-2000),(2000,-2000)] 20 (.fixed 0) 4 900 == [10,10,10,10] && hits bullet [(3000,0),(0,3000),(-3000,0),(0,-3000)] 20 (.fixed 0) 3 900 == [10,10,0,10]
#guard {walker [] with more := 1}.shots (once bullet (count := 4) (spread := 900)) = 5 && {walker [] with more := 1}.shots (once bullet (spread := 0)) = 1
-- Armor leaves one point of damage. A kind of damage can count half.
#guard hits bullet [(2000,0)] (foe := {post with armor := 4}) == [6] && hits bullet [(2000,0)] (foe := {post with armor := 99}) == [1]
#guard hits {bullet with kind := "fire"} [(2000,0)] (foe := {post with taken := [("fire",50)]}) == [5]
-- A burn: 3 points for each of its two stacks and each fifth tick. The report counts it for the weapon.
def burn : Condition := {name := "burn", ticks := 10, most := 2, pulse := -3, every := 5}
def burned : World := after (lab [(2000,0)]) (walker [once {bullet with status := some burn} (.fixed 0) 2 0]) 30
#guard lost burned == [20+2*2*3] && burned.heroes[0]!.dealt == #[32]
-- A push moves a light body and not a heavy one.
#guard (after (lab [(2000,0)]) (walker [once {bullet with shove := 800}]) 20).foes[0]!.x > 2300 && (after (lab [(2000,0)] {post with light := 0}) (walker [once {bullet with shove := 800}]) 20).foes[0]!.x = 2000

/-! ### Heroes -/

def gun (s : Shot) : Weapon := {name := "gun", every := 30, shot := s}
def dart : Shot := {damage := 30, speed := 1000, life := 20}
def hurt (k : Kit) (n : Nat) (o : Order := {}) (g : Horde := lab [(3000,0)] {post with weapons := #[gun dart]}) : World := after g k n o
def health (w : World) : Nat := w.heroes[0]!.health
#guard health (hurt (walker []) 10) = 70 && health (hurt {walker [] with armor := 12} 10) = 82 && health (hurt {walker [] with armor := 90} 10) = 99
#guard (hurt (walker []) 125).over == some .dead && (hurt (walker []) 125).heroes[0]!.taken == #[100]
-- With a second life the hero gets all health and bombs back.
def bomb : Weapon := {name := "bomb", every := 10, count := 0, hand := .power, stock := some 1, acts := [.clear 1000000,.safe 40]}
#guard let w := hurt {walker [bomb] with lives := 1} 170 {cast := some 0}; w.over == none && w.heroes[0]!.uses == #[2] && w.heroes[0]!.falls.length = 1
#guard let w := hurt {walker [bomb] with lives := 1} 70 {cast := some 0}; w.heroes[0]!.uses == #[1]
-- A power needs its fuel and its rest.
def spell : Weapon := {name := "spell", every := 10, count := 0, cost := 5, hand := .power, acts := [.gain {name := "rage", ticks := 5, deals := 200}]}
#guard (after (lab []) {walker [spell] with fuel := 12} 50 {cast := some 0}).heroes[0]!.uses == #[2] && (after (lab []) {walker [spell] with fuel := 4} 50 {cast := some 0}).heroes[0]!.uses == #[0]
#guard (after (lab []) {walker [spell] with fuel := 500} 50 {cast := some 0}).heroes[0]!.uses == #[5]
-- A dash is faster than a walk, and slow steps are slower.
def dash : Weapon := {name := "dash", every := 100, count := 0, hand := .power, acts := [.dash 1000 5]}
def place (w : World) : Point := w.heroes[0]!.at_
#guard place (after (lab []) (walker [dash]) 10 {go := some 900}) == (0,3000) && place (after (lab []) (walker [dash]) 10 {go := some 900, slow := true}) == (0,1500)
#guard (place (after (lab []) (walker [dash]) 10 {go := some 900, cast := some 0})).2 > 6000
-- Walls stop a body and a shot. A shot with `bounce` comes back, and a ghost passes.
def cell : Stage := {yard [(5000,0)] with arena := some {low := (-4000,-4000), high := (8000,4000)}, walls := #[{low := (2000,-2000), high := (3000,2000)}]}
def indoors : Horde := {lab [] with stages := #[cell]}
#guard (place (after indoors (walker []) 60 {go := some 1800})).1 = -3500 && cell.free 1500 0 500 && !cell.free 1501 0 500
#guard !cell.sees (0,0) (5000,0) && cell.sees (0,3000) (5000,3000) && !{cell with walls := #[]}.walls.any (·.holds 0 0 0)
#guard lost (after indoors (walker [once bullet]) 30) == [0] && lost (after indoors (walker [once {bullet with ghost := true}]) 30) == [10]
#guard let g := {lab [] with stages := #[{yard [(3000,0)] with arena := cell.arena}]}; lost (after g (walker [once bullet (.fixed 1800)]) 30) == [0] && lost (after g (walker [once {bullet with bounce := 1} (.fixed 1800)]) 30) == [10]

/-! ### Enemies, pickups and stages -/

-- A rush: walk, warn, rush and rest.
def bull : Foe := {post with gait := .charge 3000 5 1000 4 6, speed := 100}
#guard ((List.range 20).map fun n => (after (lab [(3200,0)] bull) (walker []) (n+1)).foes[0]!.mood).eraseDups == [0,1,2,3]
-- A boss changes its form, is safe for some time and takes its shots away.
def boss : Foe := {post with health := 100, weapons := #[gun {dart with speed := 10, life := 90}], phases := [{below := 50, gait := .still, speed := 0, weapons := #[], safe := 5}]}
#guard let w := after (lab [(3000,0)] boss) (walker [{gun bullet with every := 5}]) 40; w.foes[0]!.phase = 1 && w.balls.isEmpty && 0 < w.foes[0]!.health
#guard let w := after (lab [(3000,0)] boss) (walker []) 60; w.foes[0]!.phase = 0 && w.balls.size = 2
-- The dead drop pickups and leave children. A level opens an offer.
def egg : Horde := {foes := #[{post with health := 10, drops := [("coin",2000)], births := some ("chick",3)},{post with name := "chick"}], pickups := #[{name := "coin", gifts := [.gold 2,.wit 5]}], stages := #[yard [(2000,0)]], rules := {levels := fun _ => 10, crowds := false}}
#guard let w := after egg {walker [once bullet] with magnet := 9000} 30; w.foes.size = 3 && w.slain == #[1,0] && w.heroes[0]!.gold = 4 && w.heroes[0]!.level = 2 && w.heroes[0]!.owed = 1
#guard let w := after egg (walker [once bullet]) 30; w.loot.size = 2 && w.heroes[0]!.gold = 0
-- The schedule: groups at tick 0, 10 and 20, at most `cap` of one kind, and at most `most` in all.
def crowd (cap : Option Nat) (most : Nat := 400) : Nat := (after {lab [] with stages := #[{yard [] with spawns := [{foe := "post", until_ := 25, every := 10, count := 4, place := .ring 9000, cap}]}], rules := {most}} (walker []) 40).foes.size
#guard crowd none = 12 && crowd (some 5) = 8 && crowd none 6 = 6 && ({foe := "post", until_ := 25, every := 10} : Spawn).groups = 3
-- Each goal, one tick too short and right.
def goal (goal : Goal) (n : Nat) (late : Nat := 1000) : Option End := (after {lab [] {post with health := 10} with stages := #[{yard [(2000,0)] with goal, late}]} (walker [once bullet]) n).over
#guard goal (.survive 20) 19 == none && goal (.survive 20) 20 == some .won && goal .clear 20 == some .won && goal (.slay "post") 20 == some .won && goal (.slay "other") 60 50 == some .late
-- `twist` can change the world after each tick.
#guard (after {lab [] with rules := {twist := some fun w => {w with notes := #[(w.notes.getD 0 0)+1]}}} (walker []) 7).notes == #[7]
-- Two heroes: more health for the enemies, and help for the one who lies on the ground.
def two (raise : Option (Nat × Nat)) : World := (60 : Nat).fold (init := let w := begin_ (lab [(9000,0)]) #[walker [],walker []] (.ofSeed 1); {w with heroes := w.heroes.modify 1 ({· with health := 0})}) fun _ _ w => step (lab [(9000,0)] (rules := {raise, party := 50})) w #[{},{}]
#guard 0 < (two (some (3000,20))).heroes[1]!.health && (two none).heroes[1]!.health = 0 && (two none).foes[0]!.full = 1500

/-! ### Upgrades and gear -/

def grown (names : List String) : Hero := names.foldl (fun h n => h.take Garden.game 0 ((Garden.upgrades.findIdx? (·.name == n)).getD 99)) (Hero.start Garden.game Garden.kit (0,0))
def offered (names : List String) (n : String) : Bool := Garden.upgrades.any fun u => u.name == n && u.open_ Garden.game (grown names)
#guard offered [] "bees" && !offered ["bees","bees","bees"] "bees" && !offered ["bees","bees","bees"] "swarm" && offered ["bees","bees","bees","rain"] "swarm" && !offered ["bees","bees","rain"] "swarm"
#guard (grown ["bees","bees","bees","rain","swarm"]).kit.weapons.toList.map (·.name) == ["seed","swarm"] && (grown ["sun","sun"]).kit.might = 150
#guard (draw Garden.game (grown []) (.ofSeed 3)).1.size = 3 && (draw Garden.game (grown []) (.ofSeed 3)).1.toList.eraseDups.length = 3
-- `closes` shuts another upgrade, and the room of a family is full with two weapons.
def forked : Horde := {Garden.game with upgrades := #[{name := "a", family := "weapon", closes := ["b"], apply := fun _ k => {k with might := 120}},{name := "b", family := "weapon", apply := fun _ k => {k with might := 90}},{name := "c", family := "weapon", apply := fun _ k => {k with might := 80}},{name := "d", family := "weapon", apply := fun _ k => {k with might := 70}}]}
#guard let h := (Hero.start forked Garden.kit (0,0)).take forked 0 0; !(forked.upgrades[1]!).open_ forked h && (forked.upgrades[2]!).open_ forked h && !(forked.upgrades[3]!).open_ forked (h.take forked 0 2)
-- An item changes the kit, and a second one for the same slot takes its place.
def worn (l : List Item) : Kit := (l.foldl (fun h i => h.wear Hunt.game 0 i) (Hero.start Hunt.game Hunt.kit (0,0))).kit
#guard (worn [{base := 2, rolls := [(0,25)]}]).health = 145 && (worn [{base := 2, rolls := [(0,25)]},{base := 2, rolls := [(1,10)]}]).health = 120 && (worn [{base := 1}]).fuel = 90
-- Forged items keep the rules: affixes of the slot, each once, with values in their limits.
#guard (List.range 300).all fun s => match (forge Hunt.game (.ofSeed s)).1 with
  | none => false
  | some i => (i.rolls.map (·.1)).Nodup && i.rolls.length ≤ 2 && i.rolls.all fun (a,v) => let a := Hunt.affixes[a]!; a.low ≤ v && v ≤ a.high && (a.slots.isEmpty || a.slots.contains Hunt.swords[i.base]!.slot)
-- Fire does twice its damage to a body with frost.
#guard let f := fun l => Hunt.game.rules.harm {damage := 10, kind := "fire", foe := Hunt.wolf, statuses := l, percent := 100}; f [] = 10 && f (Condition.add [] Hunt.frost {}) = 20

/-! ### What a player sees -/

def scene (n : Nat) (view : Nat × Nat := (100000,100000)) : World := after (lab [(3000,0)] {post with weapons := #[{gun {dart with speed := 10} with first := 5}]} {view}) (walker []) n
def seen (n late : Nat) (view : Nat × Nat := (100000,100000)) : Nat × Nat := let v := look (lab [] post {view}) (scene n view) 0 late; (v.foes.size,v.shots.size)
#guard seen 8 0 == (1,1) && seen 8 4 == (1,0) && seen 12 4 == (1,1) && seen 2 4 == (0,0) && seen 8 0 (2000,2000) == (0,0)

/-! ### Mistakes in the data -/

def sound : Horde := {foes := #[post], stages := #[yard [(5000,0)]]}
def has (i : Issue) (g : Horde) (k : Kit := walker [gun bullet]) : Bool := (issues g [k]).contains i
#guard issues sound [walker [gun bullet]] == []
#guard has (.repeated "post") {sound with foes := #[post,post]} && has (.unknown "yard" "ghost") {sound with stages := #[{yard [] with spawns := [{foe := "ghost"}]}]} && has .noStage {sound with stages := #[]}
#guard has (.invalid "post") {sound with foes := #[{post with health := 0}]} && has (.invalid "gun") sound (walker [{gun bullet with every := 0}]) && has (.unused "owl") {sound with foes := #[post,{post with name := "owl"}]}
#guard has (.unreachable "u") {sound with upgrades := #[{name := "u", needs := [[("v",2)]], apply := fun _ k => {k with might := 1}},{name := "v", apply := fun _ k => {k with might := 2}}]}
#guard has (.idle "u") {sound with upgrades := #[{name := "u", apply := fun _ k => k}]} && has (.harmless "hero" "gun") sound (walker [gun {speed := 100}])
#guard has (.short "hero" "gun") sound (walker [{gun bullet with range := 40000}]) && !has (.short "hero" "gun") sound (walker [{gun bullet with range := 30000}])
#guard has (.costly "spell") sound (walker [spell]) && has (.sudden "post" "slap") {sound with foes := #[{post with weapons := #[{name := "slap", every := 9, shot := {damage := 1, radius := 900}}]}]}
#guard has (.endless "yard") {sound with stages := #[{yard [(5000,0)] with late := 10}]} && has (.endless "yard") {sound with stages := #[{yard [(5000,0)] with goal := .slay "owl"}]}
#guard has (.breeds "post") {sound with foes := #[{post with births := some ("post",1)}]} && has (.blocked "yard" "start") {sound with stages := #[{yard [(5000,0)] with walls := #[{low := (-100,-100), high := (100,100)}]}]}
#guard route? Garden.game Garden.kit "swarm" == some [("bees",1),("bees",2),("bees",3),("sun",1),("swarm",1)]

/-! ### Ways around walls -/

/-- A pocket with its opening away from the hero. The enemy stands inside. -/
def pocket (paths : Option Nat := some 1600) (closed : Bool := false) : Stage := {
  name := "pocket", arena := some (Rooms.box 480 320), paths, starts := #[(60*px,160*px)], goal := .clear, late := 120*second, spawns := [{foe := "post", place := .at_ (280*px,160*px)}]
  walls := #[Rooms.block 200 60 20 200,Rooms.block 200 60 140 20,Rooms.block 200 240 140 20] ++ if closed then #[Rooms.block 320 60 20 200] else #[]}
def runner : Foe := {post with health := 60, radius := 9*px, speed := 200, touch := 10, gait := .chase}
def hide (stage : Stage) (foe : Foe := runner) : Horde := {foes := #[{foe with name := "post"}], stages := #[stage]}
/-- The enemy hurts a hero who stands still for this number of ticks. -/
def arrives (g : Horde) (n : Nat := 600) : Bool := health (after g {walker [] with radius := 7*px} n) < 100
#guard !arrives (hide (pocket none)) && arrives (hide (pocket))
-- The other gaits find the way too: one that keeps its distance shoots, and one that rushes warns only in a clear line.
#guard !arrives (hide (pocket none) {runner with gait := .charge (150*px) 10 800 10 10}) && arrives (hide (pocket) {runner with gait := .charge (150*px) 10 800 10 10})
#guard arrives (hide (pocket) {runner with gait := .keep (100*px), touch := 0, weapons := #[gun {dart with life := 90}]}) && !arrives (hide (pocket none) {runner with gait := .keep (100*px), touch := 0, weapons := #[gun {dart with life := 90}]})
-- A maze with three turns.
def bends (paths : Option Nat := some 1600) (gap : Int := 40) : Stage := {pocket paths with walls := #[Rooms.block 120 0 20 (320-gap),Rooms.block 220 gap 20 (320-gap),Rooms.block 320 0 20 (320-gap)], spawns := [{foe := "post", place := .at_ (440*px,60*px)}]}
#guard !arrives (hide (bends none)) 900 && arrives (hide (bends)) 900
-- The radius counts: a gap of 40 is too narrow for a body with the radius 21. A body that flies needs no way.
#guard !arrives (hide (bends) {runner with radius := 21*px}) 900 && arrives (hide (bends (gap := 60)) {runner with radius := 21*px}) 900 && arrives (hide (bends none) {runner with flies := true}) 900
-- Nobody reaches a hero behind a closed wall, and the check of the data says so.
#guard !arrives (hide (pocket (closed := true))) && (after (hide (pocket (closed := true))) (walker []) 600).over == none
#guard has (.stranded "pocket" "post") (hide (pocket (closed := true))) && !has (.stranded "pocket" "post") (hide (pocket)) && has (.invalid "yard") {sound with stages := #[{yard [(5000,0)] with paths := some 100}]}
-- The flood runs again only when the hero has another square, and an open stage has no map.
def way0 (p : Point) (old : Way) : Way := old.follow (pocket).toFlatGround [(p,700)]
#guard ((FlatGround.Maze.build (pocket).toFlatGround 1600 900).map fun m =>
  let a := way0 (6000,16000) {maze := m}
  (way0 (6100,16000) {a with steps := .pure #[7]}).steps.get == #[7] && (way0 (9000,16000) {a with steps := .pure #[7]}).steps.get.size = m.open_.size) == some true
#guard (begin_ (hide (pocket none)) #[walker []] (.ofSeed 1)).maps.isEmpty && (FlatGround.Maze.build {(pocket).toFlatGround with arena := none} 1600 900).isNone
-- A computer player goes around the walls to an enemy that waits in the pocket or behind the maze.
def hunts (s : Stage) (n : Nat := 6) : Nat := (sample (hide s {runner with gait := .still}) #[{kit := Rooms.kit, player := pilot (.practiced 20) {near := 60*px, shy := 0}}] n).countP (·.won)
#guard hunts (pocket none) = 0 && hunts (pocket) = 6 && hunts (bends none) = 0 && hunts (bends) = 6

/-- Twelve walls by chance. -/
def scrambled (seed : Nat) (paths : Option Nat := some 1600) : Stage := Id.run do
  let mut d : Lab.Dice := .ofSeed seed
  let mut l := #[]
  for _ in [0:12] do
    let (x,d1) := d.roll 40
    let (y,d2) := d1.roll 26
    let (k,d3) := d2.roll 2
    let (n,d4) := d3.roll 8
    d := d4
    let b := if k = 0 then Rooms.block (10*x) (10*y) 20 (60+10*n) else Rooms.block (10*x) (10*y) (60+10*n) 20
    l := l.push b
  return {pocket paths with walls := l, spawns := [{foe := "post", place := .at_ (440*px,160*px)}]}
/-- The hero and the enemy stand in the open. -/
def fair (s : Stage) (r : Nat) : Bool := s.free 6000 16000 r && s.free 44000 16000 r
/-- The flood joins both of them. -/
def linked (s : Stage) (r : Nat) : Bool := ((FlatGround.Maze.build s.toFlatGround 1600 r).map fun m => let l := m.flood (m.around s.toFlatGround (6000,16000) (r+700)); (m.around s.toFlatGround (44000,16000) r).any fun c => l[c]! != 0) == some true
-- In 60 layouts by chance, each enemy with a way arrives, and each computer player with a way finds its target. Without the maps, many of them stay behind a wall.
def layouts : List Nat := (List.range 60).filter fun k => fair (scrambled k) 900 && linked (scrambled k) 900
#guard 20 ≤ layouts.length && layouts.all (fun k => arrives (hide (scrambled k) runner) 900) && layouts.countP (fun k => arrives (hide (scrambled k none) runner) 900) < layouts.length/2
#guard layouts.all (fun k => hunts (scrambled k) 1 = 1) && layouts.countP (fun k => hunts (scrambled k none) 1 = 1) < layouts.length/2
-- Five layouts of 1761 with a way once held a player for ever before a narrow gap: it walked past the place before the gap, or it feared the wall behind this place.
#guard [1277,1543,2404,2574,2616].all fun k => hunts (scrambled k) 1 = 1
-- A walk ends at its place, and without one it goes on.
#guard place (after (lab []) (walker [dash]) 10 {go := some 900, stop := some (0,1000)}) == (0,1000) && place (after (lab []) (walker [dash]) 10 {go := some 900}) == (0,3000)

/-! ## Can a hero pass a pattern at all? -/

def round (n every r v : Nat) (spin : Int := 0) : Weapon := {name := "ring", every, count := n, spread := 3600/n, spin, aim := .fixed 900, shot := {damage := 1, radius := r, speed := v, life := 1000}}
def pattern (w : List Weapon) (ticks : Nat := 160) (box : Box := {low := (0,0), high := (20000,24000)}) : Pattern := {nozzles := [{weapons := w, at_ := fun _ => (10000,6000)}], arena := box, ticks, radius := 250, speed := 400}
def start : Point := (10000,20000)
#guard ((pattern [round 24 30 400 250]).dodge 800 4 start).passes
-- Shots without a gap: nobody passes. A search on a coarse lattice does not know the answer.
def sealed_ : Pattern := {pattern [round 120 200 400 250] with arena := {low := (6000,2000), high := (14000,10000)}}
#guard (sealed_.dodge 200 4).shuts && sealed_.dodge 1600 4 == .unknown
-- The searches agree with the engine of a game: a computed way through the rings keeps the hero without a hit.
def rings : Horde := {foes := #[{post with name := "post", health := 100000, touch := 0, weapons := #[round 24 30 400 250]}], stages := #[{yard [(10000,6000)] with starts := #[start], arena := some {low := (0,0), high := (20000,24000)}}], rules := {crowds := false}}
def replay (path : Array Point) : World := path.foldl (init := begin_ rings #[{walker [] with speed := 400, radius := 250}] (.ofSeed 1)) fun w p => step rings {w with heroes := w.heroes.modify 0 ({· with x := p.1, y := p.2})} #[{}]
#guard match (pattern [round 24 30 400 250]).dodge 800 4 start with | .path l _ => l.size = 160 && health (replay l) = 100 | _ => false
#guard let l := (List.range 12).map fun (k : Nat) => (Array.replicate 160 ((1000+1500*k,17000) : Point)); (l.map fun p => decide (health (replay p) = 100)) == l.map (pattern [round 24 30 400 250]).survives && l.any (pattern [round 24 30 400 250]).survives && !l.all (pattern [round 24 30 400 250]).survives
-- A fan that follows the hero is not blind, so only `weave` can answer.
def fan : Pattern := pattern [{name := "fan", every := 20, count := 5, spread := 120, shot := {damage := 1, radius := 400, speed := 300, life := 1000}}]
#guard !fan.blind && fan.dodge 800 4 == .unknown && ((fan.weave start 4 20).map fun l => fan.survives l) == some true && !fan.survives (Array.replicate 160 start)

/-! ## The five games -/

def few : Nat := 64
def team (kits : Array Kit) (s : Skill) (style : Style := {}) : Array Seat := kits.map fun kit => {kit, player := pilot s style}
def won (g : Horde) (kits : Array Kit) (style : Style) (second : Nat) : List Nat := [Skill.fresh second,Skill.practiced second,Skill.strong second].map fun s => (sample g (team kits s style) few).countP (·.won)
#guard [issues Garden.game [Garden.kit],issues Screen.game [Screen.kit],issues Rooms.game [Rooms.kit],issues Hunt.game [Hunt.kit],issues Pair.game [Rooms.kit]].all (·.isEmpty)
/-- A better player wins at least as often, the best one wins some games, and the first one loses some. -/
def ordered (l : List Nat) : Bool := l.Pairwise (· ≤ ·) && 0 < l.getLastD 0 && l.headD few < few

#guard ordered (won Garden.game #[Garden.kit] {} 20) && ordered (won Screen.game #[Screen.kit] Screen.style 60) && ordered (won Rooms.game #[Rooms.kit] Rooms.style 20)
#guard ordered (won Hunt.game #[Hunt.kit] Hunt.style 20) && ordered (won Pair.game #[Rooms.kit,Rooms.kit] Rooms.style 20)
-- The number of workers changes nothing, and other seeds give other games.
def strongest (first tasks : Nat) : List Report := sample Garden.game (team #[Garden.kit] (.strong 20)) 12 first (tasks := tasks)
#guard strongest 0 1 == strongest 0 8 && strongest 0 8 != strongest 100 8
-- The report explains the score: the damage of the heroes, the upgrades and the enemies that hurt.
#guard (strongest 0 8).all fun r => r.hero.picks.length < r.hero.level && r.hero.picks.length ≤ 13 && (r.slain.map (·.2)).sum = r.hero.kills && (r.won || r.hero.killer.isSome)
#guard unfinished (strongest 0 8) = 0 && ((credit (strongest 0 8)).lookup "seed").isSome && ((blame (strongest 0 8)).map (·.2)).sum ≤ 100
-- A player who stands still wins no garden, and a player who looks at nothing at most one of 16.
#guard [({still := true} : Style),{blind := true, shy := 0}].all fun s => (sample Garden.game (team #[Garden.kit] (.strong 20) s) 16).countP (·.won) ≤ if s.still then 0 else 1
#guard (gifts Garden.game Garden.kit (pilot (.strong 20)) 4).map (·.1) == ["bees","pollen","sun","rain"] && !(Garden.game.without "sun").upgrades.any (·.name == "sun")

/-! ## A hero of `Lab` and an own rule around a tick -/

/-- Three posts stand on the right side. The gun shoots to the right. -/
def range_ : Horde := let l := lab [(6000,0),(9000,0),(12000,0)]; {l with stages := l.stages.map ({· with goal := .clear})}
def gunner : Seat := {kit := walker [{once {bullet with damage := 500} with every := 10}], player := default}
def shared (g : Lab.Party Game Order View) (p : Lab.Player View Order) : Lab.Party.Run Game := g.play #[p] (Game.begin_ range_ #[gunner] (.ofSeed 1)) (.ofSeed 1) 300
/-- A player who only knows the view: stand still. -/
def calm : Lab.Player View Order := .rule "calm" fun _ => some {}
#guard (shared (range_.party #[gunner]) calm).won == some [0]
-- Wind blows each hero down, so the shots miss. The engine does not know this rule.
def windy : Lab.Party Game Order View := let p := range_.party #[gunner]; {p with step := fun x l => let x := p.step x l; {x with world := {x.world with heroes := x.world.heroes.map fun h => {h with y := h.y+250}}}}
#guard (shared windy calm).won == none
-- The hero of `Lab` who walks against the wind wins again. A view shows the own place.
#guard (shared windy (.rule "steady" fun v => some {go := if 0 < v.me.y then some 2700 else none})).won == some [0]

end GamelibTest.Horde
