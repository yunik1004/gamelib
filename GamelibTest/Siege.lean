import Gamelib.Simulation.Siege.Players

/-! Test a small game of each kind: fixed ways, walls that change the way, towers that help others, and enemies without a road. Test the money, the end of waves, chains, slows, skills and the reference players. -/

namespace GamelibTest.SiegeTest
open Gamelib Siege

-- Ways lose at most a centimeter for each line, and an end point belongs to no way.
private def straight : Way := .through [(0,0),(1000,0)]
#guard straight.points.size == 20 && straight.length == 1000 && straight.at_ 0 == (0,0) && straight.at_ 499 == (450,0) && straight.at_ 9999 == (950,0)
#guard (Way.through [(0,0),(120,0),(120,130)]).points == #[(0,0),(50,0),(100,0),(120,30),(120,80)] && (Way.through []).points == #[] && (Way.through [(0,0),(9,9)] 0).length == 0
#guard (Way.ofRoad (Road.through [{},⟨10,0,0⟩]).lane).points == straight.points
#guard Cell.within (0,0) (3,4) 5 && !Cell.within (0,0) (3,4) 4 && Cell.far (0,0) (-3,4) == 5
#guard pace 10 100 80 == 2 && pace 10 50 80 == 5 && pace 3 90 100 == 1 && pace 0 50 80 == 0

/-! Fixed ways -/

private def wisp : Foe := {name := "wisp", health := 30, speed := 10, bounty := 5}
private def bow : Tower := {name := "bow", stages := #[{name := "bow", price := 50, every := 5, range := 300, effect := {damage := 10}},{name := "bow II", price := 40, every := 5, range := 300, effect := {damage := 30}}], next := [[1]]}
private def g : Siege := {foes := [wisp], towers := [bow], clear := 7, rest := 20}
private def f : Field := {ways := [straight], pads := #[(500,100),(500,-100)], waves := [[{foe := 0}],[{foe := 0, count := 2, gap := 10}]], gold := 100, lives := 3, stars := [1,3]}
private def play (g : Siege) (f : Field) (o : List Order) : Run Unit Follow := g.play (lanes f) f {orders := o}
private def names (x : Run S M) : List String := x.log.toList.filterMap fun e => match e.event with | .began _ => some "began" | .entered _ => some "in" | .shot .. => some "shot" | .slain .. => some "slain" | .leaked .. => some "leak" | .cleared .. => some "cleared" | .won => some "won" | .lost => some "lost" | _ => none
-- Without a tower the enemy leaks after 100 ticks of ten centimeters. It enters at tick 20 and walks in the same tick.
#guard ((play g f []).log.toList.filter fun e => e.event matches .leaked ..).map (·.atTime) == [119,239,249]
#guard (play g f []).report f == {won := false, ended := true, lives := 0, ticks := 250, lost := [1,2], gold := [100], times := [99], waves := 2} && ((play g f []).report f).loss f == 6
-- The bow hits at a distance of 283 to the side, needs three shots for each enemy and loses nothing.
private def held : Run Unit Follow := play g f [⟨0,.build 0⟩]
#guard (held.report f).won && (held.report f).lives == 3 && (held.report f).stars == 2 && held.dealt == [(0,90)] && held.built == [0] && (names held).countP (· == "shot") == 9 && (names held).getLast? == some "won"
#guard held.world.gold == 100-50+3*5+2*7 && (held.world.gold : Int) == 100+held.flow && (held.report f).gold == [55,72]
-- The order of the ticks: the game ends in the tick of the last enemy, and nothing happens later.
#guard (g.run (lanes f) f (follow g) 500 held).world.time == held.world.time
#guard (names held).take 6 == ["began","in","shot","shot","shot","slain"]
-- Pauses and double speed give the same game. The run stops in the middle of the second wave.
private def whole : Run Unit Follow := g.run (lanes f) f (follow g) 99 (g.begin_ (lanes f) f {orders := [⟨0,.build 0⟩]})
#guard let parts := (List.replicate 33 [0,2,1,0]).flatten.foldl (fun x n => g.run (lanes f) f (follow g) n x) (g.begin_ (lanes f) f {orders := [⟨0,.build 0⟩]})
  parts.log == whole.log && parts.world.gold == whole.world.gold && whole.world.time == 99 && whole.log.size > 5
-- Money: the second bow waits for gold. An upgrade must be in the tree, and a sale returns 60 percent of both prices.
private def world : World Unit := g.start (lanes f) f
private def order (w : World Unit) (o : Order) : World Unit × Deal := g.deal (lanes f) f w o
#guard (order world ⟨0,.build 0⟩).2 == .built 0 0 50 && (order (order world ⟨0,.build 0⟩).1 ⟨1,.build 0⟩).1.gold == 0 && (order {world with gold := 49} ⟨0,.build 0⟩).2 == .refused ⟨0,.build 0⟩
#guard [⟨0,.build 9⟩,⟨7,.build 0⟩,⟨0,.up 1⟩,⟨0,.sell⟩].all fun o => (order world o).2 == .refused o
#guard let w := (order (order world ⟨0,.build 0⟩).1 ⟨0,.up 1⟩).1; w.gold == 10 && (order w ⟨0,.sell⟩).2 == .sold 0 54 && (order w ⟨0,.up 1⟩).2 == .refused ⟨0,.up 1⟩ && (order w ⟨0,.build 0⟩).2 == .refused ⟨0,.build 0⟩
#guard (g.deal (lanes f) {f with offer := [1]} world ⟨0,.build 0⟩).2 == .refused ⟨0,.build 0⟩
-- A player skips orders that are not possible, and waits with the others.
#guard let x := play g {f with gold := 75} [⟨0,.up 1⟩,⟨0,.build 0⟩,⟨0,.build 0⟩,⟨0,.up 1⟩]; x.deals.toList.map (·.event) == [.built 0 0 50,.raised 0 1 40] && x.deals[1]?.any (100 < ·.atTime)
-- An early call brings gold and a second wave at once. It needs a wave that has entered.
#guard let h := (g.play (lanes f) f {orders := [], hurry := true}); let e := {g with early := 9}.play (lanes f) f {orders := [], hurry := true}
  h.world.time < 160 && e.world.gold == 100+7+9 && (h.report f).gold.length == 1
-- An income tower pays after each wave, and a map without a wave is won at once.
#guard (play {g with towers := [{name := "mill", stages := #[{name := "mill", price := 20, income := 11}]}]} {f with lives := 9} [⟨0,.build 0⟩]).world.gold == 100-20+2*(7+11)
#guard (g.start (lanes f) {f with waves := []}).over == some true && (g.spawns {f with power := 200, growth := 10} 2 [{foe := 0},{foe := 5}]).map (·.2.1.health) == [72]
-- Packs have their own clocks, so they mix.
#guard (g.spawns f 0 [{foe := 0, count := 3, gap := 10},{foe := 0, way := 1, count := 2, gap := 10, delay := 5}]).map (fun e => (e.1,e.2.2)) == [(0,0),(5,1),(10,0),(15,1),(20,0)]

/-! Hits, slows and targets -/

private def at_ (x : Int) (h : Nat := 100) (layer : String := "ground") : Walker := {foe := {wisp with layer, taken := [("fire",50)]}, way := straight, at_ := (x,0), health := h, full := 100, gone := x.toNat}
private def row : Array Walker := #[at_ 0,at_ 100,at_ 210,at_ 250 100 "air",at_ 900]
private def hits (s : Spread) : List (Nat × Nat) := reached row s 0 (fun e => e.foe.layer == "ground") fun e => e.at_.1 < 500
#guard hits .one == [(0,100)] && (hits (.ball 100)).map (·.1) == [0,1] && (hits (.ball 99)).map (·.1) == [0] && (hits .all).map (·.1) == [0,1,2]
-- A chain loses a part at each jump, hits nobody twice and skips the other layer.
#guard hits (.chain 5 110 50) == [(2,25),(1,50),(0,100)] && hits (.chain 1 110 50) == [(1,50),(0,100)] && hits (.chain 5 90 50) == [(0,100)]
#guard reached #[] .one 0 (fun _ => true) (fun _ => true) == [] && reached row (.ball 9) 9 (fun _ => true) (fun _ => true) == []
private def slow (t : Nat) (e : Effect) (l : Array Walker) (r : Rules Unit := lanes f) : Array Walker := (g.apply r t e l [(0,100)]).1
private def pair (l : Array Walker) : Option (Nat × Nat) := l[0]?.map fun w => (w.slow,w.until_)
-- The stronger slow stays, a slow that has ended counts no more, and another rule can add them up to the limit.
#guard pair (slow 3 {slow := 40, hold := 10} (slow 0 {slow := 60, hold := 5} row)) == some (60,5) && pair (slow 3 {slow := 60, hold := 10} (slow 0 {slow := 40, hold := 5} row)) == some (60,13)
#guard pair (slow 5 {slow := 40, hold := 10} (slow 0 {slow := 60, hold := 5} row)) == some (40,15) && pair (slow 3 {slow := 40, hold := 1} (slow 0 {slow := 60, hold := 5} row {lanes f with merge := (·+·)}) {lanes f with merge := (·+·)}) == some (80,5)
#guard (g.apply (lanes f) 0 {damage := 30, harm := "fire"} row [(0,100),(1,50),(9,100)]).2 == 22 && (g.apply (lanes f) 0 {damage := 1, harm := "fire"} row [(0,100)]).2 == 1 && (g.apply (lanes f) 0 {} row [(0,100)]).2 == 0
private def target (a : Aim) : Option Nat := -- The target is the one that loses health.
  let foes := #[at_ 400 90,at_ 500 20,at_ 600 50]
  let w := {world with begins := 0, time := 1, walkers := foes, posts := settle #[{pad := 0, at_ := (420,0), tower := 0, stage := {(bow.stage 0) with aim := a, effect := {damage := 1}}, spent := 0}]}
  let l := (g.advance (lanes f) w).1.walkers
  (List.range 3).find? fun i => (l[i]?.map (·.health)) != foes[i]?.map (·.health)
#guard [Aim.first,.last,.strong,.weak,.near].map target == [some 2,some 0,some 0,some 1,some 0]
-- An angry enemy walks faster below half of its health.
#guard let t (m : List (Nat × Nat)) := (play {g with foes := [{wisp with health := 100, moods := m}]} {f with lives := 9, waves := [[{foe := 0}]]} [⟨0,.build 0⟩]).world.lives; t [(50,300)] == 8 && t [] == 9
-- A skill hits a place, rests, and works against all enemies with `all`.
private def spell (s : Spread) (skills : List (Option Nat) := [some 1]) : Run Unit Follow :=
  {g with skills := [{name := "flare", effect := {damage := 20}, spread := s, wait := 1000}]}.play (lanes f) {f with waves := [[{foe := 0, count := 3, gap := 5}]]} {orders := [], skills}
#guard let casts (x : Run Unit Follow) := x.log.toList.filterMap fun e => match e.event with | .cast _ n d => some (n,d) | _ => none; casts (spell .all) == [(3,60)] && casts (spell (.ball 60)) == [(2,40)] && casts (spell (.chain 1 60 50)) == [(2,30)] && casts (spell .all [none]) == [] && casts (spell .all [some 4]) == []

/-! Towers that help others -/

private def drum : Tower := {name := "drum", stages := #[{name := "drum", price := 10, range := 250, aura := some {damage := 200, pace := 150}}]}
private def band : Siege := {g with towers := [bow,drum], foes := [{wisp with health := 100}]}
private def hall : Field := {f with pads := #[(500,100),(500,-100),(600,100),(5000,0)], waves := [[{foe := 0, count := 2, gap := 10}]], stars := []}
private def lost (o : List Order) : Nat := (play band hall o).world.lives
-- The bow alone stops one of two enemies. A drum lets it stop both, and two drums are not better than one. Drums alone, or a drum far away, do nothing.
#guard [[⟨0,.build 0⟩],[⟨0,.build 0⟩,⟨1,.build 1⟩],[⟨0,.build 0⟩,⟨1,.build 1⟩,⟨2,.build 1⟩],[⟨1,.build 1⟩,⟨2,.build 1⟩],[⟨0,.build 0⟩,⟨3,.build 1⟩]].map lost == [2,3,3,1,2]
#guard (settle #[{pad := 0, at_ := (0,0), tower := 0, stage := bow.stage 0, spent := 0},{pad := 1, at_ := (9,0), tower := 1, stage := {(drum.stage 0) with aura := some {range := 150}}, spent := 0}]).map (·.reach) == #[450,250]

/-! Walls that change the way -/

private def maze : Maze := {columns := 7, rows := 5, gates := [14], goal := 20, rocks := [3]}
private def wall : Tower := {name := "wall", stages := #[{name := "wall", price := 1}], blocks := true}
private def yard : Siege := {g with towers := [wall,bow]}
private def grid : Field := maze.field {pads := #[], waves := [[{foe := 0}]], gold := 100, lives := 3}
private def walls (l : List Nat) (g := yard) : Run (Array (Option Nat)) Follow := g.play maze.rules grid {orders := l.map (⟨·,.build 0⟩), most := 9}
#guard maze.middle 20 == (650,250) && maze.cell (650,250) == 20 && maze.cell (-5,9999) == 28 && maze.around 0 == [7,1] && maze.around 34 == [27,33] && maze.pads.size == 35
#guard (maze.distances [])[14]? == some (some 6) && maze.path (maze.distances []) 14 == some [14,15,16,17,18,19,20]
-- A wall with a gap at the bottom makes the way eight cells longer. The straight way has six cells.
#guard (walls []).world.time < (walls [10,17,24]).world.time && (maze.path (maze.distances [10,17,24]) 14).map (·.length-1) == some 10
-- The last stone would close the way. The game refuses it, also on the gate, on the goal and on a rock.
#guard (walls [10,17,24,31]).deals.toList.map (·.event) == [.built 10 0 1,.built 17 0 1,.built 24 0 1,.refused ⟨31,.build 0⟩] && [14,20,3].all fun k => (walls [k]).deals.toList.map (·.event) == [.refused ⟨k,.build 0⟩]
-- A tower that does not block can stand there, and a bird flies over the walls.
#guard (yard.play maze.rules grid {orders := [⟨3,.build 1⟩]}).deals.toList.map (·.event) == [.built 3 1 50]
#guard (walls [10,17,24] {yard with foes := [{wisp with layer := "air"}]}).world.time == (walls []).world.time
-- A wall in the middle of the walk sends the enemy around, and a wall on the enemy is refused.
private def met (k : Nat) : Run (Array (Option Nat)) Unit := let r := maze.rules
  let x := yard.run r grid (fun w _ => (if w.time = 40 then [.order ⟨k,.build 0⟩] else [],())) 41 (yard.begin_ r grid ())
  yard.run r grid (fun _ _ => ([],())) 999 x
#guard (met 16).deals.toList.map (·.event) == [.refused ⟨16,.build 0⟩] && (met 17).deals.toList.map (·.event) == [.built 17 0 1] && (met 34).world.time < (met 17).world.time

/-! Enemies without a road -/

private def ghoul : Foe := {wisp with name := "ghoul", health := 60, strike := some {damage := 5, every := 5, range := 60}}
private def fort : Tower := {name := "fort", stages := #[{name := "fort", price := 50, every := 5, range := 300, effect := {damage := 10}, health := 20}]}
private def camp : Siege := {g with foes := [wisp,ghoul], towers := [fort]}
private def ring : Array Cell := circle (0,0) 1000 8
private def field (waves : List (List Pack)) : Field := {pads := #[(300,0),(-300,0),(0,300),(0,-300)], waves, gold := 200, lives := 5}
private def siege (waves : List (List Pack)) (l : List Nat) : Run (List Cell) Follow := let f := field waves; camp.play (hunt ring (0,0) f.pads) f {orders := l.map (⟨·,.build 0⟩)}
#guard ring.size == 8 && ring[0]? == some (1000,0) && ring[2]? == some (0,1000) && ring[4]? == some (-1000,0)
-- One fort in the east stops an enemy from the east and not one from the west.
#guard (siege [[{foe := 0, way := 0}]] [0]).world.lives == 5 && (siege [[{foe := 0, way := 4}]] [0]).world.lives == 4 && (siege [[{foe := 0, way := 9}]] [0]).world.lives == 5
-- Two ghouls break the fort, and the rest walks on to the core. A ghoul without a fort in the way goes straight.
#guard let x := siege [[{foe := 1, way := 0, count := 4}]] [0]; x.log.any (·.event == .fell 0) && x.world.posts.isEmpty && x.world.lives < 5
#guard (siege [[{foe := 1, way := 4}]] [0]).world.time > (siege [[{foe := 0, way := 4}]] []).world.time && (siege [[{foe := 1, way := 4}]] []).world.time == (siege [[{foe := 0, way := 4}]] []).world.time

/-! Reference players -/

private def offer : List Nat := [0]
#guard f.worth 300 == [550,550] && f.worth 100 == [50,50] && f.choices g == [0] && {f with offer := [3]}.choices g == [3]
private def list (seed : Nat) (upgrades : Nat := 50) : List Order := learner g f (f.worth 300) (.ofSeed seed) 6 5 upgrades
-- Two pads and one upgrade for each give at most four orders. The first two are towers.
#guard (List.range 20).all fun s => (list s).length == 4 && ((list s).take 2).all fun o => o.act == .build 0
#guard (list 1 0).length == 4 && list 3 == list 3 && (careless g f (.ofSeed 1) 6).length == 6 && learner g {f with pads := #[]} [] (.ofSeed 1) == []
#guard let l := g.sample (lanes f) f (fun d => {orders := learner g f (f.worth 300) d}) 12; l.length == 12 && wins l == 12 && rate l == 1 && comeback l 2 == (0,0)
#guard let l := g.sample (lanes f) f (fun _ => {orders := []}) 3; wins l == 0 && unfinished l == 0 && (comeback l 1).2 == 3
-- With `waits`, the first wave comes 20 ticks after the first tower, also if the player calls it. Without a tower no wave comes.
#guard let late (n : Nat) (h : Field) := (g.run (lanes f) h (fun w (m : Unit) => (.call :: if w.time = n then [.order ⟨0,.build 0⟩] else [],m)) 300 (g.begin_ (lanes f) h ())).log.toList.head?.map (·.atTime)
  late 100 {f with waits := true} == some 120 && late 0 {f with waits := true} == some 20 && late 100 f == some 20 && late 999 {f with waits := true} == none
-- A limit of ten ticks stops each game. This is no defeat.
#guard let l := g.sample (lanes f) f (fun _ => {orders := []}) 3 (limit := 10); wins l == 0 && unfinished l == 3

end GamelibTest.SiegeTest
