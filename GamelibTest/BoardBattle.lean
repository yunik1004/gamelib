import Gamelib.Simulation.BoardBattle.Classes

open Gamelib Lab BoardBattle

/-! A second game on a hex board, with other rules: the fastest unit acts first, attacks never miss, an archer cannot shoot at a neighbor, a prince must live, and a skill pushes an enemy away. -/
namespace Hex
structure Piece where
  name : String
  speed : Nat
  power : Nat
  bow : Bool := false
  deriving Repr, BEq, Inhabited
def board : Board := {width := 9,height := 7,shape := .hex}
def rock (c : Nat) : Bool := [board.at_ 4 2,board.at_ 4 3].contains c
def rules : Rules Piece where
  links := board.links
  cost _ c := if rock c then 0 else 1
  steps b i := (b.unit i).kind.speed/2
  attack a d c := let r := board.far c d.at_; if a.kind.bow then (if 2 ≤ r && r ≤ 4 && board.clear rock c d.at_ then some (.sure a.kind.power) else none) else if r = 1 then some (.sure a.kind.power) else none
  answer a d := if !a.kind.bow && board.far a.at_ d.at_ = 1 then some (.sure 1) else none
  queue b := (b.living.mergeSort fun x y => y.2.kind.speed ≤ x.2.kind.speed).map (·.1)
  skills b i c := if (b.unit i).kind.name == "ogre" then (b.against (b.unit i).side).filterMap fun (j,e) => if board.far c e.at_ = 1 then some (0,j) else none else []
  use b i _ j :=
    let away := (board.near (b.unit j).at_).find? fun c => !rock c && 2 ≤ board.far c (b.unit i).at_ && !(b.taken j).contains c
    b.change j fun e => {e with at_ := away.getD e.at_,health := e.health-1}
def put (name : String) (speed power health side x y : Nat) (bow : Bool := false) (group : Nat := 0) : Fighter Piece := {kind := {name,speed,power,bow},side,at_ := board.at_ x y,health,group}
def start : Battle Piece := {dice := .ofSeed 1,fighters := #[put "prince" 4 2 6 0 0 3 false 1,put "archer" 6 2 5 0 1 2 true,put "knight" 5 3 9 0 1 4,put "ogre" 3 4 10 1 8 3,put "wolf" 8 2 4 1 8 1,put "wolf" 7 2 4 1 8 5]}
def task : Task := {goals := [.protect 1,.rout],limit := 20}
/-- Attack if possible, and otherwise walk to the next enemy. A cautious side keeps the prince away. -/
def brain (shy : Bool) : Brain Piece := rules.best fun b i o =>
  let near : Nat := (b.against (b.unit i).side).foldl (fun n (_,e) => min n (board.far o.to_ e.at_)) 99
  let run := shy && (b.unit i).group = 1
  (match o.act with | .strike j => if run then 0 else 100+10*((b.unit i).kind.power : Int)-(b.unit j).health | .use .. => 105 | _ => 0) + (if run then (near : Int) else -near)
def game (shy : Bool) : Battle Piece := rules.play task (sides [brain shy,brain false]) start
#guard rules.issues task start == []
#guard (rules.queue start) == [4,5,1,2,0,3]
-- The squad wins if the prince fights, and it loses if the prince runs away.
#guard (game false).won == some true && (game true).won == some false && !rules.broken (game true) && !rules.broken (game false)
-- No attack at one cell of distance, and none through the rock.
#guard (rules.attack (start.unit 1) (start.unit 4) (board.at_ 7 1)).isNone && (rules.attack (start.unit 1) (start.unit 3) (board.at_ 3 2)).isNone && (rules.attack (start.unit 1) (start.unit 4) (board.at_ 5 1)).isSome
-- The push moves the enemy and keeps everybody on a cell of its own.
#guard let b := start.change 2 fun f => {f with at_ := board.at_ 7 3}; (rules.obey? b 3 ⟨board.at_ 8 3,.use 0 2⟩).any fun c => (c.unit 2).at_ ≠ board.at_ 7 3 && !rules.broken c

/-! Both sides follow the same rules. The goals and the order of the turns name the first side, so they are not in this comparison. -/
/-- The same battle with the two sides exchanged. Each unit keeps its number. -/
def _root_.exchanged {K : Type} (b : Battle K) : Battle K := {b with fighters := b.fighters.map fun f => {f with side := 1-f.side}}
/-- Each unit has the same orders in the exchanged battle, the same cells of danger, and each order leads to the exchanged battle. -/
def _root_.alike {K : Type} [Inhabited K] [BEq K] (r : Rules K) (b : Battle K) : Bool :=
  let key (b : Battle K) := (b.fighters,b.dice.state,b.forecasts.map fun f => (f.mean,f.seen))
  (b.living.map (·.1)).all fun i =>
    let l := r.orders b i
    l == r.orders (exchanged b) i && (r.dangers b i).map (·.stops) == (r.dangers (exchanged b) i).map (·.stops) &&
      l.all fun o => match r.obey? b i o,r.obey? (exchanged b) i o with | some c,some d => key (exchanged c) == key d | _,_ => false
#guard (List.range 6).all fun n => alike rules (rules.rounds task (sides [brain false,brain false]) n start)
-- The compared battles hold attacks.
#guard 5 ≤ (rules.rounds task (sides [brain false,brain false]) 5 start).forecasts.length
end Hex

/-! Rules of one attack. -/
#guard (Hit.usual 75 4 20 2).rows == [(0,2500),(4,6000),(6,1500)] && (Hit.usual 75 4 20 2).chance = 3/4 && (Hit.usual 250 4).total = 10000
#guard (Hit.usual 50 4).fellsIn 8 2 = 1/4 && (Hit.usual 50 4).fells 5 = 0 && (Hit.usual 75 4 20 2).mean = 33/10 && (Hit.usual 75 4 20 2).worth = 330
#guard Hit.pick [(0,1),(3,2)] 0 = 0 && Hit.pick [(0,1),(3,2)] 2 = 3
#guard (exchange (.sure 2) (.sure 1) 5 2).chance (· = (5,0)) = 1 && (exchange (.sure 2) (.sure 1) 5 3).chance (· = (4,1)) = 1

/-! Squad tactics with classes on open ground. -/
namespace Squad
def sword : Class := {name := "sword",health := 8,steps := 4,aim := 80,damage := 3}
def bow : Class := {name := "bow",health := 6,steps := 4,aim := 90,damage := 3,near := 4,reach := 6,clip := 2}
def grid : Board := {width := 10,height := 4}
def ground : Board.Ground := {board := grid,links := grid.links,steps := .replicate 40 1,cover := .replicate 40 0,sight := grid.sight grid.links (fun _ => true) (fun _ _ => true) (fun _ => 0) 14}
def m : Mission := {name := "open field",start := [0,10],foes := [(sword,9,1),(sword,39,2)],waves := [(2,[(bow,19),(sword,0)])],task := {goals := [.rout],limit := 9}}
def s : Site := m.on ground {notice := 3,hasty := some 0}
def b : Battle Soldier := m.opening [sword,bow] (.ofSeed 3)
def go (b : Battle Soldier) (i to_ : Nat) (a : Act := .wait) : Battle Soldier := (s.rules.obey? b i ⟨to_,a⟩).getD {b with refused := 99}
#guard s.rules.issues m.task b == []
#guard s.style.hit bow 40 6 = 38 && s.style.hit sword 40 1 = 80 && s.style.hit bow 90 6 = 5
-- Orders against the rules: too far, taken, out of reach, and a second shot without ammunition.
#guard (s.rules.obey? b 0 ⟨5,.wait⟩).isNone && (s.rules.obey? b 0 ⟨10,.wait⟩).isNone && (s.rules.obey? b 0 ⟨1,.strike 2⟩).isNone && (s.rules.obey? b 0 ⟨4,.wait⟩).isSome
#guard let x := b.change 1 fun f => {f with at_ := 5,kind := {f.kind with clip := 0}}; (s.rules.obey? x 1 ⟨5,.strike 2⟩).isNone && (s.rules.obey? x 1 ⟨5,.use 1 1⟩).any fun c => (c.unit 1).kind.clip = 2
#guard (s.rules.orders b 0).all fun o => (s.rules.obey? b 0 o).isSome
-- One group wakes and the other one sleeps.
#guard let c := go (b.change 0 fun f => {f with at_ := 4}) 0 6; (c.unit 2).awake && !(c.unit 3).awake
-- The walk stops on the first cell on which a sleeping group sees the unit. If the act is not possible from there, the unit stands ready.
#guard let far := b.change 0 fun f => {f with at_ := 3}
  ((go far 0 5).unit 0).at_ = 5 && ((go far 0 7).unit 0).at_ = 6
#guard let c := go (b.change 0 fun f => {f with at_ := 5}) 0 8 (.strike 2); (c.unit 0).at_ = 6 && (c.unit 0).ready && c.forecasts.isEmpty && (c.unit 2).awake
-- A ready bow shoots once at an enemy that walks, and then never again before its next turn.
#guard let c := (b.wake 1 1).change 1 fun f => {f with at_ := 14,ready := true}; let d := go c 2 6; d.forecasts.length = 1 && (d.unit 1).kind.clip = 1 && !(d.unit 1).ready
-- The threatened cells are exactly the cells on which an awake sword can attack.
#guard (s.threat b 0) == [] && (s.threat (b.wake 1 1) 0) == grid.cells.filter fun c => ![9,10,39].contains c && grid.cells.any fun d => d ≠ c && d ≠ 10 && grid.far d 9 ≤ 4 && s.style.far grid c d ≤ 1
-- A blocked arrival waits, and nobody gets lost.
#guard let c := arrive {b with round := 2}; c.fighters.size = 5 && (c.coming.map fun w => w.fighters.length) == [1] && (arrive (c.change 0 fun f => {f with at_ := 1})).fighters.size = 6
#guard b.warned == [(2,19),(2,0)] && ({b with coming := b.coming.map fun w => {w with round := 3}} : Battle Soldier).warned == []
-- Broken missions.
#guard s.rules.issues {goals := [.protect 0],limit := 2} b == [.never 2,.noGoal] && s.rules.issues {goals := [.outlast 12],limit := 9} b == [.late (.outlast 12)]
#guard s.rules.broken (b.change 0 fun f => {f with at_ := 10})
-- The same seed gives the same battle in any number of tasks, and a loaded battle goes on in the same way.
#guard ((s.games [{name := "a"}] [sword,bow] 9 0 1).map (·.log)) == ((s.games [{name := "a"}] [sword,bow] 9 0 4).map (·.log))
#guard (s.games [{name := "a"},{name := "b",slip := 100}] [sword,bow] 6 0).all fun b => b.won.isSome && !s.rules.broken b
-- A captain with several plans goes on in the same way after a save, and other players of the library can lead the squad.
#guard let plans : List Captain := [{name := "a"},{name := "b",care := 20}]; let go n := s.rounds plans n; [1,2,3].all fun n => (go (5-n) (go n b)).log == (go 5 b).log
#guard let r := s.game.run (.chance fun _ => #[{name := "a"},{name := "b",camp := true}]) (.rule "" fun _ => none) m.task.limit b (.ofSeed 0) {dice := .ofSeed 1} {dice := .ofSeed 2}; r.result.isSome && r.empty = 0
-- An answer that the game shows at the start of the enemy phase can only change through other enemies.
#guard let (same,all) := s.rules.kept m.task (sides [s.captain {name := "a"},s.enemy]) (b.wake 1 1) 1; same = all && all = 1
-- Undo ends with a roll of the dice.
#guard let u := remember (.start 5 b) (go b 0 2); u.undo?.isSome && (remember u (go ((b.wake 1 1).change 0 fun f => {f with at_ := 8}) 0 8 (.strike 2))).undo?.isNone
-- The enemies see that a hit fells a unit whose armor leaves only one point of the damage.
#guard let plate : Class := {sword with name := "plate",armor := 5}; let weak : Fighter Soldier := {plate.at_ 0 with health := 1}
  (Hit.sure 1).points (sword.at_ 1 1) weak = 200 && (Hit.sure 1).points (sword.at_ 1 1) {weak with health := 2} = 100 && (s.style.back sword plate).rows.all (·.1 ≤ 1)
-- So an enemy between two such units strikes the one that it can fell.
#guard let plate : Class := {sword with name := "plate",armor := 5}
  let t := ({m with start := [11,13],foes := [(sword,12,1)],waves := []} : Mission).on ground
  let b := ((t.mission.opening [plate,plate] (.ofSeed 3)).wake 1 1).change 1 fun f => {f with health := 1}
  (t.enemy b 2 b.mind).act == .strike 1
-- Both sides walk, shoot, strike back, stand ready and wake in the same way, and the rule of the enemies plays both sides alike.
#guard let t : Site := {s with rules := {s.style with hasty := some 0,guards := [0,1]}.rules ground}
  (List.range 5).all fun n => let c := t.rounds [{name := "a"}] n b
    let c := {c with fighters := c.fighters.mapIdx fun i f => {f with ready := i%2 = 0}}
    alike t.rules c && c.living.all fun (i,_) => t.enemy c i c.mind == t.enemy (exchanged c) i c.mind
/-! Each goal, in the state before and after the end of a round. -/
def judge (g : List Goal) (b : Battle Soldier) (ended : Bool := false) : Option Bool := Task.judge {goals := g,limit := 5} b ended
#guard judge [.hold [9] 5] (b.change 2 fun f => {f with at_ := 8}) = none && judge [.hold [9] 5] b = some false
#guard judge [.leave [0,10]] b = some true && judge [.leave [0,10] [9]] b = none && judge [.leave [0]] b = none
#guard judge [.outlast 1] b = none && judge [.outlast 1] b true = some true && judge [.outlast 6] {b with round := 5} true = some false
#guard judge [.outlast 1,.protect 0] (b.change 0 fun f => {f with health := 0}) true = some false && judge [.touch [3]] {b with touched := [3]} = some true
end Squad

/-! Random players. The list of orders names each order once, the rules allow all of them, none breaks the battle, and each act changes something. -/
/-- Whether each order of a random battle is sound, and the number of orders. -/
def wander {K : Type} [Inhabited K] [BEq K] (r : Rules K) (b : Battle K) (seed : Nat) : Bool × Nat := Id.run do
  let mut mind := Dice.ofSeed seed
  let mut b := b
  let mut good := true
  let mut n := 0
  for _ in [0:6] do
    for i in r.queue b do
      if !(b.unit i).alive then continue
      b := b.change i fun f => {f with ready := false}
      let l := r.orders b i
      good := good && !l.isEmpty && l.toList.eraseDups.length = l.size && l.all fun o => (r.obey? b i o).any fun c =>
        !r.broken c && (o.act == .wait || c.fighters != b.fighters || c.dice.state != b.dice.state)
      n := n+l.size
      let acts := l.filter (·.act != .wait)
      let l := if acts.isEmpty then l else acts
      let (k,e) := mind.roll l.size
      mind := e
      b := ((l[k]?).bind (r.obey? b i)).getD b
    b := arrive {b with round := b.round+1}
  return (good && !r.broken b,n)
#guard let l := (List.range 8).map fun k => wander Hex.rules {Hex.start with dice := .ofSeed k} k; l.all (·.1) && 1000 ≤ (l.map (·.2)).sum
#guard let l := (List.range 8).map fun k => wander Squad.s.rules (Squad.m.opening [Squad.sword,Squad.bow] (.ofSeed k)) k; l.all (·.1) && 1000 ≤ (l.map (·.2)).sum
