import Gamelib.Simulation.BoardBattle
import Gamelib.Space.Board.Solids
import Gamelib.Verification.Balance.Players

/-! Squad tactics as data: classes, weapons with range, aim and ammunition, cover that lowers the chance to hit, strike back, ready shots, healing and groups of enemies that wake. A game with these
usual rules lists its classes and numbers and writes no rules. A game with other rules changes single entries of the result of `rules`, or writes its own `BoardBattle.Rules`. -/

namespace Gamelib.BoardBattle

/-- A class of units with its weapon. Chances are percent and distances are cells. -/
structure Class where
  name : String
  health : Nat
  steps : Nat
  aim : Nat
  damage : Nat
  critical : Nat := 5
  /-- The aim is full up to this distance. -/
  near : Nat := 1
  /-- The greatest distance of an attack. One is a melee fighter, who ignores cover. -/
  reach : Nat := 1
  /-- Damage that the armor takes away. At least one point stays. -/
  armor : Nat := 0
  /-- Shots before the unit must load. Zero means no ammunition. -/
  clip : Nat := 0
  /-- The number of times that the unit heals a friend in a mission. -/
  aid : Nat := 0
  /-- Each open cell costs one step, for example for swimmers or for flying units. -/
  light : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The usual damage of a hit on a unit of class `d`. -/
def Class.against (a d : Class) : Nat := max 1 (a.damage-d.armor)

/-- The numbers that all classes share. -/
structure Style where
  floor : Nat := 5
  ceiling : Nat := 95
  /-- Percent lost for each cell beyond `near`. -/
  fall : Nat := 6
  /-- More damage of a critical hit. -/
  extra : Nat := 2
  /-- More percent for a critical hit against a target without cover. -/
  bare : Nat := 15
  /-- Percent lost by a ready shot, or `none` for a game without ready shots. -/
  hasty : Option Nat := some 15
  /-- The sides that can stand ready. -/
  guards : List Nat := [0]
  /-- The part of the aim, in percent, with which a melee fighter strikes back. Zero turns it off. -/
  answer : Nat := 50
  /-- Sleeping units see an enemy up to this distance. -/
  notice : Nat := 7
  /-- The first side walks this many times its steps while all enemies sleep, if it does not act then. -/
  dash : Nat := 1
  heal : Nat := 4
  healReach : Nat := 1
  touch : Nat := 1
  /-- Two diagonal steps count as this many halves. Four halves give the steps of a board without diagonals and two halves give the steps of a king. Three is a usual middle. It does not matter on a
  hex board. -/
  diagonal : Nat := 3
  deriving Repr, BEq, DecidableEq, Inhabited

structure Soldier where
  type : Class
  clip : Nat := type.clip
  aid : Nat := type.aid
  deriving Repr, BEq, Inhabited

namespace Style
variable (s : Style)
/-- The distance for shots and for sight. -/
def far (b : Board) (c d : Nat) : Nat := match b.shape with
  | .hex => b.far c d
  | _ =>
    let x := max (b.x c) (b.x d) - min (b.x c) (b.x d)
    let y := max (b.y c) (b.y d) - min (b.y c) (b.y d)
    max x y + min x y*(s.diagonal-2)/2
/-- The chance to hit in percent. -/
def hit (k : Class) (cover far : Nat) (malus : Nat := 0) : Nat :=
  max s.floor (min s.ceiling (k.aim - (if k.reach ≤ 1 then 0 else cover) - s.fall*(far-k.near) - malus))
/-- The table of an attack. -/
def blow (a d : Class) (cover far : Nat) (malus : Nat := 0) : Hit :=
  .usual (s.hit a cover far malus) (a.against d) (a.critical + if 1 < a.reach && cover = 0 then s.bare else 0) s.extra
/-- The table of a strike back. -/
def back (a d : Class) : Hit := .usual (max s.floor (min s.ceiling (a.aim*s.answer/100))) (a.against d)
/-- The attack from a cell: it needs sight, reach and a loaded weapon. -/
def shot (g : Board.Ground) (malus : Nat) (a d : Fighter Soldier) (from_ : Nat) : Option Hit :=
  let r := s.far g.board from_ d.at_
  if a.kind.type.reach < r || (a.kind.type.clip ≠ 0 && a.kind.clip = 0) then none else
  match g.sight.cover? from_ d.at_ with
  | none => none
  | some c => some (s.blow a.kind.type d.kind.type c r malus)
/-- The rules of a battle on this ground. Skill 0 heals a friend who misses at least three quarters of the healed points, and skill 1 loads the weapon. -/
def rules (g : Board.Ground) : Rules Soldier where
  links := g.links
  cost k c := let n := g.cost c; if n ≠ 0 && k.type.light then 1 else n
  steps b i := (b.unit i).kind.type.steps
  dash b i := let f := b.unit i; if f.side = 0 && s.dash ≠ 1 && b.fighters.all (fun e => e.side = 0 || !e.alive || !e.awake) then s.dash*f.kind.type.steps else f.kind.type.steps
  attack := s.shot g 0
  answer a d := if s.answer ≠ 0 && a.kind.type.reach = 1 && d.kind.type.reach = 1 then some (s.back a.kind.type d.kind.type) else none
  react a d := match s.hasty with | none => none | some m => s.shot g m a d a.at_
  guards f := s.hasty.isSome && s.guards.contains f.side
  spent f := if f.kind.type.clip = 0 then f else {f with kind := {f.kind with clip := f.kind.clip-1}}
  skills b i c :=
    let f := b.unit i
    let hurt (x : Fighter Soldier) : Bool := x.health+(3*s.heal+3)/4 ≤ x.kind.type.health
    (if f.kind.aid = 0 then [] else (b.side f.side).filterMap fun (j,x) => if j ≠ i && hurt x && s.far g.board c x.at_ ≤ s.healReach then some (0,j) else none) ++
      if f.kind.clip < f.kind.type.clip then [(1,i)] else []
  use b i k j := match k with
    | 0 => (b.change j fun x => {x with health := min x.kind.type.health (x.health+s.heal)}).change i fun f => {f with kind := {f.kind with aid := f.kind.aid-1}}
    | _ => b.change i fun f => {f with kind := {f.kind with clip := f.kind.type.clip}}
  wakes e w := s.far g.board e.at_ w.at_ ≤ s.notice && g.sight.sees e.at_ w.at_
  touch a b := s.far g.board a b ≤ s.touch
end Style

/-- A fresh unit of a class. -/
def Class.at_ (k : Class) (cell : Nat) (side : Nat := 0) (group : Nat := 0) (awake : Bool := true) : Fighter Soldier := {kind := {type := k},side,at_ := cell,health := k.health,group,awake}

/-- A mission: the ground, the start cells, the enemies with their groups, and later arrivals. Enemies of the start sleep, and later ones are awake. -/
structure Mission where
  name : String
  start : List Nat
  foes : List (Class × Nat × Nat)
  /-- The round at whose end the enemies arrive. The player learns the cells one round before, and at the start for the first round. -/
  waves : List (Nat × List (Class × Nat)) := []
  task : Task
  deriving Repr, Inhabited
/-- The first state. The dice of the players come from the dice of the battle, but they differ from them. -/
def Mission.opening (m : Mission) (squad : List Class) (dice : Lab.Dice) : Battle Soldier :=
  {dice,mind := .ofSeed (dice.state.toNat+1)
   fighters := ((squad.zip m.start).map fun (k,c) => k.at_ c).toArray ++ (m.foes.map fun (k,c,g) => k.at_ c 1 g false).toArray
   coming := m.waves.map fun (t,l) => {round := t,bell := min 1 (t-1),fighters := l.map fun (k,c) => k.at_ c 1 1000}}

/-- A mission with everything that computer players need. `change` holds the own rules of the game: it takes the rules of `Style.rules` and changes single entries. `ways` holds the steps between all
cells for a unit without special skills. -/
structure Site where
  mission : Mission
  ground : Board.Ground
  style : Style
  rules : Rules Soldier
  ways : Board.Ways
  change : Rules Soldier → Rules Soldier := id
  deriving Inhabited
def Mission.on (m : Mission) (g : Board.Ground) (style : Style := {}) (change : Rules Soldier → Rules Soldier := id) : Site :=
  {mission := m,ground := g,style,change,rules := change (style.rules g),ways := Board.ways g.links g.cost (4*(g.board.width+g.board.height))}

/-- The points of an attack for a computer player: the mean damage in hundredths, and 100 more if a usual hit fells the target. -/
def Hit.points (h : Hit) (a d : Fighter Soldier) : Nat := h.worth + if d.health ≤ a.kind.type.against d.kind.type then 100 else 0

namespace Site
variable (s : Site)
private def lost : Nat := 999

/-! ## Review of the map -/

/-- The cells of all goals. A rout asks for the first cells of the enemies. -/
def goals : List Nat := s.mission.task.goals.flatMap fun
  | .touch l => l
  | .leave l _ | .hold l _ => l.take 1
  | .rout => s.mission.foes.map (·.2.1)
  | _ => []
/-- Goals that the squad cannot reach. -/
def cutOff : List Nat := Board.cutOff s.ground.links s.ground.cost (s.mission.start.headD 0) s.goals
/-- Single cells that cut the squad off from a goal. Cells of the start do not count. -/
def chokepoints : List Nat := (Board.chokepoints s.ground.links s.ground.cost (s.mission.start.headD 0) s.goals).filter (!s.mission.start.contains ·)
/-- Cells of open ground, with one step each, from which the next cover is more than `most` steps away. -/
def exposed (most : Nat) : List Nat :=
  Board.exposed s.ways (s.ground.board.cells.filter (s.ground.cost · = 1)) ((Board.covered s.ground.links (s.ground.cover.getD · 0)).filter s.ground.open_) most
/-- The first enemies as watchers with their groups. -/
def watchers : List (Nat × (Nat → Bool)) := s.mission.foes.map fun (k,c,g) => (g,fun d => s.rules.wakes (k.at_ c 1 g false) (k.at_ d))
/-- Start cells that an enemy sees, so that the enemies act on something that the player did not choose. -/
def seenStarts : List Nat := s.mission.start.filter fun c => s.watchers.any fun (_,sees) => sees c
/-- Cells within `within` steps of the start on which a unit wakes two groups at once. -/
def ambushes (within : Nat) : List Nat := Board.crowdedView s.watchers (s.ground.range (s.mission.start.headD 0) within).cells.toList

/-! ## A readable rule for enemies -/

/-- The rule of the enemies: attack where the mean damage is greatest, with more points for a target that the attack fells and for own cover. Without a target, take the shortest way to the next unit
of the other side, or to the first cell of a place that the other side must hold. The first order in the list of `Rules.orders` wins a tie. -/
def enemy : Brain Soldier := s.rules.bestAt fun b i =>
  let e := b.unit i
  let prey := (s.mission.task.goals.findSome? fun | .hold l _ => some (l.take 1) | _ => none).getD ((b.against e.side).map (·.2.at_))
  ⟨fun _ => 0,fun c a => match a with
  | .strike j =>
    let w := b.unit j
    match s.rules.attack e w c with
    | none => 0
    | some h => (1000 + h.points e w + (if e.kind.type.reach ≤ 1 then 0 else (s.ground.sight.cover? w.at_ c).getD 0) : Nat)
  | .use 0 _ => 900
  | .use _ _ => if e.kind.clip = 0 then 800 else -100000
  | _ => -10*(s.ways.nearest lost prey c : Nat)⟩

/-! ## Threat -/

/-- An estimate of the mean damage times 100 that one awake enemy can do to a unit on a cell next turn. It reads the cover from the place where the enemy stands now, so it is quick and not exact.
`Rules.dangers` gives the exact cells. -/
def fear (e v : Fighter Soldier) (c : Nat) : Nat :=
  let q := e.kind.type
  let r := s.style.far s.ground.board e.at_ c
  if !e.awake || (if q.reach ≤ 1 then q.steps+1 < s.ways.stepsOr lost e.at_ c else q.steps+q.reach < r) then 0 else
  (s.style.blow q v.kind.type ((s.ground.sight.cover? e.at_ c).getD 0) (min q.near r)).worth
/-- All cells on which the enemies can hit this unit in their next turn. Show them to the player. See `Rules.dangers` for the limits. -/
def threat (b : Battle Soldier) (i : Nat) : List Nat := s.ground.board.threatened (s.rules.dangers b i)
end Site

/-! ## Captains: computer players for the first side -/

/-- What a captain cares about. All weights are points. Compare captains with different weights to find out whether a plan is too strong. -/
structure Captain where
  name : String
  /-- The weight of the damage that a cell can bring, in tenths. -/
  care : Nat := 5
  /-- The weight of the damage that an attack does, in tenths. -/
  hunt : Nat := 10
  /-- Points for each step nearer to the goal. -/
  pull : Nat := 5
  /-- Points against each sleeping enemy that would wake. -/
  wary : Nat := 60
  /-- Points for each cell by which the next friend is farther than three cells away. -/
  flock : Nat := 15
  /-- Stay and stand ready. The captain walks only in each third round without an awake enemy. -/
  camp : Bool := false
  /-- Percent of the turns with an order by chance. -/
  slip : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Site
variable (s : Site)
/-- The cells that the first side wants next: a thing to touch, then an exit or a place to hold, and otherwise the next enemy. -/
def aim (b : Battle Soldier) (c : Nat) : List Nat :=
  let find := s.mission.task.goals.findSome? fun
    | .touch l => (l.find? (!b.touched.contains ·)).map ([·])
    | .leave l _ | .hold l _ => some l
    | _ => none
  match find with
  | some l => l
  | none => ((b.side 1).foldl (fun (best : Nat × List Nat) (_,e) => let d := s.ways.stepsOr lost c e.at_; if d < best.1 then (d,[e.at_]) else best) (lost+1,[])).2
/-- Points of an act for a captain. -/
def deed (p : Captain) (b : Battle Soldier) (i : Nat) : Nat → Act → Int :=
  let w := b.unit i
  fun c a =>
    let gain : Nat := match a with
      | .strike j =>
        let e := b.unit j
        match s.rules.attack w e c with
        | none => 0
        | some h => h.points w e
      | .use 0 _ => 200
      | .use _ _ => if w.kind.clip = 0 then 5 else 0
      | .ready => 2
      | .wait => 0
    (gain*p.hunt/10 : Nat)
/-- Points for a captain. A cell loses points for the danger, the sleeping enemies that wake there, the way to the goal and the distance to the next friend.
The captain does not foresee that a sleeping enemy stops a walk before its end. -/
def taste (p : Captain) (b : Battle Soldier) (i : Nat) : Points :=
  let w := b.unit i
  let awake := (b.against w.side).filterMap fun (_,e) => if p.care ≠ 0 && e.awake then some e else none
  let asleep := (b.against w.side).filterMap fun (_,e) => if p.wary = 0 || e.awake then none else some e
  let friends := (b.side w.side).filterMap fun (j,x) => if j = i || p.flock = 0 then none else some x.at_
  let aim := s.aim b w.at_
  let still := p.camp && !((b.side 1).all (!·.2.awake) && b.round%3 = 0)
  {act := s.deed p b i,place := fun c =>
    if still && c ≠ w.at_ then -1000000 else
    let alone := if p.flock = 0 then 0 else friends.foldl (fun n d => min n (s.style.far s.ground.board d c)) 9 - 3
    let v := {w with at_ := c}
    let risk := awake.foldl (fun n e => n+s.fear e w c) 0
    let woken := asleep.countP (s.rules.wakes · v)
    Int.neg (risk*p.care/10+woken*p.wary+alone*p.flock+s.ways.nearest lost aim c*p.pull : Nat)}
def captain (p : Captain) : Brain Soldier := fun b i d =>
  let (slips,d) := d.chance p.slip
  if slips then let l := s.rules.orders b i; l.getD (d.roll l.size).1 ⟨(b.unit i).at_,.wait⟩ else s.rules.bestAt (s.taste p) b i d
/-- The worth of an open battle for the first side: living units, their health, the health of the enemies, more for the awake ones, touched things and the way to the goal. -/
def outlook (b : Battle Soldier) : Int :=
  let squad := b.side 0
  let sum (l : List (Nat × Fighter Soldier)) := (l.map fun (_,x) => x.health).sum
  60*squad.length + 6*sum squad - 3*sum (b.side 1) - 2*sum ((b.side 1).filter (·.2.awake)) + 30*b.touched.length -
    ((squad.map fun (_,w) => min 60 (s.ways.nearest lost (s.aim b w.at_) w.at_)).sum : Nat)
/-- One round of a captain against `enemy`. -/
def round (p : Captain) (b : Battle Soldier) : Battle Soldier := s.rules.round s.mission.task (sides [s.captain p,s.enemy]) b
/-- The mission as a `Lab.Game` for one player. One step is one round, and the move is the captain who leads the squad in this round. So all players of `Balance.Players` can lead a squad. Without a
move, the default captain leads. -/
def game : Lab.Game (Battle Soldier) Captain (Battle Soldier) := {
  view := fun _ b => b
  step := fun b p _ d => (s.round (p.getD default) b,d)
  over := fun b => b.won.map .won
  lead := fun b => (b.side 0).length-(b.side 1).length}
/-- What a captain needs to think ahead. The thoughts use other dice than the battle, so they do not know the next roll. -/
def model : Lab.Model (Battle Soldier) Captain (Battle Soldier) := {
  game := s.game
  imagine := fun b d => let (n,d) := d.roll (2^53); ({b with dice := .ofSeed n},d)
  value := fun first b => if first then s.outlook b else -s.outlook b
  win := 1000}
/-- A player who tries each plan `tries` times for one round and takes the one with the best `outlook`. One plan needs no trial. -/
def leader (plans : List Captain) (tries : Nat := 2) : Lab.Player (Battle Soldier) Captain :=
  s.model.ahead (fun _ => plans.toArray) (.rule "" fun _ => plans.head?) (.rule "" fun _ => none) 1 tries
/-- Play rounds. The thoughts of each round start from the dice of the players in the battle, so a saved battle goes on in the same way. -/
def rounds (plans : List Captain) : Nat → Battle Soldier → Battle Soldier
  | 0,b => b
  | n+1,b => if b.won.isSome then b else
    let (one,two) := Lab.minds b.mind
    rounds plans n (s.game.run (s.leader plans) (.rule "" fun _ => none) 1 b b.dice one two).state
theorem rounds_add (plans : List Captain) (m n : Nat) (b : Battle Soldier) : s.rounds plans (m+n) b = s.rounds plans n (s.rounds plans m b) := by
  induction m generalizing b with
  | zero => simp [rounds]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [rounds]
    split
    · rename_i done
      cases n <;> simp [rounds,done]
    · exact ih _
/-- Play a mission with one seed. -/
def play (plans : List Captain) (squad : List Class) (seed : Nat) : Battle Soldier := s.rounds plans s.mission.task.limit (s.mission.opening squad (.ofSeed seed))
end Site

/-! ## Many games

Tasks that read the same data at once slow each other down. So each task takes a copy in new memory. The copies are equal to the originals. -/

def Class.copy (k : Class) : Class := {k with name := k.name ++ ""}
@[noinline] private def again (n : Nat) : Nat := n
def Style.copy (s : Style) : Style := {s with floor := again s.floor}
theorem Style.copy_eq (s : Style) : s.copy = s := rfl
def Captain.copy (p : Captain) : Captain := {p with name := p.name ++ ""}
def Goal.copy : Goal → Goal
  | .touch l => .touch (l ++ [])
  | .leave l f => .leave (l ++ []) (f ++ [])
  | .hold l n => .hold (l ++ []) n
  | g => g
def Mission.copy (m : Mission) : Mission := {m with
  start := m.start ++ [],foes := m.foes.map fun (k,c,g) => (k.copy,c,g),waves := m.waves.map fun (n,l) => (n,l.map fun (k,c) => (k.copy,c)),task := {m.task with goals := m.task.goals.map Goal.copy}}
theorem Class.copy_eq (k : Class) : k.copy = k := by simp [copy]
theorem Captain.copy_eq (p : Captain) : p.copy = p := by simp [copy]
theorem Goal.copy_eq (g : Goal) : g.copy = g := by cases g <;> simp [copy]
theorem Mission.copy_eq (m : Mission) : m.copy = m := by
  have h : Goal.copy = id := funext Goal.copy_eq
  simp [copy,Class.copy_eq,h]
namespace Site
variable (s : Site)
def copy : Site := let g := s.ground.copy; let style := s.style.copy; {s with mission := s.mission.copy,ground := g,style,rules := s.change (style.rules g),ways := s.ways.copy}
/-- Play many seeds in parallel. Each task has its own copy of the board. -/
def games (plans : List Captain) (squad : List Class) (runs first : Nat) (tasks : Nat := 8) : List (Battle Soldier) :=
  Lab.sweepWith runs (fun _ => (s.copy,plans.map Captain.copy,squad.map Class.copy)) (fun (s,plans,squad) k => s.play plans squad (first+k)) tasks
end Site
end Gamelib.BoardBattle
