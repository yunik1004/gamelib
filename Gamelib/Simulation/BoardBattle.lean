import Gamelib.Core.Probability.Chances
import Gamelib.Simulation.Undo
import Gamelib.Space.Board
import Gamelib.Verification.Balance.Luck
import Gamelib.Verification.Balance.Players

/-! Turn-based battles on a board of cells: squad tactics, strategy role-playing games, skirmish board games and roguelike rooms. Units walk with their steps, attack by a damage table, strike back,
stand ready for a shot at whoever comes into sight, sleep in groups until something wakes them, and arrive later with a warning. The turn order, the hit chance, the cover and the skills are small
functions of the game.

One dice state belongs to the battle, so a saved battle goes on in the same way. Another one belongs to the players, so a mistake of a player does not change the rolls of the battle. A computer
player sees the whole battle. Hide parts of it in your own `Brain` if the real player does not know them. -/

namespace Gamelib.BoardBattle
open Lab

/-- One unit. `kind` holds everything that your rules need, such as the class, the ammunition and the level. Units of one `group` wake together. -/
structure Fighter (K : Type) where
  kind : K
  side : Nat
  at_ : Nat
  health : Nat
  group : Nat := 0
  awake : Bool := true
  ready : Bool := false
  deriving Repr, BEq, Inhabited
@[inline] def Fighter.alive {K : Type} (f : Fighter K) : Bool := 0 < f.health

/-- The damage of an attack with the tickets of each result. A miss is the damage zero. -/
structure Hit where
  rows : List (Nat × Nat)
  deriving Repr, BEq, Inhabited
namespace Hit
def total (h : Hit) : Nat := (h.rows.map (·.2)).sum
/-- The usual attack: a chance to hit and a chance that a hit is critical, both in percent. -/
def usual (chance damage : Nat) (critical : Nat := 0) (extra : Nat := 0) : Hit :=
  let p := min 100 chance; let c := min 100 critical
  ⟨[(0,10000-100*p),(damage,p*(100-c)),(damage+extra,p*c)]⟩
/-- An attack that always gives this damage. -/
def sure (damage : Nat) : Hit := ⟨[(damage,1)]⟩
def pick : List (Nat × Nat) → Nat → Nat
  | [],_ => 0
  | (d,n) :: l,k => if k < n then d else pick l (k-n)
/-- A roll never gives a damage that the table does not hold. -/
theorem pick_mem {l : List (Nat × Nat)} {k : Nat} (h : k < (l.map (·.2)).sum) : ∃ n, (pick l k,n) ∈ l ∧ 0 < n := by
  induction l generalizing k with
  | nil => simp at h
  | cons r l ih =>
    obtain ⟨d,n⟩ := r
    unfold pick
    split
    · exact ⟨n,by simp,by omega⟩
    · simp only [List.map_cons,List.sum_cons] at h
      obtain ⟨m,mem,pos⟩ := ih (k := k-n) (by omega)
      exact ⟨m,by simp [mem],pos⟩
/-- The chance of any damage. Show this number to the player. -/
def chance (h : Hit) : Rat := ((h.rows.filter (0 < ·.1)).map (·.2)).sum/(max 1 h.total : Nat)
/-- The chance to bring down a target with this health. -/
def fells (h : Hit) (health : Nat) : Rat := ((h.rows.filter (health ≤ ·.1)).map (·.2)).sum/(max 1 h.total : Nat)
/-- The mean damage in hundredths, rounded down, for the scores of computer players. -/
def worth (h : Hit) : Nat := 100*(h.rows.map fun (d,n) => d*n).sum/max 1 h.total
/-- The exact health of a target after one attack. Use it with `Chances.chain` for several attacks. -/
def left (h : Hit) (health : Nat) : Distribution Nat := (Distribution.ofEntries? (h.rows.map fun (d,n) => (health-d,n))).getD (.certain health)
/-- The exact chance to bring down a target with `n` equal attacks. -/
def fellsIn (h : Hit) (health n : Nat) : Rat := ((Chances.certain health).chain (fun _ x => h.left x) n).chance (· = 0)
/-- The exact mean damage. -/
def mean (h : Hit) : Rat := ((h.rows.map fun (d,n) => d*n).sum : Nat)/(max 1 h.total : Nat)
end Hit
/-- The exact health of the attacker and of the target after an attack and the answer of a target that survives. -/
def exchange (attack answer : Hit) (a d : Nat) : Chances (Nat × Nat) :=
  ((Chances.certain d).step attack.left).step (fun y => if y = 0 then .certain (a,y) else (answer.left a).map fun x => (x,y))

inductive Act where
  | wait
  | strike (target : Nat)
  /-- Shoot at the first enemy that comes into reach before the next turn of this unit. -/
  | ready
  /-- A skill of the game with its number and its target, for example to heal or to load. -/
  | use (skill target : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited
/-- Walk to a cell, then act. -/
structure Order where
  to_ : Nat
  act : Act := .wait
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Units that arrive at the end of a round. The player learns their cells `bell` rounds before. If a cell is not free, its unit waits for the next round. -/
structure Wave (K : Type) where
  round : Nat
  bell : Nat := 1
  fighters : List (Fighter K)
  deriving Repr, BEq, Inhabited

structure Battle (K : Type) where
  fighters : Array (Fighter K)
  dice : Dice
  /-- The dice of the players. -/
  mind : Dice := .ofSeed 0
  round : Nat := 1
  coming : List (Wave K) := []
  /-- Cells that the first side has touched. -/
  touched : List Nat := []
  won : Option Bool := none
  /-- Round, unit and order, the last one first. -/
  log : List (Nat × Nat × Order) := []
  /-- The shown chance and the result of each attack, the last one first. -/
  forecasts : List Forecast := []
  /-- Orders that the rules did not allow. The unit lost its turn. -/
  refused : Nat := 0
  deriving Inhabited

variable {K : Type} [Inhabited K]

namespace Battle
variable (b : Battle K)
@[inline] def unit (i : Nat) : Fighter K := b.fighters.getD i default
/-- The living units among the first `n`, before those of `l`. -/
@[specialize] private def gather (fighters : Array (Fighter K)) (p : Fighter K → Bool) : Nat → List (Nat × Fighter K) → List (Nat × Fighter K)
  | 0,l => l
  | n+1,l => gather fighters p n (match fighters[n]? with | some f => if f.alive && p f then (n,f) :: l else l | none => l)
/-- Living units with their numbers. -/
@[inline] def living (p : Fighter K → Bool := fun _ => true) : List (Nat × Fighter K) := gather b.fighters p b.fighters.size []
def side (s : Nat) : List (Nat × Fighter K) := b.living (·.side = s)
def against (s : Nat) : List (Nat × Fighter K) := b.living (·.side ≠ s)
def change (i : Nat) (f : Fighter K → Fighter K) : Battle K := {b with fighters := b.fighters.modify i f}
def wake (side group : Nat) : Battle K := {b with fighters := b.fighters.map fun f => if f.side = side && f.group = group then {f with awake := true} else f}
/-- Cells that hold somebody else. -/
def taken (i : Nat) : List Nat := (b.living.filter (·.1 ≠ i)).map (·.2.at_)
/-- Rounds and cells of the arrivals that the player knows now. -/
def warned : List (Nat × Nat) := (b.coming.filter fun w => w.round ≤ b.round+w.bell).flatMap fun w => w.fighters.map fun f => (w.round,f.at_)
end Battle

/-- The rules of a game. Only the first four entries are necessary. -/
structure Rules (K : Type) where
  links : Board.Links
  /-- The steps to enter a cell. Zero closes the cell for this kind. -/
  cost : K → Nat → Nat
  /-- The steps of a turn with an act at its end. -/
  steps : Battle K → Nat → Nat
  /-- The attack of a unit that stands on a cell against a target. `none` means that no attack is possible, for example without sight or without ammunition. -/
  attack : Fighter K → Fighter K → Nat → Option Hit
  /-- The steps of a turn without an act. -/
  dash : Battle K → Nat → Nat := steps
  /-- What a target does that survives an attack: its attack on the attacker. -/
  answer : Fighter K → Fighter K → Option Hit := fun _ _ => none
  /-- The shot of a unit that stands ready at an enemy that moves. -/
  react : Fighter K → Fighter K → Option Hit := fun _ _ => none
  /-- The unit can stand ready. -/
  guards : Fighter K → Bool := fun _ => false
  /-- The unit after an attack or a ready shot, for example with one bullet less. -/
  spent : Fighter K → Fighter K := id
  /-- Skills with their targets that a unit can use on a cell. -/
  skills : Battle K → Nat → Nat → List (Nat × Nat) := fun _ _ _ => []
  /-- Use a skill: the battle, the unit, the skill and the target. -/
  use : Battle K → Nat → Nat → Nat → Battle K := fun b _ _ _ => b
  /-- A sleeping unit notices an enemy. -/
  wakes : Fighter K → Fighter K → Bool := fun _ _ => false
  /-- The units of a round in the order of their turns. The usual order gives one side after the other. For an order by speed, sort `b.living` by the speed. -/
  queue : Battle K → List Nat := fun b => (b.living.mergeSort fun x y => x.2.side ≤ y.2.side).map (·.1)
  /-- The greatest distance at which a unit touches a cell, as cells next to each other. -/
  touch : Nat → Nat → Bool := fun c d => c = d

instance : Inhabited (Rules K) := ⟨{links := default,cost := fun _ _ => 0,steps := fun _ _ => 0,attack := fun _ _ _ => none}⟩
variable (r : Rules K)

/-! ## Legal orders -/

/-- The list holds this cell. A search asks this for each step, so the function is not general. -/
private def isShut : List Nat → Nat → Bool
  | [],_ => false
  | d :: l,c => c == d || isShut l c

/-- The movement range of a unit. Enemies close their cells. Friends do not. -/
def Rules.range (b : Battle K) (i budget : Nat) : Board.Range :=
  let f := b.unit i
  let shut := (b.against f.side).map (·.2.at_)
  Board.range r.links (fun c => if isShut shut c then 0 else r.cost f.kind c) f.at_ budget
/-- The acts of one unit, prepared for many cells. -/
structure Choices where
  acts : Nat → List Act
def Rules.choices (b : Battle K) (i : Nat) : Choices :=
  let f := b.unit i
  let foes := b.against f.side
  let ready := if r.guards f then [Act.wait,.ready] else [.wait]
  ⟨fun c => ready ++ (foes.filterMap fun (j,e) => if (r.attack f e c).isSome then some (.strike j) else none) ++ (r.skills b i c).map fun (s,j) => .use s j⟩
/-- The acts that a unit can do on a cell. -/
def Rules.acts (b : Battle K) (i c : Nat) : List Act := (r.choices b i).acts c
/-- The cells on which a unit can end its turn, with whether it can still act there. The nearest cells come first. -/
def Rules.stops (b : Battle K) (i : Nat) : Array (Nat × Bool) :=
  let steps := r.steps b i
  let way := r.range b i (max steps (r.dash b i))
  let taken := b.taken i
  way.cells.filterMap fun c => if taken.contains c then none else some (c,way.best.getD c 0 ≤ steps+1)
/-- All orders that a unit can get, the nearest cells first. The first one is to stay and wait. -/
def Rules.orders (b : Battle K) (i : Nat) : Array Order :=
  let can := r.choices b i
  (r.stops b i).flatMap fun (c,free) => if free then ((can.acts c).map (Order.mk c)).toArray else #[⟨c,.wait⟩]

/-! ## One turn -/

/-- Roll one attack. The struck group wakes. -/
def Rules.land (b : Battle K) (i j : Nat) (h : Hit) : Battle K :=
  let (k,dice) := b.dice.roll h.total
  let damage := Hit.pick h.rows k
  let t := b.unit j
  let b := {b with dice,forecasts := .event h.chance (damage ≠ 0) :: b.forecasts}
  let b := (b.change j fun f => {f with health := f.health-damage}).change i r.spent
  if t.awake then b else b.wake t.side t.group
/-- An attack and the answer of a target that survives it. -/
def Rules.strike (b : Battle K) (i j : Nat) : Battle K :=
  match r.attack (b.unit i) (b.unit j) (b.unit i).at_ with
  | none => b
  | some h =>
    let b := r.land b i j h
    if (b.unit j).alive then match r.answer (b.unit j) (b.unit i) with | some h => r.land b j i h | none => b else b
/-- Sleeping units that notice an enemy wake their group. -/
def Rules.alarm (b : Battle K) : Battle K :=
  b.living.foldl (init := b) fun b (i,_) => let f := b.unit i
    if !f.awake && (b.against f.side).any fun (_,e) => r.wakes f e then b.wake f.side f.group else b
/-- Walk cell by cell. Each enemy that stands ready shoots once, when its shot becomes possible. A sleeping group that notices the unit wakes and stops the walk. If another unit stands on that cell,
the walk goes on to the next free one. -/
def Rules.walk (b : Battle K) (i : Nat) (way : List Nat) : Battle K := Id.run do
  let mut b := b
  let mut seen := false
  for c in way do
    if seen && !(b.taken i).contains (b.unit i).at_ then return b
    b := b.change i fun f => {f with at_ := c}
    for (j,e) in b.against (b.unit i).side do
      if e.ready && (b.unit i).alive then
        if let some h := r.react e (b.unit i) then b := (r.land b j i h).change j fun f => {f with ready := false}
    if !(b.unit i).alive then return b
    let next := r.alarm b
    seen := seen || b.fighters.countP (·.awake) < next.fighters.countP (·.awake)
    b := next
  return b
/-- Carry out an order. If a group wakes and stops the walk, the act follows if it is possible from there. Otherwise a unit that wanted to act stands ready, if it can. The answer is `none` if the rules do not allow it: a dead unit, a cell out of reach or taken, or an act that is not possible there. -/
def Rules.obey? (b : Battle K) (i : Nat) (o : Order) : Option (Battle K) :=
  let steps := r.steps b i
  let way := r.range b i (if o.act = .wait then max steps (r.dash b i) else steps)
  match way.way? o.to_ with
  | none => none
  | some path =>
    if !(b.unit i).alive || (b.taken i).contains o.to_ || !(r.acts b i o.to_).contains o.act then none else
    let b := r.alarm (r.walk {b with log := (b.round,i,o) :: b.log} i path)
    let at_ := (b.unit i).at_
    let act := if at_ = o.to_ || o.act = .wait then o.act else let can := r.acts b i at_; if can.contains o.act then o.act else if can.contains .ready then .ready else .wait
    some <| if !(b.unit i).alive then b else match act with
      | .wait => b
      | .ready => b.change i fun f => {f with ready := true}
      | .strike j => r.strike b i j
      | .use s j => r.use b i s j

/-- A walk can go back until a die rolls, a group wakes or something is touched. Then the history starts again, so nobody can scout with undo. -/
def remember (u : Undo (Battle K)) (b : Battle K) : Undo (Battle K) :=
  if u.current.dice = b.dice && u.current.fighters.map (·.awake) == b.fighters.map (·.awake) && u.current.touched == b.touched then u.record b else .start u.limit b
/-- The number of units of a side that acted in each round, for the length of its phase on the screen. -/
def Battle.acted (b : Battle K) (side : Nat) : List Nat :=
  let l := b.log.filter fun (_,i,_) => (b.unit i).side = side
  ((List.range (b.round+1)).map fun n => l.countP (·.1 = n)).filter (0 < ·)

/-! ## Goals -/

/-- What the first side must do. -/
inductive Goal where
  /-- No enemy is left, and none comes. -/
  | rout
  /-- Touch each of these cells once, for example switches, doors or captives. -/
  | touch (cells : List Nat)
  /-- All living units stand on these cells, and no enemy stands on a cell of `free`. -/
  | leave (cells : List Nat) (free : List Nat := [])
  /-- No enemy reaches these cells until the end of a round. -/
  | hold (cells : List Nat) (round : Nat)
  /-- Somebody lives at the end of a round. -/
  | outlast (round : Nat)
  /-- Each unit of this group of the first side lives. It fails with the first loss and never ends a battle by itself. -/
  | protect (group : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited
/-- The goals of a mission: all of them together win. `limit` is the last round, and a mission without a win at its end is lost. -/
structure Task where
  goals : List Goal
  limit : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `some false` is a failure that nothing repairs. `none` is still open. `ended` tells that the round is over. -/
def Goal.state (b : Battle K) (ended : Bool) : Goal → Option Bool
  | .rout => if (b.against 0).isEmpty && b.coming.isEmpty then some true else none
  | .touch l => if l.all b.touched.contains then some true else none
  | .leave l free => if (b.side 0).all (fun (_,f) => l.contains f.at_) && !(b.against 0).any (fun (_,e) => free.contains e.at_) then some true else none
  | .hold l n => if (b.against 0).any fun (_,e) => l.contains e.at_ then some false else if ended && n ≤ b.round then some true else none
  | .outlast n => if ended && n ≤ b.round then some true else none
  | .protect g => if b.fighters.any fun f => f.side = 0 && f.group = g && !f.alive then some false else some true
/-- The first side loses without a living unit, with a failed goal or after the last round. So a battle is never won and lost at once. -/
def Task.judge (t : Task) (b : Battle K) (ended : Bool := false) : Option Bool :=
  let l := t.goals.map fun g => g.state b ended
  if (b.side 0).isEmpty || l.contains (some false) then some false
  else if l.all (· == some true) then some true
  else if ended && t.limit ≤ b.round then some false else none

/-! ## Rounds -/

/-- A computer player: the order for a unit. It gets own dice for mistakes. -/
abbrev Brain (K : Type) := Battle K → Nat → Dice → Order

/-- The turn of one unit. A sleeping or a dead unit does nothing. An order against the rules counts in `refused`. -/
def Rules.turn (t : Task) (brain : Brain K) (b : Battle K) (i : Nat) : Battle K :=
  if b.won.isSome || !(b.unit i).alive || !(b.unit i).awake then b else
  let b := b.change i fun f => {f with ready := false}
  let (_,mind) := b.mind.roll 2
  match r.obey? b i (brain b i b.mind) with
  | none => {b with refused := b.refused+1,mind}
  | some c =>
    let asked := (t.goals.flatMap fun | .touch l => l | _ => []).filter fun q => !c.touched.contains q && (c.side 0).any fun (_,f) => r.touch f.at_ q
    let c := {c with mind,touched := asked ++ c.touched}
    {c with won := t.judge c}
/-- Let due units arrive on free cells. The others wait. -/
def arrive (b : Battle K) : Battle K := Id.run do
  let mut b := b
  let mut late := []
  for w in b.coming do
    if b.round < w.round then late := w :: late; continue
    let mut rest := []
    for f in w.fighters do
      if (b.living fun g => g.at_ = f.at_).isEmpty then b := {b with fighters := b.fighters.push f} else rest := f :: rest
    if !rest.isEmpty then late := {w with fighters := rest.reverse} :: late
  return {b with coming := late.reverse}
/-- All turns of one round, the arrivals and the end of the round. A finished battle stays as it is. -/
def Rules.round (t : Task) (brain : Brain K) (b : Battle K) : Battle K :=
  if b.won.isSome then b else
  let b := (r.queue b).foldl (r.turn t brain) b
  if b.won.isSome then b else
  let b := arrive b
  match t.judge b true with | some w => {b with won := some w} | none => {b with round := b.round+1}
def Rules.rounds (t : Task) (brain : Brain K) : Nat → Battle K → Battle K
  | 0,b => b
  | n+1,b => Rules.rounds t brain n (r.round t brain b)
/-- A battle that the player saves after `m` rounds and loads later ends like a battle without a break. -/
theorem Rules.rounds_add (t : Task) (brain : Brain K) (m n : Nat) (b : Battle K) : r.rounds t brain (m+n) b = r.rounds t brain n (r.rounds t brain m b) := by
  induction m generalizing b with
  | zero => simp [rounds]
  | succ m ih => rw [Nat.succ_add]; exact ih _
/-- Play until the last round of the task. -/
def Rules.play (t : Task) (brain : Brain K) (b : Battle K) : Battle K := r.rounds t brain t.limit b
theorem Rules.round_done (t : Task) (brain : Brain K) (b : Battle K) (h : b.won.isSome = true) : r.round t brain b = b := by simp [round,h]

/-! ## Rules of enemies that the player can read -/

/-- Take the order with the highest score. The first one wins a tie, so a player who knows the score knows the order. -/
def Rules.best (score : Battle K → Nat → Order → Int) : Brain K := fun b i _ =>
  (best? (r.orders b i) (score b i)).getD ⟨(b.unit i).at_,.wait⟩
/-- Points for the orders of one unit in one turn, in two parts: the cell, and the act on that cell. Prepare everything that does not depend on the cell before you build it. -/
structure Points where
  place : Nat → Int
  act : Nat → Act → Int
/-- Like `best` with `Points`. The place counts once for all acts on it, so this is much faster. -/
def Rules.bestAt (points : Battle K → Nat → Points) : Brain K := fun b i _ =>
  let p := points b i
  let can := r.choices b i
  ((r.stops b i).foldl (init := ((none : Option Int),(⟨(b.unit i).at_,.wait⟩ : Order))) fun m (c,free) =>
    let base := p.place c
    (if free then can.acts c else [.wait]).foldl (init := m) fun m a =>
      let s := base+p.act c a
      if m.1.all (· < s) then (some s,⟨c,a⟩) else m).2
/-- One player for each side. -/
def sides (l : List (Brain K)) : Brain K := fun b i d => (l.getD (b.unit i).side fun b i _ => ⟨(b.unit i).at_,.wait⟩) b i d

/-- The orders that the game shows for a side now, for example as icons over the enemies. -/
def shown (brain : Brain K) (b : Battle K) (side : Nat) : List (Nat × Order) := ((b.side side).filter (·.2.awake)).map fun (i,_) => (i,brain b i b.mind)
/-- Play one round and compare the shown orders of a side with the real ones. The game shows them when the first unit of this side begins its turn. With `early` it shows them at the start of the
round, before the others move. The answer counts the orders with the same act, and all orders that the game had shown and that a living unit carried out. An order can change because an earlier unit
takes a cell or fells the target. -/
def Rules.kept (t : Task) (brain : Brain K) (b : Battle K) (side : Nat) (early : Bool := false) : Nat × Nat := Id.run do
  let mut b := b
  let mut told := if early then some (shown brain b side) else none
  let mut same := 0
  let mut all := 0
  for i in r.queue b do
    if (b.unit i).side = side && told.isNone then told := some (shown brain b side)
    let was := b.log.length
    b := r.turn t brain b i
    if (b.unit i).side = side && was < b.log.length then
      if let some o := (told.getD []).lookup i then
        all := all+1
        if (b.log.head?).any (·.2.2.act = o.act) then same := same+1
  return (same,all)

/-- The enemies of a unit as input for `Board.threatened`: each cell on which an awake enemy can stop next turn, with the cells on which it could then attack this unit. The answer holds each cell on
which an enemy hits the unit next turn, unless another unit of its side falls first and opens a way. It can hold a few more cells, because enemies can block each other. Cells of other units are not
in the answer, because the unit cannot stand there. -/
def Rules.dangers (b : Battle K) (victim : Nat) : List Board.Danger :=
  let v := b.unit victim
  let c := b.change victim fun f => {f with health := 0}
  let shut := b.taken victim
  let friends := (c.side v.side).map (·.2.at_)
  ((c.against v.side).filter (·.2.awake)).map fun (i,e) =>
    ⟨(r.range c i (r.steps c i)).cells.toList.filter (!friends.contains ·),fun s t => s ≠ t && !shut.contains t && (r.attack e {v with at_ := t} s).isSome⟩

/-! ## Checks of the data -/

inductive Issue where
  /-- A unit begins or arrives on a closed cell. -/
  | closed (round cell : Nat)
  | shared (cell : Nat)
  /-- The battle begins too late for the whole warning, or the wave is due already. -/
  | unwarned (round : Nat)
  /-- The wave comes after the last round. -/
  | never (round : Nat)
  /-- A goal asks for something later than the last round. -/
  | late (goal : Goal)
  /-- No unit of the first side can walk to this cell of a goal. -/
  | unreachable (cell : Nat)
  | noGoal
  deriving Repr, BEq
/-- Mistakes in a mission. An empty list does not say that the mission is fair. -/
def Rules.issues (t : Task) (b : Battle K) : List Issue :=
  let all := b.fighters.toList
  let ways := (b.side 0).map fun (_,f) => Board.range r.links (r.cost f.kind) f.at_ (r.links.whole (r.cost f.kind))
  (all.filterMap fun f => if r.cost f.kind f.at_ = 0 then some (.closed 0 f.at_) else none) ++
  (((all.map (·.at_)).eraseDups.filter fun c => 1 < all.countP (·.at_ = c)).map .shared) ++
  (b.coming.flatMap fun w => (if w.round < b.round+w.bell then [.unwarned w.round] else []) ++ (if t.limit ≤ w.round then [.never w.round] else []) ++
    w.fighters.filterMap fun f => if r.cost f.kind f.at_ = 0 then some (.closed w.round f.at_) else none) ++
  (if t.goals.all fun | .protect _ => true | _ => false then [.noGoal] else []) ++
  t.goals.flatMap fun g => match g with
    | .hold _ n | .outlast n => if t.limit < n then [.late g] else []
    | .touch l => (l.filter fun c => !ways.any fun w => w.cells.any fun d => r.touch d c).map .unreachable
    | .leave l _ => if ways.all fun w => l.any w.reaches then [] else (l.take 1).map .unreachable
    | _ => []
/-- Something that no battle should show: two living units on one cell, a unit on a closed cell, or an order against the rules. -/
def Rules.broken (b : Battle K) : Bool :=
  let l := b.living.map (·.2)
  0 < b.refused || (l.map (·.at_)).eraseDups.length ≠ l.length || l.any fun f => r.cost f.kind f.at_ = 0

end Gamelib.BoardBattle
