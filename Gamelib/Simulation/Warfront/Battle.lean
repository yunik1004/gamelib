import Gamelib.Simulation.Warfront.Tick
import Gamelib.Verification.Balance.Match
import Gamelib.Verification.Balance.Party

/-! Whole battles: games with players for any number of sides, a report that explains a result, clashes of two armies with equal prices, and mistakes in the data. -/

namespace Gamelib.Warfront
open Lab (Dice Player Mind)

/-! ## Games -/

/-- The record of one battle. Sides are numbers. `course` holds the worth of the army of each side after each choice of the players.
`dealt` counts damage by side, kind and kind of the victim, as in `World`. `used` counts the choices of each side by name, such as cards or things made. A record with `swapped` names the sides in the other order than the seats of the game. -/
structure Report where
  names : Array String
  /-- The winners. An empty list is a draw, and `none` means that the limit stopped the game. -/
  won : Option (List Nat)
  ticks : Nat
  course : Array (Array Int)
  dealt : Array Nat
  healed : Array Nat
  falls : Array Fall
  first : Array (Option Nat)
  used : Array (List (String × Nat))
  /-- The price of each kind. -/
  worths : Array Nat
  swapped : Bool := false
  deriving Repr, Inhabited, DecidableEq

namespace Report
variable (r : Report)
def seat (side : Nat) : Nat := if r.swapped then 1-side else side
def winner (side : Nat) : Bool := r.won.any (·.contains (r.seat side))
/-- The first side won, the second one won, or nobody did. -/
def result : Option Bool := match r.winner 0,r.winner 1 with | true,false => some true | false,true => some false | _,_ => none
/-- The limit stopped the game. -/
def stopped : Bool := r.won.isNone
/-- Damage of a kind of a side to all kinds, or to the kinds in `to`. -/
def damage (side : Nat) (kind : String) (to : String → Bool := fun _ => true) : Nat :=
  let n := r.names.size
  match r.names.findIdx? (· == kind) with
  | some k => (((List.range n).filter fun j => (r.names[j]?).any to).map fun j => r.dealt.getD ((r.seat side*n+k)*n+j) 0).sum
  | none => 0
/-- Health that a kind of a side gave to its allies or got back. -/
def mended (side : Nat) (kind : String) : Nat := (r.names.findIdx? (· == kind)).elim 0 fun k => r.healed.getD (r.seat side*r.names.size+k) 0
/-- The kinds of a side with their damage, the greatest one first. -/
def sources (side : Nat) : List (String × Nat) := ((r.names.toList.map fun k => (k,r.damage side k)).filter (0 < ·.2)).mergeSort fun a b => b.2 ≤ a.2
/-- The price of all own bodies that fell. -/
def lost (side : Nat) : Nat := r.falls.foldl (fun n f => if f.who.side = r.seat side then n+r.worths.getD f.who.kind 0 else n) 0
/-- The price of the bodies that a side, or one kind of it, brought down. -/
def felled (side : Nat) (kind : Option String := none) : Nat :=
  r.falls.foldl (fun n f => if f.by_.any (fun s => s.side = r.seat side && kind.all fun k => r.names[s.kind]? == some k) then n+r.worths.getD f.who.kind 0 else n) 0
/-- What a side brought down for one unit of what it lost. A side without a loss counts a loss of one. -/
def trade (side : Nat) : Rat := (r.felled side : Rat)/max 1 (r.lost side)
/-- The tick of the first damage of a side. -/
def strikes (side : Nat) : Option Nat := r.first.getD (r.seat side) none
def uses (side : Nat) (name : String) : Nat := ((r.used.getD (r.seat side) []).lookup name).getD 0
def leads : List Int := r.course.toList.map fun a => a.getD (r.seat 0) 0-a.getD (r.seat 1) 0
end Report

/-- `Lab.rate` counts a stopped battle as a draw. Read `Report.stopped` too. `Course.settled` tells when a battle was decided, in choices of the players. -/
instance : Lab.Match Report := {won := Report.result,began := fun r => !r.swapped,course := fun r => ⟨r.leads,r.result⟩}

/-- A game around a battle. `S` is the whole state, `M` all that a player does at one moment and `V` what a side sees. One step is the time between two choices. `over` names the winners at the end.
`worth` is the number that the course of the report shows, and `used` counts choices by name. -/
structure Contest (S M V : Type) where
  war : War
  world : S → World
  view : Nat → S → V
  step : S → Array (Option M) → S
  over : S → Option (List Nat)
  sides : Nat := 2
  worth : S → Nat → Int := fun s i => war.army (world s) i
  used : S → Nat → List (String × Nat) := fun _ _ => []

namespace Contest
variable {S M V : Type} (g : Contest S M V)

def report (s : S) (won : Option (List Nat)) (course : Array (Array Int) := #[]) : Report :=
  let w := g.world s
  {names := g.war.rules.kinds.map (·.name),won,ticks := w.time,course,dealt := w.dealt,healed := w.healed,falls := w.falls,first := w.first
   used := (Array.range g.sides).map (g.used s),worths := g.war.rules.kinds.map (·.worth)}

/-- The same game for any driver of `Lab`. -/
def table : Lab.Party S M V := {seats := g.sides,view := g.view,step := g.step,over := g.over,worth := g.worth}
/-- Play until the end or for at most `limit` steps with the rules of `Lab.Party.play`, and make the report of the battle. -/
def play (players : Array (Player V M)) (s : S) (seed : Dice) (limit : Nat) : S × Report :=
  let r := g.table.play players s seed limit
  (r.state,g.report r.state r.won r.course)
/-- The same game for the players of `Lab`, with two sides. -/
def duel : Lab.Game S M V := g.table.duel
end Contest

/-- Games of two players for the seeds from `first` on, with a change of seats after each game. `play a b seed` plays one whole game with `a` in the first seat. The records name `a` first.
Write a definition for `play` that builds its rules itself. Then the workers share nothing and do not wait for each other. -/
@[macro_inline] def matches_ {P : Type} (play : P → P → Nat → Report) (a b : P) (runs : Nat) (first : Nat := 0) (tasks : Nat := 8) : List Report :=
  Lab.sweep runs (fun k => if k%2 = 1 then {play b a (first+k) with swapped := true} else play a b (first+k)) tasks

/-- `matches_` for many pairs with the same seeds. Each entry holds one pair and its own `play`. All games wait in one row, so no worker waits for the slowest game of a pair. -/
@[macro_inline] def pairings {P : Type} (l : List ((P → P → Nat → Report) × P × P)) (runs : Nat) (first : Nat := 0) (tasks : Nat := 64) : List (List Report) :=
  let games := (Lab.sweep (l.length*runs) (fun i => match l[i/runs]? with
    | some (play,a,b) => let k := i%runs; if k%2 = 1 then {play b a (first+k) with swapped := true} else play a b (first+k)
    | none => default) tasks).toArray
  (List.range l.length).map fun i => (games.extract (i*runs) ((i+1)*runs)).toList

/-! ## Clashes -/

/-- Some bodies of one kind. Groups stand in rows, the first group in the front. -/
structure Group where
  kind : String
  count : Nat := 1
  gear : Boost := {}
  deriving Repr, DecidableEq, Inhabited

/-- What is left after a clash: the worth of both armies before and after it, and its ticks. `ended` is false if both sides still have an army. -/
structure Clash where
  before : Nat × Nat
  after : Nat × Nat
  ticks : Nat
  ended : Bool
  deriving Repr, DecidableEq, Inhabited
/-- The part of its army that the first side keeps, minus the same part of the second side, in percent. -/
def Clash.score (c : Clash) : Int := (100*c.after.1/max 1 c.before.1 : Nat)-(100*c.after.2/max 1 c.before.2 : Nat)

namespace War
variable (g : War)

/-- Place an army with its front at `at_`. The front looks to the right for `ahead`, and to the left otherwise. A row holds up to `row` bodies. -/
def deploy (w : World) (side : Nat) (l : List Group) (at_ : Spot) (ahead : Bool) (order : Spot → Order := .push) (row : Nat := 8) : World := Id.run do
  let mut w := w
  let mut depth : Int := 0
  let face : Int := if ahead then 1 else -1
  for x in l do
    let k := g.rules.kind x.kind
    let r : Int := (g.kind k).radius
    let mut left := x.count
    while 0 < left do
      let n := min left (max 1 row)
      for i in [0:n] do
        let at_ := (at_.1-face*(depth+r),at_.2+face*((2*(i : Int)-(n-1 : Nat))*(r+2)))
        w := (g.add w k side at_ (order at_) x.gear).1
      depth := depth+2*r+5
      left := left-n
  return w

/-- The side still has a body that can strike. -/
def alive (w : World) (side : Nat) : Bool := w.bodies.any fun b => b.side = side && !(g.kind b.kind).attacks.isEmpty

/-- Two armies meet on an open field, `gap` centimeters apart, and walk toward each other. No player gives a command. -/
def clash (a b : List Group) (gap : Nat := 700) (limit : Nat := 1500) (seed : Nat := 0) : Clash := Id.run do
  let mid : Spot := (g.ground.wide/2,g.ground.deep/2)
  let w := g.deploy (g.empty 2 (.ofSeed seed)) 0 a (mid.1-(gap/2 : Nat),mid.2) true fun p => .push (mid.1+(gap/2 : Nat),p.2)
  let mut w := g.deploy w 1 b (mid.1+(gap/2 : Nat),mid.2) false fun p => .push (mid.1-(gap/2 : Nat),p.2)
  let all (w : World) := (g.army w 0 fun _ => true,g.army w 1 fun _ => true)
  let before := all w
  for _ in [0:limit] do
    if !g.alive w 0 || !g.alive w 1 then return {before,after := all w,ticks := w.time,ended := true}
    w := g.tick w
  return {before,after := all w,ticks := w.time,ended := false}
end War

/-- Everybody against everybody for the same price. -/
structure Counters where
  kinds : List String
  /-- The score of the row against the column, from -100 to 100. -/
  score : Array (Array Int)
  /-- Pairs without a decision in time. -/
  open_ : List (String × String)
  deriving Repr, Inhabited, DecidableEq

/-- Clashes of armies of one kind each, each for about `budget`. A kind that costs more than the budget comes alone, so take a budget well above all prices. -/
def Rules.counters (r : Rules) (kinds : List String) (budget : Nat) (gap : Nat := 700) (limit : Nat := 1500) (ground : Ground := {wide := 3000,deep := 3000}) (tasks : Nat := 8) : Counters := Id.run do
  let l := kinds.toArray
  let n := l.size
  let rows := Lab.sweep (n*n) (tasks := tasks) fun i =>
    if i/n < i%n then
      let g := r.on ground
      let army (k : String) : List Group := [{kind := k,count := max 1 ((budget+(g.kind (r.kind k)).worth/2)/max 1 (g.kind (r.kind k)).worth)}]
      let c := g.clash (army (l.getD (i/n) "")) (army (l.getD (i%n) "")) gap limit
      (c.score,c.ended)
    else (0,true)
  let rows := rows.toArray
  let at_ (i j : Nat) : Int × Bool := rows.getD (i*n+j) (0,true)
  return {kinds,score := (Array.range n).map fun i => (Array.range n).map fun j => if i < j then (at_ i j).1 else -(at_ j i).1
          open_ := (List.range n).flatMap fun i => (List.range n).filterMap fun j => if i < j && !(at_ i j).2 then some (l.getD i "",l.getD j "") else none}

namespace Counters
variable (c : Counters)
def look (a b : String) : Int := (c.score.getD (c.kinds.idxOf a) #[]).getD (c.kinds.idxOf b) 0
/-- The score as a rate between zero and one, for `Lab.uncountered`, `Lab.outclassed` and `Lab.cycles`. -/
def rate (a b : String) : Rat := (100+c.look a b)/200
/-- Kinds that lose to nobody by more than `margin`. No player needs another kind. -/
def rulers (margin : Int := 0) : List String := c.kinds.filter fun a => c.kinds.all fun b => -margin ≤ c.look a b
/-- Kinds that beat nobody by more than `margin`. They need another reason, such as a range over buildings. -/
def victims (margin : Int := 0) : List String := c.kinds.filter fun a => c.kinds.all fun b => c.look a b ≤ margin
/-- The best answer to each kind, for the same price. -/
def answers : List (String × String) := c.kinds.filterMap fun a => ((c.kinds.filter (· != a)).foldl (fun (b : Option String) x => if b.all fun b => c.look b a < c.look x a then some x else b) none).map (a,·)
end Counters

/-! ## Mistakes in the data -/

inductive Issue where
  | twice (name : String)
  /-- A word of the first name does not exist: a mood or a kind of a power. -/
  | unknown (at_ word : String)
  | health (kind : String)
  /-- An attack without damage, moods or time. -/
  | attack (kind : String)
  /-- No attack of the kind hits any kind. -/
  | harmless (kind : String)
  /-- No kind can hurt this one, so a battle can go on for ever. -/
  | untouched (kind : String)
  /-- A power that no fuel and no moment ever start. -/
  | idle (kind power : String)
  /-- A mood that no attack and no power gives. -/
  | unused (mood : String)
  /-- The body does not see as far as it shoots. -/
  | blind (kind : String)
  /-- A corner of a lane lies in a rock or outside of the field, or no way joins two corners. -/
  | lane (lane corner : Nat)
  /-- A power that calls its own kind can fill the field without an end. -/
  | breeds (kind : String)
  deriving Repr, DecidableEq

/-- Mistakes in the rules. An empty list does not say that the battle is good. -/
def Rules.issues (r : Rules) : List Issue :=
  let kinds := r.kinds.toList
  let names := kinds.map (·.name)
  let g := r.on {wide := 0,deep := 0}
  let acts := kinds.flatMap fun k => k.powers.toList.flatMap fun p => p.acts.map (k,p,·)
  let given := (kinds.flatMap fun k => k.attacks.flatMap fun a => a.gives.map fun (m,_) => (k.name,m)) ++ acts.filterMap fun (k,_,a) => match a with | .give m _ _ => some (k.name,m) | _ => none
  let moods := r.moods.toList.map (·.name)
  let hurts (k : Kind) := k.powers.any fun p => p.acts.any (· matches .hurt ..)
  let called (k : Kind) := k.powers.toList.flatMap fun p => p.acts.filterMap fun a => match a with | .call n _ => some n | _ => none
  (names.filter fun n => 1 < names.count n).eraseDups.map .twice ++ (moods.filter fun n => 1 < moods.count n).eraseDups.map .twice ++
  (given.filter fun (_,m) => !moods.contains m).map (fun (k,m) => .unknown k m) ++
  (acts.filterMap fun (k,_,a) => match a with | .call n _ => if names.contains n then none else some (.unknown k.name n) | _ => none) ++
  (kinds.filter (·.health = 0)).map (.health ·.name) ++
  (kinds.filter fun k => k.attacks.any fun a => a.every = 0 || a.count = 0 || a.luck = 0 || (a.damage = 0 && a.gives.isEmpty)).map (.attack ·.name) ++
  (kinds.zipIdx.filter fun (k,i) => !k.attacks.isEmpty && !(g.able.getD i #[]).any id).map (fun (k,_) => .harmless k.name) ++
  (kinds.zipIdx.filter fun (k,j) => k.life = 0 && !(g.able.any fun row => row.getD j false) && !kinds.any hurts).map (fun (k,_) => .untouched k.name) ++
  (kinds.flatMap fun k => (k.powers.toList.filter fun p => p.acts.isEmpty || k.tank.most < p.fuel || (0 < p.fuel && k.tank.start < p.fuel && k.tank.strike = 0 && k.tank.hurt = 0 && k.tank.every = 0)).map fun p => .idle k.name p.name) ++
  (moods.filter fun m => !given.any (·.2 == m)).map .unused ++
  (kinds.filter fun k => 0 < k.speed && k.attacks.any fun a => k.sight < a.range).map (.blind ·.name) ++
  (kinds.filter fun k => (called k).contains k.name).map (.breeds ·.name)

/-- Mistakes in the ground: corners of lanes that nobody can reach. -/
def Ground.issues (f : Ground) (r : Rules := {kinds := #[]}) : List Issue :=
  let g := r.on f
  f.lanes.toList.zipIdx.flatMap fun (l,i) => l.toList.zipIdx.filterMap fun (p,j) =>
    if !g.open_ p || (0 < j && g.rocky && FlatGround.Cells.nowhere ≤ (g.distances (g.cellOf (l.getD 0 p))).getD (g.cellOf p) FlatGround.Cells.nowhere) then some (.lane i j) else none

end Gamelib.Warfront
