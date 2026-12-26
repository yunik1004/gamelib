import Gamelib.Simulation.Siege.Ways
import Gamelib.Verification.Balance.Lab

/-! Players for `Siege` that follow a list of orders, and lists from a sensible and from a careless player.

These players are guesses of a designer and not records of people. A win rate of `learner` belongs to `learner`. Compare it with real players as soon as you have records. -/

namespace Gamelib.Siege
variable {S : Type}

/-- A player who follows a list of orders and saves money for the next one. The player looks each `every` ticks and gives up to `most` orders at once. An order that is not possible, such as an upgrade on an empty pad, falls away.
`skills` gives for each skill the number of enemies near the goal at which the player uses it, and `none` for a skill that the player forgets. An enemy is near the goal on the last `late` percent of its first way. With `hurry` the player calls each wave as soon as possible. -/
structure Follow where
  orders : List Order
  skills : List (Option Nat) := []
  late : Nat := 25
  hurry : Bool := false
  every : Nat := 5
  most : Nat := 4
  deriving Repr, DecidableEq, Inhabited

private def spend (g : Siege) : Nat → Nat → List (Nat × Nat × Nat) → List Order → List Order → List Order × List Order
  | 0,_,_,out,l => (out.reverse,l)
  | _,_,_,out,[] => (out.reverse,[])
  | n+1,gold,own,out,o :: l =>
    let old := own.find? (·.1 = o.pad)
    let price := match o.act,old with
      | .build k,none => (g.towers[k]?).map fun t => ((t.stage 0).price,(o.pad,k,0) :: own)
      | .up s,some (_,k,level) => if (((g.tower k).next[level]?).getD []).contains s then some (((g.tower k).stage s).price,own.map fun e => if e.1 = o.pad then (o.pad,k,s) else e) else none
      | .sell,some _ => some (0,own.filter (·.1 ≠ o.pad))
      | _,_ => none
    match price with
    | none => spend g n gold own out l
    | some (p,own) => if gold < p then (out.reverse,o :: l) else spend g n (gold-p) own (o :: out) l

def follow (g : Siege) : Player S Follow := fun w m =>
  if w.time%max 1 m.every ≠ 0 then ([],m) else
  let (now,orders) := if m.orders.isEmpty then ([],[]) else spend g m.most w.gold (w.posts.toList.map fun p => (p.pad,p.tower,p.level)) [] m.orders
  let near := if m.skills.isEmpty then [] else w.walkers.toList.filter fun e => e.rest*100 ≤ e.long*m.late
  let cast := near.head?.bind fun e => (m.skills.zipIdx.find? fun (n,k) => n.any (· ≤ near.length) && (w.skills[k]?).any (· ≤ w.time)).map fun x => .cast x.2 e.at_
  (now.map .order ++ cast.toList ++ (if m.hurry && w.queue.isEmpty && w.begins ≤ w.time then [.call] else []),{m with orders})

/-- Play a map with a list of orders up to `limit` ticks. -/
def play (g : Siege) (r : Rules S) (f : Field) (m : Follow) (limit : Nat := 20000) : Run S Follow := g.run r f (follow g) limit (g.begin_ r f m)

/-- Centimeters of all ways within `range` of each pad. A pad beside two ways counts both. -/
def Field.worth (f : Field) (range : Nat) (ways : List Way := f.ways) : List Nat :=
  f.pads.toList.map fun p => (ways.map fun w => w.points.toList.countP (p.within · range)*w.grain).sum

/-- The towers that a map offers. -/
def Field.choices (g : Siege) (f : Field) : List Nat := if f.offer.isEmpty then List.range g.towers.length else f.offer

/-- Orders of a new player with sense. The player builds on one of the `among` best free pads and spends `upgrades` percent of the orders on a chance upgrade of an own tower. The first two orders are always towers.
`worth` compares the pads, for example `Field.worth`. The kind of tower is a chance choice of the offer. -/
def learner (g : Siege) (f : Field) (worth : List Nat) (dice : Lab.Dice) (count : Nat := 18) (among : Nat := 5) (upgrades : Nat := 50) : List Order := Id.run do
  let a := worth.toArray
  let offer := f.choices g
  let mut free := (List.range f.pads.size).mergeSort fun x y => (a[y]?).getD 0 ≤ (a[x]?).getD 0
  let mut own : List (Nat × Nat × Nat) := []
  let mut out := #[]
  let mut d := dice
  for _ in [0:count] do
    let (up,d') := d.chance upgrades
    let (x,d') := d'.roll 1000
    let (y,d') := d'.roll 1000
    d := d'
    let options (e : Nat × Nat × Nat) := ((g.tower e.2.1).next[e.2.2]?).getD []
    let ready := own.filter fun e => !(options e).isEmpty
    if (up || free.isEmpty) && 2 ≤ own.length && !ready.isEmpty then
      let e := ready.getD (x%ready.length) default
      let s := (options e).getD (y%(options e).length) 0
      own := own.map fun o => if o.1 = e.1 then (o.1,o.2.1,s) else o
      out := out.push ⟨e.1,.up s⟩
    else if !free.isEmpty && !offer.isEmpty then
      let pad := free.getD (x%min (max 1 among) free.length) 0
      let k := offer.getD (y%offer.length) 0
      free := free.erase pad
      own := (pad,k,0) :: own
      out := out.push ⟨pad,.build k⟩
  return out.toList

/-- Orders of a careless player: any tower on any pad, and no upgrade. -/
def careless (g : Siege) (f : Field) (dice : Lab.Dice) (count : Nat := 18) : List Order :=
  let offer := f.choices g
  ((List.range count).foldl (init := ([],dice)) fun (l,d) _ =>
    let (x,d) := d.roll f.pads.size
    let (y,d) := d.roll offer.length
    (⟨x,.build (offer.getD y 0)⟩ :: l,d)).1

/-- The reports of `count` players with the seeds from `first` on. `mind` makes the player of a seed. Eight tasks share the work.
A game stops after `limit` ticks. Look at `unfinished` before you read a rate. -/
def sample (g : Siege) (r : Rules S) (f : Field) (mind : Lab.Dice → Follow) (count : Nat) (first : Nat := 0) (limit : Nat := 20000) : List Report :=
  Lab.sweep count fun k => (g.play r f (mind (.ofSeed (first+k))) limit).report f

def wins (l : List Report) : Nat := l.countP (·.won)
/-- Won games out of all games. A game that the limit of ticks stopped counts as not won. -/
def rate (l : List Report) : Rat := (wins l : Rat)/l.length
/-- Games that the limit of ticks stopped. If this is not zero, raise the limit, or look for a game that never ends. -/
def unfinished (l : List Report) : Nat := l.countP (!·.ended)

/-- Of the players who lost a life in the first `waves` waves, the share that still wins, and their number. -/
def comeback (l : List Report) (waves : Nat) : Rat × Nat := let hurt := l.filter fun r => 0 < (r.lost.take waves).sum; (rate hurt,hurt.length)

end Gamelib.Siege
