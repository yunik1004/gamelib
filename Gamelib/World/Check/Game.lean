import Gamelib.Verification.Balance.Party
import Gamelib.Verification.Balance.Stored
import Gamelib.World.Rule

/-! A game for the checks: any list of rules, a start for each seed, and an end. All checks of this folder read this one description. They never ask which rules the game uses.

`Game.play` plays one seed with the computer players that are among the rules. `Game.wins` and `Game.claim` give such games to the trials of `Lab`, for example to `StoredTrials`. `Game.party` lets
players of `Lab` take the place of things in the world, with any number of seats and sides.

Limits: a trial holds for the players and the seeds that it used. It does not predict people. -/

namespace Gamelib.World.Check

/-- The result of one game. `won` names the winners. An empty list is a draw or a common defeat, and `none` means that the time ended first. `course` holds the worth of each side at each second. -/
structure Result where
  won : Option (List String)
  seconds : Float
  course : Array (Array Float) := #[]
  last : World
  deriving Inhabited

/-- A game with one end.
* `start` gives the world of a seed. The checks write the seed into the world, so the dice of all rules follow from it.
* `limit` is the longest time of a game in seconds.
* `over` names the winners: sides, or names of things. Put points and rounds into the world, as meters or goods, so that `over` can read them.
* `sides` lists all that can win. `worth` is the standing of a side in any unit. A greater number is better. -/
structure Game (σ : Type) where
  rules : Rule σ
  start : Nat → World
  limit : Float := 60
  over : World → Option (List String) := fun _ => none
  sides : List String := []
  worth : World → String → Float := fun _ _ => 0

namespace Game
variable {σ : Type} (g : Game σ)

/-- The world of a seed, ready to run. -/
def begin_ (seed : Nat) : World := ready {g.start seed with seed}
/-- The world and the memory of the rules at the start, for example as the first state of `party`. -/
def both (seed : Nat) : World × σ := let w := g.begin_ seed; (w,g.rules.start w)

/-- Play one seed until the end or the limit. -/
def play (seed : Nat) : Result := Id.run do
  let (w₀,s₀) := g.both seed
  let mut w := w₀
  let mut s := s₀
  let mut course := #[]
  let each := w.ticks 1
  for k in [0:w.ticks g.limit] do
    if let some won := g.over w then return {won := some won,seconds := w.time,course,last := w}
    if k % each = 0 then course := course.push (g.sides.toArray.map (g.worth w))
    (w,s) := step g.rules w s
  return {won := g.over w,seconds := w.time,course,last := w}

/-- This side wins the game with this seed, alone or with others. Give it to `Lab.trial`, `Claim.clearly` or `StoredTrials`. -/
def wins (side : String) (seed : Nat) : Bool := (g.play seed).won.any (·.contains side)
/-- The results of the seeds `first` to `first + n - 1`. -/
@[inline] def results (n : Nat) (first : Nat := 0) (tasks : Nat := 8) : List Result := Lab.sweep n (fun k => g.play (first+k)) tasks
/-- A claim about the share of games that a side wins. `test` must ask for a clear verdict, such as `(·.between (2/5) (3/5))`. -/
def claim (side : String) (n : Nat) (test : Lab.Wins → Bool) : Lab.Claim := .clearly n (g.wins side) test

end Game

/-- The won games of a side. -/
def winsOf (side : String) (l : List Result) : Lab.Wins := ⟨l.countP fun r => r.won.any (·.contains side),l.length⟩
/-- The games that the time limit stopped. -/
def unfinished (l : List Result) : Lab.Wins := ⟨l.countP (·.won.isNone),l.length⟩

/-- How often the side that led after a part of the game also wins. Count only games in which one side led alone at that time. A share near one means that a lead decides the rest of the game.
Compare it with one divided by the number of sides. -/
def leaders (sides : List String) (part : Rat) (l : List Result) : Lab.Wins :=
  let found := l.filterMap fun r => do
    let won ← r.won
    let now ← r.course[(part*(r.course.size-1 : Nat)).floor.toNat]?
    let most ← now.foldl (fun m x => some ((m.map (max x)).getD x)) none
    let [k] := (List.range now.size).filter fun k => now.getD k 0 == most | none
    return won.contains (sides.getD k "")
  ⟨found.countP id,found.length⟩

/-- What a player wants until the next choice: `hold` are orders for each tick, such as `go`, and `once` are orders for the first tick, such as `jump`. The seat fills in `who`. -/
structure Move where
  hold : Array Order := #[]
  once : Array Order := #[]
  deriving Repr, BEq, Inhabited

/-- One tick with orders from outside. They count at once, like the orders that computer players gave in the last tick. -/
def stepWith (r : Rule σ) (orders : Array Order) (w : World) (s : σ) : World × σ := step r {w with orders := w.orders ++ orders} s

/-- The game for players of `Lab`. Each seat is the name of a thing. A player chooses each `every` seconds, sees what `view` gives, and its thing carries out the move until the next choice.
A thing that
is gone chooses nothing. A seat wins if `over` names it or its side. -/
def Game.party {σ V : Type} (g : Game σ) (seats : List String) (every : Float) (view : World → Id → V) : Lab.Party (World × σ) Move V where
  seats := seats.length
  asks s i := ((seats[i]?).bind s.1.find?).isSome
  view i s := view s.1 (((seats[i]?).bind s.1.find?).getD 0)
  step s moves := Id.run do
    let given (f : Move → Array Order) : Array Order := (seats.zipIdx.toArray).flatMap fun (n,i) => match s.1.find? n,(moves[i]?).join with
      | some who,some m => (f m).map ({· with who})
      | _,_ => #[]
    let hold := given (·.hold)
    let mut (w,m) := stepWith g.rules (hold ++ given (·.once)) s.1 s.2
    for _ in [1:w.ticks every] do
      if (g.over w).isSome then break
      (w,m) := stepWith g.rules hold w m
    return (w,m)
  over s := (g.over s.1).map fun won => (List.range seats.length).filter fun i =>
    let name := seats.getD i ""
    won.contains name || s.1.things.any fun t => t.name == name && t.side != "" && won.contains t.side
  worth s i := match (seats[i]?).bind fun n => s.1.things.find? (·.name == n) with
    | some t => (100*g.worth s.1 (if g.sides.contains t.name then t.name else t.side)).round.toInt64.toInt
    | none => 0

end Gamelib.World.Check
