import Gamelib.Verification.Balance.Party
import Std.Data.HashMap

/-! A strong player for any game of `Lab.Party`: turns or moves at the same time, chance, any number of seats and hidden cards. The player imagines a whole state that fits its view, tries a line
of moves in it, and repeats this. It
remembers for each seat and each view which move did best, so later tries follow better and better answers of all seats.

* The player gets a view and never the state. `blind` says it: two states with the same view give the same move. A state from `imagine` must fit the view, and `Thinker.misfits` tests this.
* The move is only as good as `moves`, `imagine`, the budget and the values at the cut. More tries find deeper answers. No budget proves that a move is the best one, and moves at the same time or
  bluffs can need a mix that this search does
  not find. `Study` finds such mixes for small games.
* The imagined states do not weigh what the other seats did before. If a bet speaks for a good hand, `imagine` must know it. -/

namespace Gamelib.Lab
variable {S M V : Type}

/-- The points of a seat at the end: 1000 for a winner, 1000 below zero for a loser. A draw and a game that goes on count zero. -/
def Party.points (g : Party S M V) (i : Nat) (s : S) : Int := match g.over s with
  | none | some [] => 0
  | some l => if l.contains i then 1000 else -1000

/-- A `Game` as a `Party`. The state keeps the dice of the game. A game for one has one seat. -/
def Game.party (g : Game S M V) (seats : Nat := 2) : Party (S × Dice) M V where
  seats
  asks s i := (g.turn s.1).asks (i = 0)
  view i s := g.view (i = 0) s.1
  step s l := g.step s.1 (l.getD 0 none) (l.getD 1 none) s.2
  over s := (g.over s.1).map fun | .won first => [if first then 0 else 1] | .draw => []
  worth s i := if i = 0 then g.lead s.1 else -g.lead s.1

/-- What a player needs to think about a game.
* `who` reads from the view whose view it is. A view without this fact can hold the number of the seat.
* `moves` lists the moves of the seat, the most promising ones first. It must not be empty while the seat is asked.
* `imagine` makes a whole state from a view. It fills the hidden parts and all dice of the state by chance.
* `key` is a number for the view. Two views with the same number share what the player learned, so leave out what does not matter, such as the order of a hand.
* `worth` rates a state for a seat, on the scale of 1000 points for a win. It counts at the end and where a try stops. -/
structure Thinker (S M V : Type) where
  game : Party S M V
  who : V → Nat
  moves : V → Array M
  imagine : V → Dice → S
  key : V → UInt64
  worth : Nat → S → Int := game.points

/-- The budget of one choice. -/
structure Effort where
  /-- Lines of moves that the player tries. -/
  tries : Nat := 400
  /-- Steps of one try. Then `worth` rates the state. -/
  depth : Nat := 200
  /-- How much a move with few tries attracts the player, on the scale of the points. A small number trusts early results. If a game can win or lose more than 1000 points, raise it in the same
  way. -/
  curious : Nat := 1000
  /-- With a number above zero, a view starts with this many moves and gets as many again each time its tries double. Use it for long lists with the best moves first. -/
  widen : Nat := 0
  /-- Percent of the tries that start from the view of another seat. The other seats learn only there, so they do not play as if they knew your cards. Zero is right for a game without secrets. -/
  doubt : Nat := 0
  /-- Choose by chance in proportion to the tries, not always the move with the most tries. -/
  mixed : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What the player learned about one view: for each move the tries and the sum of the points. -/
structure Thought where
  visits : Nat := 0
  tries : Array Nat
  sums : Array Int
  deriving Repr, Inhabited
abbrev Tree := Std.HashMap UInt64 Thought

namespace Thought
@[inline] private def root (n : Nat) : Nat := n.toUInt64.toFloat.sqrt.toUInt64.toNat
/-- The next move to try: a new one first, and then the one with the best mean plus a bonus for few tries. -/
def next (t : Thought) (curious widen : Nat) : Nat := Id.run do
  let open_ := if widen = 0 then t.tries.size else min t.tries.size (widen*(1+(t.visits+1).log2))
  let bonus := curious*curious*(t.visits+1).log2
  let mut best := 0
  let mut top : Int := 0
  for i in [0:open_] do
    let n := t.tries.getD i 0
    if n = 0 then return i
    let v := (t.sums.getD i 0)/(n : Int)+(root (bonus/n) : Int)
    if i = 0 || top < v then
      best := i
      top := v
  return best
def learn (t : Thought) (i : Nat) (points : Int) : Thought := {visits := t.visits+1,tries := t.tries.modify i (·+1),sums := t.sums.modify i (·+points)}
/-- The move with the most tries. The better mean wins a tie. -/
def best (t : Thought) : Nat := ((Array.range t.tries.size).foldl (init := ((0 : Nat),(0 : Nat),(0 : Int))) fun b i =>
  let n := t.tries.getD i 0
  let v := (t.sums.getD i 0)/(max 1 n : Nat)
  if b.2.1 < n || (n = b.2.1 && 0 < n && b.2.2 < v) then (i,n,v) else b).1
end Thought

namespace Thinker
variable (t : Thinker S M V)

@[inline] def slot (i : Nat) (v : V) : UInt64 := scramble (t.key v+(i+1).toUInt64*0x9E3779B97F4A7C15)

/-- One try from a state. Each seat follows what it learned until it meets a new view, and then `rest` plays for it. A seat with a player in `foes` always plays as this player. `learns` names the
seats that remember the result. -/
def line (e : Effort) (rest : Player V M) (foes : Array (Option (Player V M))) (learns : Nat → Bool) (s : S) (dice : Dice) (tree : Tree) : Tree := Id.run do
  let g := t.game
  let mut s := s
  let mut minds : Array Mind := (Array.range g.seats).map (Party.mind dice)
  let mut fresh : Array Bool := .replicate g.seats false
  let mut path : Array (Nat × UInt64 × Nat × Nat) := #[]
  for _ in [0:e.depth] do
    if (g.over s).isSome then break
    let mut out : Array (Option M) := #[]
    for i in [0:g.seats] do
      if !g.asks s i then
        out := out.push none
        continue
      let v := g.view i s
      let mind := minds.getD i default
      if let some p := foes.getD i none then
        let (x,m) := p.choose v mind
        minds := minds.setIfInBounds i m
        out := out.push x
      else if fresh.getD i true then
        let (x,m) := rest.choose v mind
        minds := minds.setIfInBounds i m
        out := out.push x
      else
        let l := t.moves v
        -- One move needs no thought and no memory.
        if l.size ≤ 1 then
          out := out.push l[0]?
          continue
        let k := t.slot i v
        let j := match tree[k]? with | some x => x.next e.curious e.widen | none => 0
        if !tree.contains k then fresh := fresh.setIfInBounds i true
        path := path.push (i,k,j,l.size)
        out := out.push l[j]?
    s := g.step s out
  let points := (Array.range g.seats).map fun i => t.worth i s
  let mut tree := tree
  for (i,k,j,n) in path do
    if learns i then
      let p := points.getD i 0
      tree := tree.alter k fun x => some ((x.getD {tries := .replicate n 0,sums := .replicate n 0}).learn j p)
  return tree

/-- What the player learns about a view with its budget. -/
def ponder (e : Effort) (rest : Player V M) (foes : Array (Option (Player V M))) (v : V) (dice : Dice) : Tree := Id.run do
  let me := t.who v
  let seats := t.game.seats
  let mut dice := dice
  let mut tree : Tree := {}
  for _ in [0:max 1 e.tries] do
    let (a,d) := dice.roll (2^53)
    let (b,d) := d.roll (2^53)
    let (c,d) := d.roll (100*(max 1 (seats-1)))
    dice := d
    let s := t.imagine v (.ofSeed a)
    let other := (me+1+c/100)%max 1 seats
    if c%100 < e.doubt && 1 < seats then
      -- Another seat does not know the hidden cards of the player, so it imagines them too.
      tree := t.line e rest foes (fun _ => true) (t.imagine (t.game.view other s) (.ofSeed (a+1))) (.ofSeed b) tree
    else tree := t.line e rest foes (fun i => e.doubt = 0 || i = me) s (.ofSeed b) tree
  return tree

/-- The search as a player. `rest` plays on after a new view, by chance if it is missing. `foes` holds the players of other seats if you know them. Then the search looks for the best answer to
them. -/
def player (e : Effort := {}) (rest : Option (Player V M) := none) (foes : Array (Option (Player V M)) := #[]) (name : String := "search") : Player V M := {name,choose := fun v mind =>
  let l := t.moves v
  if l.size ≤ 1 then (l[0]?,mind) else
  let (dice,mind) := mind.fork
  let me := t.who v
  let tree := t.ponder e (rest.getD (.chance t.moves)) (foes.setIfInBounds me none) v dice
  let found := tree.get? (t.slot me v)
  match found with
  | none => (l[0]?,mind)
  | some x =>
    if e.mixed then
      let (k,mind) := mind.roll x.visits
      (Player.weighted.pick (x.tries.toList.zip l.toList) k,mind)
    else (l[x.best]?,mind)}

/-- The seats and seeds whose imagined state does not give the same view again, or in which another seat is asked. Then the player thinks about a game that it does not play. `states` are samples
from real games. An empty answer holds for
these samples only. -/
def misfits (states : List S) (samples : Nat := 4) : List (Nat × Nat) :=
  states.zipIdx.flatMap fun (s,n) => (List.range t.game.seats).flatMap fun i => if !t.game.asks s i || (t.game.over s).isSome then [] else
    let v := t.game.view i s
    if (List.range samples).all fun k =>
        let x := t.imagine v (.ofSeed (1000*n+k))
        t.who v = i && t.game.asks x i && t.key (t.game.view i x) == t.key v && (t.moves (t.game.view i x)).size = (t.moves v).size
      then [] else [(n,i)]
end Thinker

/-- A player cannot read the hidden part of a state: two states with the same view give the same move and the same mind. -/
theorem Party.blind (g : Party S M V) (p : Player V M) (i : Nat) {s t : S} (same : g.view i s = g.view i t) (m : Mind) : p.choose (g.view i s) m = p.choose (g.view i t) m := by rw [same]

/-! ## Matches -/

/-- A game with its start and its limit, for matches between players. -/
structure Ring (S M V : Type) where
  game : Party S M V
  start : Dice → S
  limit : Nat
  worth : Nat → S → Int := game.points

namespace Ring
variable (r : Ring S M V)
/-- The points of the seat `me` in one game, or `none` if the limit stopped it. -/
def seated (players : Array (Player V M)) (me seed : Nat) : Option Int :=
  let d := Dice.ofSeed seed
  let x := r.game.play players (r.start d) d r.limit
  if x.won.isNone then none else some (r.worth me x.state)
/-- The points of `a` against copies of `b` in all other seats. The seat of `a` moves on with the seed. -/
def duel (a b : Player V M) (seed : Nat) : Option Int :=
  let me := seed%max 1 r.game.seats
  r.seated ((Array.range r.game.seats).map fun i => if i = me then a else b) me seed
end Ring
end Gamelib.Lab
