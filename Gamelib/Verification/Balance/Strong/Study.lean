import Gamelib.Verification.Balance.Strong.Search

/-! Learn a whole small game by play against itself, before the first real game. Each view gets a mix of moves. A move that would have been better than the mix gets more weight. In a game for two
in which one side wins what the other one
loses, the mean mix comes closer and closer to a play that nobody can exploit. In other games the result is only a good opponent. With a fixed player in the other seats, the same method learns
the best answer to this player.

Each round tries all moves of the seat that learns, so the work grows with the length of the game. Use it for games with few choices in a row, such as a bet, a bid or a round of a fight.
`Thinker.key` can join views that are alike. -/

namespace Gamelib.Lab
variable {S M V : Type}

/-- What a study knows about one view: how much each move was missed, and the weight of each move in the mean mix. -/
structure Lesson where
  missed : Array Int
  weights : Array Nat
  deriving Repr, Inhabited
abbrev Notes := Std.HashMap UInt64 Lesson

/-- The present mix: moves in proportion to how much they were missed, or all alike. -/
def Lesson.mix (x : Lesson) : Array Nat :=
  let l := x.missed.map Int.toNat
  if l.all (· = 0) then l.map fun _ => 1 else l
private def pickAt (l : Array Nat) (dice : Dice) : Nat := Id.run do
  let mut k := (dice.roll (l.foldl (· + ·) 0)).1
  for i in [0:l.size] do
    let w := l.getD i 0
    if k < w then return i
    k := k-w
  return 0

namespace Thinker
variable (t : Thinker S M V)

/-- The points of the seat `me` from a state on. All its moves are tried, and the other seats follow their mix or their player in `foes`. The first number is the limit of steps. -/
def study (foes : Array (Option (Player V M))) (me : Nat) : Nat → S → Dice → Notes → Int × Notes
  | 0,s,_,notes => (t.worth me s,notes)
  | fuel+1,s,dice,notes => Id.run do
    let g := t.game
    if (g.over s).isSome then return (t.worth me s,notes)
    let mut notes := notes
    let mut dice := dice
    let mut out : Array (Option M) := #[]
    for i in [0:g.seats] do
      if !g.asks s i || i = me then
        out := out.push none
        continue
      let v := g.view i s
      let (n,d) := dice.roll (2^53)
      dice := d
      if let some p := foes.getD i none then
        out := out.push (p.choose v {dice := .ofSeed n,first := i = 0}).1
      else
        let l := t.moves v
        if l.size ≤ 1 then
          out := out.push l[0]?
          continue
        let k := t.slot i v
        let x := (notes.get? k).getD {missed := .replicate l.size 0,weights := .replicate l.size 0}
        let mix := x.mix
        let all := mix.foldl (· + ·) 0
        -- The mean mix grows where the others choose.
        notes := notes.insert k {x with weights := x.weights.mapIdx fun j w => w+1000*mix.getD j 0/all}
        out := out.push l[pickAt mix (.ofSeed n)]?
    if !g.asks s me then
      return study foes me fuel (g.step s out) dice notes
    let v := g.view me s
    let l := t.moves v
    if l.size ≤ 1 then
      return study foes me fuel (g.step s (out.setIfInBounds me l[0]?)) dice notes
    let k := t.slot me v
    let mix := ((notes.get? k).getD {missed := .replicate l.size 0,weights := .replicate l.size 0}).mix
    let mut points : Array Int := #[]
    for x in l do
      let (p,next) := study foes me fuel (g.step s (out.setIfInBounds me (some x))) dice notes
      notes := next
      points := points.push p
    let all : Nat := mix.foldl (· + ·) 0
    let mean := ((List.range l.size).foldl (fun n j => n+(mix.getD j 0 : Int)*points.getD j 0) 0)/(all : Int)
    let x := (notes.get? k).getD {missed := .replicate l.size 0,weights := .replicate l.size 0}
    -- If all others play fixed players, nobody else collects the mean mix of this seat.
    let weights := if (List.range g.seats).all fun i => i = me || (foes.getD i none).isSome then x.weights.mapIdx fun j w => w+1000*mix.getD j 0/all else x.weights
    -- A loss against the mix does not stay below zero, so a move can come back soon.
    return (mean,notes.insert k {x with weights,missed := x.missed.mapIdx fun j r => max 0 (r+points.getD j 0-mean)})

/-- Play `rounds` rounds against itself, from the seed `first` on. In each round each seat without a player in `foes` learns once. -/
def lessons (start : Dice → S) (rounds : Nat) (first : Nat := 0) (foes : Array (Option (Player V M)) := #[]) (depth : Nat := 100) : Notes := Id.run do
  let mut notes : Notes := {}
  for r in [0:rounds] do
    for i in [0:t.game.seats] do
      if (foes.getD i none).isSome then continue
      let dice := Dice.ofSeed (first+r)
      notes := (t.study foes i depth (start dice) (.ofSeed (first+r+2^40*(i+1))) notes).2
  return notes

/-- The chances of the moves for a view, in thousandths. A view that the study never met gives all moves alike. -/
def chances (notes : Notes) (v : V) : Array Nat :=
  let l := t.moves v
  let w := match notes.get? (t.slot (t.who v) v) with | some x => x.weights | none => #[]
  let all := w.foldl (· + ·) 0
  if all = 0 then .replicate l.size (1000/max 1 l.size) else w.map (1000*·/all)

/-- A player who learned from a study. With `sure` it always takes the move with the greatest weight. This is right for the answer to a fixed player, and it is easy to exploit in a game with
bluffs. -/
def scholar (notes : Notes) (sure : Bool := false) (name : String := "study") : Player V M := {name,choose := fun v mind =>
  let l := t.moves v
  if l.size ≤ 1 then (l[0]?,mind) else
  let w := t.chances notes v
  let w := if sure then let top := w.foldl max 0; w.map fun n => if n = top then 1 else 0 else w
  let (n,mind) := mind.fork
  (l[pickAt w n]?,mind)}
end Thinker
end Gamelib.Lab
