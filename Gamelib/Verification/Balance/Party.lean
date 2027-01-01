import Gamelib.Verification.Balance.Players

/-! Games with any number of seats. Describe the state, what each seat sees, one step and the end, and use the players of `Lab` in each seat. `Lab.Game` is the same for one or two sides.

Use this module to test a game of any kind without an engine of its own: a step function is enough. All seats choose from the same state, and `step` gets their moves together. In a game with turns, a seat that must wait
gives no move. The limits of `Lab.Player` hold here too: rates compare versions of a design and do not predict people. -/

namespace Gamelib.Lab

/-- A game in steps for `seats` players. `S` is the whole state, `M` a move and `V` what one seat sees.
* `asks s i` tells whether the seat `i` chooses now. A seat that is not asked, or that finds no move, gives `none`.
* `over` names the winners at the end. An empty list is a draw. In a cooperative game, name all seats after a victory. After a defeat give the empty list, so `won == some []` means that the table lost.
* `worth` is the standing of a seat for the course of the game. -/
structure Party (S M V : Type) where
  seats : Nat := 2
  asks : S → Nat → Bool := fun _ _ => true
  view : Nat → S → V
  step : S → Array (Option M) → S
  over : S → Option (List Nat)
  worth : S → Nat → Int := fun _ _ => 0

/-- A game that has ended, or that the limit stopped. Then `won` is `none`. -/
structure Party.Run (S : Type) where
  state : S
  won : Option (List Nat)
  steps : Nat
  /-- The standing of each seat after each step. -/
  course : Array (Array Int) := #[]
  /-- How often each seat was asked and gave no move. -/
  empty : Array Nat := #[]
  deriving Repr, Inhabited

namespace Party
variable {S M V : Type} (g : Party S M V)

/-- The mind of a seat. Its dice depend on the seed of the game and are not the dice of the game. -/
def mind (seed : Dice) (seat : Nat) : Mind := {dice := ⟨scramble (seed.state+0x51AFD7ED558CCD*(2*seat+1).toUInt64)⟩,first := seat = 0}

/-- Play from a state until the end or for at most `limit` steps. A missing player does nothing. A player with `late` sees views that are so many steps old. The number counts steps of the game and not seconds, also those steps in which the seat is not asked. The player sees the start until then. -/
def play (players : Array (Player V M)) (s : S) (seed : Dice) (limit : Nat) : Run S := Id.run do
  let mut s := s
  let mut minds : Array Mind := (Array.range g.seats).map (mind seed)
  let mut past : Array (Array V) := .replicate g.seats #[]
  let mut course := #[]
  let mut empty : Array Nat := .replicate g.seats 0
  for t in [0:limit] do
    if let some won := g.over s then return {state := s,won := some won,steps := t,course,empty}
    let mut moves := #[]
    for i in [0:g.seats] do
      let asked := g.asks s i
      match players[i]?,minds[i]? with
      | some p,some m =>
        if !asked && p.late = 0 then
          moves := moves.push none
          continue
        let now := g.view i s
        let seen := (past.getD i #[]).push now
        let seen := if p.late+1 < seen.size then seen.extract (seen.size-p.late-1) seen.size else seen
        past := past.setIfInBounds i seen
        if asked then
          let (x,m) := p.choose (seen.getD 0 now) m
          minds := minds.setIfInBounds i m
          if x.isNone then empty := empty.modify i (·+1)
          moves := moves.push x
        else moves := moves.push none
      | _,_ => moves := moves.push none
    s := g.step s moves
    course := course.push ((Array.range g.seats).map (g.worth s))
  return {state := s,won := g.over s,steps := limit,course,empty}

/-- The first two seats as a `Lab.Game`, for its models, plans and pairs. The game must keep its own dice in the state. -/
def duel : Game S M V where
  turn s := match g.asks s 0,g.asks s 1 with | true,true => .both | true,false => .first | false,true => .second | false,false => .nobody
  view me s := g.view (if me then 0 else 1) s
  step s a b d := (g.step s #[a,b],d)
  over s := (g.over s).map fun l => match l.contains 0,l.contains 1 with | true,false => .won true | false,true => .won false | _,_ => .draw
  lead s := g.worth s 0-g.worth s 1

/-- The percent of the games that each seat wins. Several winners of one game share it. -/
def shares (seats : Nat) (l : List (Run S)) : List Rat := (List.range seats).map fun i =>
  100*(l.map fun r => match r.won with | some w => if w.contains i then (1:Rat)/w.length else 0 | none => 0).sum/(max 1 l.length : Nat)
/-- The games that the limit stopped. -/
def stopped (l : List (Run S)) : Nat := l.countP (·.won.isNone)
end Party
end Gamelib.Lab
