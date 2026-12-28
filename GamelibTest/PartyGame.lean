import Gamelib.Verification.Balance.Party

/-! `Lab.Party`: a whole game for three seats from a step function, without an engine. Three carts bid for coal, so the seats act together. A second game goes around the table in turns. -/

namespace GamelibTest.PartyGame
open Gamelib.Lab

/-! ## A sealed bid: all seats choose at the same moment -/

structure Fair where
  coins : Array Nat := .replicate 3 20
  coal : Array Nat := .replicate 3 0
  round : Nat := 0
  deriving Repr, Inhabited, DecidableEq
/-- A seat sees its own coins, the coal of all seats and the round. It does not see the coins of the others. -/
structure Sight where
  coins : Nat
  coal : Array Nat
  round : Nat
/-- The only greatest bid wins a sack, and only the winner pays. Equal greatest bids win nothing. -/
def Fair.step (s : Fair) (bids : Array (Option Nat)) : Fair :=
  let l := (List.range 3).map fun i => min (s.coins.getD i 0) ((bids.getD i none).getD 0)
  let top := l.foldl max 0
  let s := {s with round := s.round+1}
  if top = 0 || 1 < l.count top then s else
  let i := l.idxOf top
  {s with coins := s.coins.modify i (·-top),coal := s.coal.modify i (·+1)}
def fair : Party Fair Nat Sight where
  seats := 3
  view i s := ⟨s.coins.getD i 0,s.coal,s.round⟩
  step := Fair.step
  over s := if s.round < 6 then none else let top := s.coal.foldl max 0; some ((List.range 3).filter fun i => s.coal.getD i 0 = top)
  worth s i := s.coal.getD i 0
def bids (n : Nat) : Player Sight Nat := .rule s!"bids {n}" fun v => if v.coins = 0 then none else some (min n v.coins)
def whim : Player Sight Nat := .chance fun v => Array.range (v.coins+1)

def one := fair.play #[bids 5,bids 4,bids 1] {} (.ofSeed 1) 100
-- The first cart pays four times. Then the second one wins alone.
#guard one.won == some [0] && one.steps = 6
#guard one.state.coal == #[4,2,0] && one.state.coins == #[0,12,20]
#guard one.course.map (·.getD 0 0) == #[1,2,3,4,4,4]
-- The first cart had no coin in two rounds and gave no bid.
#guard one.empty == #[2,0,0]
-- Equal bids win nothing, so nobody leads and all share the first place.
#guard (fair.play #[bids 3,bids 3] {} (.ofSeed 1) 100).won == some [0,1,2]
-- A limit stops a game without a result.
#guard (fair.play #[bids 3] {} (.ofSeed 1) 5).won == none

/-- One game for each seed. The careful cart changes its seat. -/
def games (runs : Nat) : List (Party.Run Fair) := (List.range runs).map fun k => fair.play #[bids 4,whim,whim] {} (.ofSeed k) 100
#guard (Party.shares 3 (games 200)).sum == 100
#guard Party.stopped (games 20) = 0
-- The same seed gives the same game, and other seeds differ.
#guard (fair.play #[whim,whim,whim] {} (.ofSeed 3) 100).state == (fair.play #[whim,whim,whim] {} (.ofSeed 3) 100).state
#guard ((List.range 5).map fun k => (fair.play #[whim,whim,whim] {} (.ofSeed k) 100).state.coins).eraseDups.length = 5

/-! ## Turns, and players who react late -/

/-- The seats take one to three stones in turn. Who takes the last one wins. -/
def stones : Party (Nat × Nat) Nat Nat where
  seats := 3
  asks s i := s.2%3 = i
  view _ s := s.1
  step s l := let n := max 1 (min 3 ((l.findSome? id).getD 1)); (s.1-n,s.2+1)
  over s := if s.1 = 0 then some [(s.2+2)%3] else none
def takes (n : Nat) (late : Nat := 0) : Player Nat Nat := {name := "takes",choose := fun _ m => (some n,m),late}
#guard (stones.play #[takes 3,takes 1,takes 2] (9,0) (.ofSeed 1) 100).won == some [0]
-- Only the asked seat counts as empty.
#guard (stones.play #[takes 3,{choose := fun _ m => (none,m)},takes 2] (9,0) (.ofSeed 1) 100).empty == #[0,1,0]

/-- A player that repeats what it sees. -/
def echo (late : Nat) : Player Nat Nat := {choose := fun v m => (some v,m),late}
/-- A clock that keeps all moves of the first seat. -/
def clock : Party (Nat × List Nat) Nat Nat := {seats := 1,view := fun _ s => s.1,step := fun s l => (s.1+1,(l.getD 0 none).getD 99 :: s.2),over := fun _ => none}
#guard (clock.play #[echo 0] (0,[]) (.ofSeed 1) 5).state.2.reverse == [0,1,2,3,4]
-- With two steps of delay, the player sees the start until then.
#guard (clock.play #[echo 2] (0,[]) (.ofSeed 1) 5).state.2.reverse == [0,0,0,1,2]
-- The first two seats as a game for two.
#guard (stones.duel.run (takes 3) (takes 1) 50 (8,0) (.ofSeed 1) default default).result.isSome
end GamelibTest.PartyGame
