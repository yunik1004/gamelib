import Gamelib.Simulation.Supply
import Gamelib.Simulation.Turns
import Gamelib.Verification.Balance.Audit
import Gamelib.Verification.Balance.Party

/-! The order of turns, and a whole trading game for three seats that no engine knows: two phases in a round, places for one worker each, a recipe, a market with a falling price and a rotating first seat. -/

namespace GamelibTest.Turns
open Gamelib Gamelib.Turns

/-! ## Steps, seats and clocks -/

#guard run (10 ≤ ·) (·+3) 100 0 = 12 && run (10 ≤ ·) (·+3) 2 0 = 6 && trail (10 ≤ ·) (·+3) 100 0 == [0,3,6,9,12]
#guard through (5 ≤ ·) [(·+2),(·*3),(·+100)] 1 = 9
#guard around 4 2 == [2,3,0,1] && after? 4 (· != 3) 2 == some 0 && after? 4 (· == 2) 2 == some 2 && after? 4 (fun _ => false) 2 == none && around 0 5 == []
-- Three clocks: the fast one acts two times before the slow one.
def clocks (n : Nat) : List Nat := ((List.range n).foldl (init := ((#[50,70,100] : Array Nat),([] : List Nat))) fun (c,l) _ => match soonest? (c.getD · 0) [0,1,2] with
  | some i => (c.modify i (·+#[50,70,100][i]!),l ++ [i])
  | none => (c,l)).2
#guard clocks 6 == [0,1,0,2,1,0] && soonest? id [] == none

/-! ## Tables -/

/-- The seats that act in the next `n` turns, with the round and the phase. -/
def course (t : Table) (here : Moment → Nat → Bool) (n : Nat) (lead : Nat := 0) : List (Nat × Nat × List Nat) :=
  ((List.range n).foldl (init := (([] : List (Nat × Nat × List Nat)),t.first here lead)) fun (l,x) _ => (l ++ [(x.round,x.phase,(List.range t.seats).filter (t.asks here x))],t.next here x)).1
def two : Table := {seats := 3, phases := #[{name := "plan", mode := .together},{name := "act"}]}
#guard course two (fun _ _ => true) 9 == [(1,0,[0,1,2]),(1,1,[0]),(1,1,[1]),(1,1,[2]),(2,0,[0,1,2]),(2,1,[1]),(2,1,[2]),(2,1,[0]),(3,0,[0,1,2])]
-- A seat that is out is never asked, and a phase in which nobody takes part is skipped.
#guard course two (fun _ i => i != 1) 5 == [(1,0,[0,2]),(1,1,[0]),(1,1,[2]),(2,0,[0,2]),(2,1,[2])]
#guard course two (fun x _ => x.phase = 1) 4 == [(1,0,[]),(1,1,[0]),(1,1,[1]),(1,1,[2])]
#guard course {two with rotates := false} (fun x _ => x.phase = 1) 5 1 == [(1,0,[]),(1,1,[1]),(1,1,[2]),(1,1,[0]),(2,1,[1])]
-- Nobody is left: the order still goes on, and the game must end by its own rule.
#guard (two.next (fun _ _ => false) {}).round ≤ 3

/-! ## Tile Kiln: a game from `Table`, `Supply` and `Lab.Party` -/

open Lab
/-- The goods: clay, wood, tiles and coins. -/
def goods : List String := ["clay","wood","tile","coin"]
def bill (l : Supply.Bill) : Supply.Bill Nat := l.map fun (n,k) => (goods.idxOf n,k)
/-- A place takes one worker in a round. It gives goods, or runs a recipe up to `most` times. -/
structure Place where
  name : String
  takes : Supply.Bill := []
  gives : Supply.Bill := []
  most : Nat := 1
  first : Bool := false
structure Rules where
  workers : Nat := 2
  rounds : Nat := 7
  /-- The coins for each tile. The price falls by one with each tile that is sold in a round, to at least one. -/
  price : Nat := 5
  places : Array Place := #[{name := "big pit",gives := [("clay",4)]},{name := "small pit",gives := [("clay",2),("wood",1)]},{name := "forest",gives := [("wood",3)]},
    {name := "kiln",takes := [("clay",2),("wood",1)],gives := [("tile",1)],most := 3},{name := "yard oven",takes := [("clay",3),("wood",1)],gives := [("tile",1)],most := 2},{name := "carter",gives := [("coin",2)]},{name := "bell",gives := [("coin",1)],first := true}]
def usual : Rules := {}
structure State where
  turn : Moment := {}
  stock : Array (Array Nat) := .replicate 3 #[0,0,0,3]
  left : Array Nat
  taken : List Nat := []
  sold : Nat := 0
  deriving Inhabited
/-- Around the table with one worker each until all workers stand. Then each seat sells, one after the other. -/
def table : Table := {seats := 3,phases := #[{name := "work",mode := .around},{name := "market"}]}
/-- In the first phase a move is a place, and in the second one the number of tiles to sell. -/
abbrev Move := Nat
def here (s : State) (x : Moment) (i : Nat) : Bool := x.phase = 1 || 0 < s.left.getD i 0
def runsAt (s : State) (i : Nat) (p : Place) : Nat := match Supply.runs (Supply.get (s.stock.getD i #[])) (fun _ => none) (bill p.takes) (bill p.gives) p.most with | .ok n => n | .error _ => 0
def earn (r : Rules) (sold n : Nat) : Nat := ((List.range n).map fun k => max 1 (r.price-sold-k)).sum
def step (r : Rules) (s : State) (moves : Array (Option Move)) : State := Id.run do
  let i := s.turn.seat
  let m := moves.getD i none
  let mut s := s
  if s.turn.phase = 0 then
    s := {s with left := s.left.modify i (·-1)}
    if let some k := m then if let some p := r.places[k]? then if !s.taken.contains k then
      let n := runsAt s i p
      s := {s with taken := k :: s.taken,stock := s.stock.modify i fun a => Supply.gain (Supply.spend a (bill p.takes) n) (bill p.gives) n}
      if p.first then s := {s with turn := {s.turn with lead := i}}
  else
    let n := min (m.getD 0) (Supply.get (s.stock.getD i #[]) 2)
    s := {s with sold := s.sold+n,stock := s.stock.modify i fun a => Supply.gain (Supply.spend a [(2,n)]) [(3,earn r s.sold n)]}
  let was := s.turn.round
  -- The workers come home before the next round asks who has one.
  let home := {s with left := .replicate 3 r.workers,taken := [],sold := 0}
  let next := table.next (fun x i => if x.round = was then here s x i else here home x i) s.turn
  return if next.round = was then {s with turn := next} else {home with turn := next}
def coins (s : State) (i : Nat) : Nat := Supply.get (s.stock.getD i #[]) 3
def kiln (r : Rules := usual) : Party State Move State where
  seats := 3
  asks s i := table.asks (here s) s.turn i
  view _ s := s
  step := step r
  over s := if s.turn.round ≤ r.rounds then none else let most := (List.range 3).foldl (fun n i => max n (coins s i)) 0; some ((List.range 3).filter fun i => coins s i = most)
  worth s i := (coins s i : Nat)
def begin_ (r : Rules := usual) : State := {left := .replicate 3 r.workers}

def value (r : Rules) (s : State) (i k : Nat) : Int := match r.places[k]? with
  | none => 0
  | some p => if s.taken.contains k then -1 else
    let a := s.stock.getD i #[]
    let n := runsAt s i p
    let have_ (g : Nat) := Supply.get a g
    -- Clay counts more if there is wood for it, and the other way around.
    ((bill p.gives).map fun (g,m) => (n*m*(if g = 0 then (if have_ 0 < 6 then 13 else 2) else if g = 1 then (if have_ 1 < 2 then 14 else 3) else if g = 2 then 60 else 10) : Nat)).sum-((bill p.takes).map fun (_,m) => n*m*4).sum
/-- A planner takes the best place, and sells while the price is good or the game ends. -/
def planner (r : Rules := usual) : Player State Move := {name := "planner",choose := fun s m =>
  let i := s.turn.seat
  if s.turn.phase = 0 then (best? (Array.range r.places.size) (value r s i),m) else
  let have_ := Supply.get (s.stock.getD i #[]) 2
  (some (if s.turn.round = r.rounds then have_ else (List.range have_).countP fun (k : Nat) => 3+s.sold+k ≤ r.price),m)}
def chance (r : Rules := usual) : Player State Move := {name := "chance",choose := fun s m => let (n,m) := m.roll (if s.turn.phase = 0 then r.places.size else 4); (some n,m)}
/-- Takes coins only and never makes a tile. -/
def carter : Player State Move := .rule "carter" fun s => if s.taken.contains 5 then some 6 else some 5
def trial (l : Array (Player State Move)) (r : Rules := usual) (n : Nat := 60) : List (Party.Run State) := sweep n fun k => (kiln r).play l (begin_ r) (.ofSeed k) 400

-- A round has six placements and three sales, so seven rounds take 63 steps, and a worker stands in each place at most one time.
#guard let x := (kiln).play #[planner,planner,planner] begin_ (.ofSeed 1) 400; x.steps = 63 && x.won.isSome && x.state.turn.round = 8
#guard (trial #[chance,chance,chance]).all fun x => x.steps = 63 && x.won.isSome
-- A plan beats chance in each seat, and coins alone do not win.
#guard (List.range 3).all fun i => 80 ≤ ((Party.shares 3 (trial ((Array.replicate 3 chance).set! i planner))).getD i 0)
#guard ((Party.shares 3 (trial #[planner,carter,planner])).getD 1 100) = 0
-- One worker less makes a game of 42 steps, and a price of two makes tiles worthless against coins.
#guard ((kiln {usual with workers := 1}).play #[planner,planner,planner] (begin_ {usual with workers := 1}) (.ofSeed 1) 400).steps = 42
#guard let r := {usual with price := 2}; 50 ≤ ((Party.shares 3 (trial #[planner r,carter,planner r] r)).getD 1 0)
-- The bell gives the lead away from the usual order.
#guard let s := step usual {begin_ with turn := {seat := 1}} #[none,some 6,none]; s.turn.lead = 1 && s.turn.seat = 2
end GamelibTest.Turns
