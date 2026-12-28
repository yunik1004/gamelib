import Gamelib.Simulation.Supply
import Gamelib.Simulation.Turns
import Gamelib.Verification.Balance.Party

/-! Bills, recipes, jobs and a line of work, and a small management game for one player that no engine knows: a harbor that bakes bread for its workers and builds three boats before winter. -/

namespace GamelibTest.Supply
open Gamelib Gamelib.Supply

/-! ## Bills and recipes -/

def flour : Bill Nat := [(0,2),(1,1)]
#guard afford (get #[7,2]) flour 10 = 2 && afford (get #[7,0]) flour 10 = 0 && afford (get #[7,2]) [] 3 = 3 && lack? (get #[1,5]) flour == some 0
#guard pay? #[7,2] flour 2 == some #[3,0] && pay? #[7,2] flour 3 == none && gain #[3,0] flour == #[5,1]
#guard purse ["wood","coin"] [("coin",4),("wood",1),("coin",2),("silk",9)] == #[1,6] && pays #[1,6] #[1,6] && !pays #[1,6] #[2,0] && minus #[3,6] #[1,6] == #[2,0]
-- Inputs, room and the limit each stop a recipe. A run may start when a part of its results still fits.
#guard (runs (get #[9,9]) (fun _ => none) flour [(2,3)] 3) matches .ok 3
#guard (runs (get #[9,0]) (fun _ => none) flour [(2,3)] 3) matches .error (.missing 1)
#guard (runs (get #[9,9]) (fun _ => some 4) flour [(2,3)] 9) matches .ok 2
#guard (runs (get #[9,9]) (fun _ => some 0) flour [(2,3)] 9) matches .error (.full 2)
#guard (runs (get #[9,9]) (fun g => if g = 2 then some 0 else some 1) flour [(2,3),(3,1)] 9) matches .ok 1

/-! ## Jobs and lines -/

def jobs : List (Job String) := [⟨"cart",1,5⟩,⟨"door",2,9⟩,⟨"bell",1,5⟩]
#guard let (done,rest) := due 5 jobs; done.map (·.what) == ["cart","bell"] && rest.map (·.what) == ["door"] && busy rest 2 && !busy rest 1
#guard workOff 10 [("a",4),("b",4),("c",4)] == (["a","b"],[("c",2)],0) && workOff 10 [("a",4)] == (["a"],[],6) && workOff 0 [("a",0),("b",1)] == (["a"],[("b",1)],0)

/-! ## A harbor without an engine: `Supply`, `Turns.run` and `Lab.Party` with one seat -/

open Lab
/-- Goods: grain, wood and bread. A day has these steps: work, bread for all, and the boats. -/
structure Harbor where
  day : Nat := 1
  stock : Array Nat := #[12,0,14]
  people : Nat := 7
  boats : List (Nat × Nat) := [(1,40),(2,40),(3,40)]
  built : Nat := 0
/-- How many people sail for grain, cut wood and bake. The others build. -/
structure Plan where
  grain : Nat
  wood : Nat
  bake : Nat
def step (h : Harbor) (p : Plan) : Harbor :=
  let grain := min p.grain h.people
  let wood := min p.wood (h.people-grain)
  let bake := min p.bake (h.people-grain-wood)
  let build := h.people-grain-wood-bake
  let stock := gain h.stock [(0,2*grain),(1,3*wood)]
  -- A baker makes up to two loads of four breads from one grain each. The store holds 30 breads.
  let n := match runs (get stock) (fun _ => some (30-get stock 2)) [(0,1)] [(2,4)] (2*bake) with | .ok n => n | .error _ => 0
  let stock := gain (spend stock [(0,1)] n) [(2,4)] n
  -- One labor on a boat takes one wood.
  let labor := min (4*build) (get stock 1)
  let (done,boats,rest) := workOff labor h.boats
  let stock := spend stock [(1,labor-rest)]
  let fed := min h.people (get stock 2)
  {day := h.day+1,stock := spend stock [(2,fed)],people := fed,boats,built := h.built+done.length}
def harbor : Party Harbor Plan Harbor where
  seats := 1
  view _ h := h
  step h l := step h ((l.getD 0 none).getD ⟨0,0,0⟩)
  over h := if h.built = 3 then some [0] else if h.people = 0 || 30 < h.day then some [] else none
  worth h _ := (h.people : Nat)
def play (p : Harbor → Plan) : Party.Run Harbor := harbor.play #[.rule "" fun h => some (p h)] {} (.ofSeed 1) 40
/-- Bread for two days first, then wood, then boats. -/
def careful (h : Harbor) : Plan :=
  let bake := if get h.stock 2 < 2*h.people then 1 else 0
  let grain := if get h.stock 0 < 4 then 2 else 0
  ⟨grain,if get h.stock 1 < 8 then 3 else 0,bake⟩
#guard (play careful).won == some [0] && (play careful).state.people = 7
-- Who never bakes loses people, and who never cuts wood builds nothing.
#guard (play fun h => {careful h with bake := 0}).won == some [] && (play fun h => {careful h with wood := 0}).state.built = 0
end GamelibTest.Supply
