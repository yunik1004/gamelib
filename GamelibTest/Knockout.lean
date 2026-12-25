import Gamelib.Simulation.Knockout
import Gamelib.Core.Words

namespace GamelibTest.Knockout
open Gamelib Knockout

def rows : List (String × Nat) := [("a",30),("b",10),("c",20),("d",20),("e",40)]
def names (ties : Ties) (places : Nat) := (cut ties places rows).map Prod.fst
#guard names .order 2 == ["b","c"]
#guard names .keep 2 == ["b","c","d"]
#guard names .drop 2 == ["b"]
#guard names .drop 3 == ["b","c","d"]
#guard [Ties.order,.keep,.drop].all fun t => names t 0 == [] && (names t 5).length == 5 && (names t 9).length == 5
#guard (cut .keep 3 ([] : List (String × Nat))).isEmpty
-- One shared result: `keep` removes nobody and `drop` removes everybody.
#guard (cut .keep 1 [(1,7),(2,7)]).length == 2 && (cut .drop 1 [(1,7),(2,7)]).isEmpty

/-! Compare with a count of better results on all 340 lists of one to four results. -/
def lists : Nat → List (List Nat) := Gamelib.Words.of (List.range 4)
def agrees (l : List Nat) (places : Nat) : Bool :=
  let rows := l.zipIdx.map fun (k,i) => (i,k)
  let ids (t : Ties) := (cut t places rows).map Prod.fst
  rows.all fun (i,k) =>
    let better := (l.filter (· < k)).length
    let equal := (l.filter (· == k)).length
    let earlier := ((l.take i).filter (· == k)).length
    ((ids .order).contains i == decide (better + earlier < places)) &&
    ((ids .keep).contains i == decide (better < places)) &&
    ((ids .drop).contains i == decide (better + equal ≤ places))
#guard ((List.range' 1 4).flatMap lists).length == 340
#guard ((List.range' 1 4).flatMap lists).all fun l => (List.range 6).all (agrees l)

example (rows : List (Nat × Nat)) : min 8 rows.length ≤ (cut .keep 8 rows).length := le_cut_keep ..
example (rows : List (Nat × Nat)) : (cut .drop 8 rows).length ≤ 8 := cut_drop_le ..

/-! ## Rounds -/
def half : List Round := [⟨"One",fun n => n/2,.order⟩,⟨"Two",fun n => n/2,.order⟩]
#guard counts half 8 == [8,4,2] && issues half 8 2 == [] && issues half 8 == [.winners 2]
#guard issues half 1 == [.nobodyIn 0 1,.winners 0]
#guard issues [⟨"One",fun _ => 6,.order⟩] 4 4 == [.nobodyOut 0 4]
#guard issues [] 1 == [] && issues [] 2 == [.winners 2]

/-- The higher number wins the first round and the lower number wins the second. -/
def results (round : Nat) (ids : List Nat) := ids.map fun i => (i,if round = 0 then 10-i else i)
#guard play half results (List.range 8) == [[7,6,5,4],[4,5]]
#guard play half results [] == [[],[]]
-- Each round uses its own rule for ties.
#guard play [⟨"One",fun _ => 1,.keep⟩,⟨"Two",fun _ => 2,.order⟩,⟨"Three",fun _ => 1,.drop⟩] (fun _ ids => ids.map (·,7)) [1,2,3] ==
  [[1,2,3],[1,2],[]]
-- Nobody comes back, and a second result of one player does not count. A player without a result is out.
#guard play [⟨"One",fun _ => 1,.order⟩,⟨"Two",fun _ => 2,.order⟩] (fun _ _ => [(1,1),(2,2)]) [1,2] == [[1],[1]]
#guard play [⟨"One",fun _ => 2,.order⟩] (fun _ _ => [(1,1),(1,2),(2,3)]) [1,2,3] == [[1,2]]

/-! ## Teams -/
def squads := [("Ada","red"),("Ben","blue"),("Cho","red"),("Dee","gold")]
#guard teamCut .order 2 [("red",3),("blue",9),("gold",5)] squads == ["Ben","Dee"]
#guard teamCut .keep 1 [("red",9),("blue",9),("gold",5)] squads == ["Ada","Ben","Cho"]
#guard teamCut .drop 1 [("red",9),("blue",9),("gold",5)] squads == [] && teamCut .order 9 [("red",0)] squads == ["Ada","Cho"]
end GamelibTest.Knockout
