import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.Grouping.Distinct

namespace GamelibTest.LookupUniqueMany
open Gamelib

private def rows := [(3,4),(2,7),(1,0),(2,7),(4,5),(4,6)]

#guard lookupUniqueMany? [] rows == some []
#guard lookupUniqueMany? [3,1,3] rows == some [4,0,4]
#guard lookupUniqueMany? [1,2] rows == none
#guard lookupUniqueMany? [4,1] rows == none
#guard lookupUniqueMany? [1,5,3] rows == none
#guard lookupUniqueMany? [0] ([] : List (Nat × Nat)) == none
#guard lookupUniqueMany? [1] [(1,(none : Option Nat))] == some [none]

-- Force every key into the same bucket.
private structure Slot where
  id : Nat
  deriving DecidableEq

private instance : Hashable Slot := ⟨fun _ => 0⟩

private def slots : List (Slot × Nat) := [(⟨1⟩,7),(⟨2⟩,4),(⟨3⟩,0),(⟨2⟩,5)]

#guard lookupUniqueMany? [⟨3⟩,⟨1⟩,⟨3⟩] slots == some [0,7,0]
#guard lookupUniqueMany? [⟨2⟩] slots == none
#guard lookupUniqueMany? [⟨4⟩] slots == none

-- Values need no equality or hash function.
#guard (lookupUniqueMany? ["jump","run","jump"] [("run",id),("jump",Nat.succ)]).map
  (fun fs => fs.map (· 4)) == some [5,4,5]

private def sequences {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: (sequences alphabet n).flatMap (fun xs => alphabet.map (· :: xs))

private def crosscheck (data : List (Nat × Nat)) (keys : List Nat) :=
  let reference := keys.mapM fun key =>
    match data.filter (fun r => r.1 == key) with
    | [row] => some row.2
    | _ => none
  lookupUniqueMany? keys data == reference && reference == keys.mapM (lookupUnique? · data)

#guard (sequences [(0,0),(0,1),(1,0),(1,1)] 4).all fun data =>
  (sequences [0,1,2] 3).all (crosscheck data)

private def keys := List.range 100000
private def many := keys.map fun k => (k,k+1)
#guard uniqueRowsBy Prod.fst rows == [(3,4),(1,0)]
#guard (uniqueRowsBy Prod.fst slots).map Prod.snd == [7,0]
#guard (uniqueRowsBy Prod.fst [("run",id),("jump",Nat.succ),("run",id)]).map
  (fun r => r.2 4) == [5]
#guard (sequences [(0,0),(0,1),(1,0),(1,1)] 4).all fun data =>
  uniqueRowsBy Prod.fst data == data.filter fun row =>
    (lookupUnique? row.1 data).isSome
#guard uniqueRowsBy Prod.fst (many ++ [(0,1),(99999,0)]) == (many.drop 1).dropLast
#guard lookupUniqueMany? keys.reverse many == some (keys.reverse.map Nat.succ)
#guard lookupUniqueMany? keys (many ++ [(99999,100000)]) == none

end GamelibTest.LookupUniqueMany
