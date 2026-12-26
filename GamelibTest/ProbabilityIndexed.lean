import Gamelib.Core.Probability.Evolution
import Gamelib.Core.Probability.Rates

namespace GamelibTest.ProbabilityIndexed
open Gamelib

private structure Key where
  id : Nat
  deriving DecidableEq

private instance : Hashable Key where
  hash _ := 0

-- Nine zero-weight outcomes make compiled code move to the hash table. They leave no row.
private def far (d : Distribution Key) : Distribution Key :=
  ⟨(List.range 9).map (fun i => (⟨10+i⟩,0)) ++ d.entries,by
    simpa [List.range_succ] using d.positive⟩

-- The zero-weight first occurrence fixes the position of key 2. Key 3 never gains weight.
private def repeated : Distribution Key :=
  ⟨[(⟨2⟩,0), (⟨3⟩,0), (⟨1⟩,6), (⟨2⟩,0), (⟨0⟩,12), (⟨2⟩,9), (⟨1⟩,9)], by decide⟩

#guard (far repeated).compact.entries == [(⟨2⟩,3), (⟨1⟩,5), (⟨0⟩,4)]
#guard (far repeated).rates == [(⟨2⟩,1/4), (⟨1⟩,5/12), (⟨0⟩,1/3)]

-- Every four-row table on three colliding keys with weights 0, 1 or 2. The list and the hash table agree.
private def compare (code : Nat) : Bool :=
  let rows := (List.range 4).map fun i =>
    let digit := code / 9^i % 9
    (Key.mk (digit / 3), digit % 3)
  match Distribution.ofEntries? rows with
  | none => rows.all (·.2 == 0)
  | some d => (far d).compact.entries == d.compact.entries && (far d).rates == d.rates

#guard (List.range (9^4)).all compare

-- Descending keys expose iteration order changes. The common divisor is exactly six.
private def distinct (n : Nat) : Bool :=
  let keys := (List.range n).reverse
  let rows := keys.map fun i => (i, 6 * (i + 1))
  (Distribution.ofEntries? rows).any fun d =>
    let total : Rat := ↑(n * (n + 1) / 2)
    d.compact.entries == keys.map (fun i => (i, i + 1)) &&
      d.rates == keys.map (fun i => (i, (i.succ : Rat) / total))

#guard distinct 100000

private def blend (k : Key) : Distribution Key :=
  ⟨[(⟨(k.id+1)%3⟩,0), (k,2), (⟨0⟩,1), (⟨1⟩,2), (⟨2⟩,3)], by simp⟩

-- The raw rows survive tick zero. On the first transition, the leading
-- zero-weight branch determines which of the three colliding keys comes first.
#guard (repeated.evolve blend 0).entries == repeated.entries
#guard (repeated.evolve blend 1).entries == [(⟨0⟩,10), (⟨2⟩,21), (⟨1⟩,17)]

-- Up to 23 colliding keys. Compare each round with a direct merge of the raw rows.
private def drift (k : Key) : Distribution Key :=
  ⟨[(⟨(k.id*5+7)%23⟩,1), (k,2), (⟨(k.id+1)%23⟩,3)], by simp⟩

private def direct (rows : List (Key × Nat)) : List (Key × Nat) :=
  let sums := (rows.map Prod.fst).eraseDups.map fun k =>
    (k,((rows.filter (·.1 == k)).map Prod.snd).sum)
  let g := sums.foldl (fun g x => Nat.gcd g x.2) 0
  (sums.filter (0 < ·.2)).map fun x => (x.1,x.2/g)

#guard (List.range 8).all fun n =>
  let d := repeated.evolve drift n
  (d.evolve drift 1).entries == direct (d.bind drift).entries &&
    (n < 5 || d.entries.length > 9)

private def rotateKey (k : Key) : Distribution Key := .certain ⟨(k.id+1)%3⟩

-- The first tick merges keys 3 and 0. Two ticks remain after the complete periods.
#guard (repeated.evolve rotateKey (3*10^30+2)).entries ==
  [(⟨1⟩,3), (⟨2⟩,4), (⟨0⟩,5)]

end GamelibTest.ProbabilityIndexed
