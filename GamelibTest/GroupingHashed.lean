import Gamelib.Core.Grouping.Hashed

namespace GamelibTest.GroupingHashed
open Gamelib

private structure Key where
  code : Nat
  deriving DecidableEq

private instance : Hashable Key := ⟨fun _ => 0⟩

private def rows : List (Key × Nat) :=
  [(⟨2⟩,4),(⟨1⟩,7),(⟨2⟩,5),(⟨1⟩,7),(⟨2⟩,4)]

private def values := groupValuesByKey Prod.fst Prod.snd rows
#guard values.getD ⟨2⟩ [] == [4,5,4]
#guard values.getD ⟨1⟩ [] == [7,7]
#guard values[Key.mk 3]? == none
#guard (groupValuesByKey Prod.fst id rows).getD ⟨1⟩ [] == [(⟨1⟩,7),(⟨1⟩,7)]
#guard (groupValuesByKey Prod.fst Prod.snd ([] : List (Key × Nat))).isEmpty

private def totals := sumByKey Prod.fst Prod.snd ((Key.mk 0,0) :: rows)
#guard totals[Key.mk 0]? == some 0
#guard totals[Key.mk 1]? == some 14
#guard totals[Key.mk 2]? == some 13
#guard totals[Key.mk 3]? == none
#guard (sumByKey Prod.fst Prod.snd ([] : List (Key × Nat))).isEmpty
#guard (sumByKey id (fun _ => 10^60) [1,1])[1]? == some (2 * 10^60)

example (xs : List (Nat × Nat)) (k : Nat) :
    (sumByKey Prod.fst Prod.snd xs)[k]?.getD 0 =
      ((xs.filter fun x => x.1 == k).map Prod.snd).sum :=
  sumByKey_lookup Prod.fst Prod.snd xs k

example (xs : List Nat) (k : Nat) :
    k ∈ sumByKey id (fun _ => 0) xs ↔ k ∈ xs := by
  simp [mem_sumByKey]

private def collisions (n : Nat) : Bool :=
  let xs := List.range n
  let bucket := fun i => Key.mk (i % 64)
  let project := fun i => i % 17
  let groups := groupValuesByKey bucket project xs
  let amounts := sumByKey bucket project xs
  (List.range 65).all fun k =>
    let expected := (xs.filter fun i => bucket i == ⟨k⟩).map project
    groups.getD ⟨k⟩ [] == expected &&
      amounts[Key.mk k]? == (if expected.isEmpty then none else some expected.sum)

#guard collisions 4096

#guard
  let sums := sumByKey (· % 2) id (List.range 100000)
  sums[0]? == some (49999 * 50000) && sums[1]? == some (50000 * 50000)

end GamelibTest.GroupingHashed
