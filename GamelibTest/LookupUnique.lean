import Gamelib.Core.Grouping.Distinct

namespace GamelibTest.LookupUnique
open Gamelib

private def slots := [(2,7),(1,0),(2,7),(3,4),(3,5)]

#guard lookupUnique? 1 slots == some 0
#guard lookupUnique? 2 slots == none
#guard lookupUnique? 2 slots.eraseDups == some 7
#guard lookupUnique? 3 slots == none
#guard lookupUnique? 3 slots.reverse == none
#guard lookupUnique? 4 slots == none
#guard lookupUnique? 1 ([] : List (Nat × Nat)) == none
#guard lookupUnique? 1 [(1,(none : Option Nat))] == some none

#guard valuesFor 2 slots == [7,7]
#guard valuesFor 3 slots == [4,5]
#guard valuesFor 4 slots == []
#guard valuesFor 1 ([] : List (Nat × Nat)) == []
#guard (valuesFor "jump" [("jump",Nat.succ)]).map (· 4) == [5]
#guard (List.range 5).all fun k => valuesFor k slots == (slots.filter (·.1 == k)).map Prod.snd

example : (2,7) ∈ slots := (mem_valuesFor 2 slots 7).mp (by decide)

-- The value need not support equality.
#guard (lookupUnique? "jump" [("jump",Nat.succ)]).map (· 4) == some 5

example {K V : Type} [BEq K] [LawfulBEq K] {key : K} {xs : List (K × V)} {v : V}
    (found : lookupUnique? key xs = some v) : (key,v) ∈ xs := by
  have h := (lookupUnique?_eq_some_iff key xs v).mp found
  exact (List.mem_filter.mp (h.symm ▸ List.mem_singleton_self (key,v))).1

private def many := (List.range 100000).map fun i => (i, i+1)
#guard lookupUnique? 99999 many == some 100000
#guard valuesFor 99999 (many ++ many) == [100000,100000]
#guard lookupUnique? 0 (many ++ [(0,1)]) == none

#guard lookupExclusive? 1 slots == some 0
#guard lookupExclusive? 4 slots == none
#guard lookupExclusive? 1 ([] : List (Nat × Nat)) == none
#guard lookupExclusive? 1 [(1,4),(1,4)] == none
#guard lookupExclusive? 1 [(1,4),(1,5)] == none
#guard lookupExclusive? 1 [(1,4),(2,4)] == none
#guard lookupExclusive? 1 [(2,4),(1,4)] == none
#guard lookupExclusive? "guest" [("host",some 1),("guest",none)] == some none
#guard lookupExclusive? 99999 many == some 100000
#guard lookupExclusive? 0 (many ++ [(100000,1)]) == none

-- Exactly one row may touch either endpoint of the requested binding.
private def expected (key : Nat) (rows : List (Nat × Nat)) : Option Nat := do
  let candidate ← rows.lookup key
  guard (rows.filter (fun (k,v) => k == key || v == candidate) == [(key,candidate)])
  return candidate

private def check (rows : List (Nat × Nat)) : Bool :=
  [0,1,2].all fun key => lookupExclusive? key rows == expected key rows

private def tables (n : Nat) (rows : List (Nat × Nat)) : Bool :=
  match n with
  | 0 => check rows
  | n+1 => check rows && [(0,0),(0,1),(1,0),(1,1)].all fun row => tables n (row :: rows)

#guard tables 5 []

example {K V : Type} [BEq K] [BEq V] [LawfulBEq K] [LawfulBEq V]
    {key : K} {xs : List (K × V)} {v : V} (found : lookupExclusive? key xs = some v) :
    lookupUnique? key xs = some v :=
  (lookupUnique?_eq_some_iff key xs v).mpr ((lookupExclusive?_eq_some_iff key xs v).mp found).1

end GamelibTest.LookupUnique
