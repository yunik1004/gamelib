import Gamelib.Core.EraseIndices
import Gamelib.Core.Words
import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Foundation.Types
import Gamelib.Core.Foundation.Checks
import Gamelib.Core.Foundation.Sum
import Gamelib.Core.Grouping
import Gamelib.Core.Pareto.Basic
import Gamelib.Core.Threshold
import Gamelib.Core.Resources
import Gamelib.Core.Rounding
import Gamelib.Core.Scale
import Gamelib.Core.History
import Gamelib.Core.Structure

namespace GamelibTest.Core
open Gamelib

#guard eraseIndices ([] : List Nat) [0,1] == []
#guard eraseIndices [2,2,5] [] == [2,2,5]
#guard eraseIndices [2,2,5] [2,1,0] == []
#guard eraseIndices ["a","b","a","c","a"] [3,0,3,5,10^30] == ["b","a","a"]
#guard
  let xs := List.range 100000
  let evens := (List.range 50000).reverse.map (2 * ·)
  eraseIndices xs (evens ++ evens) == (List.range 50000).map (fun i => 2*i+1)

#guard sumBy id ([] : List Nat) == 0
#guard sumBy id (List.range 100000) == 4999950000
#guard sumBy (fun n : Nat => (n : Rat) / 6) [1,2,2] == 5/6
#guard sumBy id ([-2,5,-3] : List Int) == 0

#guard Interval.mk 3 3 (by decide) == Interval.mk 3 3 (Nat.le_refl _)
#guard Interval.mk 2 3 (by decide) != Interval.mk 3 3 (by decide)
#guard Interval.mk 2 3 (by decide) != Interval.mk 2 4 (by decide)
#guard Interval.mk (1/2 : Rat) 1 (by decide +kernel) == Interval.mk (2/4 : Rat) 1 (by decide +kernel)
#guard (Interval.mk 3 3 (by decide)).mapEndpoints (· + 1) == (4,4)
#guard (Interval.mk 3 7 (by decide)).mapEndpoints (fun x => 10-x) == (7,3)

private def checks : List (Check Nat) :=
  [⟨"minimum", (· ≥ 2)⟩, ⟨"even", fun n => n % 2 == 0⟩, ⟨"minimum", (· ≥ 1)⟩]

#guard Check.passes [] 0
#guard Check.firstFailure? [] 0 == none
#guard Check.passes checks 2 && (Check.firstFailure? checks 2).isNone
#guard !Check.passes checks 1
#guard Check.firstFailure? checks 1 == some "minimum"
#guard Check.firstFailure? checks.reverse 1 == some "even"
#guard Check.firstFailure? checks 3 == some "even"
#guard Check.failures checks 0 == ["minimum","minimum"]

private def rewards : Distribution Nat := ⟨[(0,1), (10,3), (99,0)], by decide⟩
#guard rewards.expectation (fun n => n) == 15/2
#guard rewards.probability (· > 0) == 3/4
#guard rewards.draw ⟨0, by decide⟩ == 0
#guard rewards.draw ⟨3, by decide⟩ == 10
#guard rewards.probability (· == 99) == 0

private def stores : Stock Bool := fun rare => if rare then 1 else 8
private def price : Stock Bool := fun rare => if rare then 1 else 3
private theorem funded : sufficient stores price := by
  intro k
  cases k <;> decide

#guard consume stores price funded true == 0
#guard consume stores price funded false == 5

example : ¬ sufficient stores (fun _ => 2) := fun h => (by decide : ¬ 2 ≤ stores true) (h true)

private inductive Meter
private inductive Second
private inductive Frame
private def rate : Rate Meter Second := ⟨3/2⟩
#guard (⟨"id"⟩ : Key Meter) != ⟨"other"⟩
#guard rate == ⟨3/2⟩
#guard (reprStr (⟨"id"⟩ : Key Meter)).contains "id"
#guard (reprStr rate).contains "value"
#guard (reprStr (rate.apply ⟨3⟩)).contains "value"
#guard rate.apply ⟨3⟩ == ⟨9/2⟩
private def secondsPerFrame : Rate Second Frame := ⟨1/60⟩
#guard (rate.compose secondsPerFrame).apply ⟨120⟩ == ⟨3⟩
example (time : Quantity Frame Rat) :
    (rate.compose secondsPerFrame).apply time = rate.apply (secondsPerFrame.apply time) :=
  rate.compose_apply secondsPerFrame time
#guard Rounding.down.scale (-1/3) 5 == -2
#guard Rounding.up.scale (-1/3) 5 == -1
#guard Rounding.ceilDiv 0 4 == 0
#guard Rounding.ceilDiv 11 4 == 3
#guard Rounding.ceilDiv 12 4 == 3
#guard Rounding.ceilDiv 13 4 == 4
#guard Rounding.ceilDiv? 0 0 == none
#guard Rounding.ceilDiv? 1 0 == none
#guard Rounding.ceilDiv? 1 9 == some 1
#guard Rounding.ceilDiv? (10^30+1) (10^30) == some 2
#guard (List.range 64).all fun amount =>
  (List.range 17).all fun size =>
    Rounding.ceilDiv? amount size ==
      (List.range (amount+1)).find? (fun n => size > 0 && amount ≤ n * size)
#guard approach 10 3 8 == 3 && approach 3 10 (-1) == 3
#guard (Scale.mk (-3) 4 (by decide)).adjust 0 (-5) == -3
#guard !(Tuning.mk "t" "s" 1 0 2).valid

#guard recent 0 [1,2] == []
#guard recent 2 ([] : List Nat) == []
#guard recent 5 ["early","late"] == ["early","late"]
#guard recent 3 [1,2,2,4] == [2,2,4]
#guard recent 2 (recent 2 [1,2,3] ++ [4,5,6]) == [5,6]
#guard recent 12 (List.range 13) == List.range' 1 12
example (xs ys : List Nat) : recent 12 (recent 12 xs ++ ys) = recent 12 (xs ++ ys) :=
  recent_append 12 xs ys
example (xs : List String) : (recent 100 xs).getLast? = xs.getLast? :=
  recent_getLast? 100 xs (by decide)
example (xs : List String) : (recent 100 xs).length ≤ 100 := by
  rw [recent_length]
  omega

#guard recentWithin id 0 [] == []
#guard recentWithin id 0 [0,5,0,0] == [0,0]
#guard recentWithin id 4 [0,4,0] == [0,4,0]
#guard recentWithin id 4 [1,5] == []
#guard recentWithin id 4 [1,5,0,1] == [0,1]
#guard recentWithin String.length 3 ["ab","","ab","c"] == ["","ab","c"]
#guard recentWithin id (10^40) [1,10^40] == [10^40]
#guard recentWithin id 1 (List.replicate 100000 1) == [1]
#guard (recentWithin id 0 (List.replicate 100000 0)).length == 100000
example (cap : Nat) (xs : List String) :
    recentWithin String.length cap xs <:+ xs :=
  recentWithin_suffix _ _ _
example (cap : Nat) (xs : List String) :
    sumBy String.length (recentWithin String.length cap xs) ≤ cap :=
  recentWithin_le _ _ _
example (cap : Nat) (xs ys : List String) (fit : sumBy String.length ys ≤ cap) :
    ys <:+ recentWithin String.length cap (xs ++ ys) :=
  recentWithin_maximal _ _ (List.suffix_append xs ys) fit
example (xs ys : List Nat) :
    recentWithin id 5 (recentWithin id 5 xs ++ ys) = recentWithin id 5 (xs ++ ys) :=
  recentWithin_append _ _ _ _

#guard recentMean? 0 [10] == none
#guard recentMean? 2 [] == none
#guard recentMean? 1 [3,5] == some 5
#guard recentMean? 3 [11,0,0,5] == some (5/3)
#guard recentMean? 4 [3,-1/2] == some (5/4)

#guard nearestRank 0 [1] == none && nearestRank 101 [1] == none
#guard nearestRank 50 [5,1,3] == some 3 && nearestRank 34 [5,1,3] == some 3 && nearestRank 33 [5,1,3] == some 1
-- The rank is the least value with at least this share of the sample at or below it.
#guard [[4],[2,2,7],[9,1,5,1],[8,3,3,6,1,0,7]].all fun xs => (List.range' 1 100).all fun p =>
  nearestRank p xs == (xs.filter fun x => p*xs.length ≤ 100*(xs.countP (· ≤ x))).min?
#guard nearestRank 90 [] == none && nearestRank 100 [5,1,3] == some 5
#guard Crossing.reach.fires 2 1 2 && !Crossing.exceed.fires 2 1 2
#guard Crossing.exceed.fires 2 2 3 && !Crossing.reach.fires 2 2 3
#guard countTime [] == 0
#guard countTime [(0,99),(2,3),(3,1)] == 9
#guard countTime (List.replicate 100000 (2,3)) == 600000
#guard recoverValid (· > 0) 5 2 == some 5 && recoverValid (· > 0) 0 2 == some 2
#guard repeatedValues [3,1,3,2,1,3] == [3,1] && repeatedValues [1,2] == []
#guard recoverValid (· > 0) 0 0 == none
#guard latch (some 7) 11 == 7
#guard (issueSerial (fun _ => 2) 1).2 0 == 2

private def link : Relation Nat Nat := ⟨"next", fun x y => x + 1 = y⟩
private def positive : Requirement Nat := ⟨"positive", fun n => n > 0⟩
example : (link.among [1] positive).holds 0 := ⟨1, by simp, rfl, Nat.zero_lt_succ 0⟩
example : ¬(link.among [] positive).holds 0 := by simp [Relation.among]

open Gamelib.Budget in
example : solvent 4 [-4, 9, -8] ∧ ¬ solvent 3 [-4, 9, -8] := by
  simp only [solvent_iff]
  decide

#guard Gamelib.Budget.required [] == 0
#guard Gamelib.Budget.required [4, -4] == 0
#guard Gamelib.Budget.required [-3, 1, -4, 8] == 6

-- The largest deficit can occur before a final deposit or at the last settlement.
private def withdrawals : List Int := 10 :: List.replicate 100000 (-1)
#guard Budget.required withdrawals == 99990
#guard Budget.required (withdrawals ++ [100000]) == 99990
#guard Budget.closing? 99989 (withdrawals ++ [100000]) == none
#guard Budget.closing? 99990 withdrawals == some 0

example (xs ys : List Int) (h : xs.sum = 0) :
    Budget.required (xs ++ ys) = max (Budget.required xs) (Budget.required ys) := by
  simp [Budget.required_append, h]

#guard Budget.required ([5, -2] ++ [-6]) == 3
#guard Budget.required ([-6] ++ [5, -2]) == 6
#guard (Budget.closing? 3 [5, -2]).bind (Budget.closing? · [-6]) == some 0
#guard (Budget.closing? 3 [-6]).bind (Budget.closing? · [5, -2]) == none

private def fade : Gamelib.Ramp := ⟨1,0,3/2,by decide +kernel⟩
#guard ([-1,0,3/4,3/2,2].map fade.sample) == [1,1,1/2,0,0]

private def rewardsByRound : Gamelib.Growth Nat := ⟨[1,4],10,3⟩
#guard (List.range 6).map rewardsByRound.value == [1,4,10,30,90,270]
#guard (Gamelib.Growth.mk ([] : List Nat) 7 1).value 0 == 7

#guard Threshold.greatestAmong? (fun _ => true) [] == none
#guard Threshold.greatestAmong? (· ≤ 10^100) [10^101,1,10^99,0] == some (10^99)
#guard (List.range 256).all fun mask => (List.range 10).all fun cap =>
  let xs := [3,0,7,6,1,4,2,5].filter (mask.testBit ·)
  let test := fun n => decide (n < cap)
  Threshold.greatestAmong? test (xs ++ xs) == (xs.filter test).max?

#guard Threshold.greatest? (fun _ => false) 0 == none
#guard Threshold.greatest? (fun _ => true) 0 == some 0
#guard Threshold.greatest? (fun n => n ≤ 10^30) (10^60) == some (10^30)
#guard (List.range 65).all fun limit => (List.range 66).all fun target =>
  let test := fun n => decide (n < target)
  Threshold.greatest? test limit == (List.range (limit+1)).reverse.find? test

#guard Threshold.leastFrom (fun n => 12 ≤ n) 7 15 == 12
#guard Threshold.leastFrom (fun n => 7 ≤ n) 7 7 == 7
#guard Threshold.firstIndex (fun _ : Nat => true) #[] == 0
#guard Threshold.firstIndex (· ≥ 0) #[0,0,2] == 0
#guard Threshold.firstIndex (· ≥ 2) #[0,0,2,2,2,3] == 2
#guard Threshold.firstIndex (· > 2) #[0,0,2,2,2,3] == 5
#guard Threshold.firstIndex (· > 3) #[0,0,2,2,2,3] == 6

-- Compare every position at which the predicate can change, including the end.
#guard (List.range 129).all fun n =>
  (List.range (n+1)).all fun pos =>
    let flags := List.replicate pos false ++ List.replicate (n-pos) true
    Threshold.firstIndex id flags.toArray == pos

example (xs : List Nat) (sorted : xs.Pairwise (· ≤ ·)) (cut : Nat) :
    Threshold.firstIndex (· ≥ cut) xs.toArray = xs.findIdx (· ≥ cut) :=
  Threshold.firstIndex_eq_findIdx _ _ (sorted.imp (by simp; intros; omega))
#guard Threshold.probeUpper (fun n => 5 ≤ n) 12 == 8
#guard Threshold.probeUpper (fun _ => false) 7 == 7
#guard Threshold.probeUpper (fun _ => false) 0 == 0

#guard (List.range 65).all fun limit => (List.range 66).all fun target =>
  let run := fun n => if n < target then some (n*n+1) else none
  let expected := (List.range (limit+1)).reverse.findSome? fun n => (run n).map (Prod.mk n)
  Threshold.greatestWith? run limit == expected

#guard Threshold.find? (fun _ => false) 0 == none
#guard Threshold.find? (fun _ => true) 0 == some 0
#guard Threshold.find? (fun n => 10^30 ≤ n) (10^30) == some (10^30)
#guard (List.range 65).all fun limit => (List.range 66).all fun target =>
  let test := fun n => decide (target ≤ n)
  Threshold.find? test limit == (List.range (limit+1)).find? test &&
    (target > limit || Threshold.least test limit == target)

-- The payload changes at every step, including successful upper bounds.
#guard (List.range 65).all fun limit => (List.range 66).all fun target =>
  let run := fun n => if target ≤ n then some (n*n+1) else none
  let expected := (List.range (limit+1)).findSome? fun n => (run n).map (Prod.mk n)
  Threshold.findWith? run limit == expected &&
    (run limit).all fun upper => some (Threshold.leastWith run limit upper) == expected

#guard Threshold.findWith? (fun n => if 10^30 ≤ n then some (n+1) else none) (10^60) ==
  some (10^30,10^30+1)

private def intermittent (n : Nat) := decide (3 ≤ n ∧ n ≤ 5 ∨ 9 ≤ n ∧ n ≤ 11 ∨ 18 ≤ n)
#guard (List.range 22).all fun lo => (List.range 22).all fun hi =>
  Threshold.firstBetween? intermittent lo hi [11,5,11] ==
    (List.range (hi+1)).find? (fun k => lo ≤ k && intermittent k)

private def dominates (a b : Nat × Nat × String) : Bool :=
  a.1 ≤ b.1 && a.2.1 ≤ b.2.1

#guard Pareto.frontier dominates
  [(3,3,"costly"),(1,2,"first"),(2,1,"other"),(1,2,"last"),(1,3,"slow")] ==
  [(2,1,"other"),(1,2,"last")]

private def requests := [("menu",5),("scene",3),("menu",2),("scene",7)]
#guard distinctFirstBy Prod.fst requests == [("menu",5),("scene",3)]
#guard requests.find? (fun r => r.2 == 2) == some ("menu",2)
#guard ((distinctFirstBy Prod.fst requests).find? (fun r => r.2 == 2)).isNone

section
local instance : Hashable String := ⟨fun _ => 0⟩

#guard matchesDistinct ["menu","map","scene"] ["scene","menu","map"]
#guard !matchesDistinct ["menu","map"] ["scene","menu"]
#guard !matchesDistinct ["menu","map"] ["menu"]
#guard !matchesDistinct ["menu","map"] ["menu","map","map"]
#guard !matchesDistinct ["menu","menu"] ["menu","menu"]
#guard !matchesDistinct ([] : List String) []

example (required actual : List String) (h : matchesDistinct required actual) : actual.Nodup := by
  obtain ⟨_,unique,perm⟩ := (matchesDistinct_iff _ _).mp h
  exact perm.nodup unique

#guard allDistinct ([] : List String)
#guard allDistinct ["menu","scene","map"]
#guard !allDistinct ["menu","scene","map","menu"]
#guard !allDistinct ["scene","scene"]
#guard firstDuplicate? ([] : List String) == none
#guard firstDuplicate? ["menu","scene","map"] == none
#guard firstDuplicate? ["menu","scene","scene","menu"] == some (2,"scene")
#guard firstDuplicate? ["map","map","map"] == some (1,"map")

example {xs : List String} {i : Nat} {k : String}
    (hit : firstDuplicate? xs = some (i,k)) : k ∈ xs.take i := by
  obtain ⟨before, rest, rfl, rfl, _, mem⟩ := firstDuplicate?_evidence hit
  simpa using mem

example (xs : List String) : allDistinct xs = true ↔ xs.Nodup :=
  allDistinct_iff xs

example (k : String) :
    (countByKey Prod.fst requests)[k]?.getD 0 = (requests.map Prod.fst).count k :=
  countByKey_lookup Prod.fst requests k

example (rows : List (String × String)) (k : String) :
    (countDistinctByKey Prod.fst Prod.snd rows)[k]?.getD 0 =
      countDistinct ((rows.filter (·.1 == k)).map Prod.snd) :=
  countDistinctByKey_lookup Prod.fst Prod.snd rows k

#guard (countDistinctByKey Prod.fst Prod.snd ([] : List (String × String))).isEmpty
#guard
  let rows := [("ice","ring"),("fire","ring"),("ice","ring"),("fire","boots")]
  [rows,rows.reverse].all fun xs =>
    let counts := countDistinctByKey Prod.fst Prod.snd xs
    counts["ice"]? == some 1 && counts["fire"]? == some 2 && counts["missing"]? == none

#guard
  let rows := requests ++ [("scene",7),("map",2)]
  [rows,rows.reverse].all fun xs =>
    let counts := countByKey Prod.fst xs
    counts["menu"]? == some 2 && counts["scene"]? == some 3 &&
      counts["map"]? == some 1 && counts["missing"]? == none

example (price : Nat) : distinctFirstBy Prod.fst (("scene",price) :: requests) =
    [("scene",price),("menu",5)] := by
  rw [distinctFirstBy_cons]
  congr 1
  dsimp only
  native_decide
end

-- The index distinguishes later occurrences even when their keys match.
private def firstPositions (keys : List Nat) : Bool :=
  let expected := keys.zipIdx.filter fun (k,i) => !(keys.take i).contains k
  let repeated := keys.zipIdx.find? fun (k,i) => (keys.take i).contains k
  let actual := distinctFirstBy Prod.fst keys.zipIdx
  let table := firstByKey Prod.fst Prod.snd keys.zipIdx
  let prepared := Grouping.Internal.buildFirst Prod.fst Prod.snd keys.zipIdx
  ([0,1,2,3].all fun k => prepared[k]? == table[k]? && table[k]? == expected.lookup k) &&
    allDistinct keys == decide keys.Nodup &&
    firstDuplicate? keys == repeated.map Prod.swap &&
    actual == expected && distinctFirst keys == expected.map Prod.fst &&
    distinctFirstBy Prod.fst actual == actual && distinctFirstBy id keys == distinctFirst keys

private def keySequences : Nat → List (List Nat) := Gamelib.Words.of [0,1,2]

#guard (List.range 8).all fun n => (keySequences n).all firstPositions

#guard
  let lists := (List.range 5).flatMap keySequences
  lists.all fun xs => lists.all fun ys =>
    matchesDistinct xs ys == decide (xs ≠ [] ∧ xs.Nodup ∧ xs.Perm ys)

#guard
  let ids := List.range 100000
  matchesDistinct ids ids.reverse && !matchesDistinct ids (ids.tail ++ [100000])

#guard weightedStreaks id (fun _ => 9) [] == ⟨0,0⟩
#guard weightedStreaks Prod.fst Prod.snd [(true,4),(true,0),(true,6)] == ⟨10,10⟩
#guard weightedStreaks Prod.fst Prod.snd [(true,4),(false,100),(true,2)] == ⟨2,4⟩
#guard weightedStreaks Prod.fst Prod.snd [(true,4),(false,0),(true,4),(false,2)] == ⟨0,4⟩
#guard weightedStreaks (· > 0) id [10^40,10^40,0] == ⟨0,2*10^40⟩
#guard weightedStreaks id (fun _ => 3) (List.replicate 100000 true) == ⟨300000,300000⟩
#guard streaks id (List.replicate 100000 true ++ [false]) == ⟨0,100000⟩
private def attemptKey (v : Nat) := if v == 0 then none else some v

#guard keyStreaks attemptKey [] == {}
#guard keyStreaks attemptKey [1,1,2] == ⟨some 2,⟨1,2⟩⟩
#guard keyStreaks attemptKey [1,0,1] == ⟨some 1,⟨1,1⟩⟩
#guard keyStreaks attemptKey [2,2,2,0] == ⟨none,⟨0,3⟩⟩
#guard keyStreaks attemptKey (List.replicate 100000 2) == ⟨some 2,⟨100000,100000⟩⟩

#guard (List.range 8).all fun n => (keySequences n).all fun xs =>
  let actual := keyStreaks attemptKey xs
  let a := streaks (· == 1) xs
  let b := streaks (· == 2) xs
  actual.lastKey == xs.getLast?.bind attemptKey &&
    actual.counts == ⟨max a.current b.current,max a.best b.best⟩ &&
    (List.range (n+1)).all fun cut =>
      (xs.drop cut).foldl (fun s x => s.step (attemptKey x))
        (keyStreaks attemptKey (xs.take cut)) == actual

-- A 1 ends the run. A 0 keeps the run open without adding any weight.
private def suffixWeight (xs : List Nat) := (xs.reverse.takeWhile (· != 1)).sum

#guard (List.range 8).all fun n => (keySequences n).all fun xs =>
  let best := ((List.range (n+1)).map fun i => suffixWeight (xs.take i)).foldl max 0
  weightedStreaks (· != 1) id xs == ⟨suffixWeight xs,best⟩

example (xs : List Nat) : weightedStreaks (· != 1) (fun _ => 1) xs = streaks (· != 1) xs :=
  weightedStreaks_unit _ _

example (xs ys : List Nat) :
    weightedStreaks (· != 1) id (xs ++ ys) =
      ys.foldl (fun s a => s.weightedStep (a != 1) a) (weightedStreaks (· != 1) id xs) :=
  weightedStreaks_append _ _ _ _

example (xs : List Nat) (target : Nat) :
    target ≤ (weightedStreaks (· != 1) id xs).best ↔
      ∃ ys zs, xs = ys ++ zs ∧ target ≤ suffixWeight ys := by
  simpa [suffixWeight] using weightedStreaks_best_iff (· != 1) id xs target

#guard (List.range 8).all fun n => (keySequences n).all fun xs =>
  let suffixes := (List.range (n+1)).map (xs.drop ·)
  (List.range 15).all fun cap =>
    suffixes.find? (fun ys => ys.sum ≤ cap) == some (recentWithin id cap xs)

private def grouped := groupByKey Prod.fst [("b",1),("a",3),("b",2),("b",1)]
#guard grouped.keys == ["a","b"]
#guard grouped.getD "b" [] == [("b",1),("b",2),("b",1)]
#guard grouped.getD "missing" [] == []

#guard keyConflict? Prod.fst Prod.snd ([] : List (String × Nat)) == none
#guard keyConflict? Prod.fst Prod.snd [("a",1),("a",1),("b",1)] == none
#guard keyConflict? Prod.fst Prod.snd [("b",1),("a",3),("b",1),("b",2),("a",1)] ==
  some (("b",1),("b",2))

-- Keep the first value, including an explicit absence. A missing key
-- and a present key with no value must remain distinguishable.
private def bindings : List (Nat × Option String) :=
  [(1,none),(2,some "jump"),(1,some "dash"),(2,none)]

#guard (firstByKey Prod.fst Prod.snd bindings)[1]? == some none
#guard (firstByKey Prod.fst Prod.snd bindings)[2]? == some (some "jump")
#guard (firstByKey Prod.fst Prod.snd bindings)[3]? == none
#guard (firstByKey Prod.fst Prod.snd bindings.reverse)[1]? == some (some "dash")

private def lookupCost := memoBy (fun n : Nat => n%4) [1,5,2,1]
  (fun n => if n%4 == 2 then none else some (n%4+1)) (by
    intro x y eq
    simp only [eq])

#guard lookupCost.run 9 == some 2
#guard lookupCost.run 6 == none
#guard lookupCost.run 7 == some 4

#guard lookupCost.runMany [6,9,7,2,7] == [none,some 2,some 4,none,some 4]

example (queries : List Nat) :
    lookupCost.runMany queries = queries.map (fun n => if n%4 == 2 then none else some (n%4+1)) := by
  simp [lookupCost]

-- Equal entries at different positions still make a pair.
#guard pairsOf [1,2,2] == [(1,2),(1,2),(2,2)]
#guard pairsOf [1] == []

end GamelibTest.Core
