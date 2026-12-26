import Gamelib.Core.Grouping.Completion
import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.Lookup
import Gamelib.Core.Words

namespace GamelibTest.GroupingCompletion
open Gamelib

/- A chapter log can contain replays and optional stages. -/
private def chapters := [5,3,5,4,1,3,2]
private def clears := [7,4,4,2]

#guard countDistinct ([] : List Nat) == 0
#guard countDistinct chapters == 5
#guard countDistinct clears == 3
#guard countDistinct [(1,2),(1,2),(2,1)] == 2
#guard countDistinct ((List.range 100000).map (· % 10000)) == 10000

private structure Token where
  id : Nat
  deriving DecidableEq

private instance : Hashable Token := ⟨fun _ => 0⟩

#guard completedCatalog? 0 [] ([] : List Nat) == none
#guard completedCatalog? 0 [1] [1] == none
#guard completedCatalog? 2 [] [1,2] == none
#guard completedCatalog? 3 [1,1,2] [1,2,3] == none
#guard completedCatalog? 2 [1,2,3] [1,2] == none
#guard completedCatalog? 2 [1,2,2] [2,3] == some false
#guard completedCatalog? 2 [1,2,2] [3,2,1,2] == some true
#guard completedCatalog? 100000 (List.range 100000) (List.range 99999) == some false

-- Compare each pair of four-ID subsets at six declared sizes. All IDs share one hash.
#guard (List.range 16).all fun needed => (List.range 16).all fun found =>
  let entries := fun (mask : Nat) => ((List.range 4).filter mask.testBit).map Token.mk
  let ids := entries needed
  (List.range 6).all fun n =>
    let expected := if n == 0 || ids.length != n then none else some (needed &&& found == needed)
    completedCatalog? n (ids ++ ids) (entries found) == expected

-- A failed attempt must not block the first clear for the same chapter.
private def attempts := [(2,false),(3,false),(2,true),(4,true),(2,true),(4,false)]
#guard countDistinctWhere Prod.snd Prod.fst attempts == 2
#guard countDistinctWhere Prod.snd Prod.fst ([] : List (Nat × Bool)) == 0
#guard countDistinctWhere (fun _ => false) Prod.fst attempts == 0
#guard countDistinctWhere (fun _ => true) Prod.fst attempts == 3
#guard countDistinctWhere (fun n => n % 2 == 0) (· % 10000) (List.range 100000) == 5000

-- Colliding keys can appear in both accepted and rejected rows.
#guard (List.range 40).all fun n =>
  let log := (List.range n).map fun i => (Token.mk (i % 7),i % 3 == 1)
  countDistinctWhere Prod.snd Prod.fst log == ((log.filter Prod.snd).map Prod.fst).eraseDups.length

example (xs : List (Nat × Bool)) :
    countDistinctWhere Prod.snd Prod.fst xs ≤ (xs.filter Prod.snd).length := by
  rw [countDistinctWhere_eq]
  simpa using countDistinct_le ((xs.filter Prod.snd).map Prod.fst)

#guard completedAllWhere [4,2,4] Prod.snd Prod.fst attempts
#guard completedAllWhere [2] Prod.snd Prod.fst attempts.reverse
#guard !completedAllWhere [2,3] Prod.snd Prod.fst attempts
#guard !completedAllWhere [] Prod.snd Prod.fst attempts
#guard !completedAllWhere [2] Prod.snd Prod.fst ([] : List (Nat × Bool))
#guard !completedAllWhere [4] (fun _ => false) Prod.fst attempts
#guard completedAllWhere [0,99998] (fun n => n % 2 == 0) id (List.range 100000)

-- Every key has a failed attempt. Only the second record can supply a win.
#guard (List.range 16).all fun needed => (List.range 16).all fun won =>
  let ids := ((List.range 4).filter needed.testBit).map Token.mk
  let log := (List.range 4).flatMap fun i => [(Token.mk i,false),(Token.mk i,won.testBit i)]
  completedAllWhere ids Prod.snd Prod.fst log == (needed != 0 && needed &&& won == needed)

example (rows : List (Nat × Bool)) (h : completedAllWhere [7,9] Prod.snd Prod.fst rows) :
    (9,true) ∈ rows := by
  obtain ⟨⟨k,v⟩,mem,hv,hk⟩ := (completedAllWhere_iff _ _ _ _).mp h |>.2 9 (by decide)
  simp only at hv hk
  exact hk ▸ hv ▸ mem

private def arrivals := [(8,1),(8,2),(2,3),(9,4)]
#guard takeDistinctBy Prod.fst 0 arrivals == []
#guard takeDistinctBy Prod.fst 2 arrivals == [(8,1),(2,3)]
#guard takeDistinctBy Prod.fst 3 arrivals == [(8,1),(2,3),(9,4)]
#guard takeDistinctBy Prod.fst 5 arrivals == distinctFirstBy Prod.fst arrivals
#guard takeDistinctBy id 1 ([] : List Nat) == []
#guard takeDistinctBy id 2 (List.replicate 100000 5 ++ [7,8]) == [5,7]

#guard (List.range 40).all fun n =>
  let log := (List.range n).map fun i => (Token.mk (i % 7),i)
  (List.range 10).all fun limit =>
    takeDistinctBy Prod.fst limit log == (distinctFirstBy Prod.fst log).take limit

-- Compare colliding keys against a list scan.
#guard (List.range 40).all fun n =>
  let log := (List.range n).map fun i => Token.mk ((i * i) % 17)
  countDistinct log == log.eraseDups.length

example (log : List Nat) : countDistinct log = log.eraseDups.length := by
  rw [countDistinct_eq, distinctFirst_eq]

example (log : List Nat) : countDistinct log ≤ log.length := countDistinct_le log

example (log : List Nat) : countDistinct log = log.length ↔ log.Nodup :=
  countDistinct_eq_length_iff log

#guard missingDistinct chapters clears == [5,3,1]
#guard missingDistinct chapters [] == [5,3,4,1,2]
#guard !completedAll chapters (clears ++ [1,5,1])
#guard completedAll chapters (clears ++ [1,5,3])

/- Empty requirements give no gaps, but cannot complete a chapter. -/
#guard missingDistinct [] clears == []
#guard !completedAll [] clears
#guard !completedAll [1] []
#guard completedAll ["A","A"] ["A"]

#guard completionRatio? [] clears == none
#guard completionRatio? chapters [] == some 0
#guard completionRatio? chapters clears == some (2/5)
#guard completionRatio? chapters (clears ++ [1,5,3]) == some 1
#guard completionRatio? [1,1,2,3] [1,1,4] == some (1/3)
#guard completionRatio? [1,2,3,4] [4,3,3,2,9] == some (3/4)
#guard (completionRatio? [1,2,3,4] [4,3,3,2,9]).any (· ≥ 3/4)
#guard !(completionRatio? [1,2,3,4] [4,3,3,2,9]).any (· > 3/4)

example (xs ys : List Nat) : completionRatio? xs ys = none ↔ xs = [] :=
  completionRatio?_none_iff xs ys

example (xs ys : List Nat) (q : Rat) (h : completionRatio? xs ys = some q) :
    0 ≤ q ∧ q ≤ 1 := completionRatio?_bounds h

example (xs ys : List Nat) : completionRatio? xs ys = some 1 ↔ xs ≠ [] ∧ xs ⊆ ys := by
  rw [completionRatio?_one_iff, completedAll_iff]

example (xs ys : List Nat) :
    missingDistinct xs ys = xs.eraseDups.filter (fun x => !ys.contains x) :=
  missingDistinct_eq xs ys

example (xs ys : List Nat) : (missingDistinct xs ys).Nodup :=
  missingDistinct_nodup xs ys

example (xs ys : List Nat) (x : Nat) (h : x ∈ missingDistinct xs ys) : x ∉ ys :=
  ((mem_missingDistinct xs ys x).mp h).2

example (xs ys : List Nat) (h : xs ⊆ ys) : missingDistinct xs ys = [] :=
  (missingDistinct_eq_nil_iff xs ys).mpr h

example (xs ys zs : List Nat) (h : completedAll xs ys) : completedAll xs (ys ++ zs) := by
  obtain ⟨ne, sub⟩ := (completedAll_iff xs ys).mp h
  exact (completedAll_iff xs _).mpr ⟨ne, fun _ hx => List.mem_append_left _ (sub hx)⟩

example (xs ys : List Nat) (h : completedAll xs ys) : missingDistinct xs ys = [] :=
  ((completedAll_iff_no_missing xs ys).mp h).2

-- Stop only after the complete field. An early tie can have a later winner.
private def earlier (a b : Nat) := decide (a < b)
private def higher (a b : Nat) := decide (a > b)

#guard uniqueBest? earlier ([] : List (Nat × Nat)) == none
#guard uniqueBest? earlier [(4,1)] == some 1
#guard uniqueBest? earlier [(4,1),(4,1)] == none
#guard uniqueBest? earlier [(4,1),(4,2),(5,3)] == none
#guard uniqueBest? earlier arrivals == some 3
#guard uniqueBest? higher arrivals == some 4
#guard uniqueBest? higher (arrivals ++ [(9,5)]) == none
#guard uniqueBest? earlier (List.replicate 100000 (8,1) ++ [(7,2)]) == some 2

-- Different keys can tie under a strict weak order.
#guard uniqueBest? (fun a b : Nat => decide (a / 10 < b / 10)) [(12,1),(13,2)] == none
#guard uniqueBest? (fun a b : Nat => decide (a / 10 < b / 10)) [(12,1),(13,2),(9,3)] == some 3

-- Check all lists of up to five entries over three times and two player IDs.
private def fields : Nat → List (List (Nat × Nat)) := Gamelib.Words.of ((List.range 6).map fun i => (i/2,i%2))

#guard (List.range 6).all fun n => (fields n).all fun xs =>
  let times := xs.map Prod.fst
  uniqueBest? earlier xs == times.min?.bind (lookupUnique? · xs) &&
  uniqueBest? higher xs == times.max?.bind (lookupUnique? · xs)

example {V : Type} (rows : List (Nat × V)) (winner : V) :
    uniqueBest? earlier rows = some winner ↔
      ∃ t, rows.filter (fun p => !earlier t p.1) = [(t,winner)] := by
  apply uniqueBest?_eq_some_iff
  · simp [earlier]
  · simp only [earlier,decide_eq_true_eq]
    omega
  · simp only [earlier,decide_eq_true_eq]
    omega

-- Replicas can agree on a checkpoint. Distinct payloads at the best rank block recovery.
#guard agreedBest? higher ([] : List (Nat × Nat)) == none
#guard agreedBest? higher [(7,1),(7,1)] == some 1
#guard agreedBest? higher [(7,1),(7,2),(7,1)] == none
#guard agreedBest? higher [(7,1),(7,2),(8,3),(7,4)] == some 3
#guard agreedBest? higher [(8,1),(7,2),(8,3)] == none
#guard agreedBest? higher (List.replicate 100000 (8,1)) == some 1
#guard agreedBest? (fun a b : Nat => a / 10 > b / 10) [(12,1),(13,1)] == some 1
#guard agreedBest? (fun a b : Nat => a / 10 > b / 10) [(12,1),(13,2)] == none

private def commonAt (xs : List (Nat × Nat)) (k : Nat) : Option Nat :=
  match ((xs.filter (·.1 == k)).map Prod.snd).eraseDups with
  | [v] => some v
  | _ => none

#guard (List.range 6).all fun n => (fields n).all fun xs =>
  let times := xs.map Prod.fst
  agreedBest? earlier xs == times.min?.bind (commonAt xs) &&
  agreedBest? higher xs == times.max?.bind (commonAt xs)

example {V : Type} [BEq V] [LawfulBEq V] (rows : List (Nat × V)) (v : V) :
    agreedBest? higher rows = some v ↔ ∃ k, (k,v) ∈ rows ∧
      ∀ p ∈ rows, higher k p.1 ∨ (higher p.1 k = false ∧ p.2 = v) := by
  apply agreedBest?_eq_some_iff
  · simp [higher]
  · simp only [higher,decide_eq_true_eq]
    omega
  · simp only [higher,decide_eq_true_eq]
    omega

end GamelibTest.GroupingCompletion
