import Gamelib.Logic.Readings

namespace GamelibTest.Readings
open Gamelib

private def caps : Readings Nat Bool := [
  ⟨"notes", (· ≤ 6)⟩,
  ⟨"guide", (· ≤ 8)⟩]

#guard caps.verdict 6 == .agreed true
#guard caps.verdict 7 == .split [("notes", false), ("guide", true)]
#guard caps.verdict 9 == .agreed false
#guard Readings.verdict ([] : Readings Nat Bool) 1 == .empty
#guard Readings.verdict (caps.take 1) 7 == .agreed false

#guard caps.firstSeparating? (List.range 12) == some 7
#guard caps.firstSeparating? [1, 6, 9] == none
#guard caps.firstSeparating? [] == none
#guard Readings.firstSeparating? (caps.take 1) (List.range 12) == none

#guard (caps.consistent [(7, true)]).labels == ["guide"]
#guard (caps.consistent [(7, false)]).labels == ["notes"]
#guard (caps.consistent [(6, true)]).labels == ["notes", "guide"]
#guard (caps.consistent []).labels == ["notes", "guide"]
-- No supplied reading explains a rejection at one.
#guard (caps.consistent [(1, false)]).labels == []
#guard (caps.consistent [(7, true), (7, false)]).labels == []

private def ends : Readings Nat Nat := [
  ⟨"seven", min 7⟩, ⟨"nine", min 9⟩, ⟨"open", id⟩]

-- Eight separates two of the three rules. Ten separates all of them.
#guard ends.firstSeparating? (List.range 12) == some 8
#guard ends.firstDecisive? (List.range 12) == some 10
#guard ends.firstDecisive? (List.range 10) == none
#guard (ends.consistent [(8, 8)]).labels == ["nine", "open"]
#guard Readings.firstDecisive? ([] : Readings Nat Nat) [3] == some 3
#guard Readings.firstDecisive? (ends.take 1) [] == none

-- Two labels can describe one rule. No case is then decisive.
#guard Readings.firstDecisive? (⟨"copy", min 7⟩ :: ends) (List.range 40) == none

-- Compare the queries with direct definitions for every pair and triple of caps.
#guard (List.range 6).all fun a => (List.range 6).all fun b => (List.range 6).all fun c =>
  let rs : Readings Nat Bool := [⟨"a", (· ≤ a)⟩, ⟨"b", (· ≤ b)⟩, ⟨"c", (· ≤ c)⟩]
  (List.range 8).all fun x =>
    let same := (decide (x ≤ a) == decide (x ≤ b)) && (decide (x ≤ a) == decide (x ≤ c))
    rs.separates x == !same &&
      (rs.verdict x == .agreed (decide (x ≤ a))) == same &&
      [true, false].all fun y => (rs.consistent [(x, y)]).labels ==
        ([("a", a), ("b", b), ("c", c)].filter fun p => decide (x ≤ p.2) == y).map Prod.fst

example (x : Nat) (h : x ≤ 6) : caps.verdict x = .agreed true := by
  rw [Readings.verdict_agreed_iff]
  simp [caps]
  omega

example (y : Nat) : (ends.consistent [(10, y)]).length ≤ 1 :=
  (ends.firstDecisive?_spec (cases := List.range 12) (by decide) y).2

private def late : Readings Nat Bool := [⟨"a", (· < 100000)⟩, ⟨"b", (· ≤ 100000)⟩]
#guard late.firstSeparating? (List.range 100001) == some 100000

end GamelibTest.Readings
