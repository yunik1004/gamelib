import Gamelib.Core.Foundation.Types

/-! Check event counts and totals in rolling windows or consecutive blocks. -/

namespace Gamelib

/-- Constrain event counts or totals in every complete block of consecutive observations. -/
structure Quota where
  width : Nat
  allowed : Interval Nat
  positive : 0 < width := by decide

namespace Quota
variable {A : Type} (q : Quota) (hit : A → Bool) (weight : A → Nat) (xs : List A)

/-- Zero-based starts of violating blocks. A shorter trace has no complete block. -/
def violations : List Nat :=
  (List.range (xs.length + 1 - q.width)).filter fun i =>
    !decide (q.allowed.contains (((xs.drop i).take q.width).countP hit))

/-- Reset the counter after each complete block, starting at index zero. -/
def blocks : List Nat :=
  (q.violations hit xs).filter (fun i => i % q.width == 0)

theorem violation_iff (i : Nat) : i ∈ q.violations hit xs ↔
    i + q.width ≤ xs.length ∧
    ¬ q.allowed.contains (((xs.drop i).take q.width).countP hit) := by
  simp only [violations, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact and_congr (by omega) Iff.rfl

/-- A disjoint block starts at a multiple of the width and fits in the trace. -/
theorem block_iff (i : Nat) : i ∈ q.blocks hit xs ↔
    i % q.width = 0 ∧ i + q.width ≤ xs.length ∧
    ¬ q.allowed.contains (((xs.drop i).take q.width).countP hit) := by
  simp only [blocks,List.mem_filter,beq_iff_eq,violation_iff]
  exact and_comm

/-- Return the start of each complete window whose total weight falls outside
the closed interval. Count each observation once, even when its weight is zero. -/
def sumViolations : List Nat :=
  (List.range (xs.length + 1 - q.width)).filter fun i =>
    !decide (q.allowed.contains ((((xs.drop i).take q.width).map weight).sum))

/-- Sum weights in disjoint windows. Reset the counter after each complete block, starting at index zero. -/
def sumBlocks : List Nat :=
  (q.sumViolations weight xs).filter (fun i => i % q.width == 0)

theorem sumViolation_iff (i : Nat) : i ∈ q.sumViolations weight xs ↔
    i + q.width ≤ xs.length ∧
    ¬ q.allowed.contains ((((xs.drop i).take q.width).map weight).sum) := by
  simp only [sumViolations, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact and_congr (by omega) Iff.rfl

/-- A disjoint block starts at a multiple of the width and fits in the trace. -/
theorem sumBlock_iff (i : Nat) : i ∈ q.sumBlocks weight xs ↔
    i % q.width = 0 ∧ i + q.width ≤ xs.length ∧
    ¬ q.allowed.contains ((((xs.drop i).take q.width).map weight).sum) := by
  simp only [sumBlocks,List.mem_filter,beq_iff_eq,sumViolation_iff]
  exact and_comm

-- The right cursor leads the left by width - 1. The count excludes the
-- incoming item. Add it before checking the window, then remove the outgoing item.
private def scan (keep : Nat → Bool) (i n : Nat) (acc : List Nat) : List A → List A → List Nat
  | x :: rest, y :: more =>
    let total := n + weight y
    let out := if keep i && !decide (q.allowed.contains total) then i :: acc else acc
    scan keep (i+1) (total - weight x) out rest more
  | _, _ => acc.reverse

private def rejected (i : Nat) (j : Nat) : Bool :=
  !decide (q.allowed.contains ((((xs.drop (j-i)).take q.width).map weight).sum))

private theorem scan_eq (keep : Nat → Bool) (i : Nat) (acc : List Nat) (ys : List A)
    (lead : xs.drop (q.width-1) = ys) :
    q.scan weight keep i (((xs.take (q.width-1)).map weight).sum) acc xs ys =
      acc.reverse ++ (((List.range' i ys.length).filter (q.rejected weight xs i)).filter keep) := by
  induction xs generalizing i acc ys with
  | nil => simp at lead; subst ys; simp [scan]
  | cons x xs ih =>
    cases ys with
    | nil => simp [scan]
    | cons y ys =>
      have w : q.width-1+1 = q.width := Nat.sub_add_cancel q.positive
      have tail : xs.drop (q.width-1) = ys := by
        have eq := congrArg (List.drop 1) lead
        rwa [List.drop_drop,List.drop_succ_cons,List.drop_succ_cons] at eq
      have total :
          (((x::xs).take (q.width-1)).map weight).sum + (weight y) =
            (((x::xs).take q.width).map weight).sum := by
        have get := congrArg List.head? lead
        rw [List.head?_drop,List.head?_cons] at get
        have extend := List.take_add_one (l := x :: xs) (i := q.width-1)
        rw [w,get] at extend
        simp [extend]
      have next :
          (((x::xs).take q.width).map weight).sum - (weight x) =
            ((xs.take (q.width-1)).map weight).sum := by
        conv => lhs; rw [← w,List.take_succ_cons,List.map_cons,List.sum_cons]
        omega
      have same :
          (List.range' (i+1) ys.length).filter (q.rejected weight (x::xs) i) =
          (List.range' (i+1) ys.length).filter (q.rejected weight xs (i+1)) := by
        apply List.filter_congr
        intro j hj
        rw [List.mem_range'_1] at hj
        unfold rejected
        rw [show j-i = j-(i+1)+1 by omega,List.drop_succ_cons]
      rw [scan]
      rw [total,next,ih _ _ _ tail,List.length_cons,List.range'_succ,List.filter_cons,same]
      by_cases ok : q.allowed.contains ((((x::xs).take q.width).map weight).sum) <;>
        cases h : keep i <;> simp [rejected,h,ok,-List.map_take,-List.map_drop]

private def rolling (keep : Nat → Bool) :=
  q.scan weight keep 0 (((xs.take (q.width-1)).map weight).sum) [] xs (xs.drop (q.width-1))

private theorem rolling_eq (keep : Nat → Bool) :
    q.rolling weight xs keep = (q.sumViolations weight xs).filter keep := by
  have w := q.positive
  simp only [rolling,scan_eq q weight xs keep 0 [] _ rfl,List.reverse_nil,List.nil_append,
    List.length_drop,show xs.length - (q.width-1) = xs.length+1-q.width by omega,
    sumViolations,List.range_eq_range']
  rfl

private def sumViolationsFast := q.rolling weight xs (fun _ => true)
private def sumBlocksFast := q.rolling weight xs (fun i => i % q.width == 0)

@[csimp] private theorem sumViolations_fast : @sumViolations = @sumViolationsFast := by
  funext A q weight xs
  simp only [sumViolationsFast,rolling_eq]
  exact (List.filter_eq_self.mpr (by simp)).symm

@[csimp] private theorem sumBlocks_fast : @sumBlocks = @sumBlocksFast := by
  funext A q weight xs
  exact (q.rolling_eq weight xs _).symm

/-- Each hit contributes one unit to the total. -/
theorem violations_eq_sum : q.violations hit xs =
    q.sumViolations (fun x => (hit x).toNat) xs := by
  have count (ys : List A) : ys.countP hit = (ys.map fun x => (hit x).toNat).sum := by
    induction ys with
    | nil => rfl
    | cons x xs ih => cases h : hit x <;> simp [h,ih,Nat.add_comm]
  simp only [violations,sumViolations,count]

theorem blocks_eq_sum : q.blocks hit xs =
    q.sumBlocks (fun x => (hit x).toNat) xs := by
  rw [blocks,violations_eq_sum]
  rfl

private def violationsFast := q.sumViolations (fun x => (hit x).toNat) xs
private def blocksFast := q.sumBlocks (fun x => (hit x).toNat) xs

@[csimp] private theorem violations_fast : @violations = @violationsFast := by
  funext A q hit xs
  exact q.violations_eq_sum hit xs

@[csimp] private theorem blocks_fast : @blocks = @blocksFast := by
  funext A q hit xs
  exact q.blocks_eq_sum hit xs

end Quota
end Gamelib
