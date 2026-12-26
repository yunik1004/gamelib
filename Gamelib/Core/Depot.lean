/-! Count items at places, such as belts, machines, bags or shops, and keep the books. Each change goes through `add`, `use?` or `move?`, and the type holds the proof that no item is lost or
doubled: what was made is what was used plus what lies somewhere. A simulation that stores its items in a `Depot` gets this theorem without own work, whatever its rules are. -/

namespace Gamelib

namespace Depot
/-- All items of one kind over all places. -/
def total (places items : Nat) (counts : Array Nat) (k : Nat) : Nat := ((List.range places).map fun p => counts.getD (p*items+k) 0).sum
end Depot

/-- Items are the numbers below `items` and places the numbers below `places`. `made` and `used` count all items since the books were opened. Items that leave the game, such as sold ones, count as used.
`before` tells how many items of each kind were there when the books were opened. It is part of the type, so no change can forge it. A new game has none. -/
structure Depot (places items : Nat) (before : Nat → Nat := fun _ => 0) where
  counts : Array Nat
  made : Array Nat
  used : Array Nat
  size : counts.size = places*items
  sizeMade : made.size = items
  sizeUsed : used.size = items
  /-- Nothing is lost and nothing is doubled. -/
  balance : ∀ k < items, Depot.total places items counts k + used.getD k 0 = before k + made.getD k 0

namespace Depot
variable {places items : Nat} {before : Nat → Nat}

private theorem sum_at (f g : Nat → Nat) (n p : Nat) (hp : p < n) (same : ∀ q < n, q ≠ p → g q = f q) :
    ((List.range n).map g).sum + f p = ((List.range n).map f).sum + g p := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil]
    by_cases e : p = n
    · subst e
      have : (List.range p).map g = (List.range p).map f := List.map_congr_left fun q hq => by have := List.mem_range.mp hq; exact same q (by omega) (by omega)
      rw [this]; omega
    · have := ih (by omega) fun q hq ne => same q (by omega) ne
      have := same n (by omega) (Ne.symm e)
      omega

private theorem at_lt {p k : Nat} (hp : p < places) (hk : k < items) : p*items+k < places*items :=
  Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega : p*items+k < (p+1)*items) (Nat.mul_le_mul_right items hp)
private theorem at_ne {p q k j : Nat} (hk : k < items) (hj : j < items) (ne : q ≠ p ∨ j ≠ k) : q*items+j ≠ p*items+k := by
  intro e
  have m := congrArg (·%items) e
  simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hj] at m
  have d := congrArg (·/items) e
  have pos : 0 < items := by omega
  simp only [Nat.mul_comm _ items,Nat.mul_add_div pos,Nat.div_eq_of_lt hk,Nat.div_eq_of_lt hj] at d
  omega
private theorem getD_set (a : Array Nat) (i j v : Nat) (hi : i < a.size) : (a.set i v hi).getD j 0 = if j = i then v else a.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_set]
  split
  · rename_i e; simp [e]
  · rename_i e; simp [Ne.symm e]

private theorem total_set (a : Array Nat) {p k j v : Nat} (hp : p < places) (hk : k < items) (hj : j < items) (hi : p*items+k < a.size) :
    total places items (a.set (p*items+k) v hi) j + (if j = k then a.getD (p*items+k) 0 else 0) = total places items a j + if j = k then v else 0 := by
  unfold total
  by_cases e : j = k
  · subst e
    have h := sum_at (fun q => a.getD (q*items+j) 0) (fun q => (a.set (p*items+j) v hi).getD (q*items+j) 0) places p hp fun q _ ne => by
      rw [getD_set,ite_eq_right (at_ne hj hj (Or.inl ne))]
    rw [getD_set,ite_eq_left rfl] at h
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact h
  · have h : (List.range places).map (fun q => (a.set (p*items+k) v hi).getD (q*items+j) 0) = (List.range places).map fun q => a.getD (q*items+j) 0 :=
      List.map_congr_left fun q _ => by rw [getD_set,ite_eq_right (at_ne hk hj (Or.inr e))]
    rw [h,ite_eq_right e,ite_eq_right e]

/-- A depot without items. -/
def empty (places items : Nat) : Depot places items where
  counts := Array.replicate (places*items) 0
  made := Array.replicate items 0
  used := Array.replicate items 0
  size := by simp
  sizeMade := by simp
  sizeUsed := by simp
  balance k _ := by
    have z (n i : Nat) : (Array.replicate n 0).getD i 0 = 0 := by simp only [Array.getD_eq_getD_getElem?,Array.getElem?_replicate]; split <;> rfl
    have (l : List Nat) : (l.map fun _ => 0).sum = 0 := by induction l <;> simp_all
    simp [total,z,this]
instance : Inhabited (Depot places items) := ⟨empty places items⟩

/-- Open new books for items that lie at places already. -/
def ofCounts (counts : Array Nat) (size : counts.size = places*items) : Depot places items (total places items counts) where
  counts := counts
  made := Array.replicate items 0
  used := Array.replicate items 0
  size := size
  sizeMade := by simp
  sizeUsed := by simp
  balance k hk := by simp [Array.getD_eq_getD_getElem?,hk]

variable (d : Depot places items before)

/-- Items of one kind at one place. An unknown place or item has none. -/
def count (p k : Nat) : Nat := if k < items then d.counts.getD (p*items+k) 0 else 0
def sum (k : Nat) : Nat := total places items d.counts k

/-- New items appear at a place. An unknown place or item changes nothing. -/
def add (p k : Nat) (n : Nat := 1) : Depot places items before :=
  if h : p < places ∧ k < items then
    have hi : p*items+k < d.counts.size := by have := at_lt h.1 h.2; have := d.size; omega
    have hm : k < d.made.size := by have := d.sizeMade; omega
    { d with
      counts := d.counts.set (p*items+k) (d.counts.getD (p*items+k) 0+n) hi
      made := d.made.set k (d.made.getD k 0+n) hm
      size := by simp [d.size]
      sizeMade := by simp [d.sizeMade]
      balance := fun j hj => by
        have a := total_set d.counts (v := d.counts.getD (p*items+k) 0+n) h.1 h.2 hj hi
        have b := d.balance j hj
        rw [getD_set]
        split at a <;> simp_all <;> omega }
  else d

/-- Items of a place are used up or leave the game. The answer is `none` if the place has fewer. -/
def use? (p k : Nat) (n : Nat := 1) : Option (Depot places items before) :=
  if h : (p < places ∧ k < items) ∧ n ≤ d.counts.getD (p*items+k) 0 then
    have hi : p*items+k < d.counts.size := by have := at_lt h.1.1 h.1.2; have := d.size; omega
    have hm : k < d.used.size := by have := d.sizeUsed; omega
    some { d with
      counts := d.counts.set (p*items+k) (d.counts.getD (p*items+k) 0-n) hi
      used := d.used.set k (d.used.getD k 0+n) hm
      size := by simp [d.size]
      sizeUsed := by simp [d.sizeUsed]
      balance := fun j hj => by
        have a := total_set d.counts (v := d.counts.getD (p*items+k) 0-n) h.1.1 h.1.2 hj hi
        have b := d.balance j hj
        have c := h.2
        rw [getD_set]
        split at a <;> simp_all <;> omega }
  else none

/-- Items go from one place to another one. The answer is `none` if the first place has fewer or if a place is unknown. -/
def move? (p q k : Nat) (n : Nat := 1) : Option (Depot places items before) :=
  if h : ((p < places ∧ q < places) ∧ k < items) ∧ n ≤ d.counts.getD (p*items+k) 0 then
    have hi : p*items+k < d.counts.size := by have := at_lt h.1.1.1 h.1.2; have := d.size; omega
    have hj : q*items+k < (d.counts.set (p*items+k) (d.counts.getD (p*items+k) 0-n) hi).size := by have := at_lt h.1.1.2 h.1.2; have := d.size; simp only [Array.size_set]; omega
    some { d with
      counts := (d.counts.set (p*items+k) (d.counts.getD (p*items+k) 0-n) hi).set (q*items+k)
        ((d.counts.set (p*items+k) (d.counts.getD (p*items+k) 0-n) hi).getD (q*items+k) 0+n) hj
      size := by simp [d.size]
      balance := fun j hj' => by
        have a := total_set d.counts (v := d.counts.getD (p*items+k) 0-n) h.1.1.1 h.1.2 hj' hi
        have b := total_set _ (v := (d.counts.set (p*items+k) (d.counts.getD (p*items+k) 0-n) hi).getD (q*items+k) 0+n) h.1.1.2 h.1.2 hj' hj
        have c := d.balance j hj'
        have e := h.2
        split at a <;> simp_all <;> omega }
  else none

/-- What was there and what was made is what was used plus what lies somewhere. -/
theorem nothing_lost {k : Nat} (h : k < items) : d.sum k + d.used.getD k 0 = before k + d.made.getD k 0 := d.balance k h

/-- A place has all items of a list. Rows for one item count one by one, so write each item once. -/
def has (p : Nat) (l : List (Nat × Nat)) : Bool := l.all fun (k,n) => n ≤ d.count p k
def addAll (p : Nat) (l : List (Nat × Nat)) : Depot places items before := l.foldl (fun d (k,n) => d.add p k n) d
/-- Use all items of a list, or none of them. -/
def useAll? (p : Nat) (l : List (Nat × Nat)) : Option (Depot places items before) := l.foldlM (fun d (k,n) => d.use? p k n) d
end Depot
end Gamelib
