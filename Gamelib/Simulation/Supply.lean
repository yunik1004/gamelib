/-! Goods and work for a game of any kind: bills, purses, recipes with room for their results, jobs that end at a time, and a line of jobs that share labor. `Colony` and the economy of `Warfront` use these parts.

A good is a number here. `purse` turns names into numbers. A bill lists each good one time. -/

namespace Gamelib.Supply

/-- Names or numbers of goods with amounts. -/
abbrev Bill (N : Type := String) := List (N × Nat)

/-! ## Bills -/

def get (a : Array Nat) (i : Nat) : Nat := a.getD i 0
def add (a : Array Nat) (i n : Nat) : Array Nat := a.modify i (·+n)
/-- How often a stock can pay a bill, at most `most` times. -/
def afford (stock : Nat → Nat) (l : Bill Nat) (most : Nat := 1) : Nat := l.foldl (fun m (g,n) => if n = 0 then m else min m (stock g/n)) most
/-- A stock that can pay has enough of each good. -/
theorem afford_ok {stock : Nat → Nat} {l : Bill Nat} {most g n : Nat} (mem : (g,n) ∈ l) : afford stock l most*n ≤ stock g := by
  have small (l : Bill Nat) (m : Nat) : l.foldl (fun m (x : Nat × Nat) => if x.2 = 0 then m else min m (stock x.1/x.2)) m ≤ m := by
    induction l generalizing m with
    | nil => exact Nat.le_refl _
    | cons a l ih => simp only [List.foldl_cons]; refine Nat.le_trans (ih _) ?_; split <;> omega
  have go (l : Bill Nat) (m : Nat) (mem : (g,n) ∈ l) : (l.foldl (fun m (x : Nat × Nat) => if x.2 = 0 then m else min m (stock x.1/x.2)) m)*n ≤ stock g := by
    induction l generalizing m with
    | nil => cases mem
    | cons a l ih =>
      rcases List.mem_cons.mp mem with rfl | h
      · by_cases zero : n = 0
        · simp [zero]
        · simp only [List.foldl_cons,zero,ite_false]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (small _ _) (Nat.min_le_right ..))) (Nat.div_mul_le_self ..)
      · exact ih _ h
  exact go l most mem
/-- The first good that a bill misses. -/
def lack? (stock : Nat → Nat) (l : Bill Nat) : Option Nat := (l.find? fun (g,n) => stock g < n).map (·.1)
/-- Take a bill `times` times. Ask `afford` first, because a stock does not fall below zero. -/
def spend (stock : Array Nat) (l : Bill Nat) (times : Nat := 1) : Array Nat := l.foldl (fun s (g,n) => s.modify g (·-n*times)) stock
def gain (stock : Array Nat) (l : Bill Nat) (times : Nat := 1) : Array Nat := l.foldl (fun s (g,n) => add s g (n*times)) stock
/-- The stock after a bill, or nothing if a good is missing. -/
def pay? (stock : Array Nat) (l : Bill Nat) (times : Nat := 1) : Option (Array Nat) := if afford (get stock) l times = times then some (spend stock l times) else none

/-! ## Purses: one amount for each good -/

/-- The amounts in the order of `goods`. A name that is not a good does not count. -/
def purse (goods : List String) (l : Bill) : Array Nat := l.foldl (fun a (n,k) => a.modify (goods.idxOf n) (·+k)) (.replicate goods.length 0)
def pays (purse price : Array Nat) : Bool := (List.range price.size).all fun i => price.getD i 0 ≤ purse.getD i 0
def minus (purse price : Array Nat) : Array Nat := purse.mapIdx fun i n => n-price.getD i 0

/-! ## Recipes -/

/-- Why a recipe does not run: a good is missing, or there is no room for the results. -/
inductive Stop where
  | missing (good : Nat)
  | full (good : Nat)
  deriving Repr, DecidableEq, Inhabited
/-- How often a recipe can run, at most `most` times, or the reason for none. `room` is the free place for a good, and `none` has no limit. A recipe with several results stops when all of them are full. The last run can fill more than the room, so clip the stock if this matters. -/
def runs (stock : Nat → Nat) (room : Nat → Option Nat) (takes gives : Bill Nat) (most : Nat := 1) : Except Stop Nat :=
  match lack? stock takes with
  | some x => .error (.missing x)
  | none =>
    let free := gives.foldl (init := some 0) fun m (x,n) => match m,room x with
      | some m,some free => some (max m (if n = 0 then 0 else (free+n-1)/n))
      | _,_ => none
    match if gives.isEmpty then none else free with
    | some 0 => .error (.full ((gives.head?.map (·.1)).getD 0))
    | some free => .ok (min (afford stock takes most) free)
    | none => .ok (afford stock takes most)
/-- The stock has enough for all runs. -/
theorem runs_ok {stock : Nat → Nat} {room : Nat → Option Nat} {takes gives : Bill Nat} {most k g n : Nat} (h : runs stock room takes gives most = .ok k) (mem : (g,n) ∈ takes) : k*n ≤ stock g := by
  have base := afford_ok (stock := stock) (most := most) mem
  unfold runs at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · cases h; exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left ..)) base
    · cases h; exact base

/-! ## Jobs -/

/-- Work that ends at the time `ends`. `maker` is the machine, the building or the person that does it. -/
structure Job (A : Type) where
  what : A
  maker : Nat
  ends : Nat
  deriving Repr, DecidableEq, Inhabited
/-- The jobs that have ended, and the others. Both keep their order. -/
def due {A : Type} (now : Nat) (l : List (Job A)) : List (Job A) × List (Job A) := l.partition fun j => j.ends ≤ now
def busy {A : Type} (l : List (Job A)) (maker : Nat) : Bool := l.any (·.maker = maker)

/-- Put `labor` into a line of jobs with the labor that each one still needs. The first job gets it first. The answer holds the finished jobs, the rest of the line and the labor that nobody used. -/
def workOff {A : Type} : Nat → List (A × Nat) → List A × List (A × Nat) × Nat
  | labor,[] => ([],[],labor)
  | labor,(a,n) :: l => if n ≤ labor then let (done,rest,left) := workOff (labor-n) l; (a :: done,rest,left) else ([],(a,n-labor) :: l,0)
/-- No labor is lost or made: the labor before is the labor that is left and the work that is gone. -/
theorem workOff_balance {A : Type} (labor : Nat) (l : List (A × Nat)) :
    (workOff labor l).2.2+(l.map (·.2)).sum = labor+((workOff labor l).2.1.map (·.2)).sum := by
  induction l generalizing labor with
  | nil => simp [workOff]
  | cons x l ih =>
    obtain ⟨a,n⟩ := x
    have rest := ih (labor-n)
    unfold workOff
    generalize workOff (labor-n) l = r at rest ⊢
    obtain ⟨x,y,z⟩ := r
    split <;> simp_all <;> omega
end Gamelib.Supply
