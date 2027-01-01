import Gamelib.World.Laws

/-! Put rules side by side. A rule reads the world and lists the changes that it wants. It never calls another rule and never changes the world, so any rules work together: write `walk ++ swim ++ fight`.
The world carries out the changes in the order of the names of the rules. So the order in which a game lists its rules makes no difference, as long as no two rules have the same name.

A change shows in the next tick. So an order of this tick moves a body one tick later. -/

namespace Gamelib.World

/-- Rules with their own memory `σ`. Keep in the memory only what no other rule needs to know. What others may read belongs into the world. -/
structure Rule (σ : Type) where
  start : World → σ
  /-- The changes under the name of each rule. -/
  act : World → σ → List (String × Array Change) × σ

namespace Rule

/-- A rule that needs no memory. -/
def of (name : String) (act : World → Array Change) : Rule Unit := ⟨fun _ => (),fun w _ => ([(name,act w)],())⟩

/-- A rule with a memory. -/
def keep (name : String) (start : World → σ) (act : World → σ → Array Change × σ) : Rule σ :=
  ⟨start,fun w s => let (c,s) := act w s; ([(name,c)],s)⟩

/-- A rule for each thing that `who` chooses. -/
def each (name : String) (who : Thing → Bool) (act : World → Id → Thing → Array Change) : Rule Unit :=
  of name fun w => w.things.zipIdx.flatMap fun (t,i) => if t.gone || !who t then #[] else act w i t

instance : HAppend (Rule σ) (Rule τ) (Rule (σ × τ)) := ⟨fun a b =>
  ⟨fun w => (a.start w,b.start w),fun w (s,t) => let (c,s) := a.act w s; let (d,t) := b.act w t; (c ++ d,s,t)⟩⟩

/-- The changes of all rules, in the order of the names. -/
def gather (l : List (String × Array Change)) : Array Change :=
  (l.mergeSort fun a b => a.1 ≤ b.1).foldl (fun out (_,c) => out ++ c) #[]

/-- The order in which a game lists its rules makes no difference, if each rule has its own name. -/
theorem gather_perm {l l' : List (String × Array Change)} (same : l.Perm l') (names : (l.map (·.1)).Nodup) : gather l = gather l' := by
  have sorted (l : List (String × Array Change)) : (l.mergeSort fun a b => a.1 ≤ b.1).Pairwise fun a b => a.1 ≤ b.1 := by
    have h := List.pairwise_mergeSort (le := fun (a b : String × Array Change) => decide (a.1 ≤ b.1))
      (fun a b c h h' => by simp only [decide_eq_true_eq] at *; exact Std.le_trans h h')
      (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact Std.le_total) l
    exact h.imp fun h => by simpa using h
  have perm := ((List.mergeSort_perm l fun a b => a.1 ≤ b.1).trans same).trans (List.mergeSort_perm l' fun a b => a.1 ≤ b.1).symm
  have distinct : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
    clear perm same sorted
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at names
      intro a ha b hb e
      rcases List.mem_cons.mp ha with h | h <;> rcases List.mem_cons.mp hb with h' | h'
      · rw [h,h']
      · exact absurd (h ▸ e.symm) (names.1 b h')
      · exact absurd (h' ▸ e) (names.1 a h)
      · exact ih names.2 a h b h' e
  unfold gather
  rw [perm.eq_of_pairwise (fun a b ha hb h h' => distinct a (List.mem_mergeSort.mp ha) b (same.mem_iff.mpr (List.mem_mergeSort.mp hb)) (Std.le_antisymm h h')) (sorted l) (sorted l')]

/-- The names of the rules that occur twice. Their order would count, so give each rule its own name. -/
def doubles (r : Rule σ) (w : World) : List String :=
  let names := (r.act w (r.start w)).1.map (·.1)
  (names.filter fun n => 1 < names.count n).eraseDups

end Rule

/-- One tick of a game. -/
def step (r : Rule σ) (w : World) (s : σ) : World × σ := let (c,s) := r.act w s; (w.apply (Rule.gather c),s)

/-- Play until `stop` or for the given number of ticks. -/
def run (r : Rule σ) (w : World) (ticks : Nat) (stop : World → Bool := fun _ => false) : World := Id.run do
  let mut w := if w.steps == 0 then w.ready else w
  let mut s := r.start w
  for _ in [0:ticks] do
    if stop w then break
    (w,s) := step r w s
  return w

/-- Play and keep the events of each tick, with the time. -/
def record (r : Rule σ) (w : World) (ticks : Nat) (stop : World → Bool := fun _ => false) : World × Array (Float × Event) := Id.run do
  let mut w := if w.steps == 0 then w.ready else w
  let mut s := r.start w
  let mut log := #[]
  for _ in [0:ticks] do
    if stop w then break
    (w,s) := step r w s
    log := log ++ w.events.map (w.time,·)
  return (w,log)

end Gamelib.World
