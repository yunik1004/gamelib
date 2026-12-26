/-! Recognize special move inputs: a row of directions and then a button, like a quarter circle, a zigzag, a double tap or a held charge direction (motion inputs and charge inputs of a fighting game, gestures of a
spell game). Find commands that hide each other, wrong moves after a walk, and the time that a person has for each direction.

A direction can have any type. For a fighter who looks to the left, exchange the directions before you call the recognizer. One input is one tick. -/

namespace Gamelib.CommandInput

/-- One part of a command: one of the directions `any`, for `hold` ticks without a break. -/
structure Stroke (D : Type) where
  any : List D
  hold : Nat := 1
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `path` lists the strokes from the first one to the last one. Other directions can lie between them. -/
structure Command (D B M : Type) where
  move : M
  path : List (Stroke D) := []
  button : B
  /-- The first stroke must end in this many ticks before the button, with the tick of the button. -/
  within : Nat := 16
  /-- The last stroke must lie in this many ticks before the button. -/
  tail : Nat := 8
  deriving Repr, Inhabited

variable {D B M : Type} [BEq D]

def Stroke.fits (s : Stroke D) (l : List D) : Bool := s.hold ≤ l.length && (l.take s.hold).all s.any.contains
/-- Find the latest place of the stroke in the past, which starts with the newest direction. The answer is the part before it. -/
def Stroke.last? (s : Stroke D) : List D → Option (List D)
  | [] => if s.fits [] then some [] else none
  | d :: l => if s.fits (d :: l) then some ((d :: l).drop s.hold) else s.last? l
/-- `strokes` starts with the last one of the command. -/
def found (strokes : List (Stroke D)) (past : List D) : Bool := match strokes with
  | [] => true
  | s :: rest => match s.last? past with | some l => found rest l | none => false

/-- The strokes lie in the past in this order, each without a break and with any directions between them. -/
inductive Done : List (Stroke D) → List D → Prop where
  | nil (past : List D) : Done [] past
  | cons (s : Stroke D) (rest : List (Stroke D)) (skip held past : List D) : held.length = s.hold → held.all s.any.contains = true → Done rest past → Done (s :: rest) (skip ++ (held ++ past))

private theorem Done.more {strokes : List (Stroke D)} {past : List D} (h : Done strokes past) (new : List D) : Done strokes (new ++ past) := by
  cases h with
  | nil => exact .nil _
  | cons s rest skip held past len all tail => rw [← List.append_assoc]; exact .cons s rest (new ++ skip) held past len all tail

private theorem fits_split {s : Stroke D} {l : List D} (h : s.fits l = true) : ∃ held past, l = held ++ past ∧ held.length = s.hold ∧ held.all s.any.contains = true ∧ l.drop s.hold = past := by
  simp only [Stroke.fits,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨l.take s.hold,l.drop s.hold,(List.take_append_drop ..).symm,by rw [List.length_take]; omega,h.2,rfl⟩
private theorem fits_of {s : Stroke D} {held past : List D} (len : held.length = s.hold) (all : held.all s.any.contains = true) : s.fits (held ++ past) = true := by
  simp only [Stroke.fits,Bool.and_eq_true,decide_eq_true_eq,← len,List.take_left']
  exact ⟨by simp,by simpa using all⟩

private theorem last_sound {s : Stroke D} {l past : List D} (h : s.last? l = some past) : ∃ skip held, l = skip ++ (held ++ past) ∧ held.length = s.hold ∧ held.all s.any.contains = true := by
  induction l with
  | nil =>
    simp only [Stroke.last?] at h
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨held,rest,e,len,all,_⟩ := fits_split ok
    have e' := List.append_eq_nil_iff.mp e.symm
    cases h; exact ⟨[],held,by simp [e'.1],len,all⟩
  | cons d l ih =>
    simp only [Stroke.last?] at h
    split at h
    · rename_i ok
      obtain ⟨held,rest,e,len,all,drop⟩ := fits_split ok
      cases h; exact ⟨[],held,by rw [drop]; exact e,len,all⟩
    · obtain ⟨skip,held,e,rest⟩ := ih h
      exact ⟨d :: skip,held,by rw [e]; rfl,rest⟩

private theorem last_complete {s : Stroke D} (skip held past : List D) (len : held.length = s.hold) (all : held.all s.any.contains = true) :
    ∃ new, s.last? (skip ++ (held ++ past)) = some (new ++ past) := by
  induction skip with
  | nil =>
    have ok := fits_of (past := past) len all
    have drop : (held ++ past).drop s.hold = past := by rw [← len]; exact List.drop_left
    refine ⟨[],?_⟩
    simp only [List.nil_append]
    cases e : held ++ past with
    | nil => rw [e] at ok drop; simp only [Stroke.last?,ok]; simp at drop; simp [← drop]
    | cons d l => rw [e] at ok drop; simp only [Stroke.last?,ok,drop]; rfl
  | cons d skip ih =>
    simp only [List.cons_append,Stroke.last?]
    split
    · rename_i ok
      simp only [Stroke.fits,Bool.and_eq_true,decide_eq_true_eq] at ok
      refine ⟨(d :: (skip ++ held)).drop s.hold,?_⟩
      have short : s.hold ≤ (d :: (skip ++ held)).length := by simp only [List.length_cons,List.length_append]; omega
      have e : d :: (skip ++ (held ++ past)) = d :: (skip ++ held) ++ past := by simp
      rw [e,List.drop_append_of_le_length short]
    · exact ih

/-- The recognizer takes the latest place of each stroke, and it misses nothing: it answers yes exactly if the strokes were done in this order. -/
theorem found_iff (strokes : List (Stroke D)) (past : List D) : found strokes past = true ↔ Done strokes past := by
  constructor
  · intro h
    induction strokes generalizing past with
    | nil => exact .nil _
    | cons s rest ih =>
      simp only [found] at h
      cases e : s.last? past with
      | none => rw [e] at h; cases h
      | some l =>
        rw [e] at h
        obtain ⟨skip,held,rfl,len,all⟩ := last_sound e
        exact .cons s rest skip held l len all (ih l h)
  · intro h
    induction strokes generalizing past with
    | nil => rfl
    | cons s rest ih =>
      cases h with
      | cons _ _ skip held past len all tail =>
        obtain ⟨new,e⟩ := last_complete skip held past len all
        simp only [found,e]
        exact ih _ (tail.more new)

/-- The input `past` starts with the direction in the tick of the button. -/
def Command.reads (c : Command D B M) (past : List D) : Bool :=
  let window := past.take (c.within + (c.path.head?.map (·.hold)).getD 1 - 1)
  (match c.path.getLast? with | some s => (window.take c.tail).any s.any.contains | none => true) && found c.path.reverse window

variable [BEq B]
/-- The first command of the table that fits wins, so put long commands before short ones. -/
def read? (table : List (Command D B M)) (past : List D) (button : B) : Option M := (table.find? fun c => c.button == button && c.reads past).map (·.move)
/-- One tick of input: the direction and the button that goes down. -/
abbrev Input (D B : Type) := D × Option B
/-- All moves of a recorded input with their ticks. -/
def moves (table : List (Command D B M)) (input : List (Input D B)) : List (Nat × M) := go 0 [] input
where go (t : Nat) (past : List D) : List (Input D B) → List (Nat × M)
  | [] => []
  | (d,b) :: rest =>
    let past := d :: past
    match b.bind (read? table past) with
    | some m => (t,m) :: go (t+1) past rest
    | none => go (t+1) past rest

/-! ## Checks of a table -/

/-- An input by hand: directions with their ticks. The button goes down in the last tick. -/
def tape (l : List (D × Nat)) (button : B) : List (Input D B) :=
  let ds := l.flatMap fun (d,n) => List.replicate n d
  ds.zipIdx.map fun (d,i) => (d,if i+1 = ds.length then some button else none)
/-- Do the command with `pace` ticks for each stroke, or longer if the stroke needs it. -/
def Command.by_hand (c : Command D B M) (pace : Nat) (before : List (D × Nat) := []) : List (Input D B) :=
  tape (before ++ c.path.filterMap fun s => s.any.head?.map (·,max pace s.hold)) c.button
/-- The last answer of the recognizer after this input. -/
def answer (table : List (Command D B M)) (input : List (Input D B)) : Option M := (moves table input).getLast?.map (·.2)
/-- Commands that give another move or none, with the move that comes instead. `before` is what the hand did before, for example a walk. A command without strokes counts only if `before` is not empty. -/
def mistaken [BEq M] (table : List (Command D B M)) (pace : Nat) (before : List (D × Nat) := []) : List (M × Option M) := table.filterMap fun c =>
  let input := c.by_hand pace before
  let a := answer table input
  if input.isEmpty || a == some c.move then none else some (c.move,a)
/-- The slowest pace, up to `most` ticks for each stroke, at which the command still gives its move. Zero means that no pace works. -/
def slowest [BEq M] (table : List (Command D B M)) (c : Command D B M) (most : Nat := 60) : Nat :=
  ((List.range most).map (·+1)).foldl (fun best n => if answer table (c.by_hand n) == some c.move then n else best) 0

end Gamelib.CommandInput
