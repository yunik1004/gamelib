import Gamelib.Time.Schedule.Booking

/-! Locate a tick in a sequence of segments and place local bookings on the global clock. -/

namespace Gamelib

section
variable {α : Type} (duration : α → Nat)

/-- List the start ticks of consecutive segments and the exclusive end tick.
Start at zero. Empty segments repeat a boundary. An empty list gives `[0]`. -/
def segmentBoundaries (xs : List α) : List Nat :=
  (xs.map duration).scanl (· + ·) 0

@[simp] theorem length_segmentBoundaries (xs : List α) :
    (segmentBoundaries duration xs).length = xs.length + 1 := by
  simp [segmentBoundaries]

/-- Boundary `i` follows the first `i` segments. The final boundary has index
`xs.length`. Higher indices have no boundary. -/
theorem getElem?_segmentBoundaries (xs : List α) (i : Nat) :
    (segmentBoundaries duration xs)[i]? =
      if i ≤ xs.length then some (((xs.take i).map duration).sum) else none := by
  simp [segmentBoundaries,List.getElem?_scanl,List.sum_eq_foldl_nat]

private def seekSegment (index tick : Nat) : List α → Option (Nat × α × Nat)
  | [] => none
  | x :: xs =>
    let length := duration x
    if tick < length then some (index,x,tick)
    else seekSegment (index + 1) (tick - length) xs

/-- Read a concatenated timeline from tick zero. Return the original zero-based
index, the segment and its local tick. A zero duration consumes an index but
no ticks. Return `none` at or after the total duration. -/
def segmentAt? (segments : List α) (tick : Nat) : Option (Nat × α × Nat) :=
  seekSegment duration 0 tick segments

private theorem seekSegment_none (xs : List α) (i t : Nat) :
    seekSegment duration i t xs = none ↔ (xs.map duration).sum ≤ t := by
  induction xs generalizing i t with
  | nil => simp [seekSegment]
  | cons x xs ih =>
    simp only [seekSegment, List.map_cons, List.sum_cons]
    split <;> simp [ih] <;> omega

theorem segmentAt?_eq_none_iff (xs : List α) (t : Nat) :
    segmentAt? duration xs t = none ↔ (xs.map duration).sum ≤ t :=
  seekSegment_none duration xs 0 t

private theorem seekSegment_some (xs : List α) (start t i : Nat) (x : α) (offset : Nat) :
    seekSegment duration start t xs = some (i,x,offset) ↔
      ∃ before after, xs = before ++ x :: after ∧ i = start + before.length ∧
        t = (before.map duration).sum + offset ∧ offset < duration x := by
  induction xs generalizing start t with
  | nil => simp [seekSegment]
  | cons y ys ih =>
    constructor
    · simp only [seekSegment]
      split
      · rintro ⟨⟩
        exact ⟨[],ys,rfl,rfl,by simp,by assumption⟩
      · intro h
        obtain ⟨front,back,hxs,hi,ht,lt⟩ := (ih _ _).mp h
        refine ⟨y :: front,back,by simp [hxs],?_,?_,lt⟩
        · simp only [List.length_cons]; omega
        · simp only [List.map_cons,List.sum_cons]; omega
    · rintro ⟨_ | ⟨z,zs⟩,back,hxs,hi,ht,lt⟩
      · simp at hxs hi ht
        obtain ⟨rfl,rfl⟩ := hxs
        simp [seekSegment,hi,ht,lt]
      · simp only [List.cons_append,List.cons.injEq] at hxs
        obtain ⟨rfl,hys⟩ := hxs
        simp only [List.length_cons,List.map_cons,List.sum_cons] at hi ht
        rw [seekSegment,ite_eq_right (by omega)]
        exact (ih _ _).mpr ⟨zs,back,hys,by omega,by omega,lt⟩

/-- The result identifies an occurrence by its prefix length. Its start tick
is the sum of the preceding durations. Equal segments can occur more than once. -/
theorem segmentAt?_eq_some_iff (xs : List α) (t i : Nat) (x : α) (offset : Nat) :
    segmentAt? duration xs t = some (i,x,offset) ↔
      ∃ before after, xs = before ++ x :: after ∧ i = before.length ∧
        t = (before.map duration).sum + offset ∧ offset < duration x := by
  simp only [segmentAt?,seekSegment_some,Nat.zero_add]

/-- A successful lookup gives the start of that occurrence, even when
several consecutive segments share a boundary. -/
theorem segmentAt?_boundary {xs : List α} {t i : Nat} {x : α} {offset : Nat}
    (found : segmentAt? duration xs t = some (i,x,offset)) :
    (segmentBoundaries duration xs)[i]? = some (t - offset) := by
  obtain ⟨before,after,rfl,rfl,rfl,_⟩ := (segmentAt?_eq_some_iff duration xs t i x offset).mp found
  rw [getElem?_segmentBoundaries]
  simp

end
end Gamelib

namespace Gamelib.Booking

/-- Bookings use local time. Only marked bookings may continue after the segment. -/
structure Segment (I T : Type) where
  duration : Nat
  bookings : List (Booking I T)
  carry : Booking I T → Bool := fun _ => false

structure StartError where
  segment : Nat
  index : Nat
  start : Nat
  duration : Nat
  deriving Repr, DecidableEq

namespace Segment

variable {I T : Type} (s : Segment I T)

def Valid := ∀ b ∈ s.bookings, b.slot.start < s.duration

/-- Place one local booking at an absolute offset and apply the exit rule. -/
def place (offset : Nat) (b : Booking I T) (h : b.slot.start < s.duration) : Booking I T :=
  let stop := if s.carry b then b.slot.stop else min b.slot.stop s.duration
  ⟨b.owner,b.task,⟨offset + b.slot.start,offset + stop,by
    have := b.slot.ordered
    unfold stop
    split <;> omega⟩⟩

theorem place_active (offset : Nat) (b : Booking I T) (h : b.slot.start < s.duration)
    (tick : Nat) :
    (s.place offset b h).slot.active tick ↔
      offset ≤ tick ∧ b.slot.active (tick - offset) ∧ (s.carry b ∨ tick < offset + s.duration) := by
  cases hc : s.carry b <;> simp [place,hc,Window.active] <;> omega

def placed (offset : Nat) (ok : s.Valid) :=
  s.bookings.attach.map fun b => s.place offset b.val (ok _ b.property)

theorem placed_length (offset : Nat) (ok : s.Valid) :
    (s.placed offset ok).length = s.bookings.length := by simp [placed]

theorem placed_at (offset : Nat) (ok : s.Valid) (i : Nat) (h : i < s.bookings.length) :
    (s.placed offset ok)[i]'(by rwa [placed_length]) =
      s.place offset s.bookings[i] (ok _ (List.getElem_mem h)) := by
  simp [placed]

private def invalid (b : Booking I T) := decide (s.duration ≤ b.slot.start)

private theorem valid_iff : s.bookings.find? s.invalid = none ↔ s.Valid := by
  simp [List.find?_eq_none,invalid,Valid]

/-- Concatenate segments in input order. The first late start fails the
whole sequence. Both indices in the error are zero-based. -/
def compile (segments : List (Segment I T)) (offset : Nat := 0) (index : Nat := 0) :
    Except StartError (List (Booking I T)) :=
  match segments with
  | [] => .ok []
  | x :: rest =>
    match hit : x.bookings.find? x.invalid with
    | some b => .error ⟨index,x.bookings.findIdx x.invalid,b.slot.start,x.duration⟩
    | none => (compile rest (offset + x.duration) (index + 1)).map
        (x.placed offset (x.valid_iff.mp hit) ++ ·)

-- Defer placement until validation succeeds. Applying the pending segments
-- from last to first preserves booking order without nesting recursive calls.
private def finish (pending : List (List (Booking I T) → List (Booking I T)))
    (tail : List (Booking I T)) :=
  pending.foldl (fun rows emit => emit rows) tail

private def collect (pending : List (List (Booking I T) → List (Booking I T)))
    (segments : List (Segment I T)) (offset index : Nat) :
    Except StartError (List (Booking I T)) :=
  match segments with
  | [] => .ok (finish pending [])
  | x :: rest =>
    match hit : x.bookings.find? x.invalid with
    | some b => .error ⟨index,x.bookings.findIdx x.invalid,b.slot.start,x.duration⟩
    | none =>
      -- Empty segments advance both counters without retaining a placement.
      let next := if x.bookings.isEmpty then pending else
        (fun tail => x.placed offset (x.valid_iff.mp hit) ++ tail) :: pending
      collect next rest (offset + x.duration) (index + 1)

private def compileTR (segments : List (Segment I T)) (offset index : Nat) :=
  collect [] segments offset index

@[csimp] private theorem compile_eq : @compile = @compileTR := by
  funext I T segments offset index
  have go (pending : List (List (Booking I T) → List (Booking I T))) :
      collect pending segments offset index =
        (compile segments offset index).map (finish pending) := by
    induction segments generalizing pending offset index with
    | nil => rfl
    | cons x xs ih =>
      rw [collect,compile]
      split
      · rfl
      · rename_i hit
        rw [ih (offset + x.duration) (index + 1)]
        cases compile xs (offset + x.duration) (index + 1) with
        | error => rfl
        | ok rows =>
          split
          · rename_i empty
            have noRows : x.placed offset (x.valid_iff.mp hit) = [] := by
              rw [← List.length_eq_zero_iff,placed_length,List.isEmpty_iff.mp empty]
              rfl
            simp [noRows,Except.map]
          · rfl
  unfold compileTR
  rw [go]
  cases compile segments offset index <;> rfl

theorem compile_cons (ok : s.Valid) (rest : List (Segment I T)) (offset index : Nat) :
    compile (s :: rest) offset index =
      (compile rest (offset + s.duration) (index + 1)).map (s.placed offset ok ++ ·) := by
  rw [compile]
  split
  · rename_i hit
    rw [s.valid_iff.mpr ok] at hit
    contradiction
  · rfl

theorem compile_iff (segments : List (Segment I T)) (offset index : Nat) :
    (∃ bs, compile segments offset index = .ok bs) ↔ ∀ x ∈ segments, x.Valid := by
  induction segments generalizing offset index with
  | nil => simp [compile]
  | cons x xs ih =>
    rw [List.forall_mem_cons]
    by_cases ok : x.Valid
    · rw [compile_cons _ ok,← ih (offset + x.duration) (index + 1)]
      cases compile xs (offset + x.duration) (index + 1) <;> simp [Except.map,ok]
    · rw [compile]
      split
      · simp [ok]
      · rename_i h
        exact (ok (x.valid_iff.mp h)).elim

theorem compile_length {segments : List (Segment I T)} {offset index : Nat}
    {bs : List (Booking I T)} (hit : compile segments offset index = .ok bs) :
    bs.length = (segments.flatMap Segment.bookings).length := by
  induction segments generalizing offset index bs with
  | nil => cases hit; rfl
  | cons x xs ih =>
    have ok := (compile_iff _ _ _).mp ⟨bs,hit⟩ x (by simp)
    rw [compile_cons _ ok] at hit
    cases r : compile xs (offset + x.duration) (index + 1) <;> rw [r] at hit
    · contradiction
    · cases hit
      simp [placed_length,ih r]

/-- A booking's global index counts all earlier bookings, across every owner.
Its absolute start uses elapsed segment time, independent of carried tails. -/
theorem compile_at (before after : List (Segment I T)) (offset index : Nat)
    {bs : List (Booking I T)} (hit : compile (before ++ s :: after) offset index = .ok bs)
    (i : Nat) (h : i < s.bookings.length) :
    ∃ valid : s.Valid, bs[(before.flatMap Segment.bookings).length + i]? =
      some (s.place (offset + (before.map Segment.duration).sum) s.bookings[i]
        (valid _ (List.getElem_mem h))) := by
  induction before generalizing offset index bs with
  | nil =>
    have ok := (compile_iff _ _ _).mp ⟨bs,hit⟩ s (by simp)
    rw [List.nil_append,compile_cons _ ok] at hit
    cases r : compile after (offset + s.duration) (index + 1) <;> rw [r] at hit
    · contradiction
    · cases hit
      refine ⟨ok,?_⟩
      simp only [List.flatMap_nil,List.length_nil,Nat.zero_add,List.map_nil,List.sum_nil,Nat.add_zero]
      rw [List.getElem?_append_left (by rwa [placed_length]),List.getElem?_eq_getElem (by rwa [placed_length]),
        placed_at]
  | cons x xs ih =>
    have ok := (compile_iff _ _ _).mp ⟨bs,hit⟩ x (by simp)
    rw [List.cons_append,compile_cons _ ok] at hit
    cases r : compile (xs ++ s :: after) (offset + x.duration) (index + 1) <;> rw [r] at hit
    · contradiction
    · cases hit
      obtain ⟨valid,eq⟩ := ih _ _ r
      refine ⟨valid,?_⟩
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      rw [List.getElem?_append_right (by rw [placed_length]; omega),placed_length,
        Nat.add_assoc x.bookings.length,Nat.add_sub_cancel_left,← Nat.add_assoc,eq]

end Segment
end Gamelib.Booking
