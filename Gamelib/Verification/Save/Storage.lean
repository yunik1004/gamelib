/-! Model the data visible during a session and the data that survives a restart. -/

namespace Gamelib

/-- One save location. Temporary data takes precedence until a durable write or restart. -/
structure SaveSlot (D : Type) where
  durable : Option D := none
  temporary : Option D := none
  deriving Repr, DecidableEq

namespace SaveSlot

/-- The caller supplies the storage result for each attempted write. -/
inductive Outcome where
  | persisted
  | sessionOnly
  | failed
  deriving Repr, DecidableEq

variable {D : Type} (slot : SaveSlot D)

/-- A durable write replaces both previous views. A failed write changes neither. -/
def write (data : D) (result : Outcome) : SaveSlot D :=
  match result with
  | .persisted => {durable := some data}
  | .sessionOnly => {slot with temporary := some data}
  | .failed => slot

def read := slot.temporary.or slot.durable

/-- Read the visible record only if its owner matches. Each record carries its
owner first. An empty slot and a record of another owner both give `none`.
Use `slot.restart.readOwned?` to read only durable data. -/
def readOwned? {K S : Type} [DecidableEq K] (slot : SaveSlot (K × S)) (owner : K) : Option S :=
  slot.read.bind fun (k, data) => if k = owner then some data else none

theorem readOwned?_eq_some_iff {K S : Type} [DecidableEq K] (slot : SaveSlot (K × S))
    (owner : K) (data : S) : slot.readOwned? owner = some data ↔ slot.read = some (owner, data) := by
  cases h : slot.read <;> simp [readOwned?, h]
  grind

@[simp] theorem read_empty : ({} : SaveSlot D).read = none := rfl

def restart : SaveSlot D := {slot with temporary := none}

/-- Try to import the visible source record into this empty destination.
Return `none` if the destination has either copy, the source is empty or
the conversion rejects the record. Otherwise return the destination after
the supplied write outcome. A failed write returns `some` of the empty slot.
Use `source.restart` to read only durable data. The source stays intact. -/
def importIfEmpty? {S : Type} (source : SaveSlot S) (convert : S → Option D)
    (result : Outcome) : Option (SaveSlot D) := do
  if slot.read.isSome then none else
    let record ← source.read
    let data ← convert record
    return slot.write data result

theorem importIfEmpty?_eq_some_iff {S : Type} (source : SaveSlot S)
    (convert : S → Option D) (result : Outcome) (next : SaveSlot D) :
    slot.importIfEmpty? source convert result = some next ↔
      slot.read = none ∧ ∃ record data, source.read = some record ∧
        convert record = some data ∧ slot.write data result = next := by
  cases h : slot.read <;> simp [importIfEmpty?, h, Option.bind_eq_some_iff]

/-- Return the visible record and an empty slot. This pure transition always
clears both copies, even if a temporary record hides the durable one.
It performs no storage I/O. Use the returned slot for subsequent reads. -/
def consume : Option D × SaveSlot D := (slot.read, {})

@[simp] theorem consume_fst : slot.consume.1 = slot.read := rfl

@[simp] theorem consume_snd : slot.consume.2 = {} := rfl

theorem consume_once : slot.consume.2.consume.1 = none := rfl

theorem read_restart_consume : slot.consume.2.restart.read = none := rfl

@[simp] theorem read_restart : slot.restart.read = slot.durable := rfl

@[simp] theorem restart_restart : slot.restart.restart = slot.restart := rfl

theorem read_write (data : D) (result : Outcome) :
    (slot.write data result).read = if result = .failed then slot.read else some data := by
  cases result <;> rfl

theorem restart_write (data : D) (result : Outcome) :
    (slot.write data result).restart =
      if result = .persisted then {durable := some data} else slot.restart := by
  cases result <;> rfl

/-- Apply writes in chronological order, starting from the supplied slot. -/
def writes (history : List (D × Outcome)) :=
  history.foldl (fun state entry => state.write entry.1 entry.2) slot

theorem writes_append (xs ys : List (D × Outcome)) :
    slot.writes (xs ++ ys) = (slot.writes xs).writes ys :=
  List.foldl_append

/-- Read the most recent successful write of either kind, or the initial value. -/
theorem read_writes (history : List (D × Outcome)) :
    (slot.writes history).read =
      ((history.reverse.find? (fun entry => entry.2 != .failed)).map Prod.fst).or slot.read := by
  induction history generalizing slot with
  | nil => rfl
  | cons entry xs ih =>
    obtain ⟨data,result⟩ := entry
    rw [show slot.writes ((data,result) :: xs) = (slot.write data result).writes xs from rfl,ih]
    cases h : xs.reverse.find? (fun entry => entry.2 != .failed) <;>
      cases result <;> simp [List.find?_append,h,write,read,Option.or]

/-- Restart with the most recent durable write, ignoring failures and temporary saves. -/
theorem restart_writes (history : List (D × Outcome)) :
    (slot.writes history).restart =
      {durable := ((history.reverse.find? (fun entry => entry.2 == .persisted)).map Prod.fst).or
        slot.durable} := by
  induction history generalizing slot with
  | nil => rfl
  | cons entry xs ih =>
    obtain ⟨data,result⟩ := entry
    rw [show slot.writes ((data,result) :: xs) = (slot.write data result).writes xs from rfl,ih]
    cases h : xs.reverse.find? (fun entry => entry.2 == .persisted) <;>
      cases result <;> simp [List.find?_append,h,write,Option.or]

theorem read_restart_writes (history : List (D × Outcome)) :
    (slot.writes history).restart.read =
      ((history.reverse.find? (fun entry => entry.2 == .persisted)).map Prod.fst).or slot.durable := by
  rw [restart_writes]
  rfl

variable {S : Type}

/-- Try one write from the same slot for each outcome. Check the decoded record
before and after a restart, in that order. Both a missing record and a decode
failure give `none`. This check does not perform storage I/O. -/
def checkWrite (data : D) (load : D → Option S)
    (check : Outcome → Option S → Option S → Bool) : Bool :=
  [Outcome.persisted, .sessionOnly, .failed].all fun outcome =>
    let next := slot.write data outcome
    check outcome (next.read.bind load) (next.restart.read.bind load)

theorem checkWrite_iff (data : D) (load : D → Option S)
    (check : Outcome → Option S → Option S → Bool) :
    slot.checkWrite data load check = true ↔
      ∀ outcome, check outcome ((slot.write data outcome).read.bind load)
        ((slot.write data outcome).restart.read.bind load) = true := by
  rw [checkWrite, List.all_eq_true]
  constructor
  · intro h outcome
    exact h outcome (by cases outcome <;> simp)
  · exact fun h outcome _ => h outcome

end SaveSlot
end Gamelib
