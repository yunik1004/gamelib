namespace Gamelib

/-- A permanent fact becomes available once all prerequisites of any one producer hold. -/
structure Unlock (F : Type) where
  requires : List F
  grants : F
  deriving Repr

namespace Unlock
variable {F : Type} [DecidableEq F] (rules : List (Unlock F))

def expand (known : List F) :=
  (known ++ rules.filterMap fun r =>
    if r.requires.all known.contains then some r.grants else none).eraseDups

def closure (seed : List F) : List F :=
  let rec grow (known : List F) : Nat → List F
    | 0 => known
    | n+1 =>
      let more := expand rules known
      if more.length == known.length then known else grow more n
  grow seed.eraseDups rules.length

/-- Keep one entry per producer with missing prerequisites, even if another
producer grants the same fact. Preserve order and repeated prerequisites. -/
def blocked (seed : List F) : List (F × List F) :=
  let known := closure rules seed
  rules.filterMap fun r =>
    let missing := r.requires.filter (!known.contains ·)
    if missing.isEmpty then none else some (r.grants,missing)

/-- Record the first producer for each new fact. Each round uses only
facts from earlier rounds. Keep the newest producers first. -/
private def producers (seed : List F) : List (Unlock F) := Id.run do
  let mut known := seed
  let mut used := []
  for _ in [:rules.length] do
    let prior := known
    for r in rules do
      if !known.contains r.grants && r.requires.all prior.contains then
        known := r.grants :: known
        used := r :: used
    if known.length == prior.length then break
  return used

/-- Return one ordered list of producers for a permanent fact. Use the
first eligible rule in input order within each round. Drop producers that
the chosen route does not need. The route need not have the fewest rules.
A starting fact needs no steps. A missing route gives `none`. -/
def plan? (seed : List F) (goal : F) : Option (List (Unlock F)) := Id.run do
  if seed.contains goal then return some []
  let mut needed := [goal]
  let mut plan := []
  for r in producers rules seed do
    if needed.contains r.grants then
      plan := r :: plan
      needed := r.requires ++ needed
  if plan.isEmpty then return none
  return some plan

inductive Obtainable (seed : List F) : F → Prop where
  | given {x : F} : x ∈ seed → Obtainable seed x
  | apply {r : Unlock F} : r ∈ rules →
      (∀ x ∈ r.requires, Obtainable seed x) → Obtainable seed r.grants

/-- A closed superset of the starting facts certifies that facts outside it cannot unlock. -/
theorem unreachable (seed known : List F) (base : ∀ f ∈ seed, f ∈ known)
    (closed : ∀ f ∈ expand rules known, f ∈ known)
    {goal : F} (missing : goal ∉ known) : ¬Obtainable rules seed goal := by
  intro h
  apply missing
  clear missing
  induction h with
  | given h => exact base _ h
  | apply hr _ ih =>
    apply closed
    simp only [expand,List.mem_eraseDups,List.mem_append,List.mem_filterMap]
    exact .inr ⟨_,hr,by simpa [List.all_eq_true] using ih⟩

end Unlock
end Gamelib
