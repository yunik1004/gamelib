import Gamelib.Core.Foundation.Lists

/-! Check permanent grants, their prerequisites and current permissions. -/

namespace Gamelib

/-- A permanent fact becomes available once all prerequisites of any one producer hold. -/
structure Unlock (F : Type) where
  requires : List F
  grants : F
  deriving Repr, DecidableEq, Inhabited

namespace Unlock

/-- Build one rule per adjacent pair. Each fact after the first requires the fact
before it. A list with fewer than two facts gives no rules. Supply the first
fact in the seed. -/
def chain {F : Type} (facts : List F) : List (Unlock F) :=
  facts.zipWith (fun before after => ⟨[before], after⟩) facts.tail

theorem chain_grants {F : Type} (facts : List F) :
    (chain facts).map grants = facts.tail := by
  simp only [chain, List.map_zipWith]
  apply List.ext_getElem <;> simp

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

/-- Report the first rejected step by zero-based index.
For an unknown rule, report its requested index in place of the grant. -/
inductive ReplayIssue (F : Type) where
  | unknownIndex (index ruleIndex : Nat)
  | unauthorized (index : Nat) (grant : F)
  | repeated (index : Nat) (grant : F)
  | missing (index : Nat) (grant : F) (requirements : List F)
  deriving Repr, DecidableEq

private def replayFrom {A : Type} (resolve : A → Except Nat (Unlock F))
    (known : List F) (index : Nat) : List A → Except (ReplayIssue F) (List F)
  | [] => .ok known.reverse
  | item :: rest =>
    match resolve item with
    | .error i => .error (.unknownIndex index i)
    | .ok r =>
      if r ∉ rules then .error (.unauthorized index r.grants)
      else if r.grants ∈ known then .error (.repeated index r.grants)
      else if r.requires.all known.contains then
        replayFrom resolve (r.grants :: known) (index + 1) rest
      else .error (.missing index r.grants (r.requires.filter (!known.contains ·)))

/-- Check submitted steps against separate authorized rules in submission order.
First require an exact rule match, including prerequisite order and repetitions.
Then reject an existing grant or list missing prerequisites in rule order.
On success, keep the seed as given and append each grant. An empty plan succeeds. -/
def replay (seed : List F) (steps : List (Unlock F)) : Except (ReplayIssue F) (List F) :=
  replayFrom rules .ok seed.reverse 0 steps

private theorem replayFrom_spec (seed known : List F) (index : Nat)
    (steps : List (Unlock F)) (result : List F)
    (base : ∀ f ∈ known, Obtainable rules seed f)
    (ok : replayFrom rules .ok known index steps = .ok result) :
    result = known.reverse ++ steps.map grants ∧
    (∀ r ∈ steps, r ∈ rules) ∧ ∀ f ∈ result, Obtainable rules seed f := by
  induction steps generalizing known index with
  | nil =>
    simp only [replayFrom, Except.ok.injEq] at ok
    subst result
    simpa using base
  | cons r rest ih =>
    simp only [replayFrom] at ok
    split at ok
    · contradiction
    next authorized =>
      split at ok
      · contradiction
      split at ok
      next ready =>
        have hr := Decidable.not_not.mp authorized
        have fresh : Obtainable rules seed r.grants :=
          .apply hr (fun x hx => base x (List.contains_iff_mem.mp (List.all_eq_true.mp ready x hx)))
        obtain ⟨shape, valid, obtained⟩ := ih _ _ (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | prior
          · exact fresh
          · exact base x prior) ok
        exact ⟨by simpa using shape, by simpa [hr] using valid, obtained⟩
      · contradiction

/-- Every accepted step belongs to the rule list. Each resulting fact has a
derivation from the seed, and the output contains exactly the seed and grants. -/
theorem replay_spec {seed : List F} {steps : List (Unlock F)} {result : List F}
    (ok : replay rules seed steps = .ok result) :
    result = seed ++ steps.map grants ∧
    (∀ r ∈ steps, r ∈ rules) ∧ ∀ f ∈ result, Obtainable rules seed f := by
  simpa using replayFrom_spec rules seed seed.reverse 0 steps result
    (fun _ h => .given (List.mem_reverse.mp h)) ok

private def ruleAt (i : Nat) : Except Nat (Unlock F) :=
  match rules[i]? with
  | some rule => .ok rule
  | none => .error i

/-- Replay zero-based rule indices in order. Resolve an index only after every
earlier step passes. An out-of-range index stops the replay at that step. -/
def replayIndices (seed : List F) (indices : List Nat) : Except (ReplayIssue F) (List F) :=
  replayFrom rules (ruleAt rules) seed.reverse 0 indices

private theorem resolve_indices (known : List F) (index : Nat) (indices : List Nat) (result : List F)
    (ok : replayFrom rules (ruleAt rules) known index indices = .ok result) :
    ∃ steps, indices.mapM (rules[·]?) = some steps ∧
      replayFrom rules .ok known index steps = .ok result := by
  induction indices generalizing known index with
  | nil => exact ⟨[], rfl, ok⟩
  | cons i rest ih =>
    cases hi : rules[i]? with
    | none => simp [replayFrom, ruleAt, hi] at ok
    | some r =>
      simp only [replayFrom, ruleAt, hi] at ok
      split at ok
      · contradiction
      next authorized =>
        split at ok
        · contradiction
        next fresh =>
          split at ok
          next ready =>
            obtain ⟨steps, found, replayed⟩ := ih _ _ ok
            exact ⟨r :: steps, by simp [hi, found],
              by simpa [replayFrom, authorized, fresh, ready] using replayed⟩
          · contradiction

/-- Every submitted index resolved, and the resulting steps passed ordinary replay. -/
theorem replayIndices_spec {seed : List F} {indices : List Nat} {result : List F}
    (ok : replayIndices rules seed indices = .ok result) :
    ∃ steps, indices.mapM (rules[·]?) = some steps ∧ replay rules seed steps = .ok result :=
  resolve_indices rules seed.reverse 0 indices result ok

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

/-- An unearned item is `locked` if the policy permits it and `excluded` otherwise.
An earned item is `usable` if the policy permits it and `deferred` otherwise. -/
inductive Availability where
  | excluded
  | locked
  | deferred
  | usable
  deriving DecidableEq, Repr

/-- Read a saved grant and a current permission separately. Supply the
actual grants, for example the output of a successful `replay`. -/
def availability (earned : List F) (permits : F → Bool) (item : F) : Availability :=
  match earned.contains item, permits item with
  | false, false => .excluded
  | false, true => .locked
  | true, false => .deferred
  | true, true => .usable

theorem availability_usable_iff (earned : List F) (permits : F → Bool) (item : F) :
    availability earned permits item = .usable ↔ item ∈ earned ∧ permits item := by
  unfold availability
  split <;> simp_all

/-- List saved grants that become usable after a policy change. Keep the
first occurrence of each item in grant order. The saved list stays intact. -/
def newlyUsable (earned : List F) (before after : F → Bool) : List F :=
  earned.eraseDups.filter fun item => !before item && after item

theorem mem_newlyUsable (earned : List F) (before after : F → Bool) (item : F) :
    item ∈ newlyUsable earned before after ↔
      availability earned before item = .deferred ∧ availability earned after item = .usable := by
  rw [availability_usable_iff]
  by_cases h : item ∈ earned <;> cases b : before item <;> simp [newlyUsable,availability,h,b]

theorem newlyUsable_nodup (earned : List F) (before after : F → Bool) :
    (newlyUsable earned before after).Nodup :=
  (eraseDups_nodup_of_lawful earned).filter _

end Unlock
end Gamelib
