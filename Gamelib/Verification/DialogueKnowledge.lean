import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.Memo
import Gamelib.Simulation.Dialogue
import Gamelib.Verification.Reachability.Search

/-! Check what a speaker can say on each branch, including visible reply labels. -/

namespace Gamelib.Dialogue

/-- The script state tracks memory, so the same page may be safe on one
branch and inconsistent on another. False requirements express ignorance. -/
structure Knowledge (S P K F : Type) where
  knows : S → P → F → Bool
  requires : P → K → List (F × Bool)

structure Conflict (P K F : Type) where
  speaker : P
  key : K
  fact : F
  expected : Bool
  deriving Repr, DecidableEq

namespace Script
variable {N S A P K R E F : Type} (d : Script N S A P K R E)

/-- Check the line, then visible labels in script order. Hidden replies
make no claim. The first discrepancy gives the speaker, key and fact. -/
def conflict? (memory : Knowledge S P K F) (s : N × S) : Option (Conflict P K F) :=
  let (p,k) := d.line s.1
  let inspect := fun key => (memory.requires p key).findSome? fun (f,expected) =>
    if memory.knows s.2 p f == expected then none else some ⟨p,key,f,expected⟩
  (inspect k).orElse fun _ => (d.choices s).findSome? (fun row => inspect row.2)

private def candidates (s : N × S) : List (Input A) :=
  .advance :: (d.choices s).map fun row => .choose row.1

variable [DecidableEq A] [BEq N] [Hashable N] [BEq S] [Hashable S]

/-- Search by page and state, using the visible choices at each page.
The inclusive depth limit counts inputs from the opening page. -/
def auditKnowledge (memory : Knowledge S P K F) (limit : Nat) :=
  d.system.findRouteBy d.candidates limit fun s => (d.conflict? memory s).isSome

theorem auditKnowledge_spec [LawfulBEq N] [LawfulBEq S]
    (memory : Knowledge S P K F) (limit : Nat) :
    RouteResult.Spec (fun path => ∃ out, d.system.replay path = some out ∧
      (d.conflict? memory out.state).isSome = true) limit (d.auditKnowledge memory limit) := by
  unfold auditKnowledge
  apply System.findRouteBy_sound_of_coverage _ rfl
  intro s _ a c h
  cases a with
  | advance => simp [candidates]
  | choose a =>
    have len := (d.choose_iff s a).mp (Option.isSome_iff_exists.mpr ⟨c,h⟩)
    obtain ⟨row,m⟩ := List.exists_mem_of_ne_nil
      ((d.choices s).filter fun row => decide (row.1 = a)) (by intro e; simp [e] at len)
    obtain ⟨mem,eq⟩ := List.mem_filter.mp m
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨row,mem,congrArg Input.choose (of_decide_eq_true eq)⟩)

variable [Hashable A]

private def menu (s : N × S) : List (A × K × Change (N × S) E) :=
  match d.page s.1 with
  | .menu _ _ rows => rows.filterMap (·.offer s.2)
  | _ => []

-- Pair the menu with its lookup so the compiler cannot move index construction
-- into the loop over individual inputs.
-- Reject a key with multiple visible replies.
@[noinline] private def dispatch (s : N × S) :
    List (Input A) × (Input A → Option (Change (N × S) E)) :=
  let table := groupValuesByKey Prod.fst id (d.menu s)
  ⟨d.candidates s, fun input => match input with
    | .advance => d.step s .advance
    | .choose a => match table.getD a [] with
      | [row] => some row.2.2
      | _ => none⟩

omit [BEq N] [Hashable N] [BEq S] [Hashable S] in
private theorem dispatch_eq (s : N × S) : d.dispatch s = (d.candidates s,d.step s) := by
  refine Prod.ext rfl ?_
  funext input
  cases input with
  | advance => rfl
  | choose a =>
    simp only [dispatch,groupValuesByKey_lookup,List.map_id]
    rfl
/-- Index visible replies once per page and state in each search and certificate
pass. A key with multiple visible replies still rejects the choice. -/
def auditKnowledgeIndexed (memory : Knowledge S P K F) (limit : Nat) :=
  System.Internal.findRouteWith d.system d.dispatch d.candidates limit fun s =>
    (d.conflict? memory s).isSome

@[simp] theorem auditKnowledgeIndexed_eq (memory : Knowledge S P K F) (limit : Nat) :
    d.auditKnowledgeIndexed memory limit = d.auditKnowledge memory limit :=
  System.Internal.findRouteWith_eq d.system d.dispatch _ _ _ d.dispatch_eq

end Script
end Gamelib.Dialogue
