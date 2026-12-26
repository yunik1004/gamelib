import Gamelib.Core.Grouping.Hashed
import Gamelib.Simulation.Dialogue
import Gamelib.Verification.Reachability.Search

/-! Check what a speaker can say on each branch, including visible reply labels. -/

namespace Gamelib.Dialogue

/-- The script state tracks memory, so the same page may be safe on one
branch and inconsistent on another. False requirements express ignorance.
`knows` gets the state of the script and not the page. A script from `Script.contextual` keeps its state in
the node, so `S` is `Unit` there and `knows` can only be constant. A constant says nothing about the story.
Use `Script.auditKnowledgeAt` for such a script. -/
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

/-- Check one position with a memory that sees the node and the state. The order is the line, then the
visible labels in script order. Hidden replies make no claim. The first discrepancy gives the speaker, key and fact. -/
def conflictAt? (knows : N × S → P → F → Bool) (needs : P → K → List (F × Bool)) (s : N × S) : Option (Conflict P K F) :=
  let (p,k) := d.line s.1
  let inspect := fun key => (needs p key).findSome? fun (f,expected) =>
    if knows s p f == expected then none else some ⟨p,key,f,expected⟩
  (inspect k).orElse fun _ => (d.choices s).findSome? (fun row => inspect row.2)

/-- `conflictAt?` for a memory that sees the state only. -/
def conflict? (memory : Knowledge S P K F) (s : N × S) : Option (Conflict P K F) :=
  d.conflictAt? (fun s => memory.knows s.2) memory.requires s

private def candidates (s : N × S) : List (Input A) :=
  .advance :: (d.choices s).map fun row => .choose row.1

variable [DecidableEq A] [BEq N] [Hashable N] [BEq S] [Hashable S]

/-- Search by page and state, using the visible choices at each page. The memory sees the node and the state,
so this function also fits a script from `contextual`: there `s.1.2` is the state of the story.
The inclusive depth limit counts inputs from the opening page. -/
def auditKnowledgeAt (knows : N × S → P → F → Bool) (needs : P → K → List (F × Bool)) (limit : Nat) :=
  d.system.findRouteBy d.candidates limit fun s => (d.conflictAt? knows needs s).isSome

/-- `auditKnowledgeAt` for a memory that sees the state only. Do not use it with a script from `contextual`:
the state is `Unit` there, so the result `unreachable` means nothing about what the player told whom. -/
def auditKnowledge (memory : Knowledge S P K F) (limit : Nat) :=
  d.auditKnowledgeAt (fun s => memory.knows s.2) memory.requires limit

theorem auditKnowledgeAt_spec [LawfulBEq N] [LawfulBEq S]
    (knows : N × S → P → F → Bool) (needs : P → K → List (F × Bool)) (limit : Nat) :
    RouteResult.Spec (fun path => ∃ out, d.system.replay path = some out ∧
      (d.conflictAt? knows needs out.state).isSome = true) limit (d.auditKnowledgeAt knows needs limit) := by
  unfold auditKnowledgeAt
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

theorem auditKnowledge_spec [LawfulBEq N] [LawfulBEq S]
    (memory : Knowledge S P K F) (limit : Nat) :
    RouteResult.Spec (fun path => ∃ out, d.system.replay path = some out ∧
      (d.conflict? memory out.state).isSome = true) limit (d.auditKnowledge memory limit) :=
  d.auditKnowledgeAt_spec _ _ limit

variable [Hashable A]

-- Pair the menu with its lookup so the compiler cannot move index construction
-- into the loop over individual inputs.
-- Reject a key with multiple visible replies.
@[noinline] private def dispatch (s : N × S) :
    List (Input A) × (Input A → Option (Change (N × S) E)) :=
  let table := groupValuesByKey Prod.fst id (d.offers s)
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
