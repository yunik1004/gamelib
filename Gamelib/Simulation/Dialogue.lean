import Gamelib.Simulation.Workflow

namespace Gamelib.Dialogue

/-- Continue a line or select a reply by its stable input identifier. -/
inductive Input (Action : Type) where
  | advance
  | choose (action : Action)
  deriving Repr, DecidableEq, Hashable

/-- A failed effect hides the reply and discards the entire batch. -/
structure Reply (Node State Action Key Event : Type) where
  action : Action
  label : Key
  target : Node
  effects : List (Effect State Event) := []
  deriving Inhabited

/-- Use a speaker type with a narrator case when the script includes narration. -/
inductive Page (Node State Action Speaker Key Ending Event : Type) where
  | line (speaker : Speaker) (text : Key) (next : Node)
  | menu (speaker : Speaker) (text : Key) (replies : List (Reply Node State Action Key Event))
  | ending (speaker : Speaker) (text : Key) (result : Ending)

/-- A total page function makes every destination a declared node. -/
structure Script (Node State Action Speaker Key Ending Event : Type) where
  start : Node
  initial : State
  page : Node → Page Node State Action Speaker Key Ending Event

inductive Problem (Action : Type) where
  | empty
  | duplicate (action : Action)
  | unlisted (action : Action)
  deriving Repr, DecidableEq

variable {N S A P K R E : Type}

def Reply.offer (r : Reply N S A K E) (s : S) : Option (A × K × Change (N × S) E) := do
  let c ← Effect.batch r.effects s
  return (r.action,r.label,⟨(r.target,c.state),c.signals⟩)

namespace Script
variable (d : Script N S A P K R E)

/-- The current speaker and message key. -/
def line (n : N) : P × K :=
  match d.page n with
  | .line p k _ | .menu p k _ | .ending p k _ => (p,k)

/-- Include hidden labels when collecting the translation keys for a page. -/
def keys (n : N) : List K :=
  match d.page n with
  | .line _ k _ | .ending _ k _ => [k]
  | .menu _ k rows => k :: rows.map Reply.label

def ending? (n : N) : Option R :=
  match d.page n with
  | .ending _ _ r => some r
  | _ => none

/-- Visible replies with their label keys and results, in author order. -/
def offers (s : N × S) : List (A × K × Change (N × S) E) :=
  match d.page s.1 with
  | .menu _ _ rows => rows.filterMap (·.offer s.2)
  | _ => []

/-- Visible inputs and their label keys in author order. -/
def choices (s : N × S) := (d.offers s).map fun r => (r.1,r.2.1)

variable [DecidableEq A]

private def matchesFor (s : N × S) (a : A) :=
  (d.offers s).filter fun r => decide (r.1 = a)

/-- Reject a missing or ambiguous selection. A terminal page accepts no input. -/
def step (s : N × S) : Input A → Option (Change (N × S) E)
  | .advance =>
    match d.page s.1 with
    | .line _ _ n => some ⟨(n,s.2),[]⟩
    | _ => none
  | .choose a =>
    match d.matchesFor s a with
    | [r] => some r.2.2
    | _ => none

def system : System (N × S) (Input A) E := ⟨(d.start,d.initial),d.step⟩

theorem choose_iff (s : N × S) (a : A) :
    (d.step s (.choose a)).isSome ↔
      ((d.choices s).filter fun row => decide (row.1 = a)).length = 1 := by
  simp only [choices,List.filter_map,List.length_map,step]
  change _ ↔ (d.matchesFor s a).length = 1
  cases d.matchesFor s a with
  | nil => simp
  | cons r rs => cases rs <;> simp

theorem terminal {s : N × S} {r : R} (h : d.ending? s.1 = some r) (i : Input A) :
    d.step s i = none := by
  cases p : d.page s.1 <;> simp [ending?,p] at h
  cases i <;> simp [step,matchesFor,offers,p]

/-- First visible input the menu cannot dispatch or the audit would skip. -/
def problem? (actions : List A) (s : N × S) : Option (Problem A) :=
  match d.page s.1 with
  | .menu _ _ _ =>
    let rows := d.offers s
    if rows.isEmpty then some .empty else
      rows.findSome? fun r =>
        if (rows.filter fun q => decide (q.1 = r.1)).length != 1 then some (.duplicate r.1)
        else if r.1 ∈ actions then none else some (.unlisted r.1)
  | _ => none

def isMenu (n : N) : Bool :=
  match d.page n with
  | .menu .. => true
  | _ => false

theorem problem_none (actions : List A) (s : N × S) :
    d.problem? actions s = none ↔
      (d.isMenu s.1 → d.choices s ≠ []) ∧
      ∀ row ∈ d.choices s, (d.step s (.choose row.1)).isSome ∧ row.1 ∈ actions := by
  cases p : d.page s.1 with
  | line | ending => simp [problem?,isMenu,choices,offers,p]
  | menu =>
    simp only [problem?,isMenu,p,choices,List.forall_mem_map,choose_iff,
      List.filter_map,List.length_map]
    split
    · simp_all
    · simp [Function.comp_def] at *
      grind

theorem step_covered (actions : List A) (s : N × S) (ok : d.problem? actions s = none)
    (i : Input A) (c : Change (N × S) E) (hit : d.step s i = some c) :
    i ∈ Input.advance :: actions.map Input.choose := by
  cases i with
  | advance => simp
  | choose a =>
    have len := (d.choose_iff s a).mp (Option.isSome_iff_exists.mpr ⟨c,hit⟩)
    obtain ⟨row,m⟩ := List.exists_mem_of_ne_nil
      ((d.choices s).filter fun row => decide (row.1 = a)) (by intro e; simp [e] at len)
    obtain ⟨mem,eq⟩ := List.mem_filter.mp m
    have := ((d.problem_none actions s).mp ok).2 row mem
    simp at eq
    simp [← eq,this.2]

section Contextual
omit [DecidableEq A]
variable (start : N) (initial : S) (page : N → S → Page N S A P K R E)

private def bindReply (s : S) (r : Reply N S A K E) : Reply (N × S) Unit A K E :=
  match Effect.batch r.effects s with
  | some c => ⟨r.action,r.label,(r.target,c.state),[fun _ => some ⟨(),c.signals⟩]⟩
  | none => ⟨r.action,r.label,(r.target,s),[fun _ => none]⟩

/-- Read the current state to select a speaker, line, menu or ending.
Use the resulting script with the standard replay and audit functions.
The node stores the state after the last accepted reply. The extra state
is `Unit`. Hidden replies retain their label keys for translation. -/
def contextual : Script (N × S) Unit A P K R E where
  start := (start,initial)
  initial := ()
  page x := match page x.1 x.2 with
    | .line p k n => .line p k (n,x.2)
    | .menu p k rows => .menu p k (rows.map (bindReply x.2))
    | .ending p k r => .ending p k r

private def pack (c : Change (N × S) E) : Change ((N × S) × Unit) E :=
  ⟨(c.state,()),c.signals⟩

private def liftOffer (row : A × K × Change (N × S) E) :=
  (row.1,row.2.1,pack row.2.2)

private theorem bindReply_offer (s : S) (r : Reply N S A K E) :
    (bindReply s r).offer () = (r.offer s).map liftOffer := by
  unfold bindReply Reply.offer
  cases h : Effect.batch r.effects s <;> simp [Effect.batch,liftOffer,pack]

private theorem contextual_offers (n : N) (s : S) :
    (contextual start initial page).offers ((n,s),()) =
      (offers ⟨start,initial,fun t => page t s⟩ (n,s)).map liftOffer := by
  cases h : page n s <;> simp [offers,contextual,h,List.filterMap_map,List.map_filterMap,
    Function.comp_def,bindReply_offer]

theorem contextual_choices (n : N) (s : S) :
    (contextual start initial page).choices ((n,s),()) =
      (choices ⟨start,initial,fun t => page t s⟩ (n,s)) := by
  simp [choices,contextual_offers,Function.comp_def,liftOffer]

/-- Each step uses the page for the current state. It has the same
rejections, destination and signals as a static script for that state. -/
theorem contextual_step [DecidableEq A] (n : N) (s : S) (i : Input A) :
    (contextual start initial page).step ((n,s),()) i =
      (step ⟨start,initial,fun t => page t s⟩ (n,s) i).map
        (fun c => ⟨(c.state,()),c.signals⟩) := by
  cases i with
  | advance => cases h : page n s <;> simp [step,contextual,h]
  | choose a =>
    simp only [step,matchesFor,contextual_offers,List.filter_map]
    generalize (offers ⟨start,initial,fun t => page t s⟩ (n,s)) = xs
    have eq : ((fun r => decide (r.1 = a)) ∘ (liftOffer (K := K) (N := N) (S := S) (E := E))) =
        fun x => decide (x.1 = a) := rfl
    rw [eq]
    cases xs.filter (fun r => decide (r.1 = a)) with
    | nil => rfl
    | cons x tail => cases tail <;> rfl

end Contextual

end Script
end Gamelib.Dialogue
