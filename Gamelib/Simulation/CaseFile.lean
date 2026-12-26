import Gamelib.Time.Agenda

/-! The truth of a case: who was where and when, what people say about it, and which of these claims cannot both be true.

Times are ticks of a unit that you choose, for example minutes. A `Stay` is an entry of the true timetable and also the content of a claim. -/

namespace Gamelib

/-- A person is in one place from one tick to another. -/
structure Stay (W P : Type) where
  who : W
  place : P
  from_ : Nat
  to : Nat
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- The true timetable of a case. `travel` gives the ticks on foot between two places, or `none` without a way.
`sees a b` means that a person in `a` sees the place `b`, and `hears a b` that the person hears it. -/
structure CaseFile (W P : Type) where
  night : List (Stay W P)
  travel : P → P → Option Nat := fun _ _ => some 0
  sees : P → P → Bool := fun _ _ => false
  hears : P → P → Bool := fun _ _ => false

namespace CaseFile
variable {K W P : Type} [DecidableEq W] [DecidableEq P] (c : CaseFile W P)

/-- A stay as an appointment that needs this person. An empty time gives `none`. -/
def visit? (s : Stay W P) : Option (Agenda.Visit W P) := (Window.ofBounds? s.from_ s.to).map fun slot => ⟨slot,s.place,[s.who]⟩

/-- One person has no time for both stays, with the way between them. Two stays of different people never clash. -/
def clash (a b : Stay W P) : Bool := match visit? a, visit? b with
  | some x, some y => !({travel := fun _ => c.travel} : Agenda W P).compatible (0,x) (1,y)
  | _, _ => false

/-- The two claims cannot both be true: one person is in two places, or the way between them takes too long. -/
def contradicts (a b : Stay W P) : Bool := a.place != b.place && c.clash a b

inductive Issue where
  /-- The stay with this number ends before it starts, or takes no time. -/
  | empty (stay : Nat)
  /-- One person has no time for both stays. -/
  | clash (first second : Nat)
  deriving Repr, DecidableEq

/-- Faults of the timetable. Numbers count from zero. -/
def issues : List Issue :=
  (c.night.zipIdx.filterMap fun (s,i) => if s.from_ < s.to then none else some (.empty i)) ++
  c.night.zipIdx.flatMap fun (a,i) => c.night.zipIdx.filterMap fun (b,j) => if i < j && c.clash a b then some (.clash i j) else none

/-- Times without a stay that are longer than the way between the two stays, with the number of spare ticks. A person in such
a gap has no alibi and no place, so a careful reader asks about it. -/
def gaps (slack : Nat := 0) : List (W × Nat × Nat × Nat) :=
  (c.night.map (·.who)).eraseDups.flatMap fun w =>
    let own := (c.night.filter (·.who = w)).mergeSort fun a b => a.from_ ≤ b.from_
    (own.zip own.tail).filterMap fun (a,b) =>
      let spare := b.from_ - a.to - (c.travel a.place b.place).getD 0
      if slack < spare then some (w,a.to,b.from_,spare) else none

/-- The timetable holds the whole time of the claim. -/
def holds (a : Stay W P) : Bool :=
  c.night.any fun s => s.who = a.who && s.place = a.place && s.from_ ≤ a.from_ && a.to ≤ s.to

/-- The ticks that a person spends in a place during a time. -/
def spent (who : W) (place : P) (from_ to : Nat) : Nat :=
  ((c.night.filter fun s => s.who = who && s.place = place).map fun s => min s.to to - max s.from_ from_).sum

/-! ## Statements -/

/-- How a claim relates to the truth. Give the secret that a lie hides, or the reason of a mistake. -/
inductive Kind where
  | truth
  | lie (hides : String)
  | mistake (why : String)
  deriving Repr, DecidableEq

/-- How the speaker knows the claim. With `told` another person says it to the speaker at this tick, in the same place. -/
inductive Source (W : Type) where
  | own
  | saw
  | heard
  | told (by_ : W) (at_ : Nat)
  deriving Repr, DecidableEq

structure Statement (K W P : Type) where
  key : K
  speaker : W
  claim : Stay W P
  kind : Kind := .truth
  source : Source W := .own
  deriving Repr, Inhabited

inductive Fault where
  /-- The statement is marked as true, and the timetable says something else. -/
  | notTrue
  /-- The statement is marked as a lie or a mistake, and it is true. -/
  | notFalse
  /-- A lie without a secret or a mistake without a reason. -/
  | noReason
  /-- The speaker was not where one can see, hear or learn this. The check does not apply to lies. -/
  | notKnown
  deriving Repr, DecidableEq

/-- The speaker stands in the place or in a place that perceives it, for the whole time of the claim. -/
def perceives (sense : P → P → Bool) (who : W) (a : Stay W P) : Bool :=
  let from_ := a.place :: ((c.night.map (·.place)).eraseDups.filter fun p => p ≠ a.place && sense p a.place)
  a.to - a.from_ ≤ (from_.map fun p => c.spent who p a.from_ a.to).sum

/-- Other people who are in the place of a stay, or in a place that sees or hears it, during a part of its time, with these ticks. Ask this about the deed: each of these people
is a witness that the story must explain. Give the stay itself and not only the time that the deed needs. -/
def onlookers (a : Stay W P) : List (W × Nat) :=
  (c.night.map (·.who)).eraseDups.filterMap fun w =>
    let near := a.place :: ((c.night.map (·.place)).eraseDups.filter fun p => p ≠ a.place && (c.sees p a.place || c.hears p a.place))
    let n := (near.map fun p => c.spent w p a.from_ a.to).sum
    if w = a.who || n = 0 then none else some (w,n)

/-- The speaker can have the knowledge in this way. For `told` both people are in one place at that tick, and it is not before the
claim starts. The check does not ask how the other person knew it. -/
def knows (speaker : W) (a : Stay W P) : Source W → Bool
  | .own => speaker = a.who
  | .saw => c.perceives c.sees speaker a
  | .heard => c.perceives c.hears speaker a
  | .told by_ at_ => by_ ≠ speaker && a.from_ ≤ at_ && c.night.any fun s => s.who = speaker && s.from_ ≤ at_ && at_ ≤ s.to &&
      c.night.any fun t => t.who = by_ && t.place = s.place && t.from_ ≤ at_ && at_ ≤ t.to

def faults (s : Statement K W P) : List Fault :=
  let true_ := c.holds s.claim
  let known := if c.knows s.speaker s.claim s.source then [] else [Fault.notKnown]
  match s.kind with
  | .truth => (if true_ then [] else [.notTrue]) ++ known
  | .lie hides => (if true_ then [.notFalse] else []) ++ if hides.isEmpty then [.noReason] else []
  | .mistake why => (if true_ then [.notFalse] else []) ++ (if why.isEmpty then [.noReason] else []) ++ known

/-- The keys and faults of all statements that have one. -/
def statementFaults (l : List (Statement K W P)) : List (K × List Fault) :=
  l.filterMap fun s => let f := c.faults s; if f.isEmpty then none else some (s.key,f)

/-! ## Contradictions that the player can use -/

/-- Each false statement with each true claim that contradicts it. `traces` are things that prove where somebody was. -/
def exposes (statements : List (Statement K W P)) (traces : List (K × Stay W P)) : List (K × K) :=
  let claims := traces ++ statements.map fun s => (s.key,s.claim)
  statements.flatMap fun s => if c.holds s.claim then [] else
    claims.filterMap fun (k,a) => if c.holds a && c.contradicts s.claim a then some (s.key,k) else none

/-- Pairs of false statements that contradict each other. One of them must be false, but neither shows the truth. -/
def tangles (statements : List (Statement K W P)) : List (K × K) :=
  let l := (statements.filter fun s => !c.holds s.claim).zipIdx
  l.flatMap fun (a,i) => l.filterMap fun (b,j) => if i < j && c.contradicts a.claim b.claim then some (a.key,b.key) else none

inductive PairFault (K : Type) where
  /-- The game accepts a pair that proves nothing. -/
  | wrong (statement other : K)
  /-- The player is right, and the game refuses the pair. -/
  | refused (statement other : K)
  deriving Repr, DecidableEq

/-- Compare the pairs that the game accepts with the pairs that expose a false statement. Remove the entries of `tangles` that the game
accepts on purpose before you call this. -/
def pairFaults [DecidableEq K] (statements : List (Statement K W P)) (traces : List (K × Stay W P)) (accepted : List (K × K)) : List (PairFault K) :=
  let real := c.exposes statements traces
  (accepted.filter (!real.contains ·)).map (fun p => .wrong p.1 p.2) ++ (real.filter (!accepted.contains ·)).map fun p => .refused p.1 p.2

/-- False statements that no true claim contradicts. The player can only believe them or guess. -/
def unexposed [DecidableEq K] (statements : List (Statement K W P)) (traces : List (K × Stay W P)) : List K :=
  let real := c.exposes statements traces
  (statements.filter fun s => !c.holds s.claim && !real.any (·.1 = s.key)).map (·.key)

/-! ## Means, motive and opportunity -/

/-- The deed needs `need` ticks without a break in this place, between two ticks. -/
structure Deed (P : Type) where
  place : P
  from_ : Nat
  to : Nat
  need : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Some time for the deed agrees with all that is known about the person. If it is false, the known stays are an alibi. -/
def chance (known : List (Stay W P)) (d : Deed P) (who : W) : Bool :=
  (List.range (d.to + 1 - d.from_)).any fun k =>
    let s : Stay W P := ⟨who,d.place,d.from_+k,d.from_+k+d.need⟩
    s.to ≤ d.to && known.all fun a => !c.contradicts a s

/-- The person really had the time: one stay of the timetable covers it. -/
def present (d : Deed P) (who : W) : Bool :=
  c.night.any fun s => s.who = who && s.place = d.place && max s.from_ d.from_ + d.need ≤ min s.to d.to

/-- The clues that show the means and the motive of a person. -/
structure Suspect (K W : Type) where
  who : W
  means : List K
  motive : List K
  deriving Repr, Inhabited

/-- Suspects with means, motive and a real opportunity. A fair case has exactly one, the culprit. -/
def doers (l : List (Suspect K W)) (d : Deed P) : List W :=
  (l.filter fun s => !s.means.isEmpty && !s.motive.isEmpty && c.present d s.who).map (·.who)

/-! ## Proofs -/

variable {c}

omit [DecidableEq W] [DecidableEq P] in
private theorem visit_some {s : Stay W P} (h : s.from_ < s.to) : visit? s = some ⟨⟨s.from_,s.to,h⟩,s.place,[s.who]⟩ := by
  simp [visit?,Window.ofBounds?,h]

omit [DecidableEq W] [DecidableEq P] in
private theorem visit_none {s : Stay W P} (h : ¬s.from_ < s.to) : visit? s = none := by simp [visit?,Window.ofBounds?,h]

omit [DecidableEq P] in
theorem clash_iff (a b : Stay W P) : c.clash a b = true ↔ a.from_ < a.to ∧ b.from_ < b.to ∧ a.who = b.who ∧
    (∀ n, c.travel a.place b.place = some n → b.from_ < a.to + n) ∧ ∀ n, c.travel b.place a.place = some n → a.from_ < b.to + n := by
  by_cases ha : a.from_ < a.to
  · by_cases hb : b.from_ < b.to
    · have := Agenda.compatible_iff ({travel := fun _ => c.travel} : Agenda W P) (0,(⟨⟨a.from_,a.to,ha⟩,a.place,[a.who]⟩ : Agenda.Visit W P))
        (1,⟨⟨b.from_,b.to,hb⟩,b.place,[b.who]⟩)
      simp only [clash,visit_some ha,visit_some hb,Bool.not_eq_true']
      rw [← Bool.not_eq_true,this]
      simp only [ha,hb,true_and,List.mem_singleton,forall_eq,Agenda.fits,Option.any_eq_true,decide_eq_true_eq]
      constructor
      · intro h
        by_cases who : a.who = b.who
        · refine ⟨who,fun n e => ?_,fun n e => ?_⟩
          · apply Nat.lt_of_not_le; intro le; exact h ⟨by decide,fun _ => .inl ⟨n,e,le⟩⟩
          · apply Nat.lt_of_not_le; intro le; exact h ⟨by decide,fun _ => .inr ⟨n,e,le⟩⟩
        · exact absurd ⟨by decide,fun e => absurd e who⟩ h
      · rintro ⟨who,one,two⟩ ⟨_,h⟩
        rcases h who with ⟨n,e,le⟩ | ⟨n,e,le⟩
        · have := one n e; omega
        · have := two n e; omega
    · simp [clash,visit_none hb,hb]
  · simp [clash,visit_none ha,ha]

omit [DecidableEq P] in
theorem clash_comm (a b : Stay W P) : c.clash a b = c.clash b a := by
  rw [Bool.eq_iff_iff,clash_iff,clash_iff]
  exact ⟨fun ⟨a,b,w,x,y⟩ => ⟨b,a,w.symm,y,x⟩,fun ⟨a,b,w,x,y⟩ => ⟨b,a,w.symm,y,x⟩⟩

private theorem holds_iff {a : Stay W P} :
    c.holds a = true ↔ ∃ s ∈ c.night, s.who = a.who ∧ s.place = a.place ∧ s.from_ ≤ a.from_ ∧ a.to ≤ s.to := by
  simp [holds,and_assoc]

/-- In a timetable without faults two true claims never contradict each other. So in each contradiction at least one claim is false. -/
theorem holds_agree (ok : c.issues = []) {a b : Stay W P} (one : c.holds a = true) (two : c.holds b = true) :
    c.contradicts a b = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [contradicts,Bool.and_eq_true,bne_iff_ne,ne_eq] at bad
  obtain ⟨apart,bad⟩ := bad
  obtain ⟨ha,hb,who,go,back⟩ := (clash_iff a b).mp bad
  obtain ⟨s,hs,sw,sp,s1,s2⟩ := holds_iff.mp one
  obtain ⟨t,ht,tw,tp,t1,t2⟩ := holds_iff.mp two
  have wide : c.clash s t = true := (clash_iff s t).mpr ⟨by omega,by omega,by rw [sw,tw,who],
    fun n e => by have := go n (by rw [← sp,← tp]; exact e); omega,fun n e => by have := back n (by rw [← sp,← tp]; exact e); omega⟩
  obtain ⟨i,hi,ei⟩ := List.getElem_of_mem hs
  obtain ⟨j,hj,ej⟩ := List.getElem_of_mem ht
  have none (x y : Stay W P) (i j : Nat) (hx : (x,i) ∈ c.night.zipIdx) (hy : (y,j) ∈ c.night.zipIdx) (lt : i < j) : c.clash x y = false := by
    have := (List.append_eq_nil_iff.mp ok).2
    rw [List.flatMap_eq_nil_iff] at this
    have := List.filterMap_eq_nil_iff.mp (this _ hx) _ hy
    simpa [lt] using this
  have at_ (x : Stay W P) (i : Nat) (h : i < c.night.length) (e : c.night[i] = x) : (x,i) ∈ c.night.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem h,e])
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · rw [none s t i j (at_ s i hi ei) (at_ t j hj ej) lt] at wide; cases wide
  · exact apart (by rw [← sp,← tp,← ei,← ej])
  · rw [clash_comm,none t s j i (at_ t j hj ej) (at_ s i hi ei) lt] at wide; cases wide

/-- True evidence never gives a false alibi: whoever really had the time keeps the chance. -/
theorem chance_of_present (ok : c.issues = []) {known : List (Stay W P)} (true_ : ∀ a ∈ known, c.holds a = true) {d : Deed P} {who : W}
    (there : c.present d who = true) : c.chance known d who = true := by
  simp only [present,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at there
  obtain ⟨s,mem,⟨rfl,place⟩,long⟩ := there
  simp only [chance,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true']
  refine ⟨max s.from_ d.from_ - d.from_,by omega,by omega,fun a ha => holds_agree ok (true_ a ha) ?_⟩
  exact holds_iff.mpr ⟨s,mem,rfl,place,by simp only; omega,by simp only; omega⟩

end CaseFile
end Gamelib
