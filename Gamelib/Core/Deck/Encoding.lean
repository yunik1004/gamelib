import Gamelib.Core.Deck.Replay
import Gamelib.Core.Grouping.Hashed

/-! Encode requests by looking up the earliest remaining occurrence of each card. -/

namespace Gamelib.Deck
variable {A : Type}

/-- Encode a requested order. With equal values, choose the first remaining copy.
Return none if any requested copy is unavailable. A long request uses a hash table of the original positions. -/
def ticketsFor [DecidableEq A] [Hashable A] (xs : List A) : List A → Option (List Nat)
  | [] => some []
  | x :: rest => do
    let i := xs.idxOf x
    if i < xs.length then
      return i :: (← ticketsFor (xs.eraseIdx i) rest)
    else none

theorem ticketsFor_sound [DecidableEq A] [Hashable A] {xs wanted : List A} {tickets : List Nat}
    (hit : ticketsFor xs wanted = some tickets) :
    ∃ d, deal xs tickets = some d ∧ d.drawn = wanted := by
  induction wanted generalizing xs tickets with
  | nil => simp [ticketsFor] at hit; subst tickets; exact ⟨⟨[],xs⟩,rfl,rfl⟩
  | cons x rest ih =>
    by_cases lt : xs.idxOf x < xs.length
    · cases next : ticketsFor (xs.eraseIdx (xs.idxOf x)) rest with
      | none => simp [ticketsFor,lt,next] at hit
      | some tail =>
        simp [ticketsFor,lt,next] at hit
        subst tickets
        obtain ⟨d,run,rfl⟩ := ih next
        exact ⟨⟨x::d.drawn,d.remaining⟩,by
          simp [deal,List.getElem?_eq_getElem lt,List.getElem_idxOf lt,run],rfl⟩
    · simp [ticketsFor,lt] at hit

theorem ticketsFor_deal [DecidableEq A] [Hashable A] {xs : List A} {tickets : List Nat} {d : Deal A}
    (distinct : xs.Nodup) (hit : deal xs tickets = some d) :
    ticketsFor xs d.drawn = some tickets := by
  induction tickets generalizing xs d with
  | nil => simp [deal] at hit; subst d; rfl
  | cons i rest ih =>
    cases h : xs[i]? with
    | none => simp [deal,h] at hit
    | some x =>
      cases eq : deal (xs.eraseIdx i) rest with
      | none => simp [deal,h,eq] at hit
      | some tail =>
        simp [deal,h,eq] at hit
        subst d
        obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
        simp [ticketsFor,distinct.idxOf_getElem i lt,lt,ih (distinct.eraseIdx i) eq]

/-- Position logs identify the exact tickets even when the cards carry no equality test. -/
theorem recover_tickets {xs : List A} {tickets : List Nat} {d : Deal (A × Nat)}
    (hit : deal xs.zipIdx tickets = some d) :
    ticketsFor (List.range xs.length) (d.drawn.map Prod.snd) = some tickets := by
  have replay := deal_map Prod.snd xs.zipIdx tickets
  rw [hit,List.zipIdx_map_snd,← List.range_eq_range'] at replay
  exact ticketsFor_deal List.nodup_range replay

/-- A requested sequence can be encoded exactly when the deck has enough
copies of every value. The order of the requests does not affect feasibility. -/
theorem ticketsFor_iff [DecidableEq A] [Hashable A] (xs wanted : List A) :
    (ticketsFor xs wanted).isSome ↔ ∀ x, wanted.count x ≤ xs.count x := by
  induction wanted generalizing xs with
  | nil => simp [ticketsFor]
  | cons x rest ih =>
    by_cases lt : xs.idxOf x < xs.length
    · have hit : xs[xs.idxOf x]? = some x :=
        List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩
      have counts (y : A) := (Internal.extract_perm hit).count_eq y
      have step : (ticketsFor xs (x :: rest)).isSome =
          (ticketsFor (xs.eraseIdx (xs.idxOf x)) rest).isSome := by
        cases h : ticketsFor (xs.eraseIdx (xs.idxOf x)) rest <;> simp [ticketsFor,lt,h]
      rw [step,ih]
      apply forall_congr'
      intro y
      rw [← counts y,List.count_cons,List.count_cons]
      omega
    · have miss : x ∉ xs := mt List.idxOf_lt_length_iff.mpr lt
      have bad : ¬ ∀ y, (x :: rest).count y ≤ xs.count y := by
        intro all
        have := all x
        simp [List.count_eq_zero_of_not_mem miss] at this
      simp [ticketsFor,lt,bad]

private def scan [DecidableEq A] (xs : List A) (acc : List Nat) : List A → Option (List Nat)
  | [] => some acc.reverse
  | x :: rest =>
    let i := xs.idxOf x
    if xs[i]?.isSome then scan (xs.eraseIdx i) (i :: acc) rest else none

private theorem scan_eq [DecidableEq A] [Hashable A] (xs : List A) (acc : List Nat) (wanted : List A) :
    scan xs acc wanted = (ticketsFor xs wanted).map (acc.reverse ++ ·) := by
  induction wanted generalizing xs acc with
  | nil => simp [scan,ticketsFor]
  | cons x rest ih =>
    by_cases lt : xs.idxOf x < xs.length
    · cases h : ticketsFor (xs.eraseIdx (xs.idxOf x)) rest <;>
        simp [scan,ticketsFor,lt,ih,h]
    · simp [scan,ticketsFor,lt]

/-- Choosing the first available copy never rules out a realizable draw order. -/
theorem ticketsFor_exists_iff [DecidableEq A] [Hashable A] (xs wanted : List A) :
    (ticketsFor xs wanted).isSome ↔
      ∃ ts d, deal xs ts = some d ∧ d.drawn = wanted := by
  constructor
  · intro ok
    obtain ⟨ts,h⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨ts,ticketsFor_sound h⟩
  · rintro ⟨ts,d,h,rfl⟩
    rw [ticketsFor_iff]
    intro x
    rw [← (deal_spec h).1.count_eq x,List.count_append]
    omega

section
variable [DecidableEq A]

namespace Encoding

private def positions : List (A × Nat) → A → List Nat
  | [], _ => []
  | p :: ps, x => if p.1 = x then p.2 :: positions ps x else positions ps x

private theorem missing (ps : List (A × Nat)) (x : A) :
    positions ps x = [] ↔ x ∉ ps.map Prod.fst := by
  induction ps with
  | nil => simp [positions]
  | cons p ps ih => by_cases h : p.1 = x <;> simp [positions,h,ih,Ne.symm]

private theorem occurs {ps : List (A × Nat)} {x : A} {n : Nat} {ns : List Nat}
    (h : positions ps x = n :: ns) : (x,n) ∈ ps := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    by_cases e : p.1 = x
    · simp [positions,e] at h
      rw [← e,← h.1]
      exact .head _
    · exact .tail _ (ih (by simpa [positions,e] using h))

private theorem first {ps : List (A × Nat)} {x : A} {n : Nat} {ns : List Nat}
    (sorted : ps.Pairwise (fun a b => a.2 < b.2)) (h : positions ps x = n :: ns) :
    let i := (ps.map Prod.fst).idxOf x
    ps.findIdx (fun p => decide (n ≤ p.2)) = i ∧ i < ps.length ∧
      ∀ y, positions (ps.eraseIdx i) y = if x = y then ns else positions ps y := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    by_cases e : p.1 = x
    · simp [positions,e] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [List.findIdx_cons,e]
      intro y
      by_cases eq : x = y <;> simp [positions,e,eq]
    · have tail : positions ps x = n :: ns := by simpa [positions,e] using h
      obtain ⟨before,rest⟩ := List.pairwise_cons.mp sorted
      have lt : p.2 < n := before (x,n) (occurs tail)
      obtain ⟨idx,bound,update⟩ := ih rest tail
      simp [List.findIdx_cons,List.idxOf_cons,e,Nat.not_le.mpr lt,idx,bound]
      intro y
      by_cases eq : x = y
      · subst y
        simp [positions,e,update]
      · simp [positions,update,eq]

variable [Hashable A]

private def build (ps : List (A × Nat)) : Std.HashMap A (List Nat) :=
  groupValuesByKey Prod.fst Prod.snd ps

private def Aligned (ps : List (A × Nat)) (m : Std.HashMap A (List Nat)) :=
  ∀ x, m.getD x [] = positions ps x

private theorem aligned (ps : List (A × Nat)) : Aligned ps (build ps) := by
  intro x
  rw [build,groupValuesByKey_snd]
  induction ps with
  | nil => rfl
  | cons p ps ih => by_cases e : p.1 = x <;> simp [positions,e,ih]

private def encode (deck : Index (A × Nat)) (m : Std.HashMap A (List Nat))
    (acc : List Nat) : List A → Option (List Nat)
  | [] => some acc.reverse
  | x :: rest => do
    let n :: ns := m.getD x [] | none
    let i := deck.partitionPoint (fun p => decide (n ≤ p.2))
    let (_,next) ← deck.draw? i
    encode next (m.insert x ns) (i :: acc) rest

private theorem encode_eq (deck : Index (A × Nat)) (m : Std.HashMap A (List Nat))
    (acc : List Nat) (wanted : List A)
    (sorted : deck.toList.Pairwise (fun a b => a.2 < b.2)) (ok : Aligned deck.toList m) :
    encode deck m acc wanted =
      (ticketsFor (deck.toList.map Prod.fst) wanted).map (acc.reverse ++ ·) := by
  induction wanted generalizing deck m acc with
  | nil => simp [encode,ticketsFor]
  | cons x rest ih =>
    let i := (deck.toList.map Prod.fst).idxOf x
    cases lookup : m.getD x [] with
    | nil =>
      have miss := (missing deck.toList x).mp ((ok x).symm.trans lookup)
      have fail := mt List.idxOf_lt_length_iff.mp miss
      simp only [encode,lookup,ticketsFor,ite_eq_right fail,Option.map_none]
    | cons n ns =>
      obtain ⟨idx,bound,update⟩ := first sorted ((ok x).symm.trans lookup)
      have point := deck.partitionPoint_eq (fun p => decide (n ≤ p.2))
        (sorted.imp (by intro a b lt; simp; omega))
      rw [idx] at point
      have lt : i < deck.size := by simpa using bound
      have pass : i < (deck.toList.map Prod.fst).length := by simpa using lt
      cases hit : deck.draw? i with
      | none => exact absurd lt (Nat.not_lt.mpr ((deck.draw?_none_iff _).mp hit))
      | some pair =>
        obtain ⟨v,next⟩ := pair
        have eq := (Index.draw?_result hit).2.1
        have ok' : Aligned next.toList (m.insert x ns) := by
          intro y
          rw [eq,Std.HashMap.getD_insert,ok y,update]
          simp
        have sorted' : next.toList.Pairwise (fun a b => a.2 < b.2) := by
          rw [eq]
          exact sorted.sublist (List.eraseIdx_sublist _ i)
        change deck.partitionPoint _ = i at point
        simp only [encode,lookup,point,hit,bind,Option.bind]
        rw [ih _ _ _ sorted' ok',eq,← eraseIdx_map,ticketsFor,ite_eq_left pass]
        cases ticketsFor ((deck.toList.map Prod.fst).eraseIdx i) rest <;> simp [i]

end Encoding

end

open Encoding in
private def ticketsFast [DecidableEq A] [Hashable A] (xs wanted : List A) : Option (List Nat) :=
  if wanted[8]?.isNone then scan xs [] wanted else
    let ps := xs.zipIdx
    encode (prepare ps) (build ps) [] wanted

open Encoding in
@[csimp] private theorem ticketsFor_fast : @ticketsFor = @ticketsFast := by
  funext A _ _ xs wanted
  unfold ticketsFast
  split
  · simpa using (scan_eq xs [] wanted).symm
  have sorted : xs.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
    apply List.pairwise_iff_getElem.mpr
    intros
    simp_all
  have eq := encode_eq (prepare xs.zipIdx) (build xs.zipIdx) [] wanted
    (by simpa using sorted) (by simpa using aligned xs.zipIdx)
  simpa [List.zipIdx_map_fst] using eq.symm

end Gamelib.Deck
