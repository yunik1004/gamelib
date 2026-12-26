import Gamelib.Verification.Orbit.Basic

/-! Find the first repeated state of a game that runs by itself, with only two states in memory. `Orbit.scan` stores and hashes each state. For large states, such as a factory with many belts, that is slow.
`Orbit.firstRepeat?` needs a few more steps, compares only, and gives the same answer. -/

namespace Gamelib.Orbit
variable {S R : Type} (next : S → Except R S) (start : S)

/-- Two equal states have equal futures. -/
private theorem shift {a b : Nat} (h : after next start a = after next start b) (n : Nat) : after next start (a+n) = after next start (b+n) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [← Nat.add_assoc,← Nat.add_assoc,after,after,ih]
private theorem many {a d : Nat} (h : after next start (a+d) = after next start a) (j : Nat) : after next start (a+d*j) = after next start a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,show a+(d*j+d) = a+d+d*j by omega,shift next start h,ih]
/-- `gap` is the first return to a marked state, and `first` is the first state that comes back after `gap` steps. Then all states before `first+gap` are different. -/
private theorem distinct_of {mark gap first : Nat} (pos : 0 < gap) (back : after next start (mark+gap) = after next start mark)
    (least : ∀ k, 0 < k → k < gap → after next start (mark+k) ≠ after next start mark)
    (early : ∀ i < first, after next start (i+gap) ≠ after next start i) {a b : Nat} (lt : a < b) (hb : b < first+gap) : after next start a ≠ after next start b := by
  intro same
  obtain ⟨d,rfl⟩ := Nat.le.dest (Nat.le_of_lt lt)
  have hd : 0 < d := by omega
  have late : first ≤ a := Nat.le_of_not_lt fun small => early a small <| by
    have big : mark ≤ a+d*mark := Nat.le_trans (Nat.le_mul_of_pos_left mark hd) (Nat.le_add_left ..)
    obtain ⟨n,hn⟩ := Nat.le.dest big
    have far := many next start same.symm mark
    rw [← shift next start far gap,← hn,show mark+n+gap = mark+gap+n by omega,shift next start back,hn,far]
  have big : a ≤ mark+gap*a := Nat.le_trans (Nat.le_mul_of_pos_left a pos) (Nat.le_add_left ..)
  obtain ⟨n,hn⟩ := Nat.le.dest big
  have far := many next start back a
  refine least d hd (by omega) ?_
  rw [← shift next start far d,← hn,show a+n+d = a+d+n by omega,← shift next start same,hn,far]

variable [DecidableEq S]

/-- Walk on and compare with one marked state. The mark moves after 1, 2, 4 and so on steps. `t` is the time of `s`, and the mark is `since` steps old. The answer is the time of the mark and the first return to it. -/
private def hunt (mark s : S) (t since span : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | n+1 => match next s with
    | .error _ => none
    | .ok u => if u = mark then some (t-since,since+1) else if since+1 = span then hunt u u (t+1) 0 (2*span) n else hunt mark u (t+1) (since+1) span n
private theorem hunt_spec {mark s : S} {t since span fuel m gap : Nat} (le : since ≤ t) (hm : after next start (t-since) = .ok mark) (hs : after next start t = .ok s)
    (new : ∀ k, 0 < k → k ≤ since → after next start (t-since+k) ≠ .ok mark) (h : hunt next mark s t since span fuel = some (m,gap)) :
    0 < gap ∧ after next start (m+gap) = after next start m ∧ ∀ k, 0 < k → k < gap → after next start (m+k) ≠ after next start m := by
  induction fuel generalizing mark s t since span with
  | zero => cases h
  | succ n ih =>
    rw [hunt] at h
    split at h
    · cases h
    rename_i u hu
    have here : after next start (t+1) = .ok u := by rw [after,hs]; exact hu
    split at h
    · rename_i eq
      cases h; subst eq
      refine ⟨by omega,by rw [hm,show t-since+(since+1) = t+1 by omega,here],fun k a b => by rw [hm]; exact new k a (by omega)⟩
    rename_i ne
    split at h
    · exact ih (by omega) (by simpa using here) here (fun k a b => by omega) h
    · refine ih (by omega) (by rwa [show t+1-(since+1) = t-since by omega]) here (fun k a b => ?_) h
      rw [show t+1-(since+1) = t-since by omega]
      by_cases e : k = since+1
      · subst e; rw [show t-since+(since+1) = t+1 by omega,here]; exact fun e => ne (by injection e)
      · exact new k a (by omega)

/-- Some steps in a row. -/
private def go (s : S) : Nat → Option S | 0 => some s | n+1 => match next s with | .ok u => go u n | .error _ => none
omit [DecidableEq S] in
private theorem go_spec {s u : S} {t n : Nat} (hs : after next start t = .ok s) (h : go next s n = some u) : after next start (t+n) = .ok u := by
  induction n generalizing s t with
  | zero => cases h; exact hs
  | succ n ih =>
    rw [go] at h; split at h
    · rename_i v hv; rw [show t+(n+1) = t+1+n by omega]; exact ih (by rw [after,hs]; exact hv) h
    · cases h
/-- Two walkers with a fixed distance meet at the first state that comes back. -/
private def meet (a b : S) (t : Nat) : Nat → Option (Nat × S)
  | 0 => none
  | n+1 => if a = b then some (t,a) else match next a,next b with | .ok a,.ok b => meet a b (t+1) n | _,_ => none
private theorem meet_spec {a b s : S} {t gap fuel first : Nat} (ha : after next start t = .ok a) (hb : after next start (t+gap) = .ok b)
    (new : ∀ i < t, after next start (i+gap) ≠ after next start i) (h : meet next a b t fuel = some (first,s)) :
    after next start first = .ok s ∧ after next start (first+gap) = .ok s ∧ ∀ i < first, after next start (i+gap) ≠ after next start i := by
  induction fuel generalizing a b t with
  | zero => cases h
  | succ n ih =>
    rw [meet] at h
    split at h
    · rename_i eq; cases h; subst eq; exact ⟨ha,hb,new⟩
    rename_i ne
    split at h
    · rename_i x y hx hy
      refine ih (by rw [after,ha]; exact hx) (by rw [show t+1+gap = t+gap+1 by omega,after,hb]; exact hy) (fun i hi => ?_) h
      by_cases e : i = t
      · subst e; rw [ha,hb]; exact fun e => ne (by injection e with e; exact e.symm)
      · exact new i (by omega)
    · cases h

/-- The first repeated state: the tick `i` of its first visit, the tick `j` of its second one, and the state. The game then repeats these `j-i` ticks for ever. `none` means that the game stops or that `limit` steps
show no repeat, and it proves nothing about the time after them. The search can need up to about three times the tick `j`. -/
def firstRepeat? (limit : Nat) : Option (Nat × Nat × S) := do
  let (mark,gap) ← hunt next start start 0 0 1 limit
  let ahead ← go next start gap
  let (first,s) ← meet next start ahead 0 (mark+1)
  return (first,first+gap,s)

/-- The answer meets the specification of `scan`: both visits are real, and no state before the second visit comes twice. -/
theorem firstRepeat?_spec {limit i j : Nat} {s : S} (h : firstRepeat? next start limit = some (i,j,s)) : Spec next start j (.cycle i j s) := by
  simp only [firstRepeat?,bind,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨mark,gap,h1,ahead,h2,first,s',h3,h4⟩ := h
  cases h4
  obtain ⟨pos,back,least⟩ := hunt_spec next start (Nat.le_refl 0) rfl rfl (fun k a b => by omega) h1
  have hb : after next start (0+gap) = .ok ahead := go_spec next start rfl h2
  obtain ⟨p,q,early⟩ := meet_spec next start rfl hb (fun i hi => by omega) h3
  refine ⟨by omega,Nat.le_refl _,p,q,fun a b ha hb s hs ht => ?_⟩
  rcases Nat.lt_trichotomy a b with lt | eq | lt
  · exact absurd (hs.trans ht.symm) (distinct_of next start pos back least early lt hb)
  · exact eq
  · exact absurd (ht.trans hs.symm) (distinct_of next start pos back least early lt ha)

/-- `firstRepeat?` and `scan` agree. So all theorems about a cycle of `scan`, such as `periodic` and `forever`, hold for this answer too. -/
theorem firstRepeat?_scan [Hashable S] {limit i j : Nat} {s : S} (h : firstRepeat? next start limit = some (i,j,s)) : scan next start j = .cycle i j s := by
  obtain ⟨lt,_,hi,hj,new⟩ := firstRepeat?_spec next start h
  have spec := scan_spec next start j
  cases res : scan next start j with
  | stopped a t e =>
    rw [res] at spec
    have := after_error next start (n := a+1) (e := e) (by rw [after,spec.2.1]; exact spec.2.2.1) j (by have := spec.1; omega)
    rw [hj] at this; cases this
  | cutoff t =>
    rw [res] at spec
    exact absurd (spec.2 i j (by omega) (by omega) s hi hj) (by omega)
  | cycle a b t =>
    rw [res] at spec
    obtain ⟨lt',le,ha,hb,new'⟩ := spec
    have eb : b = j := by
      rcases Nat.lt_or_ge b j with small | _
      · exact absurd (new a b (by omega) small t ha hb) (by omega)
      · omega
    subst eb
    have st : t = s := by have := hb.symm.trans hj; injection this
    subst st
    have := new a i (by omega) lt t ha hi
    subst this; rfl

/-- After the first visit the game repeats itself for ever. -/
theorem firstRepeat?_periodic {limit i j : Nat} {s : S} (h : firstRepeat? next start limit = some (i,j,s)) (n : Nat) : after next start (i+n) = after next start (j+n) :=
  shift next start (((firstRepeat?_spec next start h).2.2.1).trans (firstRepeat?_spec next start h).2.2.2.1.symm) n
end Gamelib.Orbit
