import Gamelib.Space.AreaMap.Roam.Tour
import Gamelib.Verification.Recovery.FromState

/-! Decide goals and dead ends of an open map without a search through every order of pickups.

`AreaMap.walkthrough` and `AreaMap.softlock` visit each set of facts, so ten more free things make a
search a thousand times longer. If the player can walk back through each door, most facts never close
anything. The search here takes such facts at once and branches only at real choices. The theorems prove
that the answers agree with the full search. -/

namespace Gamelib
namespace AreaMap
variable {P F : Type} [DecidableEq P] [DecidableEq F] (m : AreaMap P F)

/-! A `Walk` holds places and sets of facts, not lists. -/

private inductive Walk : P × (F → Prop) → P × (F → Prop) → Prop where
  | refl (s : P × (F → Prop)) : Walk s s
  | door {s : P × (F → Prop)} {H : F → Prop} (d : Door P F) (mem : d ∈ m.doors) (needs : ∀ f ∈ d.needs, H f)
      (without : ∀ f ∈ d.without, ¬H f) : Walk s (d.src,H) → Walk s (d.dst,fun f => H f ∨ f ∈ d.sets)
  | take {s : P × (F → Prop)} {H : F → Prop} (x : Find P F) (mem : x ∈ m.finds) (needs : ∀ f ∈ x.needs, H f)
      (without : ∀ f ∈ x.without, ¬H f) : Walk s (x.place,H) → Walk s (x.place,fun f => H f ∨ f = x.grants)

variable {m}
omit [DecidableEq P] [DecidableEq F]

private theorem Walk.trans {a b c : P × (F → Prop)} (one : Walk m a b) (two : Walk m b c) : Walk m a c := by
  induction two with
  | refl => exact one
  | door d mem needs without _ ih => exact .door d mem needs without ih
  | take x mem needs without _ ih => exact .take x mem needs without ih

private theorem Walk.keeps {a b : P × (F → Prop)} (w : Walk m a b) : ∀ f, a.2 f → b.2 f := by
  induction w with
  | refl => exact fun _ h => h
  | door _ _ _ _ _ ih => exact fun f h => .inl (ih f h)
  | take _ _ _ _ _ ih => exact fun f h => .inl (ih f h)

private theorem union_eq {A B : F → Prop} (sub : ∀ f, B f → A f) : (fun f => A f ∨ B f) = A :=
  funext fun f => propext ⟨fun h => h.elim id (sub f),.inl⟩

variable [DecidableEq P] [DecidableEq F]

private def has (s : Spot P F) : P × (F → Prop) := (s.place,fun f => f ∈ s.held)

private theorem walk_of_step {s t : Spot P F} {a : Act P F} (h : m.step s a = some t) : Walk m (has s) (has t) := by
  have door {d : Door P F} (mem : d ∈ m.doors) (src : d.src = s.place) (ok : Allowed d.needs d.without s.held)
      (eq : (⟨d.dst,m.gain s.held d.sets⟩ : Spot P F) = t) : Walk m (has s) (has t) := by
    subst eq
    have w : Walk m (has s) (d.src,fun f => f ∈ s.held) := by rw [src]; exact .refl _
    have := w.door d mem ok.1 ok.2
    rwa [show (fun f => f ∈ s.held ∨ f ∈ d.sets) = fun f => f ∈ m.gain s.held d.sets from
      funext fun f => propext (Tour.mem_gain (Tour.sets_known mem)).symm] at this
  cases a with
  | go dst =>
    simp only [step,Option.map_eq_some_iff] at h
    obtain ⟨d,found,eq⟩ := h
    have ok := List.find?_some found
    simp only [decide_eq_true_eq] at ok
    exact door (List.mem_of_find?_eq_some found) ok.1 ok.2.2 (by rw [ok.2.1]; exact eq)
  | take f =>
    simp only [step] at h
    split at h
    · rename_i ok
      obtain ⟨_,x,mem,here,rfl,able⟩ := ok
      cases h
      have w : Walk m (has s) (x.place,fun f => f ∈ s.held) := by rw [here]; exact .refl _
      have := w.take x mem able.1 able.2
      rw [here,show (fun f => f ∈ s.held ∨ f = x.grants) = fun f => f ∈ m.gain s.held [x.grants] from
        funext fun f => propext (by rw [Tour.mem_gain (Tour.grant_known mem),List.mem_singleton])] at this
      exact this
    · cases h
  | via i =>
    simp only [step,Option.bind_eq_some_iff] at h
    obtain ⟨d,hit,h⟩ := h
    split at h
    · rename_i ok
      exact door (List.mem_of_getElem? hit) ok.2.1 ok.2.2 (by simpa using h)
    · cases h

private theorem walk_of_reachable {start : P} {held : List F} {s t : Spot P F}
    (h : (m.system start held).ReachableFrom s t) : Walk m (has s) (has t) := by
  induction h with
  | start => exact .refl _
  | next _ step ih =>
    simp only [system,Option.map_eq_some_iff] at step
    obtain ⟨u,ok,rfl⟩ := step
    exact ih.trans (walk_of_step ok)

private theorem reachable_of_walk {start : P} {held : List F} {s : Spot P F} {b : P × (F → Prop)}
    (w : Walk m (has s) b) : ∃ t, (m.system start held).ReachableFrom s t ∧ has t = b := by
  generalize hs : has s = a at w
  induction w with
  | refl => exact ⟨s,.start,hs⟩
  | @door H d mem needs without _ ih =>
    obtain ⟨t,reached,eq⟩ := ih
    have place : t.place = d.src := congrArg Prod.fst eq
    have facts : (fun f => f ∈ t.held) = H := congrArg Prod.snd eq
    subst facts
    obtain ⟨i,lt,hit⟩ := List.getElem_of_mem mem
    obtain ⟨a,_,ok⟩ := m.door_covered (s := t) (i := i) (d := d) (by rw [List.getElem?_eq_getElem lt,hit]) place.symm ⟨needs,without⟩
    refine ⟨⟨d.dst,m.gain t.held d.sets⟩,reached.step (a := a) (events := []) (by simp [system,ok]),?_⟩
    exact Prod.ext rfl (funext fun f => propext (Tour.mem_gain (Tour.sets_known mem)))
  | @take H x mem needs without _ ih =>
    obtain ⟨t,reached,eq⟩ := ih
    have place : t.place = x.place := congrArg Prod.fst eq
    have facts : (fun f => f ∈ t.held) = H := congrArg Prod.snd eq
    subst facts
    by_cases known : x.grants ∈ t.held
    · refine ⟨t,reached,Prod.ext place ?_⟩
      exact (union_eq (B := fun f => f = x.grants) fun f h => h ▸ known).symm
    · have ok : m.step t (.take x.grants) = some ⟨t.place,m.gain t.held [x.grants]⟩ := by
        simp only [step]
        exact ite_eq_left ⟨known,x,mem,place.symm,rfl,needs,without⟩
      refine ⟨⟨t.place,m.gain t.held [x.grants]⟩,reached.step (a := .take x.grants) (events := []) (by simp [system,ok]),?_⟩
      exact Prod.ext place (funext fun f => propext (by
        show f ∈ m.gain t.held [x.grants] ↔ _
        rw [Tour.mem_gain (Tour.grant_known mem),List.mem_singleton]))

omit [DecidableEq P] in
private theorem final_choice {f : F} (h : f ∈ m.final) : f ∈ m.choices := by
  simp only [final,List.mem_filter,List.mem_eraseDups,List.mem_flatMap] at h
  obtain ⟨⟨x,mem,h⟩,_⟩ := h
  simp only [choices,List.mem_eraseDups,List.mem_flatMap,List.mem_append]
  exact ⟨x,mem,.inl h⟩

omit [DecidableEq P] in
private theorem without_choice {x : Find P F} (mem : x ∈ m.finds) {f : F} (h : f ∈ x.without) : f ∈ m.choices := by
  simp only [choices,List.mem_eraseDups,List.mem_flatMap,List.mem_append]
  exact ⟨x,mem,.inl h⟩

omit [DecidableEq P] in
private theorem free_without {x : Find P F} (mem : x ∈ m.finds) (free : x.grants ∉ m.choices) :
    ∀ f ∈ x.without, f ∈ m.final := by
  apply Classical.byContradiction
  intro no
  apply free
  simp only [choices,List.mem_eraseDups,List.mem_flatMap,List.mem_append]
  refine ⟨x,mem,.inr ?_⟩
  rw [ite_eq_right (by simpa using no)]
  exact List.mem_cons_self

omit [DecidableEq P] in
private theorem final_without {x : Find P F} (mem : x ∈ m.finds) {f : F} (h : f ∈ m.final) : f ∈ x.without := by
  simp only [final,List.mem_filter,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  exact h.2 x mem

private structure Back (m : AreaMap P F) (d : Door P F) : Prop where
  open_ : d.without = []
  free : ∀ f ∈ d.sets, f ∉ m.choices
  back : ∃ e ∈ m.doors, e.src = d.dst ∧ e.dst = d.src ∧ e.without = [] ∧ ∀ f, f ∈ e.needs ∨ f ∈ e.sets → f ∈ d.needs ∨ f ∈ d.sets

private theorem back_of_roams (h : m.roams = true) {d : Door P F} (mem : d ∈ m.doors) : Back m d := by
  simp only [roams,List.all_eq_true] at h
  have one := h d mem
  simp only [Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,List.any_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not,List.mem_append] at one
  obtain ⟨⟨a,b⟩,e,he,⟨s,t⟩,sub⟩ := one
  have two := h e he
  simp only [Bool.and_eq_true,List.isEmpty_iff] at two
  exact ⟨a,b,e,he,s,t,two.1.1,sub⟩

omit [DecidableEq P] in
/-- With the facts of a door the player crosses it in both directions and gains nothing new. -/
private theorem cross {d : Door P F} (mem : d ∈ m.doors) (b : Back m d) {H : F → Prop} (needs : ∀ f ∈ d.needs, H f)
    (sets : ∀ f ∈ d.sets, H f) : Walk m (d.src,H) (d.dst,H) ∧ Walk m (d.dst,H) (d.src,H) := by
  obtain ⟨e,he,src,dst,open_,sub⟩ := b.back
  have sub' : ∀ f, f ∈ e.needs ∨ f ∈ e.sets → H f := fun f h => (sub f h).elim (needs f) (sets f)
  constructor
  · have := (Walk.refl (m := m) (d.src,H)).door d mem needs (by simp [b.open_])
    rwa [union_eq sets] at this
  · have := (Walk.refl (m := m) (e.src,H)).door e he (fun f h => sub' f (.inl h)) (by simp [open_])
    rwa [union_eq fun f h => sub' f (.inr h),src,dst] at this

/-- The player walks freely between the start and each open room. -/
private def Free (m : AreaMap P F) (start : P) (t : Tour P F) : Prop :=
  ∀ q ∈ t.rooms, ∀ H : F → Prop, (∀ f ∈ t.held, H f) → Walk m (start,H) (q,H) ∧ Walk m (q,H) (start,H)

variable (ok : m.roams = true) {start : P}
include ok

private theorem free_next {t u : Tour P F} (free : Free m start t) (h : t.next? m m.choices = some u) : Free m start u := by
  rcases Tour.next_cases h with ⟨d,mem,src,needs,_,rooms,held⟩ | ⟨x,_,_,_,_,_,rooms,held⟩
  · intro q hq H sub
    have base : ∀ f ∈ t.held, H f := fun f hf => sub f ((held f).mpr (.inl hf))
    rcases (rooms q).mp hq with old | rfl
    · exact free q old H base
    · have go := free d.src src H base
      have c := cross mem (back_of_roams ok mem) (fun f hf => base f (needs f hf)) fun f hf => sub f ((held f).mpr (.inr hf))
      exact ⟨go.1.trans c.1,c.2.trans go.2⟩
  · intro q hq H sub
    exact free q (rooms ▸ hq) H fun f hf => sub f ((held f).mpr (.inl hf))

/-- One step of a tour is a walk from the start back to the start. It also works with more facts, while the game is not over. -/
private theorem walk_next {t u : Tour P F} (free : Free m start t) (h : t.next? m m.choices = some u) :
    ∃ N : F → Prop, (∀ f, f ∈ u.held ↔ f ∈ t.held ∨ N f) ∧ ∀ H : F → Prop, (∀ f ∈ t.held, H f) →
      ((∀ f ∈ m.final, ¬H f) ∨ H = fun f => f ∈ t.held) → Walk m (start,H) (start,fun f => H f ∨ N f) := by
  rcases Tour.next_cases h with ⟨d,mem,src,needs,_,rooms,held⟩ | ⟨x,mem,place,_,able,allowed,rooms,held⟩
  · refine ⟨fun f => f ∈ d.sets,held,fun H base _ => ?_⟩
    have b := back_of_roams ok mem
    have over := ((free d.src src H base).1).door d mem (fun f hf => base f (needs f hf)) (by simp [b.open_])
    have c := cross mem b (H := fun f => H f ∨ f ∈ d.sets) (fun f hf => .inl (base f (needs f hf))) fun f hf => .inr hf
    exact (over.trans c.2).trans (free d.src src _ fun f hf => .inl (base f hf)).2
  · refine ⟨fun f => f = x.grants,held,fun H base alive => ?_⟩
    have open_ : ∀ f ∈ x.without, ¬H f := by
      rcases alive with alive | rfl
      · exact fun f hf => alive f (free_without mem able f hf)
      · exact allowed.2
    have there := ((free x.place place H base).1).take x mem (fun f hf => base f (allowed.1 f hf)) open_
    exact there.trans (free x.place place _ fun f hf => .inl (base f hf)).2

/-- All that a proof needs to know about a tour. `made` starts from the facts at the start. -/
private structure Good (m : AreaMap P F) (start : P) (held : List F) (t : Tour P F) : Prop where
  free : Free m start t
  home : start ∈ t.rooms
  made : Walk m (start,fun f => f ∈ held) (start,fun f => f ∈ t.held)
  /-- A player with the same choices can catch up. -/
  catches : ∀ H : F → Prop, (∀ f ∈ held, H f) → (∀ f ∈ m.final, ¬H f) → (∀ f ∈ m.choices, f ∈ t.held → H f) →
    Walk m (start,H) (start,fun f => H f ∨ f ∈ t.held)

private theorem good_next {held : List F} {t u : Tour P F} (g : Good m start held t) (h : t.next? m m.choices = some u) :
    Good m start held u := by
  obtain ⟨N,facts,walk⟩ := walk_next ok g.free h
  have eq : (fun f => f ∈ u.held) = fun f => f ∈ t.held ∨ N f := funext fun f => propext (facts f)
  refine ⟨free_next ok g.free h,?_,?_,fun H base alive same => ?_⟩
  · rcases Tour.next_cases h with ⟨d,_,_,_,_,rooms,_⟩ | ⟨_,_,_,_,_,_,rooms,_⟩
    · exact (rooms _).mpr (.inl g.home)
    · exact rooms ▸ g.home
  · rw [eq]; exact g.made.trans (walk _ (fun _ h => h) (.inr rfl))
  · have one := g.catches H base alive fun f c hf => same f c ((facts f).mpr (.inl hf))
    have two := walk (fun f => H f ∨ f ∈ t.held) (fun _ h => .inr h) (.inl fun f hf h => h.elim (alive f hf)
      fun h => alive f hf (same f (final_choice hf) ((facts f).mpr (.inl h))))
    have := one.trans two
    rwa [show (fun f => (H f ∨ f ∈ t.held) ∨ N f) = fun f => H f ∨ f ∈ u.held from
      funext fun f => propext (by rw [facts,or_assoc])] at this

private theorem good_settle {held : List F} {t : Tour P F} (g : Good m start held t) :
    Good m start held (Tour.settle m m.choices t) ∧ (Tour.settle m m.choices t).next? m m.choices = none :=
  Tour.settle_induct m m.choices (Good m start held) (fun _ _ g h => good_next ok g h) t g

private theorem good_reachable {held : List F} {t : Tour P F} (h : (m.tours start held).Reachable t) :
    Good m start held t ∧ t.next? m m.choices = none := by
  induction h with
  | start =>
    apply good_settle ok
    have same : ∀ f, f ∈ m.gain held [] ↔ f ∈ held := fun f => by rw [Tour.mem_gain (by simp)]; simp
    refine ⟨fun q hq H _ => ?_,List.mem_cons_self,?_,fun H base _ _ => ?_⟩
    · rw [List.mem_singleton] at hq; subst hq; exact ⟨.refl _,.refl _⟩
    · simp only [same]; exact .refl _
    · simp only [same]; rw [union_eq base]; exact .refl _
  | @next t f c _ step ih =>
    obtain ⟨g,_⟩ := ih
    simp only [tours] at step
    split at step
    · rename_i able
      cases step
      simp only [Bool.and_eq_true,List.contains_eq_mem,decide_eq_true_eq,List.any_eq_true,Bool.not_eq_true',
        decide_eq_false_iff_not] at able
      obtain ⟨⟨hard,_⟩,x,mem,⟨rfl,place⟩,allowed⟩ := able
      have facts : ∀ f, f ∈ m.gain t.held [x.grants] ↔ f ∈ t.held ∨ f = x.grants := fun f => by
        rw [Tour.mem_gain (Tour.grant_known mem),List.mem_singleton]
      apply good_settle ok
      refine ⟨fun q hq H sub => g.free q hq H fun f hf => sub f ((facts f).mpr (.inl hf)),g.home,?_,fun H base alive same => ?_⟩
      · have there := (g.made.trans (g.free x.place place _ fun _ h => h).1).take x mem allowed.1 allowed.2
        have back := there.trans (g.free x.place place _ fun f hf => .inl hf).2
        simpa only [facts] using back
      · have one := g.catches H base alive fun f c hf => same f c ((facts f).mpr (.inl hf))
        rwa [show (fun f => H f ∨ f ∈ t.held) = fun f => H f ∨ f ∈ m.gain t.held [x.grants] from
          funext fun f => propext ⟨fun h => h.imp id fun h => (facts f).mpr (.inl h),
            fun h => h.elim .inl fun h => ((facts f).mp h).elim .inr fun e =>
              .inl (same f (e ▸ hard) ((facts f).mpr (.inr e)))⟩] at one
    · cases step

/-- A tour that goes on is a walk of the player with the facts of the tour. -/
private theorem tour_walk {held : List F} {t u : Tour P F} (seen : (m.tours start held).Reachable t)
    (far : (m.tours start held).ReachableFrom t u) : Walk m (start,fun f => f ∈ t.held) (start,fun f => f ∈ u.held) := by
  induction far with
  | start => exact .refl _
  | @next v a c before step ih =>
    obtain ⟨g,_⟩ := good_reachable ok (System.ReachableFrom.reachable seen before)
    simp only [tours] at step
    split at step
    · rename_i able
      cases step
      simp only [Bool.and_eq_true,List.contains_eq_mem,decide_eq_true_eq,List.any_eq_true] at able
      obtain ⟨_,x,mem,⟨rfl,place⟩,allowed⟩ := able
      have facts : ∀ f, f ∈ m.gain v.held [x.grants] ↔ f ∈ v.held ∨ f = x.grants := fun f => by
        rw [Tour.mem_gain (Tour.grant_known mem),List.mem_singleton]
      have there := (ih.trans (g.free x.place place _ fun _ h => h).1).take x mem allowed.1 allowed.2
      have back := there.trans (g.free x.place place _ fun f hf => .inl hf).2
      exact (Tour.settle_induct m m.choices (fun w => Free m start w ∧ Walk m (start,fun f => f ∈ t.held) (start,fun f => f ∈ w.held))
        (fun w w' h next => by
          obtain ⟨N,same,walk⟩ := walk_next ok h.1 next
          refine ⟨free_next ok h.1 next,?_⟩
          rw [show (fun f => f ∈ w'.held) = fun f => f ∈ w.held ∨ N f from funext fun f => propext (same f)]
          exact h.2.trans (walk _ (fun _ h => h) (.inr rfl)))
        ⟨v.rooms,m.gain v.held [x.grants]⟩
        ⟨fun q hq H sub => g.free q hq H fun f hf => sub f ((facts f).mpr (.inl hf)),by simpa only [facts] using back⟩).1.2
    · cases step

/-- The tour has all that the player has, and the same choices. -/
private structure Leads (m : AreaMap P F) (t : Tour P F) (s : P × (F → Prop)) : Prop where
  place : s.1 ∈ t.rooms
  more : ∀ f, s.2 f → f ∈ t.held
  same : ∀ f ∈ m.choices, f ∈ t.held → s.2 f

private theorem settle_more (hard : List F) (t : Tour P F) :
    (∀ p ∈ t.rooms, p ∈ (Tour.settle m hard t).rooms) ∧ (∀ f ∈ t.held, f ∈ (Tour.settle m hard t).held) ∧
      ∀ f ∈ m.choices, hard = m.choices → f ∈ (Tour.settle m hard t).held → f ∈ t.held := by
  refine (Tour.settle_induct m hard (fun u => (∀ p ∈ t.rooms, p ∈ u.rooms) ∧ (∀ f ∈ t.held, f ∈ u.held) ∧
    ∀ f ∈ m.choices, hard = m.choices → f ∈ u.held → f ∈ t.held) ?_ t ⟨fun _ h => h,fun _ h => h,fun _ _ _ h => h⟩).1
  intro u v ⟨a,b,c⟩ h
  rcases Tour.next_cases h with ⟨d,mem,_,_,_,rooms,held⟩ | ⟨x,_,_,_,able,_,rooms,held⟩
  · refine ⟨fun p hp => (rooms p).mpr (.inl (a p hp)),fun f hf => (held f).mpr (.inl (b f hf)),fun f k e hf => ?_⟩
    rcases (held f).mp hf with old | new
    · exact c f k e old
    · exact absurd k ((back_of_roams ok mem).free f new)
  · refine ⟨fun p hp => rooms ▸ a p hp,fun f hf => (held f).mpr (.inl (b f hf)),fun f k e hf => ?_⟩
    rcases (held f).mp hf with old | rfl
    · exact c f k e old
    · exact absurd k (e ▸ able)

/-- Each walk of the player has a tour that leads it. -/
private theorem leads_walk {held : List F} {t : Tour P F} (seen : (m.tours start held).Reachable t)
    {a b : P × (F → Prop)} (w : Walk m a b) (l : Leads m t a) :
    ∃ u, (m.tours start held).ReachableFrom t u ∧ Leads m u b := by
  induction w with
  | refl => exact ⟨t,.start,l⟩
  | @door H d mem needs _ _ ih =>
    obtain ⟨u,reached,lead⟩ := ih
    obtain ⟨_,closed⟩ := good_reachable ok (reached.reachable seen)
    have b := back_of_roams ok mem
    have all : d.dst ∈ u.rooms ∧ ∀ f ∈ d.sets, f ∈ u.held := by
      apply Classical.byContradiction
      intro no
      unfold Tour.next? at closed
      split at closed
      · cases closed
      · rename_i none
        have := List.find?_eq_none.mp none d mem
        apply this
        simp only [Bool.and_eq_true,List.contains_eq_mem,decide_eq_true_eq,List.all_eq_true]
        refine ⟨⟨lead.place,fun f hf => lead.more f (needs f hf)⟩,?_⟩
        rw [Classical.not_and_iff_not_or_not] at no
        simpa using no
    exact ⟨u,reached,all.1,fun f h => h.elim (lead.more f) (all.2 f),fun f k hf => .inl (lead.same f k hf)⟩
  | @take H x mem needs without _ ih =>
    obtain ⟨u,reached,lead⟩ := ih
    have able : Allowed x.needs x.without u.held :=
      ⟨fun f hf => lead.more f (needs f hf),fun f hf h => without f hf (lead.same f (without_choice mem hf) h)⟩
    by_cases known : x.grants ∈ u.held
    · exact ⟨u,reached,lead.place,fun f h => h.elim (lead.more f) (· ▸ known),fun f k hf => .inl (lead.same f k hf)⟩
    · by_cases hard : x.grants ∈ m.choices
      · refine ⟨Tour.settle m m.choices ⟨u.rooms,m.gain u.held [x.grants]⟩,reached.step (a := x.grants) (events := []) ?_,?_⟩
        · show (if _ then _ else _) = _
          rw [ite_eq_left]
          simp only [Bool.and_eq_true,List.contains_eq_mem,decide_eq_true_eq,List.any_eq_true,Bool.not_eq_true',
            decide_eq_false_iff_not]
          exact ⟨⟨hard,known⟩,x,mem,⟨rfl,lead.place⟩,able⟩
        · obtain ⟨rooms,more,same⟩ := settle_more ok m.choices ⟨u.rooms,m.gain u.held [x.grants]⟩
          have facts : ∀ f, f ∈ m.gain u.held [x.grants] ↔ f ∈ u.held ∨ f = x.grants := fun f => by
            rw [Tour.mem_gain (Tour.grant_known mem),List.mem_singleton]
          exact ⟨rooms _ lead.place,fun f h => more f ((facts f).mpr (h.imp (lead.more f) id)),
            fun f k hf => ((facts f).mp (same f k rfl hf)).imp (lead.same f k) id⟩
      · exfalso
        obtain ⟨_,closed⟩ := good_reachable ok (reached.reachable seen)
        unfold Tour.next? at closed
        split at closed
        · cases closed
        · rw [Option.map_eq_none_iff] at closed
          apply List.find?_eq_none.mp closed x mem
          simp only [Bool.and_eq_true,List.contains_eq_mem,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
          exact ⟨⟨⟨lead.place,known⟩,hard⟩,able⟩

private theorem leads_start (held : List F) : Leads m (m.tours start held).initial (start,fun f => f ∈ held) := by
  obtain ⟨rooms,more,same⟩ := settle_more ok m.choices ⟨[start],m.gain held []⟩
  have facts : ∀ f, f ∈ m.gain held [] ↔ f ∈ held := fun f => by rw [Tour.mem_gain (by simp)]; simp
  exact ⟨rooms _ List.mem_cons_self,fun f h => more f ((facts f).mpr h),fun f k h => (facts f).mp (same f k rfl h)⟩

omit ok in
private theorem has_start (held : List F) : has (m.system start held).initial = (start,fun f => f ∈ held) :=
  Prod.ext rfl (funext fun f => propext (by show f ∈ m.gain held [] ↔ _; rw [Tour.mem_gain (by simp)]; simp))

/-- Each open room of a tour is a real position of the player. -/
theorem tour_reachable {held : List F} {t : Tour P F} (h : (m.tours start held).Reachable t) {p : P} (hp : p ∈ t.rooms) :
    ∃ s, (m.system start held).Reachable s ∧ s.place = p ∧ ∀ f, f ∈ s.held ↔ f ∈ t.held := by
  obtain ⟨g,_⟩ := good_reachable ok h
  have w := g.made.trans (g.free p hp _ fun _ h => h).1
  rw [← has_start] at w
  obtain ⟨s,reached,eq⟩ := reachable_of_walk (start := start) (held := held) w
  exact ⟨s,reached.reachable .start,congrArg Prod.fst eq,fun f => iff_of_eq (congrFun (congrArg Prod.snd eq) f)⟩

/-- Each position of the player has a tour with all its facts and the same choices. -/
theorem reachable_tour {held : List F} {s : Spot P F} (h : (m.system start held).Reachable s) :
    ∃ t, (m.tours start held).Reachable t ∧ s.place ∈ t.rooms ∧ (∀ f ∈ s.held, f ∈ t.held) ∧
      ∀ f ∈ m.choices, f ∈ t.held → f ∈ s.held := by
  have w := walk_of_reachable (m := m) (start := start) (held := held) (s := (m.system start held).initial) h
  rw [has_start] at w
  obtain ⟨t,reached,lead⟩ := leads_walk ok .start w (leads_start ok held)
  exact ⟨t,reached.reachable .start,lead.place,lead.more,lead.same⟩

/-- The player who is not at an end can catch up with the tour that leads this position. -/
private theorem catch_up {held : List F} {s : Spot P F} (h : (m.system start held).Reachable s) {t : Tour P F}
    (seen : (m.tours start held).Reachable t) (lead : Leads m t (has s)) (alive : ∀ f ∈ m.final, f ∉ s.held) :
    Walk m (has s) (start,fun f => f ∈ t.held) := by
  have w := walk_of_reachable (m := m) (start := start) (held := held) (s := (m.system start held).initial) h
  rw [has_start] at w
  have back : ∀ {a b : P × (F → Prop)}, Walk m a b → a.1 = start → ∀ H : F → Prop, (∀ f, b.2 f → H f) → Walk m (b.1,H) (start,H) := by
    intro a b w
    induction w with
    | refl => intro e H _; rw [e]; exact .refl _
    | door d mem needs _ _ ih =>
      intro e H sub
      exact (cross mem (back_of_roams ok mem) (fun f hf => sub f (.inl (needs f hf))) fun f hf => sub f (.inr hf)).2.trans
        (ih e H fun f hf => sub f (.inl hf))
    | take x mem _ _ _ ih => intro e H sub; exact ih e H fun f hf => sub f (.inl hf)
  have home := back w rfl (has s).2 fun _ h => h
  have up := (good_reachable ok seen).1.catches (has s).2 w.keeps alive lead.same
  rw [show (fun f => (has s).2 f ∨ f ∈ t.held) = fun f => f ∈ t.held from
    funext fun f => propext ⟨fun h => h.elim (lead.more f) id,.inr⟩] at up
  exact home.trans up

omit ok in
private theorem tour_iff {g : Goal P F} {t : Tour P F} : g.tour t = true ↔ ∃ p ∈ t.rooms, g.met ⟨p,t.held⟩ = true := by
  simp [Goal.tour]

omit ok in
private theorem met_mono {g : Goal P F} {s : Spot P F} {held : List F} (h : g.met s = true) (more : ∀ f ∈ s.held, f ∈ held) :
    g.met ⟨s.place,held⟩ = true := by
  rw [Goal.met_iff] at h ⊢
  obtain ⟨p,l,mem,all⟩ := h
  exact ⟨p,l,mem,fun f hf => more f (all f hf)⟩

omit ok in
private theorem tours_cover {held : List F} : ∀ t f c, (m.tours start held).step t f = some c → f ∈ m.choices := by
  intro t f c h
  simp only [tours] at h
  split at h
  · rename_i able
    simp only [Bool.and_eq_true,List.contains_eq_mem,decide_eq_true_eq] at able
    exact able.1.1
  · cases h

omit ok
variable [Hashable P] [Hashable F]

/-- The answer `true` gives a real position that meets the goal. -/
theorem reaches_true {goal : Goal P F} {held : List F} (h : m.reaches? start goal held = some true) :
    ∃ s, (m.system start held).Reachable s ∧ goal.met s = true := by
  unfold reaches? at h
  split at h
  · rename_i ok
    split at h <;> try cases h
    rename_i path found
    obtain ⟨_,out,run,yes⟩ := ((m.tours start held).findRoute_sound found).1
    obtain ⟨p,hp,met⟩ := tour_iff.mp yes
    obtain ⟨s,reached,rfl,same⟩ := tour_reachable ok
      (((m.tours start held).reachable_iff_replay out.state).mpr ⟨path,out.signals,run⟩) hp
    exact ⟨s,reached,met_mono (s := ⟨s.place,out.state.held⟩) met fun f hf => (same f).mpr hf⟩
  · cases h

/-- The answer `false` covers every sequence of moves of any length. -/
theorem reaches_false {goal : Goal P F} {held : List F} (h : m.reaches? start goal held = some false)
    {s : Spot P F} (reached : (m.system start held).Reachable s) : goal.met s = false := by
  unfold reaches? at h
  split at h
  · rename_i ok
    split at h <;> try cases h
    rename_i none
    obtain ⟨t,seen,place,more,_⟩ := reachable_tour ok reached
    have no := (m.tours start held).findRoute_unreachable none (fun s _ a c h => tours_cover s a c h) seen
    apply Bool.eq_false_iff.mpr
    intro yes
    rw [tour_iff.mpr ⟨s.place,place,met_mono yes more⟩] at no
    cases no
  · cases h

/-- After the answer `true`, each position that the player can reach has a way to the goal. -/
theorem alwaysReaches_true {goal : Goal P F} {held : List F} (h : m.alwaysReaches? start goal held = some true)
    {s : Spot P F} (reached : (m.system start held).Reachable s) :
    ∃ t, (m.system start held).ReachableFrom s t ∧ goal.met t = true := by
  unfold alwaysReaches? at h
  split at h
  · rename_i both
    obtain ⟨ok,clear⟩ := Bool.and_eq_true_iff.mp both
    split at h <;> try cases h
    rename_i dist safe
    obtain ⟨t,seen,place,more,same⟩ := reachable_tour ok reached
    obtain ⟨u,far,yes⟩ := System.recovery_safe tours_cover safe seen
    by_cases alive : ∀ f ∈ m.final, f ∉ s.held
    · obtain ⟨p,hp,met⟩ := tour_iff.mp yes
      have up := catch_up ok reached seen ⟨place,more,same⟩ alive
      obtain ⟨g,_⟩ := good_reachable ok (far.reachable seen)
      have w := (up.trans (tour_walk ok seen far)).trans (g.free p hp _ fun _ h => h).1
      obtain ⟨v,reach,eq⟩ := reachable_of_walk (start := start) (held := held) w
      refine ⟨v,reach,?_⟩
      have place : v.place = p := congrArg Prod.fst eq
      have facts : ∀ f, f ∈ v.held ↔ f ∈ u.held := fun f => iff_of_eq (congrFun (congrArg Prod.snd eq) f)
      subst place
      exact met_mono (s := ⟨v.place,u.held⟩) met fun f hf => (facts f).mpr hf
    · refine ⟨s,.start,?_⟩
      have ⟨f,final,hf⟩ : ∃ f ∈ m.final, f ∈ s.held := by
        apply Classical.byContradiction
        intro no
        exact alive fun f hf h => no ⟨f,hf,h⟩
      -- No find is left after a final fact, so the tour stands still.
      have stay : u = t := by
        clear yes
        induction far with
        | start => rfl
        | @next v a c _ step ih =>
          subst ih
          exfalso
          simp only [tours] at step
          split at step
          · rename_i able
            simp only [Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at able
            obtain ⟨_,x,mem,_,allowed⟩ := able
            exact allowed.2 f (final_without mem final) (more f hf)
          · cases step
      subst stay
      obtain ⟨p,_,met⟩ := tour_iff.mp yes
      rw [Goal.met_iff] at met ⊢
      obtain ⟨_,l,mem,all⟩ := met
      simp only [Goal.clear,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,
        decide_eq_true_eq] at clear
      rcases clear with empty | ⟨anywhere,only⟩
      · rw [empty] at final; cases final
      · exact ⟨.inl anywhere,l,mem,fun f hf => same f (only l mem f hf) (all f hf)⟩
  · cases h

/-- After the answer `false`, the player can reach a position without any way to the goal. -/
theorem alwaysReaches_false {goal : Goal P F} {held : List F} (h : m.alwaysReaches? start goal held = some false) :
    ∃ s, (m.system start held).Reachable s ∧ ∀ t, (m.system start held).ReachableFrom s t → goal.met t = false := by
  unfold alwaysReaches? at h
  split at h
  · rename_i both
    have ok := (Bool.and_eq_true_iff.mp both).1
    split at h <;> try cases h
    rename_i path trapped
    obtain ⟨t,seen,none⟩ := System.recovery_trapped tours_cover trapped
    obtain ⟨g,_⟩ := good_reachable ok seen
    obtain ⟨s,reached,place,same⟩ := tour_reachable ok seen g.home
    refine ⟨s,reached,fun v far => ?_⟩
    obtain ⟨u,on,lead⟩ := leads_walk ok seen (walk_of_reachable far)
      ⟨show s.place ∈ _ from place ▸ g.home,fun f => (same f).mp,fun f _ => (same f).mpr⟩
    apply Bool.eq_false_iff.mpr
    intro yes
    have no := none u on
    rw [tour_iff.mpr ⟨v.place,lead.place,met_mono yes lead.more⟩] at no
    cases no
  · cases h

/-- The full search and this one never disagree. -/
theorem reaches_agrees {goal : Goal P F} {held : List F} {b : Bool} {limit : Nat} (h : m.reaches? start goal held = some b) :
    match m.walkthrough start goal.met limit held with
    | .found _ => b = true
    | .unreachable => b = false
    | _ => True := by
  split
  · rename_i path found
    obtain ⟨_,out,run,yes⟩ := ((m.system start held).findRoute_sound found).1
    cases b with
    | true => rfl
    | false => rw [reaches_false h (((m.system start held).reachable_iff_replay out.state).mpr ⟨path,out.signals,run⟩)] at yes; cases yes
  · rename_i none
    cases b with
    | false => rfl
    | true => obtain ⟨s,reached,yes⟩ := reaches_true h; rw [m.walkthrough_unreachable none reached] at yes; cases yes
  · trivial

/-- The full search and this one never disagree about dead ends. -/
theorem alwaysReaches_agrees {goal : Goal P F} {held : List F} {b : Bool} {limit : Nat} (h : m.alwaysReaches? start goal held = some b) :
    match m.softlock start goal.met limit held with
    | .safe _ => b = true
    | .trapped _ => b = false
    | _ => True := by
  have covers : ∀ s a c, (m.system start held).step s a = some c → a ∈ m.actions := by
    intro s a c h
    simp only [system,Option.map_eq_some_iff] at h
    obtain ⟨t,h,_⟩ := h
    exact m.step_mem_actions h
  split
  · rename_i dist safe
    cases b with
    | true => rfl
    | false =>
      obtain ⟨s,reached,none⟩ := alwaysReaches_false h
      obtain ⟨t,far,yes⟩ := System.recovery_safe covers safe reached
      rw [none t far] at yes; cases yes
  · rename_i path trapped
    cases b with
    | false => rfl
    | true =>
      obtain ⟨s,reached,none⟩ := System.recovery_trapped covers trapped
      obtain ⟨t,far,yes⟩ := alwaysReaches_true h reached
      rw [none t far] at yes; cases yes
  · trivial

end AreaMap
end Gamelib
