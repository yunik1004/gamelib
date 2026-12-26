import Gamelib.Verification.Save.Basic
import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.Reachability.Explore
import Gamelib.Verification.Reachability.Exclusion
import Gamelib.Verification.Reachability.Path
import Std.Data.HashMap

namespace Gamelib.SaveCodec
variable {S D A E : Type} (codec : SaveCodec S D) (game : System S A E)
  (canSave : S → Bool)

variable [DecidableEq S]
variable [Hashable S] [DecidableEq A]

inductive CollisionResult (A : Type) where
  | found (left right : List A)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

variable [DecidableEq D]

private def aliases (states : S × S) :=
  canSave states.1 && canSave states.2 && states.1 != states.2 &&
    codec.encode states.1 == codec.encode states.2

def Collision (actions xs ys : List A) : Prop :=
  (∀ a ∈ xs ++ ys, a ∈ actions) ∧ ∃ s t,
    game.endpoint game.initial xs = some s ∧ game.endpoint game.initial ys = some t ∧
    canSave s ∧ canSave t ∧ s ≠ t ∧ codec.encode s = codec.encode t

omit [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq D] in
/-- At least one of two colliding checkpoints must fail exact restoration. -/
theorem collision_loss {actions xs ys : List A}
    (hit : codec.Collision game canSave actions xs ys) :
    ∃ path ∈ [xs,ys], ∃ out, game.replay path = some out ∧ canSave out.state ∧
      codec.decode (codec.encode out.state) ≠ some out.state := by
  obtain ⟨_,s,t,left,right,hs,ht,diff,same⟩ := hit
  rw [System.endpoint_eq] at left right
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp right
  by_cases ok : codec.decode (codec.encode x.state) = some x.state
  · refine ⟨ys,by simp,y,hy,ht,fun other => diff ?_⟩
    rw [same,other] at ok
    exact (Option.some.inj ok).symm
  · exact ⟨xs,by simp,x,hx,hs,ok⟩

def CollisionSpec (actions : List A) (limit : Nat) : CollisionResult A → Prop
  | .found xs ys => codec.Collision game canSave actions xs ys ∧
    xs.length + ys.length ≤ limit ∧ ∀ us vs, codec.Collision game canSave actions us vs →
      xs.length + ys.length ≤ us.length + vs.length
  | .unreachable => ∀ xs ys, ¬ codec.Collision game canSave actions xs ys
  | .cutoff => ∀ xs ys, codec.Collision game canSave actions xs ys →
    limit < xs.length + ys.length
  | .invalidCertificate => True

omit [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq D] in
private theorem injective_of_no_collision {actions : List A}
    (cert : ∀ xs ys, ¬ codec.Collision game canSave actions xs ys)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions)
    {s t : S} (rs : game.Reachable s) (rt : game.Reachable t) (hs : canSave s) (ht : canSave t)
    (same : codec.encode s = codec.encode t) : s = t := by
  obtain ⟨xs,left,_,runLeft⟩ := game.covered_trace covers rs
  obtain ⟨ys,right,_,runRight⟩ := game.covered_trace covers rt
  apply Classical.byContradiction
  intro ne
  apply cert xs ys
  refine ⟨?_,s,t,by simp [System.endpoint_eq,runLeft],by simp [System.endpoint_eq,runRight],
    hs,ht,ne,same⟩
  intro a mem
  exact (List.mem_append.mp mem).elim (left a) (right a)

variable [Hashable D]

private structure Index (S D : Type) [DecidableEq D] [Hashable D] where
  nearest : Std.HashMap D (S × Nat) := ∅
  best : Option (S × S × Nat) := none

-- When a new representative is closer, compare it with the old one before replacing it.
private def index (depth : Std.HashMap S Nat) : Index S D :=
  depth.fold (fun acc s d =>
    if !canSave s then acc else
    let key := codec.encode s
    match acc.nearest[key]? with
    | none => {acc with nearest := acc.nearest.insert key (s,d)}
    | some (t,n) =>
      let nearest := if d < n then acc.nearest.insert key (s,d) else acc.nearest
      let best := if acc.best.all (fun p => d+n < p.2.2) then some (s,t,d+n) else acc.best
      ⟨nearest,best⟩) {}

-- Every eligible state has a representative at least as close. A different state
-- in the same bucket must be far enough from the start to respect the bound.
private def checkBound (actions : List A) (depth : Std.HashMap S Nat)
    (nearest : Std.HashMap D (S × Nat)) (bound : Option Nat) :=
  game.excludes actions (fun _ => false) bound depth &&
    depth.toList.all fun (s,d) =>
      !canSave s || nearest[codec.encode s]?.any fun (t,n) =>
        n ≤ d && (s == t || bound.any (· ≤ d+n))

omit [DecidableEq A] in
private theorem bound_sound {actions : List A} {depth : Std.HashMap S Nat}
    {nearest : Std.HashMap D (S × Nat)} {bound : Option Nat}
    (ok : codec.checkBound game canSave actions depth nearest bound)
    {xs ys : List A} (hit : codec.Collision game canSave actions xs ys) :
    ∃ b, bound = some b ∧ b ≤ xs.length + ys.length := by
  obtain ⟨allowed,s,t,left,right,saveS,saveT,diff,same⟩ := hit
  obtain ⟨cert,rows⟩ := Bool.and_eq_true_iff.mp ok
  apply Classical.byContradiction
  intro no
  have short (b : Nat) (eq : bound = some b) : xs.length + ys.length < b :=
    Nat.lt_of_not_ge fun le => no ⟨b,eq,le⟩
  obtain ⟨d,ds,le⟩ := game.excludes_depth cert (fun a h => allowed a (List.mem_append_left _ h))
    (fun b eq => by have := short b eq; omega) left
  obtain ⟨n,dt,lt⟩ := game.excludes_depth cert (fun a h => allowed a (List.mem_append_right _ h))
    (fun b eq => by have := short b eq; omega) right
  have one := List.all_eq_true.mp rows (s,d) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ds)
  have two := List.all_eq_true.mp rows (t,n) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr dt)
  cases rep : nearest[codec.encode t]? with
  | none => simp [saveT,rep] at two
  | some p =>
    obtain ⟨u,k⟩ := p
    cases bound with
    | none => simp [saveS,saveT,same,rep] at one two; grind
    | some b => simp [saveS,saveT,same,rep] at one two; grind

private def confirm (actions xs ys : List A) :=
  (xs ++ ys).all actions.contains &&
    match game.endpoint game.initial xs, game.endpoint game.initial ys with
    | some s, some t => codec.aliases canSave (s,t)
    | _,_ => false

omit [Hashable S] [Hashable D] in
private theorem confirm_sound {actions xs ys : List A}
    (hit : codec.confirm game canSave actions xs ys) :
    codec.Collision game canSave actions xs ys := by
  obtain ⟨allowed,ok⟩ := Bool.and_eq_true_iff.mp hit
  refine ⟨by simpa only [List.all_eq_true,List.contains_iff_mem] using allowed,?_⟩
  cases left : game.endpoint game.initial xs <;>
    cases right : game.endpoint game.initial ys <;>
    simp [left,right,aliases,and_assoc] at ok ⊢
  exact ok

/-- Index eligible states by encoded data after one traversal of the game.
The limit counts the inputs on both paths together. The result has the shortest combined length. -/
def findCollision (actions : List A) (limit : Nat) : CollisionResult A :=
  let (reached,depth) := game.exploreDepths actions limit
  let table := codec.index canSave depth
  let check := codec.checkBound game canSave actions depth table.nearest
  if let some (s,t,_) := table.best.filter (fun p => p.2.2 ≤ limit) then
    let xs := (reached.paths.getD s []).reverse
    let ys := (reached.paths.getD t []).reverse
    let length := xs.length + ys.length
    if length ≤ limit && codec.confirm game canSave actions xs ys && check (some length)
    then .found xs ys else .invalidCertificate
  else if reached.complete && table.best.isNone then
    if check none then .unreachable else .invalidCertificate
  else if check (some (limit+1)) then .cutoff else .invalidCertificate

theorem findCollision_sound (actions : List A) (limit : Nat) :
    codec.CollisionSpec game canSave actions limit
      (codec.findCollision game canSave actions limit) := by
  unfold findCollision
  dsimp only
  split
  · split
    · rename_i pass
      obtain ⟨⟨len,valid⟩,bound⟩ := Bool.and_eq_true_iff.mp pass |>.imp_left Bool.and_eq_true_iff.mp
      refine ⟨codec.confirm_sound game canSave valid,of_decide_eq_true len,?_⟩
      intro xs ys hit
      simpa using codec.bound_sound game canSave bound hit
    · trivial
  · split
    · split
      · rename_i bound
        intro xs ys hit
        obtain ⟨_,eq,_⟩ := codec.bound_sound game canSave bound hit
        contradiction
      · trivial
    · split
      · rename_i bound
        intro xs ys hit
        simpa [Nat.succ_le_iff] using codec.bound_sound game canSave bound hit
      · trivial

/-- Exhaustive collision search can establish injectivity even before a decoder is ready. -/
theorem injective_of_unreachable {actions : List A} {limit : Nat}
    (hit : codec.findCollision game canSave actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions)
    {s t : S} (rs : game.Reachable s) (rt : game.Reachable t) (hs : canSave s) (ht : canSave t)
    (same : codec.encode s = codec.encode t) : s = t := by
  have cert := codec.findCollision_sound game canSave actions limit
  rw [hit] at cert
  exact codec.injective_of_no_collision game canSave (actions := actions) cert covers rs rt hs ht same

end Gamelib.SaveCodec
