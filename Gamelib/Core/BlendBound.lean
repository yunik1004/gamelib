import Gamelib.Core.Foundation

/-! Bound a product of two blends over a whole rectangle of blend shares, and not only at samples.

A blend between four corner values is linear in each of two shares. The signed area of a triangle and the squared length of an edge are sums of
products of two such blends. The nine numbers of a `BlendBound.Patch` enclose such a product, because it is a weighted mean of them. -/

namespace Gamelib.BlendBound

/-- Values at the corners of a unit square. The first digit belongs to the share `s` and the second one to `t`. -/
structure Corners where
  v00 : Rat
  v10 : Rat
  v01 : Rat
  v11 : Rat
  deriving Repr, DecidableEq

namespace Corners
/-- The blend at two shares from zero to one. -/
def at_ (c : Corners) (s t : Rat) : Rat :=
  (1-s)*(1-t)*c.v00 + s*(1-t)*c.v10 + (1-s)*t*c.v01 + s*t*c.v11

instance : Sub Corners := ⟨fun a b => ⟨a.v00-b.v00,a.v10-b.v10,a.v01-b.v01,a.v11-b.v11⟩⟩

theorem at_sub (a b : Corners) (s t : Rat) : (a-b).at_ s t = a.at_ s t - b.at_ s t := by
  change (Corners.mk _ _ _ _).at_ s t = _
  simp only [at_]
  grind
end Corners

/-- The nine Bernstein coefficients of a polynomial of degree two in each share. -/
structure Patch where
  c00 : Rat
  c10 : Rat
  c20 : Rat
  c01 : Rat
  c11 : Rat
  c21 : Rat
  c02 : Rat
  c12 : Rat
  c22 : Rat
  deriving Repr, DecidableEq

namespace Patch

private def row (a b c s : Rat) : Rat := (1-s)*(1-s)*a + 2*s*(1-s)*b + s*s*c

/-- The value of the polynomial. -/
def eval (p : Patch) (s t : Rat) : Rat :=
  row (row p.c00 p.c10 p.c20 s) (row p.c01 p.c11 p.c21 s) (row p.c02 p.c12 p.c22 s) t

/-- The product of two blends. -/
def mul (f g : Corners) : Patch where
  c00 := f.v00*g.v00
  c10 := (f.v00*g.v10 + f.v10*g.v00)/2
  c20 := f.v10*g.v10
  c01 := (f.v00*g.v01 + f.v01*g.v00)/2
  c11 := (f.v00*g.v11 + f.v11*g.v00 + f.v10*g.v01 + f.v01*g.v10)/4
  c21 := (f.v10*g.v11 + f.v11*g.v10)/2
  c02 := f.v01*g.v01
  c12 := (f.v01*g.v11 + f.v11*g.v01)/2
  c22 := f.v11*g.v11

theorem eval_mul (f g : Corners) (s t : Rat) : (mul f g).eval s t = f.at_ s t * g.at_ s t := by
  simp only [eval,row,mul,Corners.at_]
  grind

/-- `a` times the first patch plus `b` times the second one. -/
def combine (a : Rat) (p : Patch) (b : Rat) (q : Patch) : Patch :=
  ⟨a*p.c00+b*q.c00,a*p.c10+b*q.c10,a*p.c20+b*q.c20,a*p.c01+b*q.c01,a*p.c11+b*q.c11,a*p.c21+b*q.c21,
    a*p.c02+b*q.c02,a*p.c12+b*q.c12,a*p.c22+b*q.c22⟩

theorem eval_combine (a b : Rat) (p q : Patch) (s t : Rat) :
    (combine a p b q).eval s t = a*p.eval s t + b*q.eval s t := by
  simp only [eval,row,combine]
  grind

/-- Swap the two shares. -/
private def swap (p : Patch) : Patch := ⟨p.c00,p.c01,p.c02,p.c10,p.c11,p.c12,p.c20,p.c21,p.c22⟩

private theorem eval_swap (p : Patch) (s t : Rat) : p.swap.eval s t = p.eval t s := by
  simp only [eval,row,swap]
  grind

/-- The part with the first share from zero to one half, stretched to the unit square. -/
private def low (p : Patch) : Patch where
  c00 := p.c00
  c10 := (p.c00+p.c10)/2
  c20 := (p.c00+2*p.c10+p.c20)/4
  c01 := p.c01
  c11 := (p.c01+p.c11)/2
  c21 := (p.c01+2*p.c11+p.c21)/4
  c02 := p.c02
  c12 := (p.c02+p.c12)/2
  c22 := (p.c02+2*p.c12+p.c22)/4

private def high (p : Patch) : Patch where
  c00 := (p.c00+2*p.c10+p.c20)/4
  c10 := (p.c10+p.c20)/2
  c20 := p.c20
  c01 := (p.c01+2*p.c11+p.c21)/4
  c11 := (p.c11+p.c21)/2
  c21 := p.c21
  c02 := (p.c02+2*p.c12+p.c22)/4
  c12 := (p.c12+p.c22)/2
  c22 := p.c22

private theorem eval_low (p : Patch) (s t : Rat) : p.low.eval s t = p.eval (s/2) t := by
  simp only [eval,row,low]
  grind

private theorem eval_high (p : Patch) (s t : Rat) : p.high.eval s t = p.eval ((s+1)/2) t := by
  simp only [eval,row,high]
  grind

/-- All nine numbers reach the limit. -/
def over (p : Patch) (m : Rat) : Bool :=
  m ≤ p.c00 && m ≤ p.c10 && m ≤ p.c20 && m ≤ p.c01 && m ≤ p.c11 && m ≤ p.c21 && m ≤ p.c02 && m ≤ p.c12 && m ≤ p.c22

private theorem row_le {m a b c s : Rat} (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (lo : 0 ≤ s) (hi : s ≤ 1) :
    m ≤ row a b c s := by
  have rest : 0 ≤ 1-s := by grind
  have := Rat.mul_nonneg (Rat.mul_nonneg rest rest) (show 0 ≤ a-m by grind)
  have := Rat.mul_nonneg (Rat.mul_nonneg lo rest) (show 0 ≤ b-m by grind)
  have := Rat.mul_nonneg (Rat.mul_nonneg lo lo) (show 0 ≤ c-m by grind)
  simp only [row]
  grind

theorem over_spec {p : Patch} {m : Rat} (h : p.over m) {s t : Rat} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    m ≤ p.eval s t := by
  simp only [over,Bool.and_eq_true,decide_eq_true_eq] at h
  exact row_le (row_le h.1.1.1.1.1.1.1.1 h.1.1.1.1.1.1.1.2 h.1.1.1.1.1.1.2 s0 s1)
    (row_le h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2 s0 s1) (row_le h.1.1.2 h.1.2 h.2 s0 s1) t0 t1

end Patch

/-- The answer for a lower limit over the whole unit square. -/
inductive Verdict where
  /-- The limit holds for all shares. -/
  | proved
  /-- The value at these shares is below the limit. -/
  | broken (s t : Rat)
  /-- The search ended without an answer. The value comes close to the limit. -/
  | undecided
  deriving Repr, DecidableEq

private def Verdict.map (f : Rat → Rat → Rat × Rat) : Verdict → Verdict
  | .broken s t => .broken (f s t).1 (f s t).2
  | v => v

/-- The first broken part counts, then a part without an answer. -/
private def Verdict.join (a b : Verdict) : Verdict :=
  match a,b with
  | .broken s t,_ | _,.broken s t => .broken s t
  | .proved,v => v
  | .undecided,_ => .undecided

/-- The answer of the nine numbers alone. The corners give broken places. -/
private def Patch.corners (p : Patch) (m : Rat) : Verdict :=
  if p.c00 < m then .broken 0 0
  else if p.c20 < m then .broken 1 0
  else if p.c02 < m then .broken 0 1
  else if p.c22 < m then .broken 1 1
  else if p.over m then .proved
  else .undecided

/-- Compare the least value of the patch with a limit. If the nine numbers do not
decide, halve the first and the second share in turn, at most `depth` times. -/
def Patch.judge (p : Patch) (m : Rat) : Nat → Verdict
  | 0 => p.corners m
  | n+1 => match p.corners m with
    | .undecided =>
      ((p.low.swap.judge m n).map (fun s t => (t/2,s))).join ((p.high.swap.judge m n).map (fun s t => ((t+1)/2,s)))
    | v => v

private def sound (p : Patch) (m : Rat) : Verdict → Prop
  | .proved => ∀ s t : Rat, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → m ≤ p.eval s t
  | .broken s t => 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ p.eval s t < m
  | .undecided => True

private theorem corners_sound (p : Patch) (m : Rat) : sound p m (p.corners m) := by
  unfold Patch.corners
  split
  · simp only [sound,Patch.eval,Patch.row]; grind
  split
  · simp only [sound,Patch.eval,Patch.row]; grind
  split
  · simp only [sound,Patch.eval,Patch.row]; grind
  split
  · simp only [sound,Patch.eval,Patch.row]; grind
  split
  · rename_i h
    intro s t a b c d
    exact Patch.over_spec h a b c d
  trivial

private theorem judge_sound (p : Patch) (m : Rat) (depth : Nat) : sound p m (p.judge m depth) := by
  induction depth generalizing p with
  | zero => exact corners_sound p m
  | succ n ih =>
    unfold Patch.judge
    split
    · have l := ih p.low.swap
      have r := ih p.high.swap
      revert l r
      cases p.low.swap.judge m n <;> cases p.high.swap.judge m n <;>
        simp only [sound,Verdict.map,Verdict.join,Patch.eval_swap,Patch.eval_low,Patch.eval_high] <;> intro l r
      case proved.proved =>
        intro s t s0 s1 t0 t1
        rcases (show s ≤ 1/2 ∨ 1/2 ≤ s from Rat.le_total) with h | h
        · have := l t (2*s) t0 t1 (by grind) (by grind)
          rwa [show 2*s/2 = s by grind] at this
        · have := r t (2*s-1) t0 t1 (by grind) (by grind)
          rwa [show (2*s-1+1)/2 = s by grind] at this
      all_goals first | trivial | exact ⟨by grind,by grind,by grind,by grind,by grind⟩
    · exact corners_sound p m

/-- A proved limit holds for every pair of shares, and not only at samples. -/
theorem Patch.judge_proved {p : Patch} {m : Rat} {depth : Nat} (h : p.judge m depth = .proved) {s t : Rat}
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) : m ≤ p.eval s t := by
  have := judge_sound p m depth
  rw [h] at this
  exact this s t s0 s1 t0 t1

/-- A broken limit names shares at which the value is below it. -/
theorem Patch.judge_broken {p : Patch} {m s t : Rat} {depth : Nat} (h : p.judge m depth = .broken s t) :
    0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ p.eval s t < m := by
  have := judge_sound p m depth
  rw [h] at this
  exact this

/-- A point of a mesh with exact numbers at the four corners of a blend. -/
structure Point where
  x : Corners
  y : Corners
  deriving Repr, DecidableEq

/-- Twice the signed area of the blended triangle. It is positive if the points run against the clock and the second axis points up. -/
def area (a b c : Point) : Patch :=
  .combine 1 (.mul (b.x-a.x) (c.y-a.y)) (-1) (.mul (b.y-a.y) (c.x-a.x))

theorem area_eval (a b c : Point) (s t : Rat) : (area a b c).eval s t =
    (b.x.at_ s t - a.x.at_ s t)*(c.y.at_ s t - a.y.at_ s t) - (b.y.at_ s t - a.y.at_ s t)*(c.x.at_ s t - a.x.at_ s t) := by
  simp only [area,Patch.eval_combine,Patch.eval_mul,Corners.at_sub]
  grind

/-- The squared length of the blended edge, with a negative sign. So a lower limit of this patch is an upper limit of the length. -/
def shortness (a b : Point) : Patch := .combine (-1) (.mul (b.x-a.x) (b.x-a.x)) (-1) (.mul (b.y-a.y) (b.y-a.y))

theorem shortness_eval (a b : Point) (s t : Rat) : (shortness a b).eval s t =
    -((b.x.at_ s t - a.x.at_ s t)*(b.x.at_ s t - a.x.at_ s t) + (b.y.at_ s t - a.y.at_ s t)*(b.y.at_ s t - a.y.at_ s t)) := by
  simp only [shortness,Patch.eval_combine,Patch.eval_mul,Corners.at_sub]
  grind

/-- A triangle that keeps its area at each corner of a blend can still flip between them. This check covers all shares. -/
theorem area_proved {a b c : Point} {m : Rat} {depth : Nat} (h : (area a b c).judge m depth = .proved) {s t : Rat}
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    m ≤ (b.x.at_ s t - a.x.at_ s t)*(c.y.at_ s t - a.y.at_ s t) - (b.y.at_ s t - a.y.at_ s t)*(c.x.at_ s t - a.x.at_ s t) :=
  area_eval a b c s t ▸ Patch.judge_proved h s0 s1 t0 t1

end Gamelib.BlendBound
