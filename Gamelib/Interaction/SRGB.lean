import Gamelib.Presentation.RGB

/-! The light of an sRGB color and the contrast of two colors, for texts and warnings. All numbers are exact bounds, so a definite answer is never an error of rounding. `uncertain` means that more
iterations can decide.

`contrast` compares two opaque colors, and `inkContrast` a layer with an opacity over a scene. The contrast is the one of the Web Content Accessibility Guidelines: 4.5 for texts, 3 for large texts and
signs. -/

namespace Gamelib.SRGB

/-! ## Light of one channel -/

/-- Inclusive rational bounds for one linear channel or a relative luminance. -/
structure Bounds where
  low : Rat
  high : Rat
  deriving DecidableEq, Repr

def Bounds.contains (b : Bounds) (x : Rat) := b.low ≤ x ∧ x ≤ b.high

def Bounds.valid (b : Bounds) := 0 ≤ b.low ∧ b.low ≤ b.high ∧ b.high ≤ 1

private def bisect (target lo hi : Rat) : Nat → Bounds
  | 0 => ⟨lo,hi⟩
  | n+1 =>
    let mid := (lo + hi) / 2
    if mid^5 ≤ target then bisect target mid hi n else bisect target lo mid n

private theorem bisect_spec (target lo hi : Rat) (n : Nat) (start : 0 ≤ lo)
    (ordered : lo ≤ hi) (stop : hi ≤ 1) (left : lo^5 ≤ target) (right : target ≤ hi^5) :
    let b := bisect target lo hi n
    b.valid ∧ b.low^5 ≤ target ∧ target ≤ b.high^5 ∧
      (b.high - b.low) * 2^n = hi - lo := by
  induction n generalizing lo hi with
  | zero => simp [bisect,Bounds.valid,start,ordered,stop,left,right]
  | succ n ih =>
    rw [bisect]
    let mid := (lo + hi) / 2
    have l : lo ≤ mid := by unfold mid; grind
    have h : mid ≤ hi := by unfold mid; grind
    split
    · rename_i yes
      obtain ⟨ok,a,b,width⟩ := ih mid hi (by grind) h stop yes right
      refine ⟨ok,a,b,?_⟩
      rw [Rat.pow_succ,← Rat.mul_assoc,width]
      unfold mid
      grind
    · rename_i no
      obtain ⟨ok,a,b,width⟩ := ih lo mid start l (by grind) left (by grind)
      refine ⟨ok,a,b,?_⟩
      rw [Rat.pow_succ,← Rat.mul_assoc,width]
      unfold mid
      grind

def encoded (v : UInt8) : Rat := v.toNat / (255 : Rat)

def base (v : UInt8) : Rat := (encoded v + 55/1000) / (1055/1000)

/-- Bound the nonlinear branch by comparing fifth powers with the twelfth power
of the normalized input. Each iteration halves the interval. Compiled code
reuses bounds at six and 24 bisections for each byte on demand. -/
def channel (v : UInt8) (iterations : Nat := 24) : Bounds :=
  if encoded v ≤ 4045/100000 then
    let y := encoded v / (1292/100)
    ⟨y,y⟩
  else if v == 255 then ⟨1,1⟩
  else bisect (base v ^ 12) 0 1 iterations

private theorem power_unit (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 1) (n : Nat) : x^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_right ih lo
    grind

theorem channel_spec (v : UInt8) (iterations : Nat) :
    let b := channel v iterations
    b.valid ∧ (b.high - b.low) * 2^iterations ≤ 1 ∧
      if encoded v ≤ 4045/100000 then b.low = encoded v / (1292/100) ∧ b.high = b.low
      else b.low^5 ≤ base v ^ 12 ∧ base v ^ 12 ≤ b.high^5 := by
  have pos : 0 ≤ (v.toNat : Rat) := Rat.natCast_nonneg
  have cap : (v.toNat : Rat) ≤ 255 := by
    have le : v.toNat ≤ 255 := by have := v.toNat_lt; omega
    exact_mod_cast le
  unfold channel
  split
  · simp [Bounds.valid,encoded] at *
    grind
  · split
    · rename_i white
      have eq : v = 255 := by simpa using white
      subst v
      simp [Bounds.valid,show (1 : Rat) - 1 = 0 by grind]
      have eq : base 255 = 1 := by unfold base encoded; simp; grind
      rw [eq]
      grind
    · have lo : 0 ≤ base v := by unfold base encoded; grind
      have hi : base v ≤ 1 := by unfold base encoded; grind
      obtain ⟨ok,l,h,width⟩ := bisect_spec (base v ^ 12) 0 1 iterations
        (by decide) (by decide) (by decide)
        (by rw [show (0 : Rat)^5 = 0 by grind]; exact Rat.pow_nonneg lo)
        (by rw [show (1 : Rat)^5 = 1 by grind]; exact power_unit _ lo hi 12)
      exact ⟨ok,by rw [width]; grind,l,h⟩

private theorem bisect_step (target lo hi : Rat) (ordered : lo ≤ hi) (n : Nat) :
    (bisect target lo hi n).low ≤ (bisect target lo hi (n+1)).low ∧
    (bisect target lo hi (n+1)).high ≤ (bisect target lo hi n).high := by
  induction n generalizing lo hi with
  | zero =>
    simp only [bisect]
    split <;> simp only <;> grind
  | succ n ih =>
    simp only [bisect]
    split
    · exact ih _ _ (by grind)
    · exact ih _ _ (by grind)

/-- Further bisections can only narrow a channel interval. -/
theorem channel_refines (v : UInt8) {m n : Nat} (le : m ≤ n) :
    (channel v m).low ≤ (channel v n).low ∧ (channel v n).high ≤ (channel v m).high := by
  induction le with
  | refl => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | @step n _ ih =>
    have step : (channel v n).low ≤ (channel v (n+1)).low ∧
        (channel v (n+1)).high ≤ (channel v n).high := by
      unfold channel
      split
      · exact ⟨Rat.le_refl,Rat.le_refl⟩
      split
      · exact ⟨Rat.le_refl,Rat.le_refl⟩
      exact bisect_step _ _ _ (by decide) _
    exact ⟨Rat.le_trans ih.1 step.1,Rat.le_trans step.2 ih.2⟩

private theorem bisect_add (target lo hi : Rat) (m n : Nat) :
    bisect target lo hi (m+n) =
      let b := bisect target lo hi m
      bisect target b.low b.high n := by
  induction m generalizing lo hi with
  | zero => simp [bisect]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [bisect]
    split <;> apply ih

-- The linear branch and pure white are exact at every precision.
private def resume (v : UInt8) (b : Bounds) (extra : Nat) : Bounds :=
  if extra == 0 || b.low == b.high then b
  else bisect (base v ^ 12) b.low b.high extra

private theorem bisect_exact (target : Rat) (b : Bounds) (same : b.low = b.high) (n : Nat) :
    bisect target b.low b.high n = b := by
  obtain ⟨lo,hi⟩ := b
  change lo = hi at same
  subst hi
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bisect,show (lo + lo) / 2 = lo by grind,ite_self,ih]

private theorem resume_eq (v : UInt8) (m n : Nat) :
    resume v (channel v m) n = channel v (m+n) := by
  by_cases zero : n = 0
  · simp [zero,resume]
  unfold resume channel
  split
  · simp
  split
  · simp
  rw [bisect_add]
  simp only [Bool.or_eq_true,beq_iff_eq,zero,false_or]
  split
  · exact (bisect_exact _ _ (by assumption) _).symm
  · rfl

-- Cache each byte on demand. The default precision reuses the six-step interval.
private structure Entry where
  coarse : Thunk Bounds
  full : Thunk Bounds

private def entry (v : UInt8) : Entry :=
  let b := Thunk.mk fun _ => channel v 6
  ⟨b,Thunk.mk fun _ => resume v b.get 18⟩

private def table : Array Entry := Array.ofFn fun i => entry (UInt8.ofFin i)

private def lookup (v : UInt8) : Entry :=
  table[v.toNat]'(by rw [table,Array.size_ofFn]; exact v.toNat_lt)

private theorem lookup_eq (v : UInt8) : lookup v = entry v := by
  exact (Array.getElem_ofFn (f := fun i => entry (UInt8.ofFin i)) (i := v.toNat)
    (by rw [Array.size_ofFn]; exact v.toNat_lt)).trans (congrArg entry (UInt8.ofFin_toFin v))

private def cached (v : UInt8) (n : Nat) : Bounds :=
  if n < 6 then channel v n
  else if n < 24 then resume v (lookup v).coarse.get (n-6)
  else resume v (lookup v).full.get (n-24)

@[csimp] private theorem channel_cached : @channel = cached := by
  funext v n
  unfold cached
  rw [lookup_eq]
  split
  · rfl
  split
  · change channel v n = resume v (channel v 6) (n-6)
    rw [resume_eq,Nat.add_sub_of_le (by omega)]
  · change channel v n = resume v (resume v (channel v 6) 18) (n-24)
    rw [resume_eq,resume_eq,show 6 + 18 + (n-24) = n by omega]

/-! ## Contrast -/

/-- The contrast of two lights from 0 to 1: at least 1, and 21 for black and white. -/
def ratio (a b : Rat) : Rat :=
  if a ≤ b then (b + 1/20) / (a + 1/20) else (a + 1/20) / (b + 1/20)

private theorem div_bound {a b r : Rat} (pos : 0 < b) :
    r ≤ a / b ↔ r * b ≤ a := by
  have := Rat.div_lt_iff (a := a) (c := r) pos
  grind

theorem ratio_ge_iff {a b r : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    r ≤ ratio a b ↔
      if a ≤ b then r * (a + 1/20) ≤ b + 1/20 else r * (b + 1/20) ≤ a + 1/20 := by
  unfold ratio
  split <;> exact div_bound (by grind)

theorem ratio_ge_either {x y r : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (pos : 1 ≤ r) :
    r ≤ ratio x y ↔ r * (y + 1/20) ≤ x + 1/20 ∨ r * (x + 1/20) ≤ y + 1/20 := by
  rw [ratio_ge_iff hx hy]
  have mono (a b : Rat) (le : a ≤ b) :=
    Rat.mul_le_mul_of_nonneg_left (c := r) (show a + 1/20 ≤ b + 1/20 by grind) (by grind)
  split
  · rename_i h
    have := mono _ _ h
    grind
  · have := mono y x (by grind)
    grind

/-- Put a layer with an opacity over a scene, in linear light. -/
def blend (shade opacity scene : Rat) := opacity*shade + (1 - opacity)*scene

def luminance (color : RGB) (iterations : Nat := 24) : Bounds :=
  let r := channel color.red iterations
  let g := channel color.green iterations
  let b := channel color.blue iterations
  ⟨RGB.weighted r.low g.low b.low,RGB.weighted r.high g.high b.high⟩

theorem luminance_valid (color : RGB) (n : Nat) : (luminance color n).valid := by
  have r := (channel_spec color.red n).1
  have g := (channel_spec color.green n).1
  have b := (channel_spec color.blue n).1
  simp only [luminance,Bounds.valid,RGB.weighted] at *
  grind

theorem luminance_width (color : RGB) (n : Nat) :
    ((luminance color n).high - (luminance color n).low) * 2^n ≤ 1 := by
  have r := (channel_spec color.red n).2.1
  have g := (channel_spec color.green n).2.1
  have b := (channel_spec color.blue n).2.1
  simp only [luminance,RGB.weighted]
  grind

theorem luminance_contains (color : RGB) (n : Nat) {r g b : Rat}
    (hr : (channel color.red n).contains r) (hg : (channel color.green n).contains g)
    (hb : (channel color.blue n).contains b) :
    (luminance color n).contains (RGB.weighted r g b) := by
  simp only [luminance,Bounds.contains,RGB.weighted] at *
  grind

inductive Verdict where
  | pass | fail | uncertain | invalid
  deriving DecidableEq, Repr

private def enough (minimum light dark : Rat) : Bool :=
  minimum * (dark + 1/20) ≤ light + 1/20

/-- Both orientations are possible until the two luminance intervals separate. -/
def compareBounds (a b : Bounds) (minimum : Rat) : Verdict :=
  if minimum < 1 then .invalid
  else if minimum == 1 || enough minimum a.low b.high || enough minimum b.low a.high then .pass
  else if enough minimum a.high b.low || enough minimum b.high a.low then .uncertain
  else .fail

private theorem enough_mono {r x y u v : Rat} (pos : 1 ≤ r) (lighter : x ≤ u) (darker : v ≤ y)
    (ok : enough r x y) : enough r u v := by
  have := Rat.mul_le_mul_of_nonneg_left (c := r) (show v + 1/20 ≤ y + 1/20 by grind) (by grind)
  simp [enough] at *
  grind

private theorem either_way {x y r : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (pos : 1 ≤ r) :
    r ≤ ratio x y ↔ enough r x y ∨ enough r y x := by
  simpa only [enough,decide_eq_true_eq] using ratio_ge_either hx hy pos

theorem compareBounds_spec {a b : Bounds} {x y : Rat} (minimum : Rat)
    (vx : 0 ≤ x) (vy : 0 ≤ y) (hx : a.contains x) (hy : b.contains y) :
    match compareBounds a b minimum with
    | .pass => minimum ≤ ratio x y
    | .fail => ratio x y < minimum
    | .uncertain => 1 < minimum
    | .invalid => minimum < 1 := by
  unfold compareBounds
  by_cases invalid : minimum < 1
  · rw [ite_eq_left invalid]; exact invalid
  · rw [ite_eq_right invalid]
    have pos : 1 ≤ minimum := by grind
    have iff := either_way (x := x) (y := y) vx vy pos
    by_cases ok : (minimum == 1 || enough minimum a.low b.high || enough minimum b.low a.high)
    · rw [ite_eq_left ok]
      apply iff.mpr
      simp only [Bool.or_eq_true,beq_iff_eq] at ok
      rcases ok with (rfl | left) | right
      · simp [enough]; grind
      · exact .inl (enough_mono pos hx.1 hy.2 left)
      · exact .inr (enough_mono pos hy.1 hx.2 right)
    · rw [ite_eq_right ok]
      by_cases maybe : (enough minimum a.high b.low || enough minimum b.high a.low)
      · rw [ite_eq_left maybe]
        simp only [Bool.or_eq_true,beq_iff_eq] at ok
        grind
      · rw [ite_eq_right maybe]
        have reject : ¬minimum ≤ ratio x y := by
          intro accepted
          apply maybe
          rw [Bool.or_eq_true]
          exact (iff.mp accepted).imp (enough_mono pos hx.2 hy.1) (enough_mono pos hy.2 hx.1)
        grind

/-- Check two opaque sRGB colors without rounding the contrast ratio. -/
def contrast (a b : RGB) (minimum : Rat) (iterations : Nat := 24) : Verdict :=
  compareBounds (luminance a iterations) (luminance b iterations) minimum

/-- A definite answer holds for every pair of rational luminances inside the bounds. -/
theorem contrast_spec (a b : RGB) (minimum : Rat) (iterations : Nat) {x y : Rat}
    (hx : (luminance a iterations).contains x) (hy : (luminance b iterations).contains y) :
    match contrast a b minimum iterations with
    | .pass => minimum ≤ ratio x y
    | .fail => ratio x y < minimum
    | .uncertain => 1 < minimum
    | .invalid => minimum < 1 :=
  compareBounds_spec minimum (Rat.le_trans (luminance_valid ..).1 hx.1)
    (Rat.le_trans (luminance_valid ..).1 hy.1) hx hy

-- Use the same background for the blend and the contrast comparison.
private def lighter (a r x y : Rat) := enough r (blend x a y) y
private def darker (a r x y : Rat) := enough r y (blend x a y)

private theorem lighter_mono {a r x y u v : Rat} (alpha : 0 ≤ a) (threshold : 1 ≤ r)
    (ink : x ≤ u) (scene : v ≤ y) (pass : lighter a r x y) : lighter a r u v := by
  have := Rat.mul_nonneg alpha (show 0 ≤ u - x by grind)
  have := Rat.mul_nonneg (show 0 ≤ r - 1 + a by grind) (show 0 ≤ y - v by grind)
  simp only [lighter,enough,blend] at *
  grind

private theorem darker_mono {a r x y u v : Rat} (alpha : 0 ≤ a) (threshold : 1 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ink : u ≤ x) (scene : y ≤ v)
    (pass : darker a r x y) : darker a r u v := by
  simp only [darker,enough,blend] at *
  have pos : 0 ≤ r * a := Rat.mul_nonneg (by grind) alpha
  have slope : 0 ≤ 1 - r * (1 - a) := by
    have := Rat.mul_nonneg pos hx
    apply Rat.not_lt.mp
    intro bad
    have := Rat.mul_pos (show 0 < r * (1 - a) - 1 by grind) (show 0 < y + 1/20 by grind)
    grind
  have := Rat.mul_nonneg pos (show 0 ≤ x - u by grind)
  have := Rat.mul_nonneg slope (show 0 ≤ v - y by grind)
  grind

private def checkInk (ink scene : Bounds) (a r : Rat) : Verdict :=
  if a < 0 ∨ 1 < a ∨ r < 1 then .invalid
  else if r == 1 || lighter a r ink.low scene.high || darker a r ink.high scene.low then .pass
  else if lighter a r ink.high scene.low || darker a r ink.low scene.high then .uncertain
  else .fail

/-- Composite translucent sRGB ink over an opaque sRGB scene in linear light.
Invalid opacity or a threshold below one returns invalid. Uncertain means the
luminance intervals do not decide the comparison at this precision. -/
def inkContrast (ink scene : RGB) (opacity minimum : Rat) (iterations : Nat := 24) : Verdict :=
  checkInk (luminance ink iterations) (luminance scene iterations) opacity minimum

/-- Every definite verdict holds for all rational luminances in the two intervals. -/
theorem inkContrast_spec (ink scene : RGB) (a r : Rat) (iterations : Nat) {x y : Rat}
    (hx : (luminance ink iterations).contains x) (hy : (luminance scene iterations).contains y) :
    match inkContrast ink scene a r iterations with
    | .pass => r ≤ ratio (blend x a y) y
    | .fail => ratio (blend x a y) y < r
    | .uncertain => 1 < r
    | .invalid => a < 0 ∨ 1 < a ∨ r < 1 := by
  unfold inkContrast checkInk
  let i := luminance ink iterations
  let b := luminance scene iterations
  by_cases valid : a < 0 ∨ 1 < a ∨ r < 1
  · rw [ite_eq_left valid]; exact valid
  · rw [ite_eq_right valid]
    have alpha : 0 ≤ a := by grind
    have threshold : 1 ≤ r := by grind
    have ix := (luminance_valid ink iterations).1
    have sy := (luminance_valid scene iterations).1
    have nx := Rat.le_trans ix hx.1
    have ny := Rat.le_trans sy hy.1
    have nb : 0 ≤ blend x a y := by
      have := Rat.mul_nonneg alpha nx
      have := Rat.mul_nonneg (show 0 ≤ 1 - a by grind) ny
      unfold blend
      grind
    have iff := either_way nb ny threshold
    by_cases ok : (r == 1 || lighter a r i.low b.high || darker a r i.high b.low)
    · rw [ite_eq_left ok]
      simp only [Bool.or_eq_true,beq_iff_eq] at ok
      apply iff.mpr
      rcases ok with (rfl | light) | dark
      · simp [enough]; grind
      · exact .inl (lighter_mono alpha threshold hx.1 hy.2 light)
      · exact .inr (darker_mono alpha threshold (Rat.le_trans nx hx.2) sy hx.2 hy.1 dark)
    · rw [ite_eq_right ok]
      simp only [Bool.or_eq_true,beq_iff_eq] at ok
      by_cases impossible : (lighter a r i.high b.low || darker a r i.low b.high)
      · rw [ite_eq_left impossible]; grind
      · rw [ite_eq_right impossible]
        apply Rat.not_le.mp
        intro pass
        apply impossible
        rw [Bool.or_eq_true]
        exact (iff.mp pass).imp (lighter_mono alpha threshold hx.2 hy.1)
          (darker_mono alpha threshold nx ny hx.1 hy.2)

/-- Opaque ink gives the same verdict as the two-color check at every precision. -/
@[simp] theorem inkContrast_opaque (ink scene : RGB) (minimum : Rat) (iterations : Nat) :
    inkContrast ink scene 1 minimum iterations = contrast ink scene minimum iterations := by
  simp [show ¬(1 : Rat) < 0 by decide,inkContrast,checkInk,contrast,compareBounds,lighter,darker,blend,
    Rat.sub_self,Rat.one_mul,Rat.add_zero]

/-- The more precise luminance interval lies inside the earlier interval. -/
theorem luminance_refines (color : RGB) {m n : Nat} (le : m ≤ n) :
    (luminance color m).low ≤ (luminance color n).low ∧
    (luminance color n).high ≤ (luminance color m).high := by
  have := channel_refines color.red le
  have := channel_refines color.green le
  have := channel_refines color.blue le
  simp only [luminance,RGB.weighted]
  grind

private theorem stable {p q u v : Bool} (sure : p → q) (possible : v → u) (sound : q → p ∨ u)
    (decided : (if p then Verdict.pass else if u then .uncertain else .fail) ≠ .uncertain) :
    (if q then Verdict.pass else if v then .uncertain else .fail) =
      (if p then Verdict.pass else if u then .uncertain else .fail) := by
  grind

/-- Increasing the precision preserves every definite translucent ink verdict. -/
theorem inkContrast_stable (ink scene : RGB) (a r : Rat) {m n : Nat} (le : m ≤ n)
    (decided : inkContrast ink scene a r m ≠ .uncertain) :
    inkContrast ink scene a r n = inkContrast ink scene a r m := by
  unfold inkContrast checkInk at *
  by_cases bad : a < 0 ∨ 1 < a ∨ r < 1
  · simp [bad]
  simp only [ite_eq_right bad] at decided ⊢
  have alpha : 0 ≤ a := by grind
  have threshold : 1 ≤ r := by grind
  have i := luminance_refines ink le
  have s := luminance_refines scene le
  have im := luminance_valid ink m
  have sm := luminance_valid scene m
  have fine := luminance_valid ink n
  have bg := luminance_valid scene n
  refine stable ?_ ?_ ?_ decided <;> simp only [Bool.or_eq_true]
  · exact Or.imp (Or.imp id (lighter_mono alpha threshold i.1 s.2))
      (darker_mono alpha threshold (Rat.le_trans im.1 im.2.1) sm.1 i.2 s.1)
  · exact Or.imp (lighter_mono alpha threshold i.2 s.1)
      (darker_mono alpha threshold fine.1 (Rat.le_trans bg.1 bg.2.1) i.1 s.2)
  · rintro ((one | light) | dark)
    · exact .inl (.inl (.inl one))
    · exact .inr (.inl (lighter_mono alpha threshold (Rat.le_trans fine.2.1 i.2)
        (Rat.le_trans s.1 bg.2.1) light))
    · exact .inr (.inr (darker_mono alpha threshold (Rat.le_trans fine.1 fine.2.1) bg.1
        (Rat.le_trans i.1 fine.2.1) (Rat.le_trans bg.2.1 s.2) dark))

/-- Increasing the precision preserves every definite opaque verdict. -/
theorem contrast_stable (ink scene : RGB) (r : Rat) {m n : Nat} (le : m ≤ n)
    (decided : contrast ink scene r m ≠ .uncertain) :
    contrast ink scene r n = contrast ink scene r m := by
  simpa using inkContrast_stable ink scene 1 r le (by simpa using decided)

-- A short first pass avoids decoding all channels at full precision for easy cases.
private def quick (check : Nat → Verdict) (n : Nat) : Verdict :=
  if n < 12 then check n else
    match check 6 with
    | .uncertain => check n
    | verdict => verdict

private theorem quick_eq (check : Nat → Verdict)
    (preserve : ∀ {m n : Nat}, m ≤ n → check m ≠ .uncertain → check n = check m) (n : Nat) :
    check n = quick check n := by
  unfold quick
  split
  · rfl
  · cases h : check 6 with
    | uncertain => rfl
    | _ => exact (preserve (m := 6) (by omega) (by simp [h])).trans h

private def fastContrast (ink scene : RGB) (r : Rat) :=
  quick fun n => compareBounds (luminance ink n) (luminance scene n) r

private def fastInk (ink scene : RGB) (a r : Rat) :=
  quick fun n => checkInk (luminance ink n) (luminance scene n) a r

@[csimp] private theorem contrast_fast : @contrast = fastContrast := by
  funext ink scene r n
  exact quick_eq (fun k => contrast ink scene r k) (contrast_stable ink scene r) n

@[csimp] private theorem inkContrast_fast : @inkContrast = fastInk := by
  funext ink scene a r n
  exact quick_eq (fun k => inkContrast ink scene a r k) (inkContrast_stable ink scene a r) n

end Gamelib.SRGB
