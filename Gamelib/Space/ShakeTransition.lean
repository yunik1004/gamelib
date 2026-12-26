import Gamelib.Space.Interpolation.Camera
import Gamelib.Space.CameraShake.Offsets
import Gamelib.Space.CameraShake.Visibility
import Gamelib.Space.Interpolation.Timed
import Gamelib.Time.Partition

namespace Gamelib.CameraShake
open CameraRig Motion

/-- The part of an open interval that lies inside one hold of the shake.
The shake hold includes its start. The open interval excludes both edges. -/
structure HoldSpan where
  hold : Window
  enter : Rat
  leave : Rat
  deriving Repr

namespace HoldSpan
variable (c : HoldSpan)

def During (time : Rat) :=
  c.hold.start ≤ time ∧ time < c.hold.stop ∧ c.enter < time ∧ time < c.leave

def lower := max (c.hold.start : Rat) c.enter
def upper := min (c.hold.stop : Rat) c.leave
def witness := (c.lower + c.upper) / 2

theorem witness_spec (h : c.lower < c.upper) : c.During c.witness := by
  have pos : (0 : Rat) < 2 := by decide
  have lo : c.lower < c.witness := by unfold witness; rw [Rat.lt_div_iff pos]; grind
  have hi : c.witness < c.upper := by unfold witness; rw [Rat.div_lt_iff pos]; grind
  unfold lower upper at *
  unfold During
  grind

theorem nonempty (t : Rat) (h : c.During t) : c.lower < c.upper := by
  have := c.hold.ordered
  unfold During at h
  unfold lower upper
  grind

end HoldSpan

/-- A panel covers a subject during a part of a shake hold. -/
structure Crossing (Id : Type) extends HoldSpan where
  target : Target Id
  panel : Rect
  deriving Repr

variable {Id I : Type}
variable (camera : I) [DecidableEq I] (plan : List (Booking I Point))
  (w : Window) (first last : Shot) (targets : List (Target Id)) (panels : List Rect)

def path (d : Point) (world : Rect) : Tween :=
  ⟨shifted first d world,shifted last d world⟩

/-- Place an exposure on the clock of the transition and keep its part inside one hold. -/
private def clip? (s : Window) (found : Option Exposure) : Option HoldSpan := do
  let e ← found
  let c : HoldSpan := ⟨s,Tween.stamp w e.enter,Tween.stamp w e.leave⟩
  if c.lower < c.upper then some c else none

private theorem clip_witness {s : Window} {found : Option Exposure} {c : HoldSpan}
    (hit : clip? w s found = some c) : c.During c.witness := by
  simp only [clip?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,Option.some.injEq] at hit
  obtain ⟨e,_,h,rfl⟩ := hit
  exact HoldSpan.witness_spec _ h

private theorem active_real (s : Window) (t : Rat) (ht : 0 ≤ t) :
    s.active t.floor.toNat ↔ s.start ≤ t ∧ t < s.stop := by
  have pos : 0 ≤ t.floor := Rat.le_floor_iff.mpr (by simpa)
  simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
  rw [← Rat.intCast_natCast,← Rat.intCast_natCast (n := s.stop),
    ← Rat.le_floor_iff,← Rat.floor_lt_iff]
  omega

/-- A condition that a search decides at each fixed offset holds at time `t` exactly when `t` lies in a clipped span of some hold. -/
private theorem clip_iff {find : Point → Option Exposure} {Holds : Point → Rat → Prop}
    (spec : ∀ d u, (∃ e, find d = some e ∧ e.During u) ↔ (0 < u ∧ u < 1) ∧ Holds d u) (t : Rat) :
    (∃ s ∈ w.partition (Capacity.boundaries camera plan), ∃ c,
      clip? w s (find (offset camera plan s.start)) = some c ∧ c.During t) ↔
    (w.start : Rat) < t ∧ t < w.stop ∧ Holds (offset camera plan t.floor.toNat) (Tween.phase w t) := by
  have stable (s : Window) (m : s ∈ w.partition (Capacity.boundaries camera plan)) (on : s.active t.floor.toNat) :
      offset camera plan t.floor.toNat = offset camera plan s.start := by
    unfold offset
    rw [Capacity.activeAt_stable camera plan (Window.partition_stable m on)]
  simp only [clip?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,Option.some.injEq]
  constructor
  · rintro ⟨s,m,_,⟨e,hit,_,rfl⟩,lo,hi,a,b⟩
    have on := (active_real s t (Rat.le_trans Rat.natCast_nonneg lo)).mpr ⟨lo,hi⟩
    have z := (spec _ _).mp ⟨e,hit,(Tween.stamp_iff w t _ _).mp ⟨a,b⟩⟩
    have r := (Tween.phase_range w t).mpr z.1
    exact ⟨r.1,r.2,stable s m on ▸ z.2⟩
  · rintro ⟨lo,hi,hit⟩
    have pos := Rat.le_trans Rat.natCast_nonneg (Rat.le_of_lt lo)
    obtain ⟨s,m,on⟩ := (w.active_partition (Capacity.boundaries camera plan) _).mp
      ((active_real w t pos).mpr ⟨Rat.le_of_lt lo,hi⟩)
    rw [stable s m on] at hit
    obtain ⟨e,he,during⟩ := (spec _ _).mpr ⟨(Tween.phase_range w t).mp ⟨lo,hi⟩,hit⟩
    have hs := (active_real s t pos).mp on
    have d : HoldSpan.During ⟨s,Tween.stamp w e.enter,Tween.stamp w e.leave⟩ t :=
      ⟨hs.1,hs.2,(Tween.stamp_iff w t _ _).mpr during⟩
    exact ⟨s,m,_,⟨e,he,HoldSpan.nonempty _ t d,rfl⟩,d⟩

namespace Internal

-- Share the indexed lookup and signed sum across every subject and edge of a hold.
def holds : List (Window × Point) :=
  let index := Capacity.index camera plan
  (w.partition (Capacity.boundaries camera plan)).map fun s => (s,mix (index.lookup s.start))

-- Query only the holds reached before the first failure.
def everyHold (ok : Window × Point → Bool) :=
  let index := Capacity.index camera plan
  (w.partition (Capacity.boundaries camera plan)).all fun s => ok (s,mix (index.lookup s.start))

theorem everyHold_eq (ok : Window × Point → Bool) :
    everyHold camera plan w ok = (holds camera plan w).all ok := by
  rw [everyHold,holds,List.all_map]
  rfl

private def crossing? (s : Window) (target : Target Id) (motion : Tween) (panel : Rect) : Option (Crossing Id) :=
  (clip? w s (motion.overlap (.fixed panel))).map fun c => {c with target,panel}

def crossingsFor (h : Window × Point) :=
  targets.flatMap fun target =>
    let motion := path first last h.2 target.world
    panels.filterMap (crossing? w h.1 target motion)

def panelsClear (h : Window × Point) :=
  targets.all fun target =>
    let motion := path first last h.2 target.world
    panels.all fun panel => (crossing? w h.1 target motion panel).isNone

theorem panelsClear_iff (h : Window × Point) :
    panelsClear w first last targets panels h ↔ crossingsFor w first last targets panels h = [] := by
  simp only [panelsClear,crossingsFor,List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff,
    List.all_eq_true,Option.isNone_iff_eq_none]

end Internal

/-- Intersect each continuous HUD crossing with the hold that produced its offset. -/
def crossings :=
  (w.partition (Capacity.boundaries camera plan)).flatMap fun s =>
    Internal.crossingsFor w first last targets panels (s,offset camera plan s.start)

namespace Internal

def collectCrossings :=
  (holds camera plan w).flatMap (crossingsFor w first last targets panels)

@[csimp] theorem crossings_fast : @crossings = @collectCrossings := by
  funext Id I camera inst plan w first last targets panels
  simp only [collectCrossings,holds,List.flatMap_map]
  rfl

end Internal

private theorem mem_crossings (c : Crossing Id) :
    c ∈ crossings camera plan w first last targets panels ↔
      c.target ∈ targets ∧ c.panel ∈ panels ∧ ∃ s ∈ w.partition (Capacity.boundaries camera plan),
        clip? w s ((path first last (offset camera plan s.start) c.target.world).overlap (.fixed c.panel)) =
          some c.toHoldSpan := by
  cases c
  simp [crossings,Internal.crossingsFor,Internal.crossing?,List.mem_flatMap,List.mem_filterMap]
  grind

theorem crossings_iff (target : Target Id) (panel : Rect) (t : Rat) :
    (∃ c ∈ crossings camera plan w first last targets panels,
      c.target = target ∧ c.panel = panel ∧ c.During t) ↔
    target ∈ targets ∧ panel ∈ panels ∧ (w.start : Rat) < t ∧ t < w.stop ∧
      ((path first last (offset camera plan t.floor.toNat) target.world).sample
        (Tween.phase w t)).Overlaps (.ofRect panel) := by
  rw [← clip_iff camera plan w (find := fun d => (path first last d target.world).overlap (.fixed panel))
    (Holds := fun d u => ((path first last d target.world).sample u).Overlaps (.ofRect panel))
    (fun d u => by simpa only [Tween.sample_fixed] using Tween.overlap_iff (path first last d target.world) (.fixed panel) u)]
  constructor
  · rintro ⟨c,mem,rfl,rfl,h⟩
    obtain ⟨mt,mp,s,m,hit⟩ := (mem_crossings ..).mp mem
    exact ⟨mt,mp,s,m,_,hit,h⟩
  · rintro ⟨mt,mp,s,m,c,hit,h⟩
    exact ⟨{c with target,panel},(mem_crossings ..).mpr ⟨mt,mp,s,m,hit⟩,rfl,rfl,h⟩

theorem crossing_witness {c : Crossing Id} (m : c ∈ crossings camera plan w first last targets panels) :
    c.During c.witness := by
  obtain ⟨_,_,_,_,hit⟩ := (mem_crossings ..).mp m
  exact clip_witness w hit

theorem path_sample (d : Point) (world : Rect) (u : Rat) :
    (path first last d world).sample u =
      let b := (first.transition last world).sample u
      ⟨b.left + d.1,b.top + d.2,b.right + d.1,b.bottom + d.2⟩ := by
  simp only [path,Shot.transition,Tween.sample,shifted,ScreenBox.mk.injEq]
  grind

theorem crossings_empty_iff :
    crossings camera plan w first last targets panels = [] ↔
      ∀ target ∈ targets, ∀ panel ∈ panels, ∀ t : Rat, (w.start : Rat) < t → t < w.stop →
        ¬((path first last (offset camera plan t.floor.toNat) target.world).sample
          (Tween.phase w t)).Overlaps (.ofRect panel) := by
  constructor
  · intro empty target mt panel mp t lo hi hit
    obtain ⟨c,m,_⟩ := (crossings_iff ..).mpr ⟨mt,mp,lo,hi,hit⟩
    simp [empty] at m
  · intro clear
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c m
    obtain ⟨mt,mp,lo,hi,hit⟩ :=
      (crossings_iff camera plan w first last targets panels c.target c.panel c.witness).mp
        ⟨c,m,rfl,rfl,crossing_witness _ _ _ _ _ _ _ m⟩
    exact clear _ mt _ mp _ lo hi hit

/-- A projected map must cover the screen. A projected subject must fit its window. -/
inductive Limit (Id : Type) where
  | map (rig : CameraRig)
  | subject (target : Target Id)
  deriving Repr, DecidableEq

inductive Side where
  | left | right | top | bottom
  deriving Repr, DecidableEq

def Side.all : List Side := [.left,.right,.top,.bottom]

theorem Side.mem_all (side : Side) : side ∈ Side.all := by cases side <;> simp [Side.all]

def Side.gap (side : Side) (outer inner : ScreenBox) : Rat :=
  match side with
  | .left => outer.left - inner.left
  | .right => inner.right - outer.right
  | .top => outer.top - inner.top
  | .bottom => inner.bottom - outer.bottom

def Limit.world : Limit Id → Rect
  | .map rig => rig.bounds
  | .subject target => target.world

/-- A positive value measures how many screen pixels cross the specified edge. -/
def Limit.gap (limit : Limit Id) (side : Side) (box : ScreenBox) :=
  match limit with
  | .map rig => side.gap box (.ofRect rig.screen)
  | .subject target => side.gap (.ofRect target.window) box

private theorem gap_sample (limit : Limit Id) (side : Side) (p : Tween) (t : Rat) :
    limit.gap side (p.sample t) =
      limit.gap side p.start + t*(limit.gap side p.finish - limit.gap side p.start) := by
  cases limit <;> cases side <;> simp only [Limit.gap,Side.gap,Tween.sample] <;> grind

/-- A view crosses one edge of a limit during a part of a shake hold. -/
structure Breach (Id : Type) extends HoldSpan where
  limit : Limit Id
  side : Side
  deriving Repr

variable (limits : List (Limit Id))

namespace Internal

private def breach? (s : Window) (l : Limit Id) (motion : Tween) (side : Side) : Option (Breach Id) :=
  (clip? w s (Exposure.positive (l.gap side motion.start) (l.gap side motion.finish))).map fun c => {c with limit := l,side}

def breachesFor (h : Window × Point) :=
  limits.flatMap fun l =>
    let motion := path first last h.2 l.world
    Side.all.filterMap (breach? w h.1 l motion)

def edgesClear (h : Window × Point) :=
  limits.all fun l =>
    let motion := path first last h.2 l.world
    Side.all.all fun side => (breach? w h.1 l motion side).isNone

theorem edgesClear_iff (h : Window × Point) :
    edgesClear w first last limits h ↔ breachesFor w first last limits h = [] := by
  simp only [edgesClear,breachesFor,List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff,
    List.all_eq_true,Option.isNone_iff_eq_none]

end Internal

/-- Report strict edge violations in the open transition, split at changes in shake. -/
def breaches :=
  (w.partition (Capacity.boundaries camera plan)).flatMap fun s =>
    Internal.breachesFor w first last limits (s,offset camera plan s.start)

namespace Internal

def collectBreaches :=
  (holds camera plan w).flatMap (breachesFor w first last limits)

@[csimp] theorem breaches_fast : @breaches = @collectBreaches := by
  funext Id I camera inst plan w first last limits
  simp only [collectBreaches,holds,List.flatMap_map]
  rfl

end Internal

private theorem mem_breaches (b : Breach Id) :
    b ∈ breaches camera plan w first last limits ↔
      b.limit ∈ limits ∧ ∃ s ∈ w.partition (Capacity.boundaries camera plan),
        let p := path first last (offset camera plan s.start) b.limit.world
        clip? w s (Exposure.positive (b.limit.gap b.side p.start) (b.limit.gap b.side p.finish)) = some b.toHoldSpan := by
  cases b
  simp [breaches,Internal.breachesFor,Internal.breach?,List.mem_flatMap,List.mem_filterMap,Side.mem_all]
  grind

def gapAt (l : Limit Id) (side : Side) (t : Rat) :=
  l.gap side ((path first last (offset camera plan t.floor.toNat) l.world).sample (Tween.phase w t))

theorem breaches_iff (l : Limit Id) (side : Side) (t : Rat) :
    (∃ b ∈ breaches camera plan w first last limits,
      b.limit = l ∧ b.side = side ∧ b.During t) ↔
      l ∈ limits ∧ (w.start : Rat) < t ∧ t < w.stop ∧
        0 < gapAt camera plan w first last l side t := by
  unfold gapAt
  rw [← clip_iff camera plan w
    (find := fun d => let p := path first last d l.world; Exposure.positive (l.gap side p.start) (l.gap side p.finish))
    (Holds := fun d u => 0 < l.gap side ((path first last d l.world).sample u))
    (fun d u => by simpa only [gap_sample] using Exposure.positive_iff _ _ u)]
  constructor
  · rintro ⟨b,mem,rfl,rfl,h⟩
    obtain ⟨ml,s,m,hit⟩ := (mem_breaches ..).mp mem
    exact ⟨ml,s,m,_,hit,h⟩
  · rintro ⟨ml,s,m,c,hit,h⟩
    exact ⟨{c with limit := l,side},(mem_breaches ..).mpr ⟨ml,s,m,hit⟩,rfl,rfl,h⟩

theorem breach_witness {b : Breach Id} (m : b ∈ breaches camera plan w first last limits) :
    b.During b.witness := by
  obtain ⟨_,_,_,hit⟩ := (mem_breaches ..).mp m
  exact clip_witness w hit

theorem breaches_empty_iff :
    breaches camera plan w first last limits = [] ↔
      ∀ l ∈ limits, ∀ side, ∀ t : Rat, (w.start : Rat) < t → t < w.stop →
        gapAt camera plan w first last l side t ≤ 0 := by
  constructor
  · intro empty l ml side t lo hi
    apply Rat.not_lt.mp
    intro hit
    obtain ⟨b,m,_⟩ := (breaches_iff ..).mpr ⟨ml,lo,hi,hit⟩
    simp [empty] at m
  · intro clear
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b m
    obtain ⟨ml,lo,hi,hit⟩ :=
      (breaches_iff camera plan w first last limits b.limit b.side b.witness).mp
        ⟨b,m,rfl,rfl,breach_witness _ _ _ _ _ _ m⟩
    exact Rat.not_lt.mpr (clear _ ml _ _ lo hi) hit


/-- Include both endpoint offsets, even when a new hold begins at the final tick. -/
def checkBounds :=
  (breaches camera plan w first last limits).isEmpty &&
    limits.all fun l => Side.all.all fun side =>
      gapAt camera plan w first last l side w.start ≤ 0 &&
      gapAt camera plan w first last l side w.stop ≤ 0

namespace Internal

-- A hold ending at the stop tick cannot supply the final endpoint's offset.
def withinAt (t : Rat) :=
  let d := offset camera plan t.floor.toNat
  let u := Tween.phase w t
  limits.all fun l =>
    let box := (path first last d l.world).sample u
    Side.all.all fun side => l.gap side box ≤ 0

theorem withinAt_iff (t : Rat) :
    withinAt camera plan w first last limits t ↔
      ∀ l ∈ limits, ∀ side, gapAt camera plan w first last l side t ≤ 0 := by
  simp only [withinAt,List.all_eq_true,Side.mem_all,forall_const,decide_eq_true_eq,gapAt]

private def boundsFast :=
  withinAt camera plan w first last limits w.start &&
  withinAt camera plan w first last limits w.stop &&
  everyHold camera plan w (edgesClear w first last limits)

@[csimp] private theorem checkBounds_fast : @checkBounds = @boundsFast := by
  funext Id I camera inst plan w first last limits
  apply Bool.eq_iff_iff.mpr
  simp only [boundsFast,everyHold_eq,checkBounds,Bool.and_eq_true,List.isEmpty_iff,breaches_fast,
    collectBreaches,List.flatMap_eq_nil_iff,withinAt_iff,List.all_eq_true,edgesClear_iff,
    Side.mem_all,forall_const,decide_eq_true_eq,forall_and]
  exact and_comm

end Internal

theorem checkBounds_iff :
    checkBounds camera plan w first last limits ↔
      ∀ l ∈ limits, ∀ side, ∀ t : Rat, (w.start : Rat) ≤ t → t ≤ w.stop →
        gapAt camera plan w first last l side t ≤ 0 := by
  simp only [checkBounds,Bool.and_eq_true,List.isEmpty_iff,breaches_empty_iff,List.all_eq_true,
    Side.mem_all,forall_const,decide_eq_true_eq]
  have order := Rat.natCast_lt_natCast.mpr w.ordered
  constructor
  · rintro ⟨inside,ends⟩ l m side t lo hi
    have := ends l m side
    by_cases a : t = w.start
    · exact a.symm ▸ this.1
    by_cases b : t = w.stop
    · exact b.symm ▸ this.2
    exact inside l m side t (by grind) (by grind)
  · intro h
    exact ⟨fun l m side t lo hi => h l m side t (Rat.le_of_lt lo) (Rat.le_of_lt hi),
      fun l m side => ⟨h l m side _ (by grind) (by grind),h l m side _ (by grind) (by grind)⟩⟩

end Gamelib.CameraShake
