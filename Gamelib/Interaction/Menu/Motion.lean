import Gamelib.Interaction.Menu.Screen

/-! Motion of the plates of a game interface: slides one after another, a cut between two screens and what the player sees at each tick.

A `Change` builds the picture of each tick as a `Screen`, so all checks of a still screen also work in the middle of a motion. Motion here means a slide or a late appearance.
Plates do not grow, turn or fade. `SRGB.inkContrast` and `Contrast.fadePasses` check a text that fades. -/

namespace Gamelib.Menu

/-- `out` starts fast and ends slowly. -/
inductive Pace where | even | out deriving Repr, BEq, DecidableEq

/-- The share of the way after `t` ticks. -/
def share (pace : Pace) (delay len t : Nat) : Rat :=
  if t < delay then 0 else if len ≤ t-delay then 1 else
    let u : Rat := mkRat (t-delay) len
    match pace with | .even => u | .out => u*(2-u)

/-- One slide between two offsets. A new target can come at each moment. The slide then starts again from the place where the plate is. -/
structure Glide where
  from_ : P
  to_ : P
  start : Nat := 0
  delay : Nat := 0
  len : Nat
  pace : Pace := .out
  deriving Repr

namespace Glide
def at_ (g : Glide) (t : Nat) : P := .mix (share g.pace g.delay g.len (t-g.start)) g.from_ g.to_
def aim (g : Glide) (t : Nat) (target : P) : Glide := {g with from_ := g.at_ t, to_ := target, start := t}
/-- Follow a list of new targets with their ticks. -/
def play (g : Glide) (l : List (Nat × P)) : Glide := l.foldl (fun g x => g.aim x.1 x.2) g

private theorem mix_one (a b : P) : P.mix 1 a b = b := by simp only [P.mix]; cases b; simp; grind
private theorem mix_zero (a b : P) : P.mix 0 a b = a := by simp only [P.mix]; cases a; simp; grind

private theorem play_parts (l : List (Nat × P)) (g : Glide) : (g.play l).delay = g.delay ∧ (g.play l).len = g.len := by
  induction l generalizing g with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih => exact ih (g.aim x.1 x.2)

theorem rests (g : Glide) {t : Nat} (h : g.start+g.delay+g.len ≤ t) : g.at_ t = g.to_ := by
  have a : ¬ t-g.start < g.delay := by omega
  have b : g.len ≤ t-g.start-g.delay := by omega
  simp [at_,share,a,b,mix_one]

/-- After any interruptions, at any ticks, the plate rests at the last target when the delay and the length of one slide have passed. -/
theorem settles (g : Glide) (l : List (Nat × P)) (t : Nat) (p : P) {u : Nat} (h : t+g.delay+g.len ≤ u) : (g.play (l ++ [(t,p)])).at_ u = p := by
  have e : g.play (l ++ [(t,p)]) = (g.play l).aim t p := by simp [play,List.foldl_append]
  have parts := play_parts l g
  rw [e]
  exact rests _ (by simp only [aim]; omega)

/-- An interruption does not move the plate in its own tick. -/
theorem no_jump (g : Glide) (t : Nat) (p : P) (h : 0 < g.delay+g.len) : (g.aim t p).at_ t = g.at_ t := by
  have zero : share g.pace g.delay g.len 0 = 0 := by
    by_cases d : g.delay = 0
    · have n : g.len ≠ 0 := by omega
      cases e : g.pace <;> simp [share,d,n]
    · simp [share,Nat.pos_of_ne_zero d]
  show P.mix (share g.pace g.delay g.len (t-t)) (g.at_ t) p = _
  rw [Nat.sub_self,zero,mix_zero]
end Glide

/-- The way of one element into its screen. It starts `from_` away from its place. With `pops` nobody sees it before `delay`. -/
structure Track where
  element : String
  from_ : P := ⟨0,0⟩
  delay : Nat := 0
  len : Nat := 0
  pace : Pace := .out
  pops : Bool := false
  deriving Repr

def Track.stop (t : Track) : Nat := t.delay+t.len
/-- Tracks for several elements, each one `gap` ticks after the last one. -/
def Track.stagger (elements : List String) (from_ : P) (gap len : Nat) (delay : Nat := 0) : List Track :=
  elements.zipIdx.map fun (element,i) => {element, from_, delay := delay+i*gap, len}
/-- The number of ticks until each element rests. -/
def Track.last (l : List Track) : Nat := l.foldl (fun n t => max n t.stop) 0

/-- Move the elements of a screen. Elements without a track stay in their places. With `leaves` they go the same way out in the same order. -/
def Screen.move (s : Screen) (tracks : List Track) (t : Nat) (leaves : Bool := false) : Screen :=
  {s with elements := s.elements.filterMap fun e => match tracks.find? (·.element == e.name) with
    | none => some e
    | some k =>
      if k.pops && (t < k.delay) != leaves then none else
      let u := share k.pace k.delay k.len t
      let d := k.from_.scale (if leaves then u else 1-u)
      if d == ⟨0,0⟩ then some e else some {e with shape := e.shape.shift d, labels := e.labels.map fun l => {l with at_ := l.at_+d}}}

private theorem last_ge (l : List Track) (n : Nat) : n ≤ l.foldl (fun n t => max n t.stop) n ∧ ∀ k ∈ l, k.stop ≤ l.foldl (fun n t => max n t.stop) n := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    have h := ih (max n x.stop)
    refine ⟨by simp only [List.foldl_cons]; omega,?_⟩
    intro k m
    rcases List.mem_cons.mp m with rfl | m
    · simp only [List.foldl_cons]; omega
    · exact h.2 k m

/-- After the last track has ended, the picture is the still screen. The checks of the still screen then hold for all later ticks. -/
theorem Screen.move_rests (s : Screen) (tracks : List Track) {t : Nat} (h : Track.last tracks ≤ t) : s.move tracks t = s := by
  have all : ∀ e ∈ s.elements, (match tracks.find? (·.element == e.name) with
    | none => some e
    | some k =>
      if k.pops && (t < k.delay) != false then none else
      let u := share k.pace k.delay k.len t
      let d := k.from_.scale (if false then u else 1-u)
      if d == ⟨0,0⟩ then some e else some {e with shape := e.shape.shift d, labels := e.labels.map fun l => {l with at_ := l.at_+d}}) = some e := by
    intro e _
    split
    · rfl
    · rename_i k found
      have stop := (last_ge tracks 0).2 k (List.mem_of_find?_eq_some found)
      have le : k.delay+k.len ≤ t := Nat.le_trans stop h
      have a : ¬ t < k.delay := by omega
      have b : k.len ≤ t-k.delay := by omega
      simp [share,a,b,P.scale,show (1 : Rat)-1 = 0 by grind]
  have keep : ∀ (l : List Element) (f : Element → Option Element), (∀ e ∈ l, f e = some e) → l.filterMap f = l := by
    intro l f hf
    induction l with
    | nil => rfl
    | cons e l ih => rw [List.filterMap_cons,hf e (by simp)]; simp [ih fun x m => hf x (by simp [m])]
  simp only [Screen.move]
  rw [keep _ _ all]

/-- A plate that flies over the whole picture. Behind it the old screen becomes the new one at the tick `swap`. -/
structure Wipe where
  shape : Shape
  fill : Fill
  from_ : P
  to_ : P
  len : Nat
  pace : Pace := .even
  deriving Repr

def Wipe.at_ (w : Wipe) (t : Nat) : Shape := w.shape.shift (.mix (share w.pace 0 w.len t) w.from_ w.to_)

/-- The way from one screen to the next one. The old screen leaves before the tick `swap`, and the tracks of the new one start at it. -/
structure Change where
  old : Screen
  new : Screen
  leave : List Track := []
  enter : List Track := []
  wipe : Option Wipe := none
  swap : Nat := 0
  deriving Repr

/-- A change of a value on the new screen, for example a loss of health. The player must see its place without a cover for `need` ticks from the tick `at_` on. -/
structure News where
  what : String
  place : Convex
  at_ : Nat
  need : Nat
  deriving Repr

inductive Change.Issue where
  /-- The change needs more ticks than the limit. -/
  | long (ticks : Nat)
  /-- The wipe does not cover the picture at the swap, so the player sees the old screen jump. -/
  | gap
  /-- The wipe lies over the picture before its start or after its end. -/
  | stays
  /-- A track names no element of its screen. -/
  | lost (element : String)
  /-- The old screen needs more time than the swap gives it. -/
  | hurried
  /-- The wipe or a moving plate hides the news at this tick. -/
  | hidden (what : String) (tick : Nat)
  /-- An issue of the picture in the middle of the change. -/
  | frame (tick : Nat) (issue : Screen.Issue)
  deriving Repr, BEq

namespace Change
/-- The number of ticks until the new screen is still. -/
def len (c : Change) : Nat := max (c.swap+Track.last c.enter) ((c.wipe.map (·.len)).getD 0)
/-- The picture at a tick. -/
def frame (c : Change) (t : Nat) : Screen :=
  let s := if t < c.swap then c.old.move c.leave t true else c.new.move c.enter (t-c.swap)
  match c.wipe with
  | some w => if t < w.len then {s with elements := s.elements ++ [{name := "wipe", shape := w.at_ t, fill := w.fill, needed := false}]} else s
  | none => s

/-- The wipe, or a plate on its way into the new screen, lies over the place at this tick. A plate that also rests on the place is its ground. -/
private def covers (c : Change) (place : Convex) (t : Nat) : Bool :=
  (match c.wipe with | some w => t < w.len && !(w.at_ t).apart [place] | none => false) ||
  let now := c.new.move c.enter (t-c.swap)
  c.enter.any fun k => t-c.swap < k.stop && match c.new.element? k.element,now.element? k.element with
    | some rest,some e => rest.shape.apart [place] && !e.shape.apart [place]
    | _,_ => false

/-- `most` is the longest change in ticks. For a moving picture the check keeps only texts without enough contrast. Texts under the wipe or outside of the picture are normal there. -/
def issues (c : Change) (look : Look) (most : Nat) (news : List News := []) (l : Screen.Limits := {}) : List Issue :=
  let view := c.new.view
  (if most < c.len then [.long c.len] else []) ++
  (c.leave.filterMap fun k => if (c.old.element? k.element).isNone then some (.lost k.element) else none) ++
  (c.enter.filterMap fun k => if (c.new.element? k.element).isNone then some (.lost k.element) else none) ++
  (if c.swap < Track.last c.leave then [.hurried] else []) ++
  (match c.wipe with
    | none => []
    | some w => (if (w.at_ c.swap).any fun p => view.all p.holds then [] else [.gap]) ++ if (w.at_ 0).apart [view] && (w.at_ w.len).apart [view] then [] else [.stays]) ++
  (news.flatMap fun n => ((List.range' n.at_ n.need).find? fun t => t < c.swap || c.covers n.place t).toList.map (.hidden n.what)) ++
  (List.range c.len).flatMap fun t => ((c.frame t).issues look l).filterMap fun | .faint a b g => some (.frame t (.faint a b g)) | _ => none

/-- The first tick from which the picture has no issue up to the end. The player can read the new screen from then on. -/
def ready (c : Change) (look : Look) (l : Screen.Limits := {}) : Nat :=
  (((List.range (c.len+1)).reverse.takeWhile fun t => c.swap ≤ t && ((c.frame t).issues look l).isEmpty).getLast?).getD (c.len+1)
end Change
end Gamelib.Menu
