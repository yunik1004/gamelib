import Gamelib.Verification.Balance.Lab

/-! Pools of short lines that people say again and again: greetings of villagers, barks of soldiers, comments of a radio host, tips on a loading screen. Each talk takes one line that fits the moment.
Find lines that come back too soon, moments without a line, lines that nobody ever hears, and the time after which a player has heard everything.

This is not a conversation. For a script with replies use `Dialogue.Script` and `DialogueStory`. A line and a moment are types of the game, and `fits` compares them, for example with a condition
of `Almanac`. The checks count lines. A person must judge the words. -/

namespace Gamelib

/-- How the game chooses among the lines that fit and have rested. -/
inductive Chatter.Rule where
  /-- New lines first, then the one that rested longest. Ties follow the order of the list. -/
  | rested
  /-- The first one of the list. Put the special lines first. -/
  | order
  /-- Any of them with the same chance. -/
  | chance
  deriving Repr, DecidableEq, Inhabited

/-- A pool of lines. After a line, the same line rests for `apart` other talks. With zero it can come back at once. -/
structure Chatter (L C : Type) where
  lines : List L
  fits : L → C → Bool
  apart : Nat := 1
  rule : Chatter.Rule := .rested

namespace Chatter
variable {L C : Type} (p : Chatter L C)

/-- `heard` holds for each line the number of the last talk with it. `talk` is the number of the next talk. -/
structure State where
  heard : List (Option Nat)
  talk : Nat := 0
  deriving Repr, Inhabited, DecidableEq
def begin_ : State := {heard := p.lines.map fun _ => none}

/-- The numbers of the lines that the game can take now, with their last talk. -/
def ready (s : State) (c : C) : List (Nat × Option Nat) :=
  ((p.lines.zip s.heard).zipIdx.filter fun ((l,h),_) => p.fits l c && h.all fun t => t + p.apart < s.talk).map fun ((_,h),i) => (i,h)

private def older : Option Nat → Option Nat → Bool
  | none,some _ => true
  | some a,some b => a < b
  | _,none => false
private def longest : List (Nat × Option Nat) → Option (Nat × Option Nat)
  | [] => none
  | x :: l => some (l.foldl (fun b y => if older y.2 b.2 then y else b) x)
/-- The next line, or `none` if no line is ready. -/
def pick (s : State) (c : C) (dice : Lab.Dice) : Option Nat × Lab.Dice :=
  let l := p.ready s c
  match p.rule with
  | .rested => ((longest l).map (·.1),dice)
  | .order => (l.head?.map (·.1),dice)
  | .chance => let (n,dice) := dice.roll l.length; ((l[n]?).map (·.1),dice)
def step (s : State) (c : C) (dice : Lab.Dice) : Option Nat × State × Lab.Dice :=
  let (i,dice) := p.pick s c dice
  (i,⟨match i with | some i => s.heard.set i (some s.talk) | none => s.heard,s.talk+1⟩,dice)
/-- The numbers of the lines in a row of moments. `none` is a moment without a line. -/
def run (moments : List C) (dice : Lab.Dice := .ofSeed 0) : List (Option Nat) :=
  (moments.foldl (init := (([] : List (Option Nat)),p.begin_,dice)) fun (out,s,d) c => let (i,s,d) := p.step s c d; (i :: out,s,d)).1.reverse

private theorem longest_mem {l : List (Nat × Option Nat)} {x : Nat × Option Nat} (h : longest l = some x) : x ∈ l := by
  cases l with
  | nil => cases h
  | cons a l =>
    simp only [longest,Option.some.injEq] at h
    subst h
    have : ∀ (l : List (Nat × Option Nat)) (a : Nat × Option Nat), l.foldl (fun b y => if older y.2 b.2 then y else b) a ∈ a :: l := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        intro a
        rw [List.foldl_cons]
        rcases List.mem_cons.mp (ih (if older b.2 a.2 then b else a)) with h | h
        · split at h <;> simp_all
        · simp [h]
    exact this l a

/-- Whatever the rule is, the line fits the moment, and it has rested for more than `apart` talks. -/
theorem pick_fits {s : State} {c : C} {dice : Lab.Dice} {i : Nat} (h : (p.pick s c dice).1 = some i) :
    ∃ l, p.lines[i]? = some l ∧ p.fits l c = true ∧ ∀ t, s.heard[i]? = some (some t) → t + p.apart < s.talk := by
  have mem : ∃ o, (i,o) ∈ p.ready s c := by
    unfold pick at h
    split at h
    · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨x.2,longest_mem hx⟩
    · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨x.2,List.mem_of_head? hx⟩
    · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨x.2,List.mem_of_getElem? hx⟩
  obtain ⟨o,mem⟩ := mem
  obtain ⟨⟨⟨l,q⟩,j⟩,m,e⟩ := List.mem_map.mp mem
  obtain ⟨m,ok⟩ := List.mem_filter.mp m
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  have at_ := List.mem_zipIdx_iff_getElem?.mp m
  simp only [List.getElem?_zip_eq_some] at at_
  simp only [Bool.and_eq_true] at ok
  refine ⟨l,at_.1,ok.1,fun t ht => ?_⟩
  rw [at_.2] at ht
  cases ht
  simpa using ok.2

/-! ## Checks. The numbers of lines and talks count from zero. -/

/-- Lines that fit none of the listed moments. If the list holds every moment of the game, no player can hear them, whatever the rule is. -/
def never (moments : List C) : List Nat := ((p.lines.zipIdx).filter fun (l,_) => !moments.any (p.fits l)).map (·.2)
/-- Such a line really never comes. -/
theorem never_silent {moments : List C} {i : Nat} (h : i ∈ p.never moments) {s : State} {c : C} (mem : c ∈ moments) {dice : Lab.Dice} : (p.pick s c dice).1 ≠ some i := by
  intro hit
  obtain ⟨l,at_,ok,_⟩ := p.pick_fits hit
  obtain ⟨⟨k,j⟩,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨m,no⟩ := List.mem_filter.mp m
  have := List.mem_zipIdx_iff_getElem?.mp m
  simp only at at_ this
  rw [this] at at_
  cases at_
  simp only [Bool.not_eq_true',List.any_eq_false] at no
  exact no c mem ok
/-- Lines that no run played. `never` finds the ones without a moment. The others lose against other lines, or they need more talks. -/
def unheard (runs : List (List (Option Nat))) : List Nat := (List.range p.lines.length).filter fun i => !runs.any (·.contains (some i))
/-- Talks of a run without a line. -/
def silences (run : List (Option Nat)) : List Nat := (run.zipIdx.filter (·.1.isNone)).map (·.2)
/-- The shortest way between two equal lines, in talks. It is `none` if no line comes twice. -/
def echo? (run : List (Option Nat)) : Option Nat :=
  (run.zipIdx.filterMap fun (x,i) => x.bind fun _ => ((run.drop (i+1)).findIdx? (· == x)).map (·+1)).min?
/-- The number of talks up to the last new line. After that the player hears only old ones. -/
def lastNew (run : List (Option Nat)) : Nat :=
  (run.foldl (init := (([] : List Nat),0,0)) fun (seen,last,i) x => match x with
    | some k => if seen.contains k then (seen,last,i+1) else (k :: seen,i+1,i+1)
    | none => (seen,last,i+1)).2.1
/-- Moments with fewer than `least` fitting lines, by their number in the list. There a player hears the same words soon. -/
def thin (moments : List C) (least : Nat) : List Nat := (moments.zipIdx.filter fun (c,_) => p.lines.countP (p.fits · c) < least).map (·.2)

end Chatter
end Gamelib
