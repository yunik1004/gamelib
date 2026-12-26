import Gamelib.Interaction.LaneChart.Chart

/-! Judge the time of a touch. Compare the windows with the device, and find notes that claim the same touch.

All times are milliseconds. A window `w` accepts errors from `-w` to `w`. A late touch has a positive error. -/

namespace Gamelib.LaneChart

/-- The grade of an error: the position of the first window that accepts it, or the number of windows for a miss. The windows must rise. -/
def grade (windows : List Nat) (error : Int) : Nat := windows.findIdx (error.natAbs ≤ ·)

/-- A device. `touch` and `frame` are rates in hertz. The game reads touches at the touch rate. If `stamped` is true, the game uses the time of the touch. Otherwise it uses the time of the next
frame. `delay` is the constant delay of the sound against the clock of the game, and `offset` is the correction from the settings of the player. -/
structure Rig where
  name : String
  touch : Nat
  frame : Nat
  stamped : Bool := true
  delay : Int := 0
  offset : Int := 0
  deriving Repr, DecidableEq, Inhabited

namespace Rig
variable (r : Rig)
/-- The error that the device adds lies in a span of this length. A rate of zero counts as one hertz. -/
def blur : Rat := 1000/(max 1 r.touch : Nat) + if r.stamped then 0 else 1000/(max 1 r.frame : Nat)
/-- The least and the greatest error that the device adds to the touch of a player who follows the sound. -/
def error : Rat × Rat := let c : Rat := (r.delay - r.offset : Int); (c,c + r.blur)
/-- The error that the device adds in the worst case. -/
def worst : Rat := max r.error.1.abs r.error.2.abs
/-- The part of a window that the device leaves to the player. -/
def left (window : Nat) : Rat := window - r.worst
/-- The offset in whole steps that puts the span of errors around zero. -/
def calibrate (step : Nat := 1) : Rig :=
  let step := max 1 step
  {r with offset := (((r.delay : Rat) + r.blur/2)/step + 1/2).floor*step}

/-- A player inside the part that is left stays inside the window, whatever the device adds. -/
theorem left_sound {window : Nat} {player device : Rat} (inside : player.abs ≤ r.left window) (low : r.error.1 ≤ device) (high : device ≤ r.error.2) :
    (player+device).abs ≤ window := by
  have hd : device.abs ≤ r.worst := by
    simp only [worst]
    grind [Rat.abs]
  simp only [left] at inside
  grind [Rat.abs]
end Rig

/-- Pairs of notes that can claim the same touch. `window` is the widest window. A touch counts for a note if it is at most `reach` lanes away. Zero means that only its own lane counts. -/
def contested (window reach : Nat) (hits : List Hit) : List (Nat × Nat) :=
  hits.flatMap fun a => hits.filterMap fun b =>
    if a.row < b.row && (a.start ≤ b.start+2*window && b.start ≤ a.start+2*window) && (a.lane ≤ b.lane+2*reach && b.lane ≤ a.lane+2*reach) then some (a.row,b.row) else none

/-- Without a contested pair, one touch lies in the window of at most one note. -/
theorem contested_nil {window reach : Nat} {hits : List Hit} (h : contested window reach hits = []) {a b : Hit} (ha : a ∈ hits) (hb : b ∈ hits) (other : a.row ≠ b.row)
    {time lane : Nat} (ta : a.start ≤ time+window ∧ time ≤ a.start+window) (tb : b.start ≤ time+window ∧ time ≤ b.start+window)
    (la : a.lane ≤ lane+reach ∧ lane ≤ a.lane+reach) (lb : b.lane ≤ lane+reach ∧ lane ≤ b.lane+reach) : False := by
  have one : ∀ {a b : Hit}, a ∈ hits → b ∈ hits → a.row < b.row →
      ¬ ((a.start ≤ b.start+2*window ∧ b.start ≤ a.start+2*window) ∧ a.lane ≤ b.lane+2*reach ∧ b.lane ≤ a.lane+2*reach) := by
    intro a b ha hb lt k
    have := List.filterMap_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h a ha) b hb
    simp [lt,k.1,k.2] at this
  rcases Nat.lt_or_gt_of_ne other with lt | lt
  · exact one ha hb lt ⟨⟨by omega,by omega⟩,by omega,by omega⟩
  · exact one hb ha lt ⟨⟨by omega,by omega⟩,by omega,by omega⟩

/-- A hint for the settings: the middle error of a play, if it has at least `least` errors and the middle is at least `far` from zero. Add it to the offset. -/
def advice (errors : List Int) (least : Nat := 30) (far : Nat := 8) : Option Int := do
  let l := errors.mergeSort
  let middle ← l[l.length/2]?
  if least ≤ l.length && far ≤ middle.natAbs then some middle else none
end Gamelib.LaneChart
