import Gamelib.Interaction.Menu.Style

/-! Count flashes for players with photosensitive epilepsy, after the general and the red flash threshold of the Web Content Accessibility Guidelines (WCAG) 2.1, criterion 2.3.1.

The rule, as this module reads it: A general flash is a pair of opposing changes of the relative luminance by at least a tenth of the greatest luminance, where the darker picture lies below 0.80.
A red flash is a pair of opposing changes with a saturated red. More than three flashes of one kind in any second are not allowed, unless the flashing parts take at most 0.006
steradian within any ten degrees of the view. A saturated red has at least 0.8 of its linear light in the red channel. The older note to the criterion counts a change if `320*(R-G-B)`, not below zero, changes by more than 20.
The note in "Understanding WCAG 2.2" counts a change to or from a saturated red if the colors lie more than 0.2 apart in the CIE 1976 chromaticity diagram. `red` takes the greater result of both.

The check follows sample points and counts an odd change as a whole flash, so it is a little stricter than the rule. Fine patterns such as stripes have rules of their own, and
no calculation replaces a test tool for photosensitivity on the finished video. Read the current text of the criterion before a release. -/

namespace Gamelib.Menu.Flash

/-- Follow a number over time. Give the ticks at which it has moved by `step` against its last turn. `counts` decides from the lower and the higher value whether the change counts. -/
def swings (l : List (Nat × Float)) (step : Float) (counts : Float → Float → Bool := fun _ _ => true) : List Nat := Id.run do
  let some (_,first) := l.head? | return []
  let mut (low,high) := (first,first)
  let mut up : Option Bool := none
  let mut out := #[]
  for (t,x) in l do
    if up != some true && step ≤ x-low && counts low x then
      out := out.push t
      (up,low,high) := (some true,x,x)
    else if up != some false && step ≤ high-x && counts x high then
      out := out.push t
      (up,low,high) := (some false,x,x)
    else (low,high) := (min low x,max high x)
  return out.toList

/-- Flashes in the worst second. Two swings make a flash, and one swing alone counts as one too. -/
def worst (swings : List Nat) (rate : Nat) : Nat :=
  ((swings.map fun t => swings.countP fun u => t ≤ u && u < t+rate).foldl max 0+1)/2

/-- General flashes in the worst second, for the colors of one place. Each color holds from its tick on. -/
def general (l : List (Nat × RGB)) (rate : Nat) : Nat :=
  worst (swings (l.map fun (t,c) => (t,(Vision.gray.see c).1)) 0.1 fun low _ => low < 0.8) rate

private def redness (c : RGB) : Float := let (r,g,b) := Vision.full.see c; 320*max 0 (r-g-b)
/-- The place of a color in the CIE 1976 chromaticity diagram. Black gets the place of white. -/
def chroma (c : RGB) : Float × Float :=
  let (r,g,b) := Vision.full.see c
  let x := 0.4124*r + 0.3576*g + 0.1805*b
  let y := 0.2126*r + 0.7152*g + 0.0722*b
  let z := 0.0193*r + 0.1192*g + 0.9505*b
  let n := x + 15*y + 3*z
  if n < 1e-9 then (0.1978,0.4683) else (4*x/n,9*y/n)

/-- Ticks at which a color lies more than 0.2 from the color of the last such tick in the chromaticity diagram, if one of both is a saturated red. -/
def reddish (l : List (Nat × RGB)) : List Nat := Id.run do
  let saturated (c : RGB) : Bool := let (r,g,b) := Vision.full.see c; 0 < r && 0.8*(r+g+b) ≤ r
  let some (_,first) := l.head? | return []
  let mut last := first
  let mut out := #[]
  for (t,c) in l do
    let (a,b) := (chroma last,chroma c)
    if (saturated last || saturated c) && 0.2 < ((a.1-b.1)*(a.1-b.1) + (a.2-b.2)*(a.2-b.2)).sqrt then
      out := out.push t
      last := c
    -- A slow way from red to another color counts from the red, and a color that is not red moves the start.
    else if !saturated last then last := c
  return out.toList

/-- Red flashes in the worst second. A color that is not a saturated red counts as zero, so a change
between a saturated and another red can count more than in the rule. -/
def red (l : List (Nat × RGB)) (rate : Nat) : Nat :=
  let saturated (c : RGB) : Bool := let (r,g,b) := Vision.full.see c; 0 < r && 0.8*(r+g+b) ≤ r
  max (worst (swings (l.map fun (t,c) => (t,if saturated c then redness c else 0)) 20.000001) rate) (worst (reddish l) rate)

/-- Show at most one new picture each `gap` ticks. The presses act at once, but a picture that comes too early waits and then shows the newest state. `next` is the first free tick,
and the presses must be in the order of time. The answer lists the ticks of the pictures. -/
def paced (gap next : Nat) : List Nat → List Nat
  | [] => []
  | p :: l => max p next :: paced gap (max p next+gap) (l.dropWhile (· ≤ max p next))
termination_by l => l.length
decreasing_by
  have := (List.dropWhile_sublist (l := l) (· ≤ max p next)).length_le
  simp only [List.length_cons]; omega

private theorem paced_ge (gap next : Nat) (l : List Nat) : ∀ t ∈ paced gap next l, next ≤ t := by
  fun_induction paced gap next l with
  | case1 => simp
  | case2 next p l ih =>
    intro t m
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := ih t m; omega

/-- Two pictures always lie at least `gap` ticks apart, however fast the player is. With 60 ticks in a second and a gap of 10, no place can flash more than three times in a second. -/
theorem paced_apart (gap next : Nat) (l : List Nat) : (paced gap next l).Pairwise fun a b => a+gap ≤ b := by
  fun_induction paced gap next l with
  | case1 => simp
  | case2 next p l ih => exact List.pairwise_cons.mpr ⟨paced_ge _ _ _,ih⟩

/-- No press stays without a picture. -/
theorem paced_shows (gap next : Nat) (l : List Nat) : ∀ p ∈ l, ∃ t ∈ paced gap next l, p ≤ t := by
  fun_induction paced gap next l with
  | case1 => simp
  | case2 next p l ih =>
    intro q m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,by omega⟩
    by_cases h : q ∈ l.dropWhile (· ≤ max p next)
    · obtain ⟨t,a,b⟩ := ih q h; exact ⟨t,List.mem_cons_of_mem _ a,b⟩
    · refine ⟨_,List.mem_cons_self,?_⟩
      have split := List.takeWhile_append_dropWhile (p := (· ≤ max p next)) (l := l)
      rw [← split,List.mem_append] at m
      have all := List.all_takeWhile (p := (· ≤ max p next)) (l := l)
      simpa using List.all_eq_true.mp all q (m.resolve_right h)

/-- The worst result of a set of places: the greatest number of flashes at one place, and the share of the places with more flashes than `most`. -/
structure Report where
  flashes : Nat
  red : Nat
  share : Float
  deriving Repr

def report (places : List (List (Nat × RGB))) (rate : Nat) (most : Nat := 3) : Report :=
  let n := places.map fun l => (general l rate,red l rate)
  ⟨(n.map (·.1)).foldl max 0,(n.map (·.2)).foldl max 0,(n.countP fun (a,b) => most < a || most < b).toFloat/(max 1 n.length).toFloat⟩

/-- `area` is the area of the whole picture in square units. The check adds all flashing places, wherever they are in the view, so it is stricter than the rule. -/
def Report.safe (r : Report) (d : Device) (area : Rat) (most : Nat := 3) (solid : Float := 0.006) : Bool :=
  (r.flashes ≤ most && r.red ≤ most) || r.share*d.solid area ≤ solid
end Gamelib.Menu.Flash
