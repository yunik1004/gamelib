import VersoManual
import Gamelib.Interaction.Contrast
import Gamelib.Interaction.Contrast.Basic
import Gamelib.Interaction.LightLayer
import Gamelib.Interaction.Palette
import Gamelib.Interaction.Palette.Basic
import Gamelib.Interaction.SRGB
import Gamelib.Interaction.SRGB.Channel
import Gamelib.Interaction.TextFade
import Gamelib.Presentation.RGB
import Gamelib.Verification.Search

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Interface and contrast" =>
%%%
tag := "systems-interface-and-contrast"
%%%

# Check assets and controls
%%%
tag := "systems-check-assets-and-controls"
%%%

- Use `Assembly.appearance` after checking `Assembly.issues`. It follows a mounting path and compares the material and color on the same part.
- Define persistent music and effects in `Presentation.active` and one-shot animations in `cues`. The contract expects stops in old list order, starts in new list order, then one-shot events. Shared tracks continue. It checks asset and channel bindings on both sides. Use `Presentation.missingCues` to check required channels across declared transitions, including edges outside a test run. Use `System.breach` to locate the first missing stop or cue.
- Supply a widget ID, control, point and action to `Panel.diagnose`. A disabled overlay can block another widget. `diagnose_sound` connects a passing probe to the real input binding. Use `Panel.accessible` to search for a state where a required target fails.
- Use `Panel.unnamed` for blank labels and `Panel.focusAudit` for keyboard or controller routes. The audit respects first-match priority before excluding edges through hidden or disabled widgets. These checks cover the supplied probes, labels and focus graph. They leave screen reader behavior and rendered contrast for separate tests.

# Decode linear RGB bytes
%%%
tag := "systems-linear-rgb-bytes"
%%%

Use `RGB.relativeLuminance` when the asset format specifies how to decode each byte to linear light in the sRGB primaries. For bytes already linear in intensity, divide by 255. For encoded sRGB bytes, use {ref "systems-check-opaque-srgb-colors"}[the sRGB decoder].

Import `Gamelib.Presentation.RGB`.

```lean
namespace SystemsExamples.LinearRGBBytes
open Gamelib

def linear (v : UInt8) : Rat := (v.toNat : Rat) / 255
def green : RGB := ⟨0,255,0⟩

#guard green.relativeLuminance linear == some (7152/10000)
#guard (RGB.mk 85 85 85).relativeLuminance linear == some (1/3)
#guard green.relativeLuminance (fun v => (v.toNat : Rat) / 100) == none
end SystemsExamples.LinearRGBBytes
```

The last decoder maps 255 above one. A single channel outside the closed unit interval rejects the color before weighting. `RGB.relativeLuminance_bounds` proves that every successful result lies between zero and one, inclusive.

# Check opaque sRGB colors
%%%
tag := "systems-check-opaque-srgb-colors"
%%%

Use `SRGB.contrast` for two opaque 8-bit sRGB colors. At a minimum ratio of 9/2, changing all three channels by one can change the result.

Import `Gamelib.Interaction.SRGB`.

```lean
namespace SystemsExamples.CheckOpaqueSrgbColors
open Gamelib

def white : RGB := ⟨255,255,255⟩
def gray (v : UInt8) : RGB := ⟨v,v,v⟩

#guard SRGB.contrast (gray 118) white (9/2) == .pass
#guard SRGB.contrast (gray 119) white (9/2) == .fail
#guard SRGB.contrast (gray 118) white (9/2) 2 == .uncertain
#guard SRGB.iterationsFor (9/2) (1/1000) == some 17
#guard SRGB.uncertaintyBound (9/2) 16 ≥ 1/1000
#guard SRGB.uncertaintyBound (9/2) 17 < 1/1000
def blue : RGB := ⟨55,114,210⟩
#guard SRGB.rampContrast (gray 0) blue white (9/2) 17 == .uncertain
#guard SRGB.rampContrast (gray 0) blue white (9/2) 26 == .fail
end SystemsExamples.CheckOpaqueSrgbColors
```

The last argument controls precision and defaults to 24 bisections. The [sRGB conversion in the W3C contrast definition](https://www.w3.org/WAI/WCAG22/Understanding/contrast-minimum.html) raises a normalized value to the power 12/5. `SRGB.channel` bounds that result by comparing fifth powers against a twelfth power. `channel_spec` proves both bounds, and `luminance_width` bounds the width of the weighted interval by `1 / 2^iterations`.

`SRGB.contrast_spec` proves that a pass or failure holds for every pair of rational luminances inside the computed intervals. Increase the iteration count if the result is `.uncertain`. An exact boundary may remain unresolved. A threshold below one returns `.invalid`. For a translucent backplate, use the linear-light model below.

Use {name Gamelib.SRGB.iterationsFor}`iterationsFor` to choose a precision before checking a palette. It returns the least number of bisections that makes {name Gamelib.SRGB.uncertaintyBound}`uncertaintyBound` strictly smaller than the requested margin. A minimum below one or a nonpositive margin returns `none`. The margin uses contrast ratio units.

For a minimum of `9/2`, an uncertain result after 17 bisections puts the exact ratio less than `1/1000` from the minimum. Many pairs resolve sooner. The same bound covers translucent ink and the lowest contrast over a linear-light background transition. The margin never changes the pass threshold. In the blue-to-white transition above, black text gets an uncertain verdict at 17 bisections and fails at 26.

The optional mathlib project in `proofs/` checks the real contrast ratios. Import `GamelibProofs.SRGB` there. In the `Gamelib.SRGB` namespace, `contrast_real` proves that gray 118 on white reaches `9/2` and gray 119 falls below it when applied to the two definite verdicts above. `inkContrast_real` covers linear-light blending and `rampContrast_real` covers the full closed background interval. A failing transition can include a luminance that no rendered frame samples.

## Decode a single channel
%%%
tag := "systems-srgb-channel"
%%%

Codes zero through ten and pure white have exact values at every precision. Each bisection halves the interval for other codes. The full `Gamelib.Interaction.SRGB` module also exports these channel definitions.

Import `Gamelib.Interaction.SRGB.Channel`.

```lean
namespace SystemsExamples.ChannelBounds
open Gamelib.SRGB

#guard channel 0 0 == ⟨0,0⟩
#guard channel 255 0 == ⟨1,1⟩
#guard (channel 10).low == (channel 10).high
#guard (channel 11 6).high - (channel 11 6).low == 1/64

example (v : UInt8) :
    (channel v 6).low ≤ (channel v 24).low ∧ (channel v 24).high ≤ (channel v 6).high :=
  channel_refines v (by decide)
end SystemsExamples.ChannelBounds
```

# Check translucent sRGB colors
%%%
tag := "systems-translucent-srgb"
%%%

A half-opacity white icon on black reaches a contrast ratio of 11. Reversing the colors gives only 21/11. Both pixels have the same blended luminance, but the background changes.

Import `Gamelib.Interaction.SRGB`.

```lean
namespace SystemsExamples.TranslucentIcon
open Gamelib

def gray (v : UInt8) : RGB := ⟨v,v,v⟩
#guard SRGB.inkContrast (gray 255) (gray 0) (1/2) 11 == .pass
#guard SRGB.inkContrast (gray 0) (gray 255) (1/2) 2 == .fail
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) 3 2 == .uncertain
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) 3 == .pass
#guard SRGB.inkContrast (gray 255) (gray 0) (3/2) 2 == .invalid

-- The same pair straddles the threshold at 11 bisections.
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) (67/20) 11 == .uncertain
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) (67/20) 12 == .pass

example (ink scene : RGB) (opacity ratio : Rat)
    (ok : SRGB.inkContrast ink scene opacity ratio 6 = .pass) :
    SRGB.inkContrast ink scene opacity ratio 24 = .pass := by
  rw [SRGB.inkContrast_stable ink scene opacity ratio (show 6 ≤ 24 by decide)
    (by simp [ok]),ok]
end SystemsExamples.TranslucentIcon
```

Pass the foreground, opaque background, opacity and minimum ratio in that order. Use this check when the renderer blends in linear light. The same background luminance enters both the blend and the ratio. The minimum is inclusive. Opacity must lie between zero and one inclusive and the minimum must be at least one.

Increase the final argument to narrow the luminance intervals. The default is 24 bisections. A threshold on an interval boundary can remain uncertain. {name Gamelib.SRGB.inkContrast_spec}`inkContrast_spec` proves definite results for every rational luminance pair in the intervals. At opacity one, {name Gamelib.SRGB.inkContrast_opaque}`inkContrast_opaque` gives the same verdict as `SRGB.contrast` at the same precision.

With fixed colors, opacity and threshold, increasing precision preserves every verdict except that `uncertain` can become definite. The computed channel and luminance intervals can only shrink. See {name Gamelib.SRGB.contrast_stable}`contrast_stable`, {name Gamelib.SRGB.inkContrast_stable}`inkContrast_stable` and {name Gamelib.SRGB.rampContrast_stable}`rampContrast_stable`.

For requests of 12 or more bisections, compiled checks try six first. An uncertain result triggers another comparison at the requested precision. The decoder stores intervals at six and 24 bisections for each byte on demand. For example, a request for 25 bisections starts from the 24-step interval and performs one more bisection. Lean proves that resuming and starting from scratch give the same bounds.

# Check a background transition behind a label
%%%
tag := "systems-check-a-background-transition-behind-a-label"
%%%

A gray label clears a contrast ratio of 4 on both black and white. During a linear-light crossfade between those backgrounds, the scene reaches the label’s luminance. The ratio drops to 1.

Import `Gamelib.Interaction.SRGB`.

```lean
namespace SystemsExamples.CheckABackgroundTransitionBehindALabel
open Gamelib

def gray (v : UInt8) : RGB := ⟨v,v,v⟩
#guard SRGB.contrast (gray 118) (gray 0) 4 == .pass
#guard SRGB.contrast (gray 118) (gray 255) 4 == .pass
#guard SRGB.rampContrast (gray 118) (gray 0) (gray 255) 4 == .fail

-- White text stays readable when the background stops at gray 118.
#guard SRGB.rampContrast (gray 255) (gray 0) (gray 118) (9/2) == .pass
#guard SRGB.rampContrast (gray 255) (gray 0) (gray 119) (9/2) == .fail
end SystemsExamples.CheckABackgroundTransitionBehindALabel
```

Use `rampContrast` for constant opaque text over a background that covers the closed luminance interval between two opaque colors. The order of the endpoints does not matter. For a hard cut, check the two colors separately. Interpolating encoded sRGB bytes can follow a different luminance path.

`rampContrast_spec` connects each definite verdict to `Contrast.passes` for every rational choice of luminances inside the three decoding bounds. A failure means some background in the interval misses the threshold. It does not identify a rendered frame. Increase the optional bisection count for an uncertain verdict.

# Locate unreadable ticks over layered backgrounds
%%%
tag := "systems-locate-unreadable-ticks-over-layered-backgrounds"
%%%

An opaque label has luminance `1/5` and requires a contrast ratio of 4. The background rises from black to white over 80 ticks. At ticks 1 and 76 the ratio equals 4, so both ticks pass. An opaque black panel restores contrast at ticks 4 and 5.

Import `Gamelib.Interaction.LightLayer`.

```lean
namespace SystemsExamples.LocateUnreadableTicksOverLayeredBackgrounds
open Gamelib

def view : Window := ⟨0,81,by decide⟩
def ramp : LightLayer := {slot := view, shade := 1, fade := {rise := 80}}
def panel : LightLayer := {slot := ⟨4,6,by decide⟩, shade := 0}
def gaps := LightLayer.lowContrast [ramp,panel] 0 (1/5) 4 view
#guard gaps.map (fun w => (w.start,w.stop)) == [(2,4),(6,76)]
#guard Window.totalTicks gaps == 72
#guard Window.continuous gaps 70
#guard !Window.continuous gaps 71

-- A one-tick change skips the intermediate luminances.
#guard (LightLayer.lowContrast [{ramp with fade := {rise := 1}}] 0 (1/5) 4 view).isEmpty
end SystemsExamples.LocateUnreadableTicksOverLayeredBackgrounds
```

Supply {ref "audio-count-pulses-after-alpha-blending"}[layers in drawing order], the scene luminance, the ink luminance, the minimum ratio and the observation window. Use linear-light values at one point behind constant opaque text. A scene or ink luminance outside `[0,1]` or a minimum below 1 flags the entire window.

`lowContrast_iff` characterizes the flagged ticks. Each run includes its start and excludes its stop. For valid inputs, `lowContrastTicks_eq` proves the total matches a tick-by-tick count. `lowContrastContinuous_iff` checks for an uninterrupted stretch of at least the requested length. The search skips intervals whose brightness bounds settle the result and can visit every tick in the worst case.

# Fade a label and its background together
%%%
tag := "systems-fade-a-label-and-its-background-together"
%%%

A white label fades in over 10 ticks. The sky behind it fades from black to white over 20 ticks. The label reaches the required ratio of 2 at tick 2 and falls below it at tick 9 as the sky brightens.

Import `Gamelib.Interaction.LightLayer`.

```lean
namespace SystemsExamples.FadeALabelAndItsBackgroundTogether
open Gamelib

def view : Window := ⟨0,21,by decide⟩
def sky : LightLayer := {slot := view, shade := 1, fade := {rise := 20}}
def label : LightLayer := {slot := view, shade := 1, fade := {rise := 10}}
def gaps := label.fadingGaps [sky] 0 2 view

#guard label.ratioAt [sky] 0 2 == 11/5
#guard gaps.map (fun w => (w.start,w.stop)) == [(0,2),(9,21)]
#guard (label.readableRuns [sky] 0 2 view).map (fun w => (w.start,w.stop)) == [(2,9)]
#guard Window.totalTicks gaps == 14
#guard Window.continuous gaps 12
#guard !Window.continuous gaps 13
end SystemsExamples.FadeALabelAndItsBackgroundTogether
```

Pass the foreground separately. `ratioAt` compares the composite with the label against the same scene without it. The foreground opacity equals its fade gain times its configured opacity. Outside its slot the ratio is 1. Choose the observation window to cover the ticks when the label must be readable.

`fadingGaps_spec` proves that the runs are separate and cover exactly the failing ticks. Invalid scene luminance or a target below 1 flags the whole window. `readableRuns` returns the complementary intervals and gives an empty list for invalid inputs. Use these intervals to {ref "text-keep-captions-readable-through-background-effects"}[budget caption reading time]. For valid inputs, `fadingGapTicks_eq` and `fadingGapContinuous_iff` justify the total and uninterrupted duration checks. The search uses `SRGB.compareBounds` on linear luminance intervals. It {ref "audio-sample-a-timeline-by-subdividing-windows"}[subdivides uncertain windows] until it can decide the result.

# Repair a shared UI palette
%%%
tag := "systems-repair-a-shared-ui-palette"
%%%

A menu uses the same text color on idle and focused buttons. The existing gray fails on both white backgrounds. Recoloring the text once fixes both states. Changing both backgrounds would take two edits.

Import `Gamelib.Interaction.Palette`.

```lean
namespace SystemsExamples.RepairASharedUiPalette
open Gamelib

inductive Role where
  | text | idle | focused
  deriving DecidableEq, Repr

open Role

def white : RGB := ⟨255,255,255⟩
def black : RGB := ⟨0,0,0⟩
def gray : RGB := ⟨119,119,119⟩

def menu : Palette Role where
  pairs := [(text,idle,9/2),(text,focused,9/2)]
  original := fun role => if role == text then gray else white
  choices := fun role => if role == text then [gray,black] else [white,black]

#guard (menu.issues menu.original).length == 2
private def checkResult1 : Bool :=
  match menu.repair with
    | some xs => menu.changed xs == [text] && menu.resolve xs text == black &&
        (menu.issues (menu.resolve xs)).isEmpty
    | none => false
#guard checkResult1

def cost (role : Role) := if role == text then 5 else 1

private def checkResult2 : Bool :=
  match menu.repairWith cost with
    | some xs => menu.changed xs == [idle,focused] && menu.changeCost cost xs == 2 &&
        menu.resolve xs text == gray && (menu.issues (menu.resolve xs)).isEmpty
    | none => false
#guard checkResult2

def charcoal : RGB := ⟨48,48,48⟩
def theme := {menu with choices := fun role =>
  if role == text then [gray,black,charcoal] else [white]}

def price (role : Role) (c : RGB) : Nat :=
  if c == theme.original role then 0 else if c == charcoal then 1 else 4

private def checkResult3 : Bool :=
  (theme.choose price).any fun (xs,total) =>
    total == 1 && theme.resolve xs text == charcoal
#guard checkResult3
end SystemsExamples.RepairASharedUiPalette
```

Import `Gamelib.Interaction.Palette.Basic` to audit a fixed palette without loading the search algorithms. Each requirement gives two roles and an inclusive minimum contrast ratio. Reuse a role to share one color across widgets or states. Include the original color in its choices to allow keeping it, or supply only that color to lock it. Roles absent from all pairs keep their original colors.

`Palette.issues` reports each failed, unresolved or invalid comparison in declaration order. `repair` selects only definite passes at the configured precision. A result of `none` excludes every assignment with definite passes among the supplied choices. Increasing `iterations` can resolve uncertain comparisons. Empty candidate lists for referenced roles and invalid thresholds also prevent a solution.

`repair_spec` proves that the chosen assignment minimizes the number of changed roles. Equal-cost assignments can differ in hue. `repair_contrast` proves that the resolved colors satisfy each declared comparison throughout their computed luminance bounds. The search can grow exponentially with the number of roles.

## Budget for shared colors
%%%
tag := "systems-budget-for-shared-colors"
%%%

Changing the shared text costs five units in this example. Each background costs one. `repairWith cost` keeps the gray text and changes both backgrounds to black for two units. `changeCost` charges each changed role once even when several comparisons use it. A zero cost permits a free change. To forbid changes, give that role a single choice.

`repairWith_spec` proves minimum cost among assignments that pass every comparison. `repairWith_budget_iff` proves that a valid assignment fits the budget exactly when the returned solution fits it. `repairWith_contrast` gives the same luminance guarantee as `repair_contrast`. The cost depends on the role and applies to any replacement color. Ties can yield different numbers of edits.

See the example in {ref "systems-repair-a-shared-ui-palette"}[Repair a shared UI palette].

## Price individual colors
%%%
tag := "systems-price-individual-colors"
%%%

Use `Palette.choose` when some replacements cost more than others. In the example, the backgrounds stay white. Both black and charcoal pass the contrast checks. Charcoal costs one unit and black costs four. The function charges for each referenced role once, including unchanged colors. Set the original color's price to zero to keep it for free.

`choose_spec` proves that every selected pair passes and that the total is minimal among the declared choices. A result of `none` rules out all assignments with definite passes at the chosen precision.

See the example in {ref "systems-repair-a-shared-ui-palette"}[Repair a shared UI palette].

## Check a palette budget at low precision
%%%
tag := "systems-palette-budget-precision"
%%%

Gray text costs one unit and black costs four. The white background is free. With two iterations, the contrast check leaves gray unresolved. A budget of four buys a definite pass. A budget of one leaves a candidate to check again.

Import `Gamelib.Interaction.Palette`.

```lean
namespace SystemsExamples.PaletteBudget
open Gamelib

def black : RGB := ⟨0,0,0⟩
def white : RGB := ⟨255,255,255⟩

def plan (v : UInt8) (n : Nat) : Palette Nat where
  pairs := [(0,1,9/2)]
  original := fun i => if i == 0 then ⟨v,v,v⟩ else white
  choices := fun i => if i == 0 then [⟨v,v,v⟩,black] else [white]
  iterations := n

def price (i : Nat) (c : RGB) : Nat :=
  if i == 1 then 0 else if c == black then 4 else 1

#guard ((plan 118 2).choosePlausible price).map Prod.snd == some 1
#guard ((plan 118 2).choose price).map Prod.snd == some 4
#guard (plan 118 2).checkBudget price 4 == .within [(0,black),(1,white)] 4
#guard (plan 118 2).checkBudget price 1 == .uncertain [(0,⟨118,118,118⟩),(1,white)] 1
#guard (plan 118 24).checkBudget price 1 == .within [(0,⟨118,118,118⟩),(1,white)] 1
#guard (plan 119 2).checkBudget price 1 == .uncertain [(0,⟨119,119,119⟩),(1,white)] 1
#guard (plan 119 24).checkBudget price 1 == .impossible

end SystemsExamples.PaletteBudget
```

`checkBudget` includes the limit and prefers the cheapest definite pass. If none fits, `.uncertain` returns the cheapest affordable selection with no failed or invalid comparisons. At 24 iterations gray 118 passes and gray 119 fails. An unresolved selection can also stay unresolved.

`choose_bounds` proves that when both searches succeed, any definite minimum found after increasing only the iteration count lies between the prices from `choosePlausible` and `choose`, inclusive. The selected colors can change. `Palette.totalPrice` sums every listed choice, including unchanged colors.

`checkBudget_impossible` rules out an affordable definite pass at every higher precision with the same inputs. Invalid thresholds and missing choices also yield `.impossible`. Use `diagnose` to check those inputs before raising the budget.

## Isolate conflicting palette requirements
%%%
tag := "systems-isolate-conflicting-palette-requirements"
%%%

Three roles must contrast with one another, but only black and white are available. Each pair works alone. All three pairs together require a third color. A separate caption requirement plays no part in the conflict.

Import `Gamelib.Interaction.Palette`.

```lean
namespace SystemsExamples.IsolateConflictingPaletteRequirements
open Gamelib

def triangle : Palette String where
  pairs := [("caption","sky",3),("text","fill",3),
            ("fill","outline",3),("outline","text",3)]
  original := fun _ => ⟨0,0,0⟩
  choices := fun _ => [⟨0,0,0⟩,⟨255,255,255⟩]

#guard triangle.diagnose == .conflict
  [("text","fill",3),("fill","outline",3),("outline","text",3)]
end SystemsExamples.IsolateConflictingPaletteRequirements
```

`Palette.diagnose` checks for an invalid ratio first, then an empty candidate list for a referenced role. It returns the first such pair or role in declaration order. Otherwise it reports one of three outcomes.

- `.ready xs` gives a minimum-edit selection with definite passes.
- `.uncertain xs` gives a provisional assignment. No selection has definite passes for every pair. Inspect `p.issues (p.resolve xs)` and increase `iterations` before using it.
- `.conflict core` gives a subsequence that remains impossible even if every uncertain comparison is allowed. Removing any one requirement from the core admits an assignment under that same assumption. Other independent conflicts may remain in the full palette.

`Palette.diagnose_spec` proves these assignment and conflict properties. Input order can affect which conflict appears. The core is minimal under deletion and may be longer than another conflict.

# Check HUD contrast over a changing scene
%%%
tag := "systems-check-hud-contrast-over-a-changing-scene"
%%%

A caption can disappear during a fade even if it passes at both ends. For opaque text, the worst background in a closed luminance interval is the point closest to the text luminance. `Contrast.passes_iff` proves that checking this point covers every rational luminance in the interval.

Import `Gamelib.Interaction.Contrast`.

```lean
namespace SystemsExamples.CheckHudContrastOverAChangingScene
open Gamelib

def caption : Contrast := ⟨1,0,1,9/2⟩
#guard !caption.passes
#guard caption.firstOpacity 0 [0,4/5,49/60,1] == some (49/60)

def hud : Panel String Bool Unit Unit where
  viewport := ⟨0,0,800,600⟩
  widgets := [{id := "caption",frame := ⟨100,480,600,80⟩,handle := fun _ _ => none}]

def style (backplate : Bool) (_ : String) :=
  if backplate then caption.overlay 0 (49/60) else some caption

#guard hud.contrastIssues style false == [.low "caption" 1 1 (9/2)]
#guard (hud.readable style).test true
end SystemsExamples.CheckHudContrastOverAChangingScene
```

The four inputs are foreground luminance, darkest scene, brightest scene and minimum ratio. White text over a black backplate at opacity `49/60` reaches exactly `9/2` against the brightest scene. `firstOpacity` tries the supplied choices in order and skips invalid values. Supply ascending choices for the smallest passing value on that list.

`Contrast.ratio` and `RGB.relativeLuminance` use the [W3C contrast and luminance formulas](https://www.w3.org/WAI/WCAG22/Understanding/contrast-minimum.html). See {ref "systems-linear-rgb-bytes"}[Decode linear RGB bytes] for a custom decoder. The ratio comparison uses exact fractions without rounding. Choose a threshold for each control.

`Panel.contrastIssues` reports missing styles, invalid ranges and low ratios for all visible widgets, including disabled ones. A low-ratio issue carries the widget ID, worst background, actual ratio and threshold. Use `Panel.readable` with `System.violation` to find actions that expose a failing state.

`Contrast.overlay_passes` covers a uniform panel composited in linear light over the declared scene range. Check the range against rendered frames, especially with post-processing, translucent text or a different blending space.

# Check text opacity during a fade
%%%
tag := "systems-check-text-opacity-during-a-fade"
%%%

A white caption fades over a black panel. At panel opacity `9/10`, a scene ranging from black to white produces background luminances from `0` to `1/10`. The caption can fade to `7/12` opacity and still meet a contrast ratio of `9/2` throughout the scene.

Import `Gamelib.Interaction.Contrast.Basic`.

```lean
namespace SystemsExamples.CheckTextOpacityDuringAFade
open Gamelib

def scene : Contrast := ⟨1,0,1,9/2⟩
def caption := scene.overlay 0 (9/10)

#guard (caption.bind Contrast.minimumInkOpacity) == some (7/12)
#guard caption.any (fun c => c.fadePasses 1 (7/12))
#guard caption.any (fun c => !c.inkPasses (7/12 - 1/1000))
#guard scene.minimumInkOpacity == none
end SystemsExamples.CheckTextOpacityDuringAFade
```

`minimumInkOpacity` computes the exact lowest passing foreground opacity. It returns `none` for invalid inputs or when even opaque text fails. `firstOpacity` instead selects a panel opacity from a supplied list. Keep the two opacity values separate.

`inkPasses_iff` covers every rational background luminance in the declared range. `fadePasses_iff` covers every rational foreground opacity between the endpoints in either direction. Both endpoints must lie in `[0,1]`. These checks assume uniform linear-light blending. For an animation that overshoots its keyframes, supply the actual opacity extrema.

# Find the first unreadable tick on a panel
%%%
tag := "systems-find-the-first-unreadable-tick-on-a-panel"
%%%

A caption appears at tick 100 and disappears at tick 140. Its opacity rises and falls over 12 ticks on each side. The reading requirement can exclude the faint ends of the animation. Extending the requirement by one tick exposes a failure during the fade out.

Import `Gamelib.Interaction.TextFade`, `Gamelib.Verification.Search`.

```lean
namespace SystemsExamples.FindTheFirstUnreadableTickOnAPanel
open Gamelib

def caption : TextFade where
  contrast := ⟨1,0,1/10,9/2⟩
  display := Window.mk 100 140
  required := Window.mk 107 134
  fade := ⟨12,12⟩

#guard (caption.readableWindow.map fun w => (w.start,w.stop)) == some (107,134)
#guard caption.firstMiss == none

def hud : Panel String Bool Unit Unit where
  viewport := ⟨0,0,800,600⟩
  widgets := [{id := "caption",frame := ⟨100,480,600,80⟩,handle := fun _ _ => none}]

def style (extended : Bool) (_ : String) : Option TextFade :=
  some (if extended then {caption with required := Window.mk 107 135} else caption)

#guard hud.fadeIssues style true == [.low "caption" 134 (1/2) (7/12)]
def game : System Bool Bool Unit := ⟨false,fun _ a => some ⟨a,[]⟩⟩
#guard (game.violation [false,true] 1 [hud.readableFades style]).map (·.actions) == some [true]
end SystemsExamples.FindTheFirstUnreadableTickOnAPanel
```

Both windows exclude their stop tick. At tick 134 the caption has opacity `1/2` and needs `7/12`. `TextFade.readableWindow` uses the linear ramps of `Fade.gain` to compute the exact interval without iterating over the display duration. Overlapping ramps use the lower opacity. `readableWindow_iff` and `firstMiss_iff` relate the results to checks at each tick.

`Panel.fadeIssues` reports one issue per failing visible widget in declaration order, including disabled widgets. Missing styles and invalid contrast inputs take priority. For a valid style, `.outside` identifies a required tick outside the display, `.unattainable` means even opaque text fails, and `.low` gives the actual and minimum opacity. `Panel.readableFades_iff` covers every required tick for the widgets visible in the supplied context. The context fixes the schedule and background range for the whole check.
