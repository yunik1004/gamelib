import VersoManual
import Gamelib.Space.UnitDirection
import Guide.Assets.Inventory
import Guide.Assets.Motion
import Guide.Assets.Equipment
import Guide.Assets.Mounts
import Guide.Assets.Revisions
import Guide.Assets.Transfers
import Guide.Assets.Animation
import Guide.Assets.Particles
import Guide.Assets.Catalog
import Guide.Assets.Assembly

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Character assets and assembly" =>
%%%
tag := "assets"
%%%

Check characters, items and effects before they reach the game engine.

* Items: {ref "assets-inventory-rules-and-mounts"}[inventory rules and mounts], {ref "assets-find-appearance-issue"}[transfers and attachments], {ref "assets-check-impact-timing"}[strike timing and appearance].
* Selection: {ref "assets-catalog-selection"}[a catalog under several budgets], {ref "assets-nested-assets-and-revisions"}[nested assets].
* Mounts: {ref "assets-add-delays-along-a-mount-path"}[mount paths and exceptions], {ref "assets-revise-a-shared-asset-and-check-every-required-path"}[revisions].
* Motion: {ref "assets-radical-joint"}[joints, contact and fluids], {ref "assets-layer-a-landing-over-a-walk-cycle"}[animation layers], {ref "assets-budget-overlapping-particle-effects"}[particles].

{include 1 Guide.Assets.Inventory}

{include 1 Guide.Assets.Motion}

{include 1 Guide.Assets.Equipment}

{include 1 Guide.Assets.Mounts}

{include 1 Guide.Assets.Revisions}

{include 1 Guide.Assets.Transfers}

{include 1 Guide.Assets.Animation}

{include 1 Guide.Assets.Particles}

{include 1 Guide.Assets.Catalog}

{include 1 Guide.Assets.Assembly}

# Check a spotlight cone without rounding directions
%%%
tag := "assets-unit-direction"
%%%

A helmet lamp points along positive X. A target at offset `(1, -1, 0)` has a cosine of `1 / √2` with the beam axis. The lamp lights the target at a minimum cosine of `7/10` and misses at `71/100`.

Import `Gamelib.Space.UnitDirection`.

```lean
namespace AssetExamples.HelmetLamp
open Gamelib

def beam : UnitDirection := {axis := ⟨1,0,0⟩}
def target : UnitDirection := {axis := ⟨1,-1,0⟩}
def alignment := beam.cosine target

#guard (UnitDirection.ofVector ⟨0,0,0⟩).isNone
#guard alignment.toRat? == none
#guard alignment.square == 1/2
#guard alignment.atLeast (7/10)
#guard !alignment.atLeast (71/100)
#guard alignment.bounds? 10 == some (7/10,3/4)

def turn : Rotation3 := {q := ⟨1,0,0,1⟩}
#guard !((beam.rotate turn).cosine target).atLeast 0

example (r : Rotation3) : (beam.rotate r).cosine (target.rotate r) = alignment :=
  beam.cosine_rotate target r
end AssetExamples.HelmetLamp
```

{name Gamelib.UnitDirection.cosine}`UnitDirection.cosine` keeps the square root in the denominator. {name Gamelib.RootRatio.atLeast}`RootRatio.atLeast` checks the sign as well as the square, so turning the lamp away excludes the target. Use {name Gamelib.RootRatio.bounds?}`RootRatio.bounds?` for a display interval. The interval above spans both thresholds, so it cannot resolve the two lighting decisions.
