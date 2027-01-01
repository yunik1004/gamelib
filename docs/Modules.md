# Module guide

Find a [check for a design question](#find-a-check-for-a-design-question), look up an [import](#module-index) or read the [API limits by task](#api-behavior-and-limits). To design a new game, start with the [guide for briefs](../manual/Guide/Briefs.lean).

- [Install or upgrade](#install-or-upgrade) · [Find a missing import](#find-a-missing-import)
- [Build the documentation](#build-the-documentation) · [Verify real bounds](#verify-real-bounds)
- [Manual chapters](#manual-chapters) · [Source briefs](#source-briefs) · [Evaluation](#external-observations)

## Install or upgrade

For a Git dependency, follow the [installation instructions](../README.md#installation). Run `lake update gamelib` to follow `main`. Keep `lake-manifest.json` in version control to share the resolved revision. To pin a revision across updates, replace `main` with a full commit hash.

For a checkout or unpacked archive, add a path dependency to your project's `lakefile.toml`. Adjust the path to the directory containing gamelib's `lakefile.toml`. This example puts the two projects side by side.

```toml
[[require]]
name = "gamelib"
path = "../gamelib"
```

Run `lake update gamelib` and `lake build Gamelib` from your project root. To test the library itself, follow the [test guide](../GamelibTest/README.md).

### Find a missing import

Use `import Gamelib` for the [full library](../Gamelib.lean). Add `open Gamelib` to use names such as `Window` without the namespace prefix.

A single module loads only the modules that it needs. If Lean does not know a name after an import, find the module that defines it. Save the following code in a temporary Lean file and run `lake env lean` with its path. For a file with simulations, use `lake lean`, which loads the compiled library. Replace the two quoted names with the fully qualified declarations you need.

```lean
import Lean.Elab.Command
import Gamelib
open Lean
run_cmd do
  let env ← getEnv
  for decl in [``Gamelib.System.pipe, ``Gamelib.Distribution.rates] do
    let some idx := env.getModuleIdxFor? decl | throwError "No defining import for {decl}"
    logInfo m!"import {env.header.moduleNames[idx]!}"
```

For this example, add `import Gamelib.Simulation.Dynamics.Pipe` for `System.pipe` and `import Gamelib.Core.Probability.Rates` for `Distribution.rates`. The lookup identifies the defining module. Additional notation, instances or tactics may need their own imports. The notes under each area of the [module index](#module-index) tell what a parent module includes.

These cases are frequent. Put `Gamelib.` before each module.

| You import | You need | Add |
|---|---|---|
| `Logic.Contract`, `Presentation.Lifecycle` | specifications and reachable states | `Logic.Specification` |
| `Verification.Balance`, `Verification.Search` | specifications | `Logic.Specification` |
| `Space.Navigation` | relations and requirements | `Core.Structure` |
| `Time.Ducking` | fade samples and voice gain measurements | `Time.Fade.Voices` |
| `Time.Runs.Bookings` | calendar indexes, capacity admission and ranking | `Time.Capacity.Calendar` |
| `Interaction.Input` | `Input` | `Interaction.Controls` |
| `Space.PixelSlide` | grids and zones | `Space.Basic` |
| `Time.TimedModifier.Limits` | the audit of each admission | `Time.TimedModifier.Compilation` |
| `Verification.Assignment.Path` | `solve` | `Verification.Assignment.Basic` |
| `Verification.Rig` | facts and rules for images, meshes and sounds | `Verification.Inspection` |
| `Core.ModifierFrontier` | modifier tuning | `Core.Modifier` |
| `Logic.BandImpact` | variation bounds | `Core.Variation` |
| `Time.Playback`, `Time.Settings.Bookings`, `Time.Preparation.Bookings` | calendar admission | `Time.Capacity.Calendar` |
| `Time.WeightedAdmission` | `Window.select_map` | `Time.Admission.Map`. `Time.Admission` includes it |
| `Verification.CueWindow.Timing`, `Verification.ReplayAudit.Stops` | `ReplayAudit.findIssue` | `Verification.ReplayAudit.Basic` |
| `Verification.Save.Repair` | reload checks | `Verification.Save.Reload` |
| `Verification.DialogueKnowledge` | cached functions | `Core.Memo` |
| `Simulation.Knockout`, `Verification.Cover.Placements` | keys, quantities and intervals | `Core.Foundation.Types` |
| `Verification.Disclosure.Observations` | list lemmas | `Core.Foundation.Lists` |

Import `Gamelib.Core.Foundation` for all shared declarations. For a smaller import, choose a module below.
Both `Time.Spacetime` and `Verification.Search` expose intervals and checks.

| Import | Declarations |
|---|---|
| `Gamelib.Core.Foundation.Types` | `Key`, `Quantity`, `Interval` |
| `Gamelib.Core.Foundation.Checks` | `Property`, `Requirement`, `Check` |
| `Gamelib.Core.Foundation.Lists` | List lemmas |

`Gamelib.Physics.UnitDynamics` imports `Gamelib.Physics.TensorDynamics`. `Gamelib.Tactic.RuleSuite` imports `Gamelib.Tactic.DesignTrace` for incremental checks.

`Gamelib.Time.TrackPeak.Copies`, `Mix` and `Phases` use `Gamelib.Time.Pulse.Basic`. When importing these modules individually, add `Gamelib.Time.Pulse.Search` for `firstCommon` or `nextOverlap`, or `Gamelib.Time.Pulse` for all window operations. `TrackPeak.Overlap` includes `Pulse.Overlap` and needs a separate `Pulse.Search` import for common ticks. The full `Gamelib.Time.TrackPeak` import retains both.

For a single recording, use `Gamelib.Verification.Cues.Recording`. The full `Gamelib.Verification.Cues` import adds replay search. For infinite goal avoidance, use `Gamelib.Verification.Witness.Search`. Import `Gamelib.Verification.Witness` to include softlock detection and input reconstruction.

Import `Gamelib.Interaction.FocusScroll` explicitly for `diagnose`, `findIssue` and `findIssueReport`. `Gamelib.Interaction.ScrollMotion` imports only `FocusScroll.Basic` for layout. The report includes the final state and the reason a shortest route fails. Its route projection agrees with `findIssue`.

`Gamelib.Space.Region` defines `Camera` and `Layout` alongside `Region` and `Transform`. Both `Space.Basic` and `Presentation.Representation` expose these types. For assets, visuals, colors, audio or animation, import `Gamelib.Presentation.Representation`. `Verification.Inspection` imports `Space.Rect` for image bounds. Add `Gamelib.Space.Basic` for grids and zones.

Import `Gamelib.Time.Spacetime` for the full timeline API and coordinate transforms. `Time.Schedule` imports `Time.Spacetime.Basic` for timed events. If Lean does not find a name, add `Gamelib.Time.Spacetime.Order` for sorting proofs, `Gamelib.Time.Order.Delivery` for queues or `Gamelib.Space.Region` for transforms. `Physics.Drag` and `Space.Space3` do not import timeline definitions.

Import `Gamelib.Logic.Bands` for all range operations. Tuning, cadence, framing, rewards, cue pricing and band impact load only the range modules that they need. For other range operations, import their module. For example, `Time.Cadence` imports `Bands.Basic`. Add `Gamelib.Logic.Bands.Table` for `Band.partitioned` or `Gamelib.Logic.Bands.Diff` for `Band.diff`.

Import `Gamelib.Verification.Repair` for all preference solvers. Repair, routing, attribution, remapping and residency do not import the full `Gamelib.Verification.Assignment` module. Import the assignment modules you use directly. For example, add `Gamelib.Verification.Assignment.Limits` for `Assignment.diagnoseLimits` alongside residency checks.

## Build the documentation

The [API reference](../docbuild/lakefile.toml) and [manual](../manual/lakefile.toml) have separate Lake projects. Both use the local gamelib checkout. Run each command from the repository root. Use separate terminals for the two HTTP servers. The first build downloads the documentation tools and needs a C compiler.

### API reference

Run [BuildDocs.lean](../docbuild/BuildDocs.lean) from a Git checkout with a supported origin. For an unpacked archive, use the local file command below.

```sh
(cd docbuild && lean --run BuildDocs.lean)
python3 -m http.server 8000 --bind 127.0.0.1 --directory docbuild/.lake/build/doc
```

Open `http://127.0.0.1:8000/`. The first build also indexes Lean, Init, Lake and Std.

| Source links | Build command from the repository root |
|---|---|
| Current Git commit | `(cd docbuild && lean --run BuildDocs.lean)` |
| Unpublished edits in VS Code | `(cd docbuild && DOCGEN_SRC=vscode lean --run BuildDocs.lean)` |
| Local files or a source archive | `(cd docbuild && DOCGEN_SRC=file lean --run BuildDocs.lean)` |

For local links, use a path without `#`, `?` or `%`. Spaces are allowed. The build script refreshes pages with stale source links and checks their URLs without contacting GitHub. Running `lake build Gamelib:docs` alone can leave links from an earlier build.

If a removed or renamed module still appears in the search index, move `docbuild/.lake/build` aside and rebuild. The script repairs known missing anchors in Init. Some Lean, Lake and Std pages omit equations when doc-gen4 reports warnings.

### Verso manual

Build the [manual](../manual/Guide.lean) and check its links and examples. Verso checks each block in the context of its chapter. Run the manual tests to catch dependencies on imports or definitions from elsewhere in the chapter.

```sh
(cd manual && lake test && lake exe manual)
python3 -m http.server 8001 --bind 127.0.0.1 --directory manual/.lake/build/manual/html-multi
```

Open `http://127.0.0.1:8001/`. Serve the entire `html-multi` directory to keep navigation and search working.

With no arguments, [the publisher](../manual/Publish.lean) builds in a fresh directory and replaces **all of `html-multi`** after Verso produces `index.html` and `xref.json`. Keep personal files elsewhere. If publication stops between directory moves, rerun the command to restore the previous site. If both `html-multi` and `.previous-html-multi` exist, inspect them and move the backup aside before retrying.

Passing arguments enables incremental builds. Use an empty directory for a separate render.

```sh
output=$(mktemp -d) &&
  (cd manual && lake exe manual --output "$output") &&
  printf '%s\n' "$output/html-multi"
```

#### Check the manual

Run `(cd manual && lake test)` to check the documentation without rendering HTML.

- [Chapters and tasks](../manual/CheckGuide.lean) must link to checked examples. The [example runner](../manual/CheckExamples.lean) compiles each example in a fresh Lean process using its listed imports. A continuation includes the preceding code. The runner also checks Lean snippets in this guide and the README.
- [Local Markdown links](../manual/CheckLinks.lean) must resolve to a file or heading. This check skips external URLs.
- [Package checks](../manual/CheckPackage.lean) compare installation snippets, Lake targets, toolchains and the mathlib release. They do not install the Git dependency.
- [Module checks](../manual/CheckModules.lean) compare source files, the public import and both indexes. [Import checks](../manual/CheckImports.lean) catch duplicate imports. Run [the library tests](../GamelibTest/README.md) separately.

The example runner uses six workers by default. On a machine with limited memory, try `(cd manual && GAMELIB_EXAMPLE_JOBS=2 lake test)`. Use a positive integer.

## Verify real bounds

The [optional proof project](../proofs/lakefile.toml) uses mathlib to verify real-valued geometry, exponential damping and sRGB contrast. The root package and its tests have no mathlib dependency. Run these commands from the repository root to fetch the relevant mathlib cache and check the proofs and [examples](../proofs/GamelibProofsTest.lean).

```sh
(cd proofs && lake exe cache get Mathlib.Analysis.SpecialFunctions.Exp Mathlib.Analysis.SpecialFunctions.Pow.Real && lake build && lake test)
```

The proof tests inspect the transitive axiom dependencies of every declaration defined in the imported `GamelibProofs` modules, including private helpers. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The check excludes examples in the test driver and unrelated mathlib declarations.

When adding a proof file, import it directly or indirectly from `GamelibProofsTest.lean`. Run `(cd manual && lake test)` to check that these imports reach every source file under `proofs/GamelibProofs/`. This check reads import headers without loading mathlib. Run the proof tests above to check the compiled declarations.

### Verify joint positions and root intervals

Use [GamelibProofs.InverseKinematics](../proofs/GamelibProofs/InverseKinematics.lean) for real inputs. In `Gamelib.Animation.TwoBone`, `RealPose.solve?` accepts real coordinates for the initial pose, target and pole. Its specification proves that a successful pose reaches the target and preserves both link lengths.

Import [GamelibProofs.TwoBone](../proofs/GamelibProofs/TwoBone.lean) to connect executable poses to real geometry. `solveRadical?_real` interprets the symbolic joint using the principal real square root. `Gamelib.Radical.sqrtBounds?_real` bounds the root and the width of the returned interval.

[GamelibProofs.LandingTime](../proofs/GamelibProofs/LandingTime.lean) verifies exact comparisons between radical times, descending crossings and earliest selection among accepted platforms.

[GamelibProofs.OrbitContact](../proofs/GamelibProofs/OrbitContact.lean) checks the executable earliest-contact bracket for an orbiting sphere and a fixed sphere. The tangent of the half-angle must be a constant times a positive integer power of time.

[GamelibProofs.FreeIK](../proofs/GamelibProofs/FreeIK.lean) verifies the real pose and minimum endpoint error for freely jointed links. Supply lengths and target distance in a target-aligned frame. Use the pinned solver for intermediate anchors.

[GamelibProofs.RealMotion](../proofs/GamelibProofs/RealMotion.lean) gives proof-only selectors for the first contact of continuous sphere trajectories over a frame and for a minimum-error real chain pose under closed constraints. Both use classical choice. Use `RotationSearch` for a bounded executable search. It can return an unresolved interval and does not promise the first contact.

[GamelibProofs.GuidedIK](../proofs/GamelibProofs/GuidedIK.lean) verifies the link lengths and coordinate bounds of a successful pinned chain. The caller supplies rational pins. Each two-link span can have its own irrational joint.

[GamelibProofs.BendBounds](../proofs/GamelibProofs/BendBounds.lean) proves that the computed box encloses the exact real joint and that a rigid transform preserves the squared distance to its anchor.

[GamelibProofs.UnitDirection](../proofs/GamelibProofs/UnitDirection.lean) proves that `RootRatio.atLeast` agrees with the real comparison for either sign and that the real value lies within the computed bounds.

[GamelibProofs.ContactTime](../proofs/GamelibProofs/ContactTime.lean) proves that a quadratic gap starting above zero reaches zero in the returned window. The gap stays positive at every earlier nonnegative real time. If the search returns `none`, the gap stays positive throughout the search interval.

### Verify exponential damping

Within that project, import `GamelibProofs.Drag`. The [convergence proof](../proofs/GamelibProofs/Exponential.lean) identifies the limit of the upper endpoints. The [damping proofs](../proofs/GamelibProofs/Drag.lean) use interval refinement to place that limit inside every computed interval.

| Theorem in `Gamelib.Motion` | Guarantee |
|---|---|
| `dragBounds_real` | If `dragBounds x n` returns `(lo, hi)`, then `lo ≤ exp(-x) ≤ hi`. |
| `damp_error_real` | The absolute error of an accepted fixed-order velocity is at most the input speed times the multiplier tolerance. |
| `dampAuto_error_real` | The same error bound holds for the automatically selected order. |

### Verify sRGB contrast

Import `GamelibProofs.SRGB` in the proof project. The [sRGB proofs](../proofs/GamelibProofs/SRGB.lean) use the [real contrast ratio and blend](../proofs/GamelibProofs/Contrast.lean) to check definite verdicts at every bisection count. A threshold counts as met at equality. An uncertain verdict leaves the comparison open.

| Theorem in `Gamelib.SRGB` | Guarantee |
|---|---|
| `channel_real` | The channel interval contains the decoded value, including the nonlinear branch with exponent `12/5`. |
| `luminance_real` | The luminance interval contains the weighted sum of the real channel values. |
| `contrast_real` | A pass meets the minimum ratio and a failure falls below it. |
| `inkContrast_real` | The comparison uses the same background for linear-light compositing and contrast. |
| `rampContrast_real` | A pass covers every luminance between the endpoints. A failure proves that at least one luminance in that interval misses the minimum. |

If the verdict is `.uncertain` after `n` bisections at threshold `r`, the distance from the exact contrast to `r` is at most `20 × (1 + r) / 2^n`. The proofs are `contrast_uncertain`, `inkContrast_uncertain` and `rampContrast_uncertain`. For a transition, `worstRatioReal_min` identifies the minimum over the closed luminance interval.

Use `SRGB.iterationsFor r margin` in the root library to choose the least count whose bound is strictly below a positive margin. The count is conservative for a specific pair. The three `_eventually` theorems rule out persistent uncertainty when the exact ratio differs from the threshold. At equality, this convergence guarantee does not apply.

## Choose an API by task

In the [built manual](#verso-manual), select a task to open its example. Hover over an API name to inspect its type. To browse the Lean source, open the [task index](../manual/Guide/Tasks.lean) or a chapter below.

### Find a check for a design question

Go to the topic of your game, then find the nearest question. Put `Gamelib.` before each name. Open the module for its limits. Many of these tools play or search only a part of all games, so read what a result means before you call it a proof.

[Win rates and matchups](#win-rates-and-matchups) · [Choices, items and upgrades](#choices-items-and-upgrades) · [Levels, lessons and progress](#levels-lessons-and-progress) · [Fights](#fights) · [Cards and chance](#cards-and-chance) · [Economy and production](#economy-and-production) · [Story and time](#story-and-time) · [Levels in meters](#levels-in-meters) · [Boards, cells and buildings](#boards-cells-and-buildings) · [Roads and vehicles](#roads-and-vehicles) · [Camera](#camera) · [Controls](#controls) · [Menus and screens](#menus-and-screens) · [Look and sound](#look-and-sound) · [Rules, code and briefs](#rules-code-and-briefs)

#### Win rates and matchups

| I want to check … | Use | Module |
|---|---|---|
| the chance to win a fight, level or map, with the sampling error | `Lab.trial`, `Lab.sweep`, `Lab.Band.judge`, `Lab.Band.holds` | [Verification.Balance.Lab](../Gamelib/Verification/Balance/Lab.lean) |
| one simple idea that beats a sensible player, such as "always attack" | `Lab.Arena.ideas`, `Lab.beaters` | [Verification.Balance.Players](../Gamelib/Verification/Balance/Players.lean) |
| computer players for any game: by chance, greedy, with mistakes, with a late reaction or with a look ahead | `Lab.Game`, `Lab.Player.greedy`, `Lab.Player.slips`, `Lab.Player.reacts`, `Lab.Model.ahead` | [Verification.Balance.Players](../Gamelib/Verification/Balance/Players.lean) |
| a game of any kind for one or more seats without an engine: a step function, what each seat sees and the shares of wins | `Lab.Party`, `Lab.Party.play`, `Lab.Party.shares` | [Verification.Balance.Party](../Gamelib/Verification/Balance/Party.lean) |
| one character, class or weapon that beats all others, or loses to all | `Lab.lopsided`, `Lab.uncountered`, `Lab.outclassed` | [Verification.Balance.Audit](../Gamelib/Verification/Balance/Audit.lean) |
| the records of all pairs, the gain of the side that starts, both seats, and a match of several games | `Lab.Pairs.of`, `Lab.openers`, `Lab.bothSeats`, `Lab.bestOf` | [Verification.Balance.Match](../Gamelib/Verification/Balance/Match.lean) |
| a counter cycle (rock, paper, scissors) and the best mix of choices | `Lab.cycles`, `Lab.shares`, `Lab.rulers` | [Verification.Balance.Metagame](../Gamelib/Verification/Balance/Metagame.lean) |
| the best mixed strategy of a guess, such as a throw against a block | `Contest.floor?`, `Contest.ceiling?`, `Contest.learn?` | [Simulation.Showdown](../Gamelib/Simulation/Showdown.lean) |
| rounds of everybody against everybody: mean places, and who wins too often | `Lab.meanPlace`, `Lab.uneven` | [Verification.Balance.Field](../Gamelib/Verification/Balance/Field.lean) |
| a race with items and help at the back: the gap between the first and the last | `Racing.races`, `Racing.Heat.spread?` | [Simulation.Racing.Race](../Gamelib/Simulation/Racing/Race.lean) |
| comebacks, and games that are decided too early | `Lab.early`, `Lab.comebacks` | [Verification.Balance.Luck](../Gamelib/Verification/Balance/Luck.lean) |
| more skill gives more wins, and how much of a result is luck | `Lab.skillShare`, `Lab.luckShare` | [Verification.Balance.Luck](../Gamelib/Verification/Balance/Luck.lean) |
| skill of the player against a lead by equipment, level or luck | `Lab.Ladder`, `Lab.Ladder.split` | [Verification.Balance.Edge](../Gamelib/Verification/Balance/Edge.lean) |
| ranked play: how many matches until a rating fits the strength | `Rating.Rule.track`, `Rating.settled`, `Rating.ordered` | [Simulation.Rating](../Gamelib/Simulation/Rating.lean) |
| a simulation agrees with a chance that you can calculate | `Lab.Forecast`, `Lab.Forecast.gap`, `Lab.Forecast.fits` | [Verification.Balance.Luck](../Gamelib/Verification/Balance/Luck.lean) |
| a yes or no about many slow games, without the games that cannot change it any more | `Lab.Claim.about`, `Lab.verdicts`, `Lab.verdicts_eq` | [Verification.Balance.Claim](../Gamelib/Verification/Balance/Claim.lean) |
| many games with a large table: one copy for each worker | `Lab.playsWith`, `Lab.sweepWith` | [Verification.Balance.Sample](../Gamelib/Verification/Balance/Sample.lean) |
| a strong player for any game, with chance, many seats and hidden cards | `Lab.Thinker.player`, `Lab.Thinker.misfits` | [Verification.Balance.Strong.Search](../Gamelib/Verification/Balance/Strong/Search.lean) |
| a small game with bluffs or with moves at the same time | `Lab.Thinker.lessons`, `Lab.Thinker.scholar` | [Verification.Balance.Strong.Study](../Gamelib/Verification/Balance/Strong/Study.lean) |
| whether a win rate still changes when the players get better | `Lab.climb`, `Lab.verdict`, `Lab.skillTo` | [Verification.Balance.Strong.Score](../Gamelib/Verification/Balance/Strong/Score.lean) |
| how much an opponent wins who was tuned against one player | `Lab.exploit`, `Lab.league` | [Verification.Balance.Strong.Learn](../Gamelib/Verification/Balance/Strong/Learn.lean) |
| the best answer to every role of a game with several sides, and a table of all pairs | `Lab.Roles.alone`, `Lab.Roles.league`, `Lab.Roles.table` | [Verification.Balance.Strong.Roles](../Gamelib/Verification/Balance/Strong/Roles.lean) |
| an option that is always or never the best one, also in offers of some of many upgrades | `Lab.obvious?`, `Lab.unused`, `Lab.dullOffers` | [Verification.Balance.Choice](../Gamelib/Verification/Balance/Choice.lean) |
| a prize that the player takes now or risks for more | `Lab.Pot.best?`, `Lab.Pot.issues` | [Verification.Balance.Choice](../Gamelib/Verification/Balance/Choice.lean) |
| a failure on purpose that pays, a result that is certain too early, or an end without a wish | `Lab.feigned`, `Lab.undecided`, `Lab.wishless` | [Verification.Balance.Choice](../Gamelib/Verification/Balance/Choice.lean) |
| how near to the goal players lose, and how long the way back is | `Lab.Defeat.close`, `Lab.Defeat.slowest` | [Verification.Balance.Choice](../Gamelib/Verification/Balance/Choice.lean) |

#### Choices, items and upgrades

| I want to check … | Use | Module |
|---|---|---|
| an item, card, tower or perk that nobody needs, or that everybody takes | `Lab.dead`, `Lab.trap`, `Lab.dominant` | [Verification.Balance.Lab](../Gamelib/Verification/Balance/Lab.lean) |
| an item that another one beats somewhere and that is never better, such as a weaker gun for the same bullets | `Lab.outdone` | [Verification.Balance.Lab](../Gamelib/Verification/Balance/Lab.lean) |
| two items that are too strong together | `Lab.combos` | [Verification.Balance.Lab](../Gamelib/Verification/Balance/Lab.lean) |
| which choices are the best in some way, if you compare several measures | `Pareto.frontier` | [Core.Pareto](../Gamelib/Core/Pareto.lean) |
| the worth of each upgrade for its price | `Lab.stepWorth`, `Lab.deadEnds` | [Verification.Balance.Audit](../Gamelib/Verification/Balance/Audit.lean) |
| jumps in power, and upgrades that change nothing | `Lab.leaps`, `Lab.flats` | [Verification.Balance.Audit](../Gamelib/Verification/Balance/Audit.lean) |
| the best amount of something: how many copies, how long to wait, or an amount that is always right and no real choice | `Lab.Dial`, `Lab.Dial.verdict`, `Lab.Dial.shift` | [Verification.Balance.Dial](../Gamelib/Verification/Balance/Dial.lean) |
| a claim about wins or numbers that luck cannot make true, and the games that are missing | `Lab.Wins`, `Lab.Gap`, `Lab.Mean`, `Lab.Wins.issue?` | [Verification.Balance.Stored](../Gamelib/Verification/Balance/Stored.lean) |
| a trial that is too long for the build | `Lab.StoredTrials`, `Lab.StoredMeans`, `Lab.StoredTrials.issues` | [Verification.Balance.Stored](../Gamelib/Verification/Balance/Stored.lean) |
| which number of the rules changes the win rate most, and a better value for it | `Lab.sway`, `Lab.brittle`, `Lab.tune` | [Verification.Balance.Lab](../Gamelib/Verification/Balance/Lab.lean) |
| a build order or a list of moves that wins, or a simple trick that breaks the game | `Lab.beam`, `Lab.PlanSpace.seek`, `Lab.absence` | [Verification.Balance.Plans](../Gamelib/Verification/Balance/Plans.lean) |
| offers of upgrades during one run: slots, conditions, and upgrades that no order of offers reaches | `Perk.offer`, `Perk.issues` | [Simulation.Perk](../Gamelib/Simulation/Perk.lean) |

#### Levels, lessons and progress

| I want to check … | Use | Module |
|---|---|---|
| the difficulty curve of a list of levels: targets, rests, new things and near losses | `Lab.offTarget`, `Lab.restless`, `Lab.crowdedDebuts`, `Lab.nearLosses` | [Verification.Balance.Levels](../Gamelib/Verification/Balance/Levels.lean) |
| how a level changes with one or two moves more or less | `Lab.winsIn`, `Lab.limitFor`, `Lab.around` | [Verification.Balance.Levels](../Gamelib/Verification/Balance/Levels.lean) |
| the length of a game or session: the typical, the shortest and the longest ones | `Lab.quantile`, `Lab.within` | [Verification.Balance.Stages](../Gamelib/Verification/Balance/Stages.lean) |
| the first session: the order of lessons and the time of each one | `DesignDoc.Flow`, `DesignDoc.guardBriefFlow` | [Tactic.Brief.Flow](../Gamelib/Tactic/Brief/Flow.lean) |
| a player can become stuck for ever: soft lock | `System.recovery`, `System.worstRecovery` | [Verification.Recovery](../Gamelib/Verification/Recovery.lean) |
| what a skill tree or research tree opens, and what stays closed | `Unlock.closure`, `Unlock.blocked`, `Unlock.plan?` | [Logic.Unlock](../Gamelib/Logic/Unlock.lean) |
| keys, doors and abilities of a large map: the order, and items that can be missed | `AreaMap.walkthrough`, `AreaMap.softlock`, `AreaMap.issues` | [Space.AreaMap](../Gamelib/Space/AreaMap.lean) |
| a level with rooms of any outline, steps, lifts and windows: shapes, ways, views and noise | `Sectors.issues`, `Sectors.areaMap`, `Sectors.sees`, `Sectors.hears` | [Space.Sectors](../Gamelib/Space/Sectors.lean) |
| the danger of a level with rooms, enemies and items for players of different skill | `Sectors.Fight.play`, `Sectors.Fight.playSaved` | [Space.Sectors.Fight](../Gamelib/Space/Sectors/Fight.lean) |
| what a gun, a power, a shield or a low wall is worth in a shooter | `Sectors.Fight.Pack`, `Sectors.Fight.Power`, `Sectors.Fight.Layer`, `Sectors.Fight.Crouch` | [Space.Sectors.Fight.Parts](../Gamelib/Space/Sectors/Fight/Parts.lean) |
| a world of square steps: steps out of reach, ways without return, the way back from each step, persons in the way and boulders | `Tiles.World.reach`, `Tiles.World.returns`, `Tiles.World.crowded`, `Tiles.World.heave` | [Space.Tiles](../Gamelib/Space/Tiles.lean) |
| the same level with several players, together or against each other: deaths, frags, starts and shots of friends | `Sectors.Fight.playCrew` | [Space.Sectors.Fight](../Gamelib/Space/Sectors/Fight.lean) |
| a match between teams of shooters: zones, a cart, flags, a ring, help on the floor and the mistakes in such rules | `Sectors.Fight.Game.issues` | [Space.Sectors.Fight.Check](../Gamelib/Space/Sectors/Fight/Check.lean) |
| a jump, a jetpack, a push by a blast, a car or a plane with parachutes in a shooter | `Sectors.Fight.Air`, `Sectors.Fight.Ride`, `Sectors.Fight.Flight` | [Space.Sectors.Fight.Parts](../Gamelib/Space/Sectors/Fight/Parts.lean) |
| water to swim in, boats, ladders, cables, a gun on a car, a trap or a crate to stand on in a shooter | `Sectors.Fight.Swim`, `Sectors.Fight.Ride`, `Sectors.Fight.Foe` | [Space.Sectors.Fight.Parts](../Gamelib/Space/Sectors/Fight/Parts.lean) |
| a river with a current in a level of rooms | `Sectors.Kind.water` | [Space.Sectors](../Gamelib/Space/Sectors.lean) |
| a bridge, a balcony or a second floor in a level of rooms | `Sectors.Deck`, `Sectors.Panel` | [Space.Sectors](../Gamelib/Space/Sectors.lean) |
| the goals, rings, downs, teams and starts of such a match | `Sectors.Fight.Goal`, `Sectors.Fight.Ring`, `Sectors.Fight.Down`, `Sectors.Fight.Rules` | [Space.Sectors.Fight.Parts](../Gamelib/Space/Sectors/Fight/Parts.lean) |
| a campaign over days with stars, lives and gates | `Campaign.Road.travel`, `Campaign.quits`, `Campaign.walls` | [Verification.Balance.Campaign](../Gamelib/Verification/Balance/Campaign.lean) |
| a shop of permanent upgrades: items that nobody can ever buy, and long times without a purchase | `Career.Shop.stuck`, `Career.walls`, `Career.drought` | [Verification.Balance.Career](../Gamelib/Verification/Balance/Career.lean) |
| a squad that stays between missions: permanent loss, recruits, pay and the cost of one bad loss | `Roster.run`, `Roster.rate`, `Roster.sting` | [Verification.Balance.Roster](../Gamelib/Verification/Balance/Roster.lean) |
| friendship, mood or reputation that rises and falls each day: days to each level | `Bond`, `Bond.run` | [Simulation.Bond](../Gamelib/Simulation/Bond.lean) |
| the time limit of an event, late results and rewards (not the seasons of a year) | `Season`, `Season.settle` | [Simulation.Season](../Gamelib/Simulation/Season.lean) |
| points of a cup or party game, and whether the last round still matters | `PointMatch.play`, `PointMatch.hopeful`, `PointMatch.settled` | [Simulation.PointMatch](../Gamelib/Simulation/PointMatch.lean) |
| rounds that remove players: how many advance, and equal results | `Knockout.issues`, `Knockout.cut` | [Simulation.Knockout](../Gamelib/Simulation/Knockout.lean) |
| a match-three board: goals out of reach, dead boards and cascades | `TileMatch.Engine.unreached`, `TileMatch.cascadeShare`, `TileMatch.Engine.games` | [Simulation.TileMatch](../Gamelib/Simulation/TileMatch.lean) |

#### Fights

| I want to check … | Use | Module |
|---|---|---|
| one attack of an action game: startup, active and recovery ticks, cancels and the first hit on each target | `Combat.Action`, `Combat.Action.phase`, `Combat.Action.canCancel`, `Combat.Action.connects` | [Simulation.Combat](../Gamelib/Simulation/Combat.lean) |
| frame data of a fighting game with two fighters: advantage after a hit or a guard, unsafe moves and what punishes them | `Bout.Rules.frames`, `Bout.Rules.advantage`, `Bout.Rules.unsafe_`, `Bout.Rules.punishers` | [Simulation.Bout.Frames](../Gamelib/Simulation/Bout/Frames.lean) |
| the strongest combo of a fighting game, a combo without an end and the spare ticks for each input | `Bout.Rules.strongest`, `Bout.Rules.endless`, `Bout.Rules.slack` | [Simulation.Bout.Combo](../Gamelib/Simulation/Bout/Combo.lean) |
| a chain of actions that never stops, in a game with rules of your own: the longest run of actions | `System.longestRun`, `System.findRunOver` | [Verification.LoopRoute](../Gamelib/Verification/LoopRoute.lean) |
| the highest value that play can reach, such as the most damage, in a game with rules of your own | `System.peak`, `System.peakBy` | [Verification.Reachability.Peak](../Gamelib/Verification/Reachability/Peak.lean) |
| hit chance, critical hits, a counterattack and the chance to defeat a target in some attacks | `Chances`, `Chances.map`, `Chances.chance` | [Core.Probability.Chances](../Gamelib/Core/Probability/Chances.lean) |
| an action battle of one hero against waves of enemies on a real map | `Blockout.Brawl` | [Space.Blockout.Brawl](../Gamelib/Space/Blockout/Brawl.lean) |
| a team shooter: angles, rotations and win rates of both sides on a real map | `Blockout.Skirmish`, `Blockout.Skirmish.rate` | [Space.Blockout.Skirmish](../Gamelib/Space/Blockout/Skirmish.lean) |
| a brawl of many players who throw each other out of an arena | `Blockout.Rumble`, `Blockout.Rumble.issues` | [Space.Blockout.Rumble](../Gamelib/Space/Blockout/Rumble.lean) |
| tower defense: paths, towers, waves, leaks and money | `Siege`, `Siege.run`, `Siege.rate` | [Simulation.Siege](../Gamelib/Simulation/Siege.lean) |
| which part of a path each tower covers | `Siege.Site.cover`, `Siege.Site.shares`, `Siege.Site.issues` | [Simulation.Siege.Site](../Gamelib/Simulation/Siege/Site.lean) |
| a turn-based squad battle on cells: hit chance, strike back, ready shots, waves and mission goals | `BoardBattle.Rules.play`, `BoardBattle.Rules.issues`, `BoardBattle.Hit.fellsIn` | [Simulation.BoardBattle](../Gamelib/Simulation/BoardBattle.lean) |
| the cells that an enemy can hit next turn, and starts that an enemy already sees | `BoardBattle.Site.threat`, `BoardBattle.Site.seenStarts`, `BoardBattle.Site.ambushes` | [Simulation.BoardBattle.Classes](../Gamelib/Simulation/BoardBattle/Classes.lean) |
| a turn-based role-playing battle from a menu: elements, states, mana, weaknesses, extra actions, a timeline or a gauge that breaks | `PartyBattle.Rules.play`, `PartyBattle.Rules.many`, `PartyBattle.Rules.issues` | [Simulation.PartyBattle](../Gamelib/Simulation/PartyBattle.lean) |
| what a skill is worth in such battles | `PartyBattle.Rules.without` | [Simulation.PartyBattle.Parts](../Gamelib/Simulation/PartyBattle/Parts.lean) |
| what a skill did for one side in such a battle | `PartyBattle.Rules.counted` | [Simulation.PartyBattle.Flow](../Gamelib/Simulation/PartyBattle/Flow.lean) |
| the orders of two creatures together, and which creatures to bring to a battle | `PartyBattle.Brain.partners`, `PartyBattle.Brain.brings` | [Simulation.PartyBattle.Players](../Gamelib/Simulation/PartyBattle/Players.lean) |
| a dungeon for one party: health, mana, items and levels from battle to battle | `PartyBattle.Journey.many`, `PartyBattle.Journey.issues` | [Simulation.PartyBattle.Journey](../Gamelib/Simulation/PartyBattle/Journey.lean) |
| burns, chills, stuns and blessings with stacks, pulses and their givers, in a game of any kind, with ticks or with turns | `Condition`, `Condition.add`, `Condition.pulses`, `Condition.cure` | [Simulation.Condition](../Gamelib/Simulation/Condition.lean) |
| a flat map with walls, seen from above: room for a body, lines of sight, walks along walls | `FlatGround`, `FlatGround.free`, `FlatGround.sees`, `FlatGround.walk` | [Space.FlatGround](../Gamelib/Space/FlatGround.lean) |
| the way of a body around walls to a goal that moves | `FlatGround.toward`, `FlatGround.Way`, `FlatGround.Maze` | [Space.FlatGround.Ways](../Gamelib/Space/FlatGround/Ways.lean) |
| ways for many bodies on a large ground with rocks, one map for all bodies with the same goal | `FlatGround.Cells.build`, `FlatGround.Cells.steer`, `FlatGround.Cells.distances` | [Space.FlatGround.Cells](../Gamelib/Space/FlatGround/Cells.lean) |
| a crowd in which some bodies stand firm and some pass through others | `FlatGround.jostle` | [Space.FlatGround.Cells](../Gamelib/Space/FlatGround/Cells.lean) |
| a ball that rolls, flies and bounces, a body that needs time to turn, and a crash by mass, in a game without an engine | `Momentum.Motion.roll`, `Momentum.steer`, `Momentum.collide` | [Simulation.Momentum](../Gamelib/Simulation/Momentum.lean) |
| bullets, blades, beams, homing shots, chains and blasts in a game without an engine | `Projectile.Ball.tick`, `Projectile.fan`, `Projectile.Shot` | [Simulation.Projectile](../Gamelib/Simulation/Projectile.lean) |
| near bodies in a crowd, and a push that keeps them apart | `FlatGround.grid`, `FlatGround.Grid.visit`, `FlatGround.Grid.push` | [Space.FlatGround](../Gamelib/Space/FlatGround.lean) |
| who acts now in a game with rounds and phases, seats that pass or are out, and a first seat that moves | `Turns.Table`, `Turns.Table.asks`, `Turns.Table.next`, `Turns.soonest?` | [Simulation.Turns](../Gamelib/Simulation/Turns.lean) |
| costs, recipes that stop for a missing good or a full store, timed jobs and a line of work, in a game without an engine | `Supply.runs`, `Supply.pay?`, `Supply.due`, `Supply.workOff` | [Simulation.Supply](../Gamelib/Simulation/Supply.lean) |
| a rule of your own around a tick of `Horde`, or a hero with a player of your own | `Horde.party` | [Simulation.Horde.Run](../Gamelib/Simulation/Horde/Run.lean) |
| a rule of your own around a tick of `Colony` | `Colony.Game.party` | [Simulation.Colony.Run](../Gamelib/Simulation/Colony/Run.lean) |
| a survival run, a bullet-hell screen, rooms with a dash or a hunt for gear: how often each skill wins, what hurts the hero and which weapon does the damage | `Horde.sample`, `Horde.blame`, `Horde.credit` | [Simulation.Horde.Run](../Gamelib/Simulation/Horde/Run.lean) |
| the worth of one upgrade in such a run, and a build that is a trap | `Horde.gifts`, `Horde.without` | [Simulation.Horde.Run](../Gamelib/Simulation/Horde/Run.lean) |
| a plan for the upgrades of a computer player | `Horde.Plan` | [Simulation.Horde.Pilot](../Gamelib/Simulation/Horde/Pilot.lean) |
| a pattern of shots that nobody can pass | `Horde.Pattern.dodge`, `Horde.Pattern.weave` | [Simulation.Horde.Dodge](../Gamelib/Simulation/Horde/Dodge.lean) |
| mistakes in weapons, enemies, upgrades and schedules of such a game, before any trial | `Horde.issues`, `Horde.route?` | [Simulation.Horde.Check](../Gamelib/Simulation/Horde/Check.lean) |
| a real-time battle of two or more armies seen from above: units, armor, splash, powers, fog and rocks | `Warfront.War.clash`, `Warfront.Rules.issues` | [Simulation.Warfront.Battle](../Gamelib/Simulation/Warfront/Battle.lean) |
| which unit beats which one for the same price, and a unit that nothing stops | `Warfront.Rules.counters`, `Warfront.Counters.rulers`, `Warfront.Counters.answers` | [Simulation.Warfront.Battle](../Gamelib/Simulation/Warfront/Battle.lean) |
| why a side won a battle: damage of each kind, value for value, the first attack and the course of both armies | `Warfront.Report.sources`, `Warfront.Report.trade`, `Warfront.Report.strikes` | [Simulation.Warfront.Battle](../Gamelib/Simulation/Warfront/Battle.lean) |
| a real-time strategy game: workers, bases, build orders, studies, scouting and factions | `Warfront.Realm.Game`, `Warfront.Realm.Plan`, `Warfront.Realm.Game.issues` | [Simulation.Warfront.Economy](../Gamelib/Simulation/Warfront/Economy.lean) |
| an opening of a strategy game that beats all other openings | `Warfront.matches_`, `Warfront.pairings` | [Simulation.Warfront.Battle](../Gamelib/Simulation/Warfront/Battle.lean) |
| an auto-battler: shop odds, a shared stock, stars, traits, interest and places | `Warfront.Shop.play`, `Warfront.Shop.table`, `Warfront.Shop.issues` | [Simulation.Warfront.Shop](../Gamelib/Simulation/Warfront/Shop.lean) |
| a lane battle with a deck, a hand, points that come back and towers | `Warfront.Cards.Game.contest`, `Warfront.Cards.Dealer`, `Warfront.Cards.Game.issues` | [Simulation.Warfront.Cards](../Gamelib/Simulation/Warfront/Cards.lean) |
| lanes with waves, towers and heroes who gain levels, gold and items | `Warfront.Lanes.Game.contest`, `Warfront.Lanes.Captain`, `Warfront.Lanes.Game.issues` | [Simulation.Warfront.Heroes](../Gamelib/Simulation/Warfront/Heroes.lean) |
| equal halves, narrow gaps and walking times on a field for armies | `Warfront.Ground.even`, `Warfront.Ground.walk`, `Warfront.Ground.seconds` | [Simulation.Warfront.Site](../Gamelib/Simulation/Warfront/Site.lean) |
| a guard that sees a player in a cone, with walls between them | `Sight.inCone`, `Sight.sees` | [AI.Perception](../Gamelib/AI/Perception.lean) |
| whether a battle of a group needs each role and each class | `OnlineWorld.Raid.lacking`, `OnlineWorld.Raid.worth` | [Simulation.OnlineWorld](../Gamelib/Simulation/OnlineWorld.lean) |
| whether gear or one person decides a battle of a group | `OnlineWorld.Raid.odds`, `OnlineWorld.Raid.swaps` | [Simulation.OnlineWorld](../Gamelib/Simulation/OnlineWorld.lean) |

#### Cards and chance

| I want to check … | Use | Module |
|---|---|---|
| card fights of a run: a hero with a deck against enemies, and endless plays in one turn | `CardFight`, `CardFight.Rules.loops` | [Simulation.CardFight](../Gamelib/Simulation/CardFight.lean) |
| a whole run with a deck through a branching map with fights, rewards and shops | `DeckRun` | [Simulation.DeckRun](../Gamelib/Simulation/DeckRun.lean) |
| the cards of a duel between built decks: texts that can never act, turns without an end, and faulty states in duels by chance | `CardDuel.Rules.issues`, `CardDuel.wander`, `CardDuel.Rules.loops`, `CardDuel.Rules.turnLimit?` | [Simulation.CardDuel.Audit](../Gamelib/Simulation/CardDuel/Audit.lean) |
| the decks of a card duel against each other: win rates, the worth of a card and the length of a duel | `CardDuel.table`, `CardDuel.cardWorth`, `CardDuel.Report.turns` | [Simulation.CardDuel.Field](../Gamelib/Simulation/CardDuel/Field.lean) |
| a deck whose result depends on the order in which its list is written | `CardDuel.Design.orderless` | [Simulation.CardDuel.Review](../Gamelib/Simulation/CardDuel/Review.lean) |
| thousands of duels for a clear claim about a card game, without a long build | `CardDuel.Goal`, `CardDuel.Duels.play`, `CardDuel.StoredWorth` | [Simulation.CardDuel.Asks](../Gamelib/Simulation/CardDuel/Asks.lean) |
| card duels of three or more players and of teams: win rates of decks and seats, and the time that a loser waits | `CardDuel.seatings`, `CardDuel.entryRate`, `CardDuel.seatRate`, `CardDuel.Seating.wait` | [Simulation.CardDuel.Field](../Gamelib/Simulation/CardDuel/Field.lean) |
| a unit that comes with other cards: fusions, levels that add up, units below it, arrows and rites | `CardDuel.Recipe.sets` | [Simulation.CardDuel.Recipes](../Gamelib/Simulation/CardDuel/Recipes.lean) |
| two decks in a match of several duels with side decks | `CardDuel.versusSeries`, `CardDuel.Kit.plan`, `CardDuel.Kit.issues` | [Simulation.CardDuel.Series](../Gamelib/Simulation/CardDuel/Series.lean) |
| the moments at which a card can answer, abilities that start together, and a second choice for an attack | `CardDuel.legal`, `CardDuel.ties` | [Simulation.CardDuel.Legal](../Gamelib/Simulation/CardDuel/Legal.lean) |
| the parts of a fight between two units, and what happens in each one | `CardDuel.beat`, `CardDuel.meet` | [Simulation.CardDuel.Chain](../Gamelib/Simulation/CardDuel/Chain.lean) |
| mana of several colors from cards on the table | `CardDuel.payHues?`, `CardDuel.draw?`, `CardDuel.Body.fueled` | [Simulation.CardDuel.Sources](../Gamelib/Simulation/CardDuel/Sources.lean) |
| attacks with several units at once, blocks and first strikes | `CardDuel.simpleBlocks`, `CardDuel.War.blows`, `CardDuel.War.strike` | [Simulation.CardDuel.Ranks](../Gamelib/Simulation/CardDuel/Ranks.lean) |
| one unit in front, others behind it, strikes, ails and prizes | `CardDuel.smite`, `CardDuel.checkup`, `CardDuel.award` | [Simulation.CardDuel.Front](../Gamelib/Simulation/CardDuel/Front.lean) |
| a battle of a few characters with action cards, a distance and dice | `RangeDuel.Rules.issues`, `RangeDuel.Prep.play` | [Simulation.RangeDuel](../Gamelib/Simulation/RangeDuel.lean) |
| a battle of two decks in which a clock counts the damage and climax cards cancel it | `ClockDuel.Rules.issues`, `ClockDuel.play` | [Simulation.ClockDuel](../Gamelib/Simulation/ClockDuel.lean) |
| the odds of an opening hand, also after a mulligan | `Deck.probabilityAt`, `Deck.openingChance` | [Core.Deck](../Gamelib/Core/Deck.lean) |
| loot tables and drop rates | `Distribution`, `Distribution.auditRates`, `Distribution.probability` | [Core.Distribution](../Gamelib/Core/Distribution.lean) |
| pity counters and guaranteed drops after bad luck | `FirstHit.guarantee`, `FirstHit.expectedAttempts`, `FirstHit.probabilityWithin` | [Core.FirstHit](../Gamelib/Core/FirstHit.lean) |
| the worst price of a drawn card, and rewards that only money reaches | `Lab.Banner.worst`, `Lab.paywalled` | [Verification.Balance.Timed](../Gamelib/Verification/Balance/Timed.lean) |

#### Sports and secret roles

| I want to check … | Use | Module |
|---|---|---|
| a team sport with one ball: goals, hoops, a net or a zone at the end, fouls, clocks, tactics and powers | `Pitch.Match.trial`, `Pitch.Match.issues`, `Pitch.Match.faults` | [Simulation.Pitch](../Gamelib/Simulation/Pitch.lean) |
| a tactic of a sport that beats all others, the weaker team, comebacks and the causes of scores | `Pitch.Match.duels`, `Pitch.unanswered`, `Pitch.turned`, `Pitch.causes` | [Simulation.Pitch.Check](../Gamelib/Simulation/Pitch/Check.lean) |
| bodies that push each other in a sport, hard hits, illegal hits and blocks above a net | `Pitch.Contact`, `Pitch.Block` | [Simulation.Pitch.Basic](../Gamelib/Simulation/Pitch/Basic.lean) |
| the chance that a player withstands a hit | `Pitch.Contact.sturdy` | [Simulation.Pitch.Kit](../Gamelib/Simulation/Pitch/Kit.lean) |
| a season of a sport with squads, tired players and transfers | `Pitch.League.season`, `Pitch.League.titles`, `Pitch.Match.quick` | [Simulation.Pitch.League](../Gamelib/Simulation/Pitch/League.lean) |
| how far matches from ratings only differ from full matches | `Pitch.Match.calibrate`, `Pitch.Match.gap` | [Simulation.Pitch.League](../Gamelib/Simulation/Pitch/League.lean) |
| a game with secret roles and teams: nights, votes, missions, elected pairs, exchanged cards or a crew that walks through rooms | `Masquerade`, `Masquerade.trial`, `Masquerade.teamRate` | [Simulation.Masquerade](../Gamelib/Simulation/Masquerade.lean) |
| a role that never changes a result, and what one role is worth | `Masquerade.idle`, `Masquerade.worth` | [Simulation.Masquerade.Run](../Gamelib/Simulation/Masquerade/Run.lean) |
| what each role learns, blind first votes and who goes out first | `Masquerade.bits`, `Masquerade.blind`, `Masquerade.firstHit`, `Masquerade.firstLeavers` | [Simulation.Masquerade.Run](../Gamelib/Simulation/Masquerade/Run.lean) |
| a claim that proves a team, that is always safe or that nobody believes | `Masquerade.tells`, `Masquerade.sayings` | [Simulation.Masquerade.Run](../Gamelib/Simulation/Masquerade/Run.lean) |
| how long a player without a seat waits, and tables on which a team has no more hope | `Masquerade.away`, `Masquerade.hopeless` | [Simulation.Masquerade.Run](../Gamelib/Simulation/Masquerade/Run.lean) |
| a vote without a rule for a tie, or a table size without a set of roles | `Masquerade.issues` | [Simulation.Masquerade.Run](../Gamelib/Simulation/Masquerade/Run.lean) |
| a bluffing game with hidden hands, claims and challenges | `Masquerade.Bluff`, `Masquerade.Bluff.trial`, `Masquerade.Bluff.rate`, `Masquerade.Bluff.alwaysSafe` | [Simulation.Masquerade.Bluff](../Gamelib/Simulation/Masquerade/Bluff.lean) |

#### Economy and production

| I want to check … | Use | Module |
|---|---|---|
| an endless money loop: buy, craft and sell for a profit | `System.profitable`, `System.opportunity` | [Verification.Balance.Cash](../Gamelib/Verification/Balance/Cash.lean) |
| no recipe loop makes items from nothing | `Exchange.audit` | [Verification.Production](../Gamelib/Verification/Production.lean) |
| the raw materials that an order needs, and the steps to make it | `Exchange.requiredFor`, `Exchange.plan` | [Verification.Production](../Gamelib/Verification/Production.lean) |
| how many machines of each kind a factory needs: exact recipe ratios, also with loops and by-products | `RecipeBook.runs?`, `RecipeBook.machinesFor?`, `RecipeBook.perfect` | [Simulation.RecipeBook](../Gamelib/Simulation/RecipeBook.lean) |
| a factory with belts, splitters and power: throughput, jams and the bottleneck | `Belts.rate?`, `Belts.stuck?`, `Belts.bottlenecks`, `Belts.halts` | [Simulation.Belts](../Gamelib/Simulation/Belts.lean) |
| any fixed machine without a player that jams or repeats: deadlock and steady rate | `Orbit.scan`, `Orbit.firstRepeat?`, `Orbit.after` | [Verification.Orbit](../Gamelib/Verification/Orbit.lean) |
| growth by purchases, as in a factory or an idle game, without places, people or roads (use `Colony` for a game with people): build orders, long waits and offers that nobody buys | `Expansion.run`, `Expansion.Rule.payback`, `Expansion.State.longestWait`, `Expansion.State.never` | [Simulation.Expansion](../Gamelib/Simulation/Expansion.lean) |
| a survival colony, a town, a park with guests, a village with porters or a sealed station: people with needs, jobs, buildings and events | `Colony`, `Colony.game`, `Colony.Game.sample`, `Colony.rate` | [Simulation.Colony](../Gamelib/Simulation/Colony.lean) |
| who died or left and why, what each building waited for and where the time went | `Colony.Report.causes`, `Colony.Report.why`, `Colony.Report.bottlenecks`, `Colony.Report.time` | [Simulation.Colony.Run](../Gamelib/Simulation/Colony/Run.lean) |
| a shortage that feeds itself, how long a mistake can be repaired, and the day after which nothing is dangerous | `Colony.Report.spirals`, `Colony.Game.repair`, `Colony.Report.calmAt` | [Simulation.Colony.Run](../Gamelib/Simulation/Colony/Run.lean) |
| a chain that cannot start, a good that nothing uses, or more labor for one person than a day has | `Colony.issues`, `Colony.reach`, `Colony.burden` | [Simulation.Colony.Check](../Gamelib/Simulation/Colony/Check.lean) |
| what one building, event or technology is worth in a management game | `Colony.without`, `Colony.withoutEvent`, `Colony.withoutTech` | [Simulation.Colony.Run](../Gamelib/Simulation/Colony/Run.lean) |
| a kitchen or workshop with cooks, stations and orders: jams and the bottleneck | `Workshop.jams`, `Workshop.Engine.pinches`, `Workshop.useless` | [Simulation.Workshop.Audit](../Gamelib/Simulation/Workshop/Audit.lean) |
| money over the rounds of a match, and the recovery after a loss | `RoundEconomy.report`, `RoundEconomy.recovery` | [Simulation.RoundEconomy](../Gamelib/Simulation/RoundEconomy.lean) |
| the value after many levels of growth (compound growth, not crops) | `Growth.value` | [Core.Growth](../Gamelib/Core/Growth.lean) |
| the days of a farm or a village life: energy, time, crops, animals and tools that pay back | `DayLife`, `DayLife.step` | [Simulation.DayLife](../Gamelib/Simulation/DayLife.lean) |
| the profit of a crop and the last day to plant it | `Grower.harvests` | [Simulation.Grower](../Gamelib/Simulation/Grower.lean) |
| the reserve that a bad season needs | `Budget.required` | [Core.Budget](../Gamelib/Core/Budget.lean) |
| whether the money of an online world keeps its worth over months | `OnlineWorld.play`, `OnlineWorld.State.balanced`, `OnlineWorld.State.index`, `OnlineWorld.State.purse` | [Simulation.OnlineWorld](../Gamelib/Simulation/OnlineWorld.lean) |
| a good or a way to earn in an online world that is useless or beats all others | `OnlineWorld.State.collapsed`, `OnlineWorld.State.wages` | [Simulation.OnlineWorld](../Gamelib/Simulation/OnlineWorld.lean) |
| what programs, late starters or weekly limits do to an online world | `OnlineWorld.plays`, `OnlineWorld.State.payOf`, `OnlineWorld.State.gearOf`, `OnlineWorld.State.finish` | [Simulation.OnlineWorld](../Gamelib/Simulation/OnlineWorld.lean) |
| how long each role waits for a group, and when a new player first plays in one | `OnlineWorld.State.queue`, `OnlineWorld.State.first` | [Simulation.OnlineWorld](../Gamelib/Simulation/OnlineWorld.lean) |
| after how many blocks a tool pays | `BlockWorld.Game.payback` | [Simulation.BlockWorld](../Gamelib/Simulation/BlockWorld.lean) |

#### Story and time

| I want to check … | Use | Module |
|---|---|---|
| timetables of villagers, suspects or guards: who is where at which hour | `CaseFile`, `CaseFile.visit?`, `CaseFile.issues`, `CaseFile.gaps` | [Simulation.CaseFile](../Gamelib/Simulation/CaseFile.lean) |
| who saw or knows something, and which statement is false | `CaseFile.knows`, `CaseFile.exposes`, `CaseFile.statementFaults` | [Simulation.CaseFile](../Gamelib/Simulation/CaseFile.lean) |
| appointments that must not overlap or need a free person | `Agenda.optimize`, `Agenda.timetable` | [Time.AgendaPlan](../Gamelib/Time/AgendaPlan.lean) |
| a talk uses a fact that the player does not know yet | `Dialogue.Script.auditKnowledge`, `Dialogue.Script.conflict?` | [Verification.DialogueKnowledge](../Gamelib/Verification/DialogueKnowledge.lean) |
| the days on which an event or shop is open | `Window.ofYmd?`, `Window.activeYmd?` | [Time.Schedule.DateWindow](../Gamelib/Time/Schedule/DateWindow.lean) |
| something that repeats every few days or ticks | `Cycle.due`, `Cycle.count` | [Time.Schedule](../Gamelib/Time/Schedule.lean) |
| spawn times of enemy waves | `Wave.Group`, `Wave.schedule`, `Wave.count` | [Time.Wave](../Gamelib/Time/Wave.lean) |
| energy, lives or charges that return with time | `Recharge`, `Recharge.State.waitFor`, `Recharge.replay` | [Time.Recharge](../Gamelib/Time/Recharge.lean) |
| lap times, target times and ghosts | `TimeTrial.run`, `TimeTrial.finish` | [Time.TimeTrial](../Gamelib/Time/TimeTrial.lean) |
| seasons, weekdays, opening hours, weather and festivals: when something is possible, and days without a rule | `Almanac.When`, `Almanac.When.next?`, `Almanac.earliest` | [Time.Almanac](../Gamelib/Time/Almanac.lean) |
| short lines, greetings and ranked alarms that repeat too soon or that nobody ever hears | `Chatter` | [Simulation.Chatter](../Gamelib/Simulation/Chatter.lean) |

#### Levels in meters

| I want to check … | Use | Module |
|---|---|---|
| a map of solids in meters can be played from start to goal | `Blockout.Trail`, `Blockout.Trail.run?` | [Space.Blockout.Play](../Gamelib/Space/Blockout/Play.lean) |
| a player can never leave the map or reach a forbidden place (proof) | `Blockout.Trail.shut`, `Blockout.Trail.bars`, `Blockout.Trail.limits` | [Space.Blockout.Limits](../Gamelib/Space/Blockout/Limits.lean) |
| rooms, doors and windows in real sizes on one floor plan | `Plan`, `Plan.issues`, `Plan.reached` | [Space.Blockout.Plan](../Gamelib/Space/Blockout/Plan.lean) |
| a line of sight between two points of a map: cover, guards and vision | `Blockout.Scene.clear`, `Blockout.sees`, `Blockout.Guard.notices` | [Space.Blockout.Trek](../Gamelib/Space/Blockout/Trek.lean) |
| the top of a jump under a low ceiling, and the speeds that land on a platform | `Motion.Jump.apex`, `Motion.Jump.clears`, `Motion.Jump.speeds?` | [Physics.Jump](../Gamelib/Physics/Jump.lean) |
| how far a vehicle or a thrown thing flies, without wind and without bounce | `Vehicle.leap` | [Simulation.Racing.Vehicle](../Gamelib/Simulation/Racing/Vehicle.lean) |
| puzzles that need two players or a switch | `Blockout.Crew`, `Blockout.Crew.issues`, `Blockout.Crew.alone` | [Space.Blockout.Crew](../Gamelib/Space/Blockout/Crew.lean) |
| a co-op room that really needs all players, for every way to play and not only for a search | `Blockout.Crew.bound`, `Blockout.Crew.verdict` | [Space.Blockout.Crew.Bound](../Gamelib/Space/Blockout/Crew/Bound.lean) |
| a soft body with two hands that climbs, carries, pulls and drops things | `Blockout.Rig`, `Blockout.Rig.explore` | [Space.Blockout.Rig](../Gamelib/Space/Blockout/Rig.lean) |
| a timed way past things that repeat, such as traps or moving floors | `PhasePlan.route` | [Space.PhasePlan](../Gamelib/Space/PhasePlan.lean) |
| places out of reach or without a way back in a very large open world | `Continent.World.rounds`, `Continent.World.lost`, `Continent.World.traps` | [Space.Continent.Audit](../Gamelib/Space/Continent/Audit.lean) |
| empty walks, crowds of places and long detours in a very large open world | `Continent.World.quiet`, `Continent.World.empties`, `Continent.World.crowd`, `Continent.World.detours` | [Space.Continent.Audit](../Gamelib/Space/Continent/Audit.lean) |
| whether a traveller sees a landmark or the next goal | `Continent.World.landmarks`, `Continent.World.sights` | [Space.Continent.Sight](../Gamelib/Space/Continent/Sight.lean) |
| whether a very large world loads in time and fits into the memory | `Continent.World.stream`, `Continent.World.heap`, `Continent.World.loading` | [Space.Continent.Sight](../Gamelib/Space/Continent/Sight.lean) |
| in what time different players finish a very large world | `Continent.World.travel`, `Continent.World.worstGap` | [Space.Continent.Walk](../Gamelib/Space/Continent/Walk.lean) |

#### Boards, cells and buildings

| I want to check … | Use | Module |
|---|---|---|
| the movement range on a board of square or hex cells, with cover, chokepoints and areas that are cut off | `Board.range`, `Board.chokepoints`, `Board.cutOff`, `Board.covered` | [Space.Board](../Gamelib/Space/Board.lean) |
| cells, cover and sight for a game on a board, read from solids in meters | `Board.Layout.ground` | [Space.Board.Solids](../Gamelib/Space/Board/Solids.lean) |
| a hexagon board | `Hex.distance`, `Hex.neighbors` | [Space.Hex](../Gamelib/Space/Hex.lean) |
| the cells that a unit can reach if each kind of terrain has a price, on a grid of your own | `LeastPath.table`, `LeastPath.cheapest` | [Core.LeastPath](../Gamelib/Core/LeastPath.lean) |
| the shortest way between rooms or cells if all steps have the same price | `Network.route`, `Network.failedEdges` | [Space.Route](../Gamelib/Space/Route.lean) |
| the cheapest way to a goal if each action of the game has another price, such as time or danger | `System.cheapestBy`, `System.cheapest` | [Verification.CostRoute](../Gamelib/Verification/CostRoute.lean) |
| furniture, machines or buildings on a grid: overlap, free way to each piece, reach and one more layout | `Placement.Rules.issues`, `Placement.Rules.unreached`, `Placement.uncovered`, `Placement.Rules.arrange?` | [Space.Placement](../Gamelib/Space/Placement.lean) |
| the cells of a street or a wall that the player drags with the mouse | `Placement.trail` | [Space.Placement](../Gamelib/Space/Placement.lean) |
| random resource patches with a fair start: enough of each kind near the home | `Deposit.Land.make?`, `Deposit.Land.issues`, `Deposit.Land.failing` | [Space.Deposits](../Gamelib/Space/Deposits.lean) |
| more people or goods than a street or a door can hold, for routes that you give | `Network.failedEdges` | [Space.Route](../Gamelib/Space/Route.lean) |
| names, technologies out of reach and useless kinds of a game about empires | `Dominion.issues` | [Simulation.Dominion](../Gamelib/Simulation/Dominion.lean) |
| whether a plan, a seat or a goal wins too often in a game about empires | `Dominion.tales`, `Dominion.Tale.wins`, `Dominion.Tale.seatWins`, `Dominion.Tale.ends` | [Simulation.Dominion](../Gamelib/Simulation/Dominion.lean) |
| whether an early leader always wins, or treaties make war pointless | `Dominion.Tale.runaway`, `Dominion.Tale.fruitful` | [Simulation.Dominion](../Gamelib/Simulation/Dominion.lean) |
| how long a beaten power waits, and how many decisions a turn needs | `Dominion.Tale.waits`, `Dominion.Tale.busy` | [Simulation.Dominion](../Gamelib/Simulation/Dominion.lean) |
| a world of blocks with useless goods, closed ore or goods for nothing | `BlockWorld.issues`, `BlockWorld.World.faults` | [Simulation.BlockWorld](../Gamelib/Simulation/BlockWorld.lean) |
| which seeds of a world of blocks nobody can win, and the next good one | `BlockWorld.Game.poor`, `BlockWorld.Game.fair?` | [Simulation.BlockWorld](../Gamelib/Simulation/BlockWorld.lean) |
| whether players reach the last goal of a world of blocks, and what stops them | `BlockWorld.Game.games`, `BlockWorld.Report` | [Simulation.BlockWorld](../Gamelib/Simulation/BlockWorld.lean) |

#### Roads and vehicles

| I want to check … | Use | Module |
|---|---|---|
| a road or race track: a closed loop, its length, corners and width | `Road.close?`, `Road.Lane.radius?`, `Road.Lane.total` | [Space.Road](../Gamelib/Space/Road.lean) |
| a vehicle: time to top speed, stopping distance, drift boosts, and zigzag that is faster than the straight way | `Vehicle.timeTo`, `Vehicle.stopping`, `Vehicle.snake` | [Simulation.Racing.Vehicle](../Gamelib/Simulation/Racing/Vehicle.lean) |
| lap times, and the gain of the racing line over the middle of the road | `Vehicle.lapTime`, `Road.Lane.racing` | [Simulation.Racing.Driver](../Gamelib/Simulation/Racing/Driver.lean) |
| a shortcut and the way around it | `Racing.Course.detour`, `Racing.Swap` | [Simulation.Racing.Course](../Gamelib/Simulation/Racing/Course.lean) |
| braking distance, corner speed, top speed or understeer of a real car | `Chassis.Car.stopping`, `Chassis.Car.cornering`, `Chassis.Car.top`, `Chassis.Car.understeer` | [Physics.Chassis.Car](../Gamelib/Physics/Chassis/Car.lean) |
| how a car moves on four slipping tires | `Chassis.Rig.step` | [Physics.Chassis.Motion](../Gamelib/Physics/Chassis/Motion.lean) |
| round times of a car, a setup and a driver | `Chassis.Track.pace`, `Chassis.Track.laps` | [Physics.Chassis](../Gamelib/Physics/Chassis.lean) |
| passes, stops, rain, flags and penalties in a race of real cars | `Chassis.race` | [Physics.Chassis.Race](../Gamelib/Physics/Chassis/Race.lean) |
| whether one plan for tires always wins | `Chassis.Book.ranking`, `Chassis.quick` | [Physics.Chassis.Strategy](../Gamelib/Physics/Chassis/Strategy.lean) |
| how an aircraft flies, stalls and spins | `Airframe.Flight.step`, `Airframe.Flight.steady`, `Airframe.Flight.stallTest` | [Physics.Airframe](../Gamelib/Physics/Airframe.lean) |
| stall speed, glide, climb, range and the length of a strip | `Airframe.stallSpeed`, `Airframe.bestGlide`, `Airframe.climb`, `Airframe.range`, `Airframe.startRoll` | [Physics.Airframe.Numbers](../Gamelib/Physics/Airframe/Numbers.lean) |
| whether pilots of different skill finish a flight | `Airframe.Pilot.fly`, `Airframe.Log` | [Physics.Airframe.Pilot](../Gamelib/Physics/Airframe/Pilot.lean) |
| orders that no aircraft can fly, and aircraft without work | `Airframe.refuses`, `Airframe.orphans`, `Airframe.grounded` | [Physics.Airframe.Check](../Gamelib/Physics/Airframe/Check.lean) |
| whether a machine that the player builds from parts works, breaks or flies | `Contraption.Mission.run`, `Contraption.Report` | [Simulation.Contraption](../Gamelib/Simulation/Contraption.lean) |
| whether a built machine may start, or an engine gives energy from nothing | `Contraption.Mission.faults`, `Contraption.Shop.issues`, `Contraption.Report.gain` | [Simulation.Contraption](../Gamelib/Simulation/Contraption.lean) |
| whether builders of different skill solve a building mission | `Contraption.Bench.search`, `Contraption.Bench.many`, `Contraption.Builder` | [Simulation.Contraption](../Gamelib/Simulation/Contraption.lean) |
| parts that no machine needs, and one machine that wins everywhere | `Contraption.worthless`, `Contraption.Bench.needs`, `Contraption.everywhere` | [Simulation.Contraption](../Gamelib/Simulation/Contraption.lean) |
| whether the result of a machine depends on the tick or on a small change | `Contraption.Bench.steady`, `Contraption.Bench.touchy` | [Simulation.Contraption](../Gamelib/Simulation/Contraption.lean) |

#### Camera

| I want to check … | Use | Module |
|---|---|---|
| subjects in the picture, their size on the screen and a crossed line | `Viewpoint.issues`, `Viewpoint.fills`, `Viewpoint.jumps` | [Space.Viewpoint](../Gamelib/Space/Viewpoint.lean) |
| a camera that keeps two or more targets in the frame | `CameraRig.frame`, `CameraRig.follow` | [Space.Framing](../Gamelib/Space/Framing.lean) |
| a camera behind a runner or a vehicle: the way ahead stays visible | `Viewpoint.Chase.along`, `Viewpoint.Chase.blind`, `Viewpoint.warning` | [Space.Viewpoint](../Gamelib/Space/Viewpoint.lean) |
| camera shake that hides the player or a target | `CameraShake.firstSettingIssue?` | [Space.CameraShake](../Gamelib/Space/CameraShake.lean) |
| the size of a thing in the picture at a zoom level | `CameraRig.Shot.projectBox` | [Space.Zoom.Projection](../Gamelib/Space/Zoom/Projection.lean) |

#### Controls

| I want to check … | Use | Module |
|---|---|---|
| two actions use the same button, or an action has none | `Keymap.conflicts`, `Keymap.missing` | [Interaction.Rebinding](../Gamelib/Interaction/Rebinding.lean) |
| two actions of one moment need the same finger | `Grasp.clashes`, `Grasp.missing`, `Grasp.issues` | [Interaction.Grasp](../Gamelib/Interaction/Grasp.lean) |
| input buffer and late or early presses | `InputBuffer.select`, `InputBuffer.dispatch` | [Interaction.Buffer](../Gamelib/Interaction/Buffer.lean) |
| a guard against a press by accident, for example when a choice appears during a fight | `Timeline.debounce` | [Time.Schedule.Debounce](../Gamelib/Time/Schedule/Debounce.lean) |
| one press at the right moment: a swing meter, a quick-time event, a parry or a click with a normal error | `LaneChart.grade`, `LaneChart.wobble`, `LaneChart.Rig` | [Interaction.LaneChart](../Gamelib/Interaction/LaneChart.lean) |
| inputs with a direction path or a charge, and an input that gives a wrong move | `CommandInput.moves`, `CommandInput.mistaken` | [Interaction.CommandInput](../Gamelib/Interaction/CommandInput.lean) |
| drag and drop of items or tiles | `DragDrop.resolve`, `DragDrop.hit` | [Interaction.DragDrop](../Gamelib/Interaction/DragDrop.lean) |
| the notes of a rhythm game: fingers, timing windows and difficulty | `LaneChart.plan?`, `LaneChart.grade`, `LaneChart.Chart.rate` | [Interaction.LaneChart](../Gamelib/Interaction/LaneChart.lean) |
| a minigame in which the player keeps a moving target in a ring, such as fishing | `Tracking` | [Interaction.Tracking](../Gamelib/Interaction/Tracking.lean) |
| a call in a headset game that a short, seated or one-handed player cannot reach | `BodyPlay.issues`, `BodyPlay.Chart.suited` | [Interaction.BodyPlay.Audit](../Gamelib/Interaction/BodyPlay/Audit.lean) |
| how often bodies of several sizes finish strikes, throws and ducks in a headset, and how tired the arms get | `BodyPlay.play`, `BodyPlay.Run` | [Interaction.BodyPlay.Play](../Gamelib/Interaction/BodyPlay/Play.lean) |
| a hand that meets a wall or a guest | `BodyPlay.Room`, `BodyPlay.Run.bumps` | [Interaction.BodyPlay](../Gamelib/Interaction/BodyPlay.lean) |
| an estimate of the discomfort of jumps, glides and turns in a headset | `BodyPlay.journey`, `BodyPlay.Unease` | [Interaction.BodyPlay.Travel](../Gamelib/Interaction/BodyPlay/Travel.lean) |
| a text or a thing too near, too small or too high for the eyes in a headset | `BodyPlay.Optics.issues` | [Interaction.BodyPlay.Travel](../Gamelib/Interaction/BodyPlay/Travel.lean) |

#### Menus and screens

| I want to check … | Use | Module |
|---|---|---|
| a menu, shop or pause screen: every page opens and returns, and the number of presses | `Menu.Nav.issues`, `Menu.Nav.quickest` | [Interaction.Menu.Flow](../Gamelib/Interaction/Menu/Flow.lean) |
| text or buttons that overlap, leave the screen or are hard to read | `Menu.Screen.issues`, `Menu.Screen.hit` | [Interaction.Menu.Screen](../Gamelib/Interaction/Menu/Screen.lean) |
| a radial menu | `Menu.Ring.radius?`, `Menu.Ring.place` | [Interaction.Menu.Ring](../Gamelib/Interaction/Menu/Ring.lean) |
| the size of text or a button for the eye on a phone or TV | `Menu.Device.arcOf`, `Menu.Device.small` | [Interaction.Menu.Style](../Gamelib/Interaction/Menu/Style.lean) |
| colors that color-blind players confuse | `Menu.Vision.apart`, `Menu.Style.confused` | [Interaction.Menu.Style](../Gamelib/Interaction/Menu/Style.lean) |
| contrast of text and background | `SRGB.contrast`, `SRGB.inkContrast` | [Interaction.SRGB](../Gamelib/Interaction/SRGB.lean) |
| flashes that can cause a seizure | `Menu.Flash.report`, `Menu.Flash.Report.safe` | [Interaction.Menu.Flash](../Gamelib/Interaction/Menu/Flash.lean) |

#### Look and sound

| I want to check … | Use | Module |
|---|---|---|
| a talking portrait with parameters: holes, bends that go too far, hair, blinks and lips | `Puppet.Model.issues`, `Puppet.Blink`, `Puppet.Lips` | [Presentation.Puppet](../Gamelib/Presentation/Puppet.lean) |
| a figure with bones: feet that slide, hard joints, and strikes that agree with the rules | `Puppet.Motion.issues`, `Puppet.Attack.issues` | [Presentation.Puppet](../Gamelib/Presentation/Puppet.lean) |
| every event has a cue in time that can be seen and heard | `CuePlan.issues`, `CuePlan.accepts` | [Presentation.Feedback](../Gamelib/Presentation/Feedback.lean) |
| many sounds at the same time: which sound stops and which one stays | `VoicePool.Stealing.rule`, `VoicePool.Grouped.rule`, `VoicePool.Grouped.minimumFor` | [Time.VoiceStealing](../Gamelib/Time/VoiceStealing.lean) |
| music that becomes quiet under a voice | `Duck.attenuation`, `Duck.firstUncovered` | [Time.Ducking](../Gamelib/Time/Ducking.lean) |
| the time to read a caption | `Caption.readingShortfalls`, `Caption.audit` | [Presentation.Captions](../Gamelib/Presentation/Captions.lean) |
| places that a lamp lights and places in its shadow | `Spotlight.sample`, `Spotlight.illumination` | [Presentation.SceneLighting](../Gamelib/Presentation/SceneLighting.lean) |
| a noise that goes through rooms and doors | `RoomAudio.path` | [Presentation.RoomAudio](../Gamelib/Presentation/RoomAudio.lean) |
| a piece of music: bars, range, chords and the end of the loop | `Score.uneven`, `Score.within`, `Score.rough`, `Score.seam` | [Presentation.Score](../Gamelib/Presentation/Score.lean) |

#### Rules, code and briefs

| I want to check … | Use | Module |
|---|---|---|
| a design brief has all topics, links and samples, and each sample can fail | `DesignDoc.guardBrief`, `DesignDoc.guardBriefTopics`, `DesignDoc.guardBriefSamples` | [Tactic.Brief](../Gamelib/Tactic/Brief.lean) |
| a programmer or an artist must guess something: camera, look, start and end, pauses, network, printed parts | `DesignDoc.guardBriefWhole` | [Tactic.Brief.Whole](../Gamelib/Tactic/Brief/Whole.lean) |
| a key without a rule, a value that no screen shows, or an event without a sound | `DesignDoc.guardBriefWires` | [Tactic.Brief.Whole](../Gamelib/Tactic/Brief/Whole.lean) |
| a number without a unit, and rules that only the library knows | `DesignDoc.guardBriefUnits`, `DesignDoc.guardBriefBorrowed` | [Tactic.Brief.Whole](../Gamelib/Tactic/Brief/Whole.lean) |
| only the rows of a brief that you just changed, with the values of a failed sample | `DesignDoc.Brief.draft` | [Tactic.Brief.Draft](../Gamelib/Tactic/Brief/Draft.lean) |
| every state that play can reach follows a rule, or the shortest way to break it | `System.findStateIssue`, `System.findRoute` | [Verification.Reachability](../Gamelib/Verification/Reachability.lean) |
| the behavior of an enemy, and a plan that reaches its goal | `Behavior.selector`, `Behavior.shadowed`, `System.plan` | [AI.Planning](../Gamelib/AI/Planning.lean) |
| an order by several keys, such as the turn order or the places with ties | `preferBy` | [Logic.Ranking](../Gamelib/Logic/Ranking.lean) |
| undo and redo | `Undo.record`, `Undo.undo?`, `Undo.redo?` | [Simulation.Undo](../Gamelib/Simulation/Undo.lean) |
| online play with rollback after a late input | `System.predict`, `System.Prediction.correct` | [Simulation.Prediction](../Gamelib/Simulation/Prediction.lean) |
| a saved game that loses a part of the state | `SaveCodec.findLoss`, `SaveCodec.firstLoss` | [Verification.Save](../Gamelib/Verification/Save.lean) |
| a system of linear equations with exact fractions | `Linear.solve`, `Linear.satisfies` | [Core.Linear](../Gamelib/Core/Linear.lean) |
| an exact fraction as a decimal number for a formula | `Menu.real` | [Interaction.Menu.Shape](../Gamelib/Interaction/Menu/Shape.lean) |

To collect the answers for one game in a file, [write a brief](../manual/Guide/Briefs.lean).

### Manual chapters

- [Write a brief for a new game](../manual/Guide/Briefs.lean)
- [Choose an API by task](../manual/Guide/Tasks.lean)
- [Modeling game systems](../manual/Guide/Modeling.lean)
- [Verification guide](../manual/Guide/Verification.lean)
- [Traces and recordings](../manual/Guide/Recordings.lean)
- [Stories, clues and mysteries](../manual/Guide/Stories.lean)
- [Checking finite games](../manual/Guide/Finite.lean)
- [Random rewards and drop rates](../manual/Guide/Rewards.lean)
- [Repeated attempts and guarantees](../manual/Guide/Attempts.lean)
- [Cards and shuffled schedules](../manual/Guide/Decks.lean)
- [Event cascades and predicted inputs](../manual/Guide/Network.lean)
- [Planning routes and AI behavior](../manual/Guide/Planning.lean)
- [Search for plans and costs](../manual/Guide/Search.lean)
- [Traps, dead buttons and recovery](../manual/Guide/Traps.lean)
- [Timetables, deadlines and resets](../manual/Guide/Timetables.lean)
- [Dashes, landings and joints](../manual/Guide/Motion.lean)
- [Simulate a game and test its balance](../manual/Guide/Balance.lean)
- [Economy and production](../manual/Guide/Economy.lean)
- [Play a game of your genre](../manual/Guide/Genres.lean)
- [Recharge and cooldowns](../manual/Guide/Recharge.lean)
- [Show a dash recharge on the HUD](../manual/Guide/Dash.lean)
- [Platform jumps and moving surfaces](../manual/Guide/Platforming.lean)
- [Layout and scrolling](../manual/Guide/Layout.lean)
- [Levels and maps](../manual/Guide/Maps.lean)
- [Sticks, holds, taps and buffers](../manual/Guide/Controls.lean)
- [Key bindings](../manual/Guide/Bindings.lean)
- [Buttons, pointers and drags](../manual/Guide/Pointer.lean)
- [Settings, focus and dialogs](../manual/Guide/Focus.lean)
- [Dialogue, localization and captions](../manual/Guide/Text.lean)
- [Character assets and assembly](../manual/Guide/Assets.lean)
- [Sound feedback and beats](../manual/Guide/Audio.lean)
- [Voices and channels](../manual/Guide/Voices.lean)
- [Volume, fades and music](../manual/Guide/Music.lean)
- [Sound in space](../manual/Guide/SpatialAudio.lean)
- [Checking interacting systems](../manual/Guide/Systems.lean)
- [Loading and scene transitions](../manual/Guide/Transitions.lean)

## Module index

[AI](#ai-modules) · [Core](#core-modules) · [Interaction](#interaction-modules) · [Logic](#logic-modules) · [Physics](#physics-modules) · [Presentation](#presentation-modules) · [Simulation](#simulation-modules) · [Space](#space-modules) · [Tactic](#tactic-modules) · [Time](#time-modules) · [Verification](#verification-modules)

Append the linked name to the section name. For example, under **Time modules**, import `Runs.Basic` as `Gamelib.Time.Runs.Basic`. For a row named after its section, use the section name once, as in `Gamelib.Tactic`.

### AI modules

| Module | Features |
|---|---|
| [Belief](../Gamelib/AI/Belief.lean) | Combine teammates’ observations, predict hidden moves and choose a joint plan that handles all listed rival replies |
| [TeamLearning](../Gamelib/AI/TeamLearning.lean) | Update a shared belief from noisy reports, optimize legal joint plans and learn from observed team rewards |
| [Flock](../Gamelib/AI/Flock.lean) | Steer a flock from one snapshot using separation, alignment, cohesion and per-axis speed limits |
| [Perception](../Gamelib/AI/Perception.lean) | Check sight cones and segment occlusion, then share visible targets across observers |
| [Planning](../Gamelib/AI/Planning.lean) | Behavior trees, utility scores, shadowed branches and unit-cost plans |
| [Routine](../Gamelib/AI/Routine.lean) | Typed behavior memory, interruption, world replay and rejected action search |

### Core modules

| Module | Features |
|---|---|
| [Angle](../Gamelib/Core/Angle.lean) | Convert degrees and radians |
| [Decimal](../Gamelib/Core/Decimal.lean) | Read a decimal `Float` such as `0.7` in a loop without the slow conversion of Lean. `open Gamelib` turns it on, and each bit stays the same |
| [Blank](../Gamelib/Core/Blank.lean) | Detect fields that contain only spaces, controls or selected invisible formatting marks |
| [BlendBound](../Gamelib/Core/BlendBound.lean) | Prove that a triangle keeps its area and an edge its length over a whole blend of one or two parameters, or find a point that fails |
| [Budget](../Gamelib/Core/Budget.lean) | Minimum reserves, closing balances and payments from funds with separate limits |
| [BudgetIndex](../Gamelib/Core/BudgetIndex.lean) | Price or input priority under an inclusive usage limit |
| [LinearLimit](../Gamelib/Core/LinearLimit.lean) | Exact rational parameter ranges and conflicting linear inequalities |
| [Slider](../Gamelib/Core/Slider.lean) | Rational increments, allowed menu positions and nearest valid settings |
| [CheckTable](../Gamelib/Core/CheckTable.lean) | Row and rule indices for the first failure or every failure in a table |
| [Charge](../Gamelib/Core/Charge.lean) | Nondecreasing costs with setup fees, blocks and marginal price tiers |
| [Checked](../Gamelib/Core/Checked.lean) | Validated values, scoped references and capacity bounds |
| [Circular](../Gamelib/Core/Circular.lean) | Periodic coordinates and shortest signed displacements. `Circular.delta_advance` proves that a common offset preserves the displacement after both positions wrap |
| [Compensation](../Gamelib/Core/Compensation.lean) | Minimize the largest unpaid loss under a fixed budget and prove the minimum cost for a given limit and each one-unit reduction |
| [CompletionCost](../Gamelib/Core/CompletionCost.lean) | Independent reward schedules, completion costs and minimum budgets |
| [ConditionalModifier](../Gamelib/Core/ConditionalModifier.lean) | Stat-dependent choices, transition tests and minimum reachable targets |
| [Deck](../Gamelib/Core/Deck.lean) | Import hand probabilities, ordered draw replay and indexed encoding |
| [Deck.Encoding](../Gamelib/Core/Deck/Encoding.lean) | Encode requested cards as tickets, choose the first remaining copy and state when a request fails |
| [Deck.Groups](../Gamelib/Core/Deck/Groups.lean) | Exact chances for hands with several kinds of cards at once, also after a replacement of cards and more draws |
| [Deck.Index](../Gamelib/Core/Deck/Index.lean) | Draw by remaining position, search partitioned decks and retain earlier versions |
| [Deck.Mix](../Gamelib/Core/Deck/Mix.lean) | Exact chances for a hand from a deck with several kinds of cards. Find the chance to pay for a mix of needs when each card has several ends and pays only one |
| [Deck.Probability](../Gamelib/Core/Deck/Probability.lean) | Exact match counts and probabilities for uniform hands without replacement |
| [Deck.Replay](../Gamelib/Core/Deck/Replay.lean) | Replay logs with automatic indexing, and report the first invalid ticket. [Exchange cards](../manual/Guide/Decks.lean) with `Deck.redraw?`. Supply equal numbers of valid tickets for the shrinking hand and reserve. Draw replacements before returning cards. |
| [Deck.Reveal](../Gamelib/Core/Deck/Reveal.lean) | Exact chances for damage that turns up cards until a cancel card stops it, also over several attacks and after a new deck. Compare races to a last level |
| [Depot](../Gamelib/Core/Depot.lean) | Count items at places and move them. The type proves that no item is lost or doubled, for each simulation that stores its items here |
| [EraseIndices](../Gamelib/Core/EraseIndices.lean) | Remove original zero-based positions in one scan. Ignore duplicate and out-of-range indices |
| [Distribution](../Gamelib/Core/Distribution.lean) | Draw tickets, count event weights and compute exact expectations and probabilities |
| [Probability.Chances](../Gamelib/Core/Probability/Chances.lean) | Merge equal outcomes after each random step, so a long chain keeps a short exact table with the sum one |
| [Probability.Pool](../Gamelib/Core/Probability/Pool.lean) | Exact distribution for a pool of dice and for attack dice against defense dice. Prove that the sum is one and that one more die never lowers its side |
| [FirstDifference](../Gamelib/Core/FirstDifference.lean) | Find the first changed or missing list item after projecting each side to a common type |
| [FirstHit](../Gamelib/Core/FirstHit.lean) | Finite schedules, streaks, reward policies, budgets and stopping times |
| [FirstHit.Budget](../Gamelib/Core/FirstHit/Budget.lean) | Find affordable attempts, minimum budgets and actual spending |
| [FirstHit.Comparison](../Gamelib/Core/FirstHit/Comparison.lean) | Compare expected attempt counts before and after the forced draw |
| [FirstHit.Reach](../Gamelib/Core/FirstHit/Reach.lean) | Compute first-hit probabilities and mean steps to success or timeout, inspect the stopping state and search for a deadline |
| [FirstHit.Rewards](../Gamelib/Core/FirstHit/Rewards.lean) | Record each draw and select reward tables from inventory |
| [FirstHit.Schedule](../Gamelib/Core/FirstHit/Schedule.lean) | Calculate first success times, guarantees and probability thresholds |
| [FirstHit.Streak](../Gamelib/Core/FirstHit/Streak.lean) | Carry misses across sessions and count hits under a reset schedule |
| [FloorSum](../Gamelib/Core/FloorSum.lean) | Sum integer quotients or test whether a modular progression enters a half-open window |
| [Foundation](../Gamelib/Core/Foundation.lean) | Distinct `Key` and `Quantity` types, closed intervals, properties, requirements and executable checks |
| [Foundation.Checks](../Gamelib/Core/Foundation/Checks.lean) | Properties, logical requirements, pass checks, first failures and complete diagnostics |
| [Foundation.Lists](../Gamelib/Core/Foundation/Lists.lean) | All pairs of a list, duplicate removal, filtering and bounds on sums over subsets |
| [Foundation.Sum](../Gamelib/Core/Foundation/Sum.lean) | Add one value per entry in a single pass, including repeated entries |
| [Foundation.Types](../Gamelib/Core/Foundation/Types.lean) | Tagged identifiers, quantities and closed intervals. Compare both endpoints with `==` when the endpoint type has decidable equality. Use `Interval.mapEndpoints` to evaluate a function at both ends. |
| [Frontier](../Gamelib/Core/Frontier.lean) | Indexed selection of incomparable pairs with input order and tie guarantees |
| [Grouping](../Gamelib/Core/Grouping.lean) | Duplicate removal, ordered groups, conflicting values and prepared lookups |
| [Grouping.Completion](../Gamelib/Core/Grouping/Completion.lean) | Use `missingDistinct required seen` to list missing IDs once in first requirement order. Use `completedAll required seen` when the required list must contain at least one ID. Use [`completedCatalog? total required seen`](../manual/Guide/Transitions.lean) when the catalog can hide IDs. A zero total or a different distinct count gives `none`. Check catalog membership separately. Use `completionRatio? required seen` for the exact fraction of distinct required IDs found. An empty requirement list gives `none`. The module imports `Gamelib.Core.Ramp` for the fraction. |
| [Grouping.ConflictSpec](../Gamelib/Core/Grouping/ConflictSpec.lean) | Characterize the first disagreement by its consistent prefix and prove that appending rows preserves the reported pair |
| [Grouping.Conflicts](../Gamelib/Core/Grouping/Conflicts.lean) | Check consistency per key or list every pair of positions with conflicting values |
| [Grouping.Distinct](../Gamelib/Core/Grouping/Distinct.lean) | Use `allDistinct` for uniqueness or `firstDuplicate?` for the first repeated value and its zero-based position. Keep the [first row per key](../manual/Guide/Transitions.lean) or the first occurrence of each value. Use `takeDistinctBy key limit rows` to stop after the first `limit` distinct keys. Zero skips all rows. Use `distinctFirstBy_cons` to remove later rows with the first key. Use `eraseDups_flatMap` to skip repeated inputs before expanding and deduplicating outputs. Use `countDistinct` to count different IDs without building a list of them. |
| [Grouping.FirstConflict](../Gamelib/Core/Grouping/FirstConflict.lean) | [Find the first disagreement](../manual/Guide/Text.lean) in one pass with a hash map |
| [Grouping.Hashed](../Gamelib/Core/Grouping/Hashed.lean) | Sum amounts, count rows or count distinct values per key. Keep duplicate values in input order with `groupValuesByKey`. |
| [Grouping.Lookup](../Gamelib/Core/Grouping/Lookup.lean) | Read the values of a key with `valuesFor`. Use `lookupUnique?` or `lookupExclusive?` when one row must match. Use `uniqueBest?` or `agreedBest?` for the sole best row or value. |
| [Grouping.Memo](../Gamelib/Core/Grouping/Memo.lean) | [Index the first row per key](../manual/Guide/Text.lean) or cache computations that agree on equal keys |
| [Grouping.Ordered](../Gamelib/Core/Grouping/Ordered.lean) | Group rows in a tree map |
| [Grouping.Ready](../Gamelib/Core/Grouping/Ready.lean) | Use `extractReady ready limit rows` to [take eligible rows](../manual/Guide/Transitions.lean). Keep all other rows in queue order. A zero limit keeps the entire queue. |
| [Growth](../Gamelib/Core/Growth.lean) | Compound growth of a number: given opening values, then one factor for each step. Use it for prices or health by level, not for crops |
| [History](../Gamelib/Core/History.lean) | First-value retention, recovery candidates, sequence numbers, threshold crossings, bounded histories, recent means, percentiles and trace differences. Use [`beforeCutoff?`](../manual/Guide/Systems/Ranking.lean) on events in play order. A goal before any cutoff gives `some true`. An earlier cutoff or a tie in one event gives `some false`. With neither signal, the result is `none`. |
| [IndexedSearch](../Gamelib/Core/IndexedSearch.lean) | Find the first result or collect matching values and positions in input order with `filterMapIndexed` |
| [Lineup](../Gamelib/Core/Lineup.lean) | One positional pick per group, shuffled into ticket order with exact replay |
| [Lineup.Draw](../Gamelib/Core/Lineup/Draw.lean) | Count ordered draws, decode a ticket and recover it from recorded picks |
| [Lineup.Probability](../Gamelib/Core/Lineup/Probability.lean) | Exact single-slot, joint and conditional probabilities for uniform tickets |
| [Lineup.Schedule](../Gamelib/Core/Lineup/Schedule.lean) | Assign picks to distinct keys, diagnose invalid schedules and replay keyed logs |
| [Lineup.Slot](../Gamelib/Core/Lineup/Slot.lean) | Read one pick and test its value without constructing the shuffled list |
| [LeastPath](../Gamelib/Core/LeastPath.lean) | Choose one action for each entry of a list with the least sum of costs, if each action changes a state. Prove that no way is cheaper and that a blocked list has no way |
| [Linear](../Gamelib/Core/Linear.lean) | Exact recipe ratios: how many machines of each kind make a target amount. `Linear.solve` solves as many linear equations as unknowns, with fractions and for one or more targets, and `Linear.satisfies` checks the result |
| [Minimum](../Gamelib/Core/Minimum.lean) | Prove eligibility, minimum score and tie order for `List.minOn?` without comparing items for equality |
| [Memo](../Gamelib/Core/Memo.lean) | Prepare a lookup using decidable equality, evaluate unlisted inputs directly and query any prepared lookup with `Memoized.runMany` |
| [Modifier](../Gamelib/Core/Modifier.lean) | Ordered stat changes, state-dependent choices, shared budgets and attainable extremes |
| [Needed](../Gamelib/Core/Needed.lean) | Find all smallest sets of clues, keys, skills or parts that suffice for a goal, the things that each way needs and the things that no way needs. Prove that no smallest set is missing |
| [Modifier.Basic](../Gamelib/Core/Modifier/Basic.lean) | Apply ordered changes, fold groups and bound results over a closed range of base stats |
| [Modifier.Choices](../Gamelib/Core/Modifier/Choices.lean) | Ordered choices, traces and stat bounds without policy constraints |
| [Modifier.Policy](../Gamelib/Core/Modifier/Policy.lean) | Allowed choices, shared budgets and reference outcomes |
| [Modifier.Endpoints](../Gamelib/Core/Modifier/Endpoints.lean) | Search for attainable extremes under a modifier policy |
| [Modifier.Tuning](../Gamelib/Core/Modifier/Tuning.lean) | Check tuning constraints with or without a policy |
| [ModifierFrontier](../Gamelib/Core/ModifierFrontier.lean) | Shared choice traces, secondary stats and Pareto frontiers |
| [Pareto](../Gamelib/Core/Pareto.lean) | Incomparable choices, tie handling and coverage under a preorder |
| [Tuning](../Gamelib/Core/Tuning.lean) | Clamp integer stats, move toward a target and check tuning limits |
| [Variation](../Gamelib/Core/Variation.lean) | Total variation distance, outcomes with increased probability and bounds across random draws |
| [Words](../Gamelib/Core/Words.lean) | List all inputs up to a length for an exhaustive test. `mem_of` and `mem_upTo` prove that no list is missing |
| [Probability](../Gamelib/Core/Probability.lean) | Probability operations, indexed compaction and the full ticket API |
| [Probability.Bind](../Gamelib/Core/Probability/Bind.lean) | Map outcomes and combine draws. Compiled `bind` stores pending branches on the heap and preserves the original ticket order and denominator |
| [Probability.Compact](../Gamelib/Core/Probability/Compact.lean) | Merge repeated outcomes and reduce weights while preserving means and probabilities |
| [Probability.Conditional](../Gamelib/Core/Probability/Conditional.lean) | Filter weighted rows, recover original ticket ranks and apply Bayes’ rule |
| [Probability.Evolution](../Gamelib/Core/Probability/Evolution.lean) | Split a run at any tick and prove invariants. Compiled `evolve` skips full periods when the ordered outcomes and integer weights repeat |
| [Probability.Expectation](../Gamelib/Core/Probability/Expectation.lean) | Construct fixed outcomes and percentage tables, calculate weighted sums and compare means |
| [Probability.Rates](../Gamelib/Core/Probability/Rates.lean) | List positive outcome probabilities and check when a nonnegative score has zero mean |
| [Quadratic](../Gamelib/Core/Quadratic.lean) | Exact minimum times on closed intervals starting at zero and first integer deadlines with a nonpositive value |
| [Radical](../Gamelib/Core/Radical.lean) | Extract rational square roots or enclose the principal real root with a requested width |
| [Ramp](../Gamelib/Core/Ramp.lean) | Check `proportion? part total` for a share of a count. Interpolate rational values and clamp tick fractions with `Ramp.fraction`. |
| [Rate](../Gamelib/Core/Rate.lean) | Apply and compose rational rates with distinct input and output units |
| [Resources](../Gamelib/Core/Resources.lean) | Resource spending, balance conservation, batch settlement, minimum reserves and distributions with integer weights |
| [Precision](../Gamelib/Core/Precision.lean) | Round tagged rational values and bound absolute error and denominator size |
| [Rounding](../Gamelib/Core/Rounding.lean) | Floor and ceiling of signed rational values and scaled counts. `Rounding.ceilDiv` gives the minimum whole count for a positive unit size. `ceilDiv?` rejects zero size. |
| [Scale](../Gamelib/Core/Scale.lean) | Rates with units, ramps, geometric growth, rounding, clamping, expected values and probabilities |
| [StableSort](../Gamelib/Core/StableSort.lean) | Prove that filtering before or after a stable sort preserves the same sequence |
| [Spawn](../Gamelib/Core/Spawn.lean) | Start a task as `Task.spawn` does, but send its error messages to the error stream of the caller. A check can then keep the messages of a bad version quiet. `anew` copies a value into new memory. Give each task or each long game its own copy, because tasks that share one object wait for each other. Texts and functions stay shared. `stopped` tells a long search that its caller needs no answer any more. Each task has a thread of its own, because the shared pool of Lean can leave many long tasks to a few threads |
| [Stock](../Gamelib/Core/Stock.lean) | Check and deduct costs by resource kind |
| [Structure](../Gamelib/Core/Structure.lean) | Composition of relations, and requirements that a relation carries from one type to another |
| [SublistCost](../Gamelib/Core/SublistCost.lean) | Minimum-cost accepted subsequence, filtering with `cheapest_filter`, coverage and capacity pruning, [ties and budget changes](../manual/Guide/Modeling/Selection.lean) |
| [SublistCost.Length](../Gamelib/Core/SublistCost/Length.lean) | Compare total cost, then item count, and preserve the inclusive budget |
| [NatRange](../Gamelib/Core/NatRange.lean) | Find a match, minimize cost or check every value in a range without building a list |
| [Threshold](../Gamelib/Core/Threshold.lean) | All threshold searches |
| [Threshold.Basic](../Gamelib/Core/Threshold/Basic.lean) | Least and greatest passing inputs, known bounds and exponential probes |
| [Threshold.Candidates](../Gamelib/Core/Threshold/Candidates.lean) | Greatest passing value in an unsorted list with duplicates |
| [Threshold.Changes](../Gamelib/Core/Threshold/Changes.lean) | Change points on constant intervals |
| [Threshold.Intervals](../Gamelib/Core/Threshold/Intervals.lean) | Equal-value ranges and the first hit across resets |
| [Threshold.Pairs](../Gamelib/Core/Threshold/Pairs.lean) | Minimal passing pairs in two dimensions |
| [Threshold.Prefix](../Gamelib/Core/Threshold/Prefix.lean) | Return a full solution or [locate the first failing prefix](../manual/Guide/Modeling/Taps.lean) for a solver that preserves success on shorter prefixes |
| [Threshold.Witness](../Gamelib/Core/Threshold/Witness.lean) | Least and greatest successful inputs with their results, including reuse of a known passing upper bound |
| [TicketSource.Wide](../Gamelib/Core/TicketSource/Wide.lean) | Run and resume a list of draws. Each draw reads as many words as its table needs. Trace of all words |
| [TicketSource](../Gamelib/Core/TicketSource.lean) | One draw from a source of words by bounded rejection, generator state and replay differences. Use `TicketSource.Wide` to run a list of draws |
| [Tickets](../Gamelib/Core/Tickets.lean) | All three ticket modules |
| [Tickets.Count](../Gamelib/Core/Tickets/Count.lean) | Count event tickets and characterize probabilities zero and one on positive-weight rows |
| [Tickets.Rank](../Gamelib/Core/Tickets/Rank.lean) | Read zero-based tickets, find the first ticket of each row and locate ranked matches |
| [Tickets.Replay](../Gamelib/Core/Tickets/Replay.lean) | Compare two tables and find the first change or replay failure |

#### Core imports

**Rows and groups**

| You need | Import |
|---|---|
| All operations on groups | `Gamelib.Core.Grouping` |
| `distinctFirst`, `countDistinctWhere`, `matchesDistinct` | `Gamelib.Core.Grouping.Distinct` |
| `completedAll`, `completedAllWhere` | `Gamelib.Core.Grouping.Completion` |
| One row or value per key: `lookupUnique?`, `lookupExclusive?`, `uniqueBest?`, `agreedBest?`, `valuesFor` | `Gamelib.Core.Grouping.Lookup` |
| Tables for many keys: `countByKey`, `sumByKey`, `countDistinctByKey`, `groupValuesByKey`, `uniqueRowsBy`, `lookupUniqueMany?` | `Gamelib.Core.Grouping.Hashed` |
| The proof `lookupUniqueMany?_eq_mapM` | `Gamelib.Core.Grouping` |
| `groupByKey` | `Gamelib.Core.Grouping.Ordered` |
| `keyConflict?` | `Gamelib.Core.Grouping.FirstConflict` |
| `memoBy` | `Gamelib.Core.Grouping.Memo` |

**Money, rates and lineups**

| You need | Import |
|---|---|
| Cash flows in order, such as `Budget.statement?` | `Gamelib.Core.Budget` |
| Quantities by kind | `Gamelib.Core.Stock` |
| Cash flows, quantities and distributions | `Gamelib.Core.Resources` |
| Unit conversions | `Gamelib.Core.Rate` |
| Opening schedules and geometric growth | `Gamelib.Core.Growth` |
| Rates, growth and stock | `Gamelib.Core.Scale` |
| Checks of reward jumps, such as `Growth.firstJump` | `Gamelib.Verification.Balance.Growth` |
| All draws and replays of a lineup | `Gamelib.Core.Lineup` |
| Tickets of a lineup | `Gamelib.Core.Lineup.Draw` |
| Keyed schedules of a lineup | `Gamelib.Core.Lineup.Schedule` |
| One slot of a lineup | `Gamelib.Core.Lineup.Slot` |
| Exact odds of a lineup | `Gamelib.Core.Lineup.Probability` |

**Probability**

| You need | Import |
|---|---|
| Weighted rows, draws, means and event probabilities | `Gamelib.Core.Distribution` |
| The full API for distributions, with tickets | `Gamelib.Core.Probability` |
| `Distribution.expectation_add`, `Distribution.expectation_congr`, `certain`, `percent` | `Gamelib.Core.Probability.Expectation` |
| `probability_add_complement`, `probability_compl` | `Gamelib.Core.Tickets.Count` |
| The sum and complement lemmas together | `Gamelib.Core.Variation` |
| `Distribution.rates` | `Gamelib.Core.Probability.Rates` |
| `Distribution.compact` | `Gamelib.Core.Probability.Compact` |
| `Distribution.evolve` | `Gamelib.Core.Probability.Evolution` |
| `expectation_evolve_project`, `probability_evolve_project` for a smaller state | `Gamelib.Core.Probability.Evolution` |
| Bayes’ rule and ticket recovery | `Gamelib.Core.Probability.Conditional` |
| `firstReplayFailure` for recorded tickets | `Gamelib.Core.Tickets.Replay` |
| All calculations for the first hit | `Gamelib.Core.FirstHit` |
| Rewards that depend on the inventory | `Gamelib.Core.FirstHit.Rewards` |
| Labels of rates for the screen | `Gamelib.Presentation.ProbabilityText` |

### Interaction modules

| Module | Features |
|---|---|
| [Access](../Gamelib/Interaction/Access.lean) | Input routing, action-specific hit regions, game responses and shortest failing replays, focus navigation and accessible names |
| [Access.Target](../Gamelib/Interaction/Access/Target.lean) | Diagnose a click and check the requested widget and action |
| [Access.Focus](../Gamelib/Interaction/Access/Focus.lean) | Audit focus transitions between live widgets |
| [Access.Exposure](../Gamelib/Interaction/Access/Exposure.lean) | Prepare one target or an entire screen and report hit areas and gaps in focus order |
| [Access.LargestExposure](../Gamelib/Interaction/Access/LargestExposure.lean) | Maximize hit target dimensions and bound the scale of a specific action |
| [Access.ActionArea](../Gamelib/Interaction/Access/ActionArea.lean) | Find fixed-size and maximum-scale targets that dispatch one action |
| [Access.Action](../Gamelib/Interaction/Access/Action.lean) | Check game acceptance and effects for one target or a list of probes |
| [Access.Search](../Gamelib/Interaction/Access/Search.lean) | Find a shortest pointer replay leading to a failed probe |
| [Analog](../Gamelib/Interaction/Analog.lean) | Axis calibration, dead zones, hysteresis and button changes from device samples. Imports `Core.Rounding` for upward rounding. |
| [Basic](../Gamelib/Interaction/Basic.lean) | State-dependent controllers, feedback on rejected inputs, presentation controls that preserve gameplay, and timing checks |
| [Binding](../Gamelib/Interaction/Binding.lean) | Resolve each input against the current game state |
| [Buffer](../Gamelib/Interaction/Buffer.lean) | Bounded action queues, inclusive deadlines, cancellation and replay of executed actions |
| [BufferTuning](../Gamelib/Interaction/BufferTuning.lean) | Lifetime and capacity ranges, nearest settings and conflicting recordings |
| [ChartIndex](../Gamelib/Interaction/ChartIndex.lean) | Reuse press and rest data across chart judgments with an initial set of held keys |
| [Chord](../Gamelib/Interaction/Chord.lean) | Held modifiers, overlapping shortcuts and conflict-free rebinding |
| [Consumption](../Gamelib/Interaction/Consumption.lean) | Fresh presses, exclusive input ownership, partial rests and interrupted scoring |
| [CommandInput](../Gamelib/Interaction/CommandInput.lean) | Recognize motion inputs of a fighting game, such as a quarter circle, a zigzag or a double tap, held charge inputs and gestures. Find commands that hide each other, wrong moves after a walk and the slowest pace that still works |
| [Contrast](../Gamelib/Interaction/Contrast.lean) | Visible widget diagnostics, panel checks and the linear-light contrast API |
| [Contrast.Shared](../Gamelib/Interaction/Contrast/Shared.lean) | Lowest luminance for opaque text that meets the contrast threshold across background ranges |
| [Contrast.Basic](../Gamelib/Interaction/Contrast/Basic.lean) | Luminance ranges, overlays, minimum ink opacity and fades without widget dependencies |
| [ControlMode](../Gamelib/Interaction/ControlMode.lean) | Replay hold and toggle actions for one key. Repeated samples have no effect. Cancellation stops the action and a held key must be released before it can activate again. |
| [Controls](../Gamelib/Interaction/Controls.lean) | Actor inputs, contextual bindings and direct action mapping |
| [DoubleTap](../Gamelib/Interaction/DoubleTap.lean) | Pair short releases by key, defer singles and preserve hold events |
| [DoubleTap.Basic](../Gamelib/Interaction/DoubleTap/Basic.lean) | Recognize releases, validate timestamps and cancel pending gestures |
| [DoubleTap.Isolation](../Gamelib/Interaction/DoubleTap/Isolation.lean) | Project a recording onto one key while retaining the clock and cancellations |
| [DoubleTap.Recording](../Gamelib/Interaction/DoubleTap/Recording.lean) | Insert or remove clock ticks while preserving gesture replay |
| [DoubleTap.Replay](../Gamelib/Interaction/DoubleTap/Replay.lean) | Count taps and predict the output of isolated presses |
| [DoubleTap.Timing](../Gamelib/Interaction/DoubleTap/Timing.lean) | Convert an inclusive pairing gap to a single-tap latency and back |
| [DoubleTapTracks](../Gamelib/Interaction/DoubleTapTracks.lean) | Import joint replay, forecast proofs and gap fitting together |
| [DoubleTapTracks.Fit](../Gamelib/Interaction/DoubleTapTracks/Fit.lean) | Fit per-key gaps and identify conflicting deadlines or invalid recordings |
| [DoubleTapTracks.Isolation](../Gamelib/Interaction/DoubleTapTracks/Isolation.lean) | Prove that a key keeps its forecast during joint replay and that fitting all trials rules out audit discrepancies |
| [DoubleTapTracks.Replay](../Gamelib/Interaction/DoubleTapTracks/Replay.lean) | Merge key tracks, compare event order and audit each key against its forecast |
| [DoubleTapTuning](../Gamelib/Interaction/DoubleTapTuning.lean) | Fit tap groups, validate press durations and forecast gestures |
| [DoubleTapTuning.Trials](../Gamelib/Interaction/DoubleTapTuning/Trials.lean) | Find the first failing trial, fit per-key timing or report conflicting requirements |
| [DragArea](../Gamelib/Interaction/DragArea.lean) | Press and release rectangles for a game action, with pixel and region searches |
| [DragDrop](../Gamelib/Interaction/DragDrop.lean) | Pointer ownership, drag previews, cancellation and accepted drop actions |
| [DragRoute](../Gamelib/Interaction/DragRoute.lean) | Shortest paths to infeasible drag requirements and concrete pointer recordings |
| [EditPreview](../Gamelib/Interaction/EditPreview.lean) | Timed draft previews, rollback, dialog IDs and save confirmation |
| [EditSession](../Gamelib/Interaction/EditSession.lean) | Tabbed drafts, discard confirmation, pending writes, save acknowledgements and first-error diagnostics |
| [Feedback](../Gamelib/Interaction/Feedback.lean) | React to rejected inputs and add presentation controls that preserve reachable game states |
| [Grasp](../Gamelib/Interaction/Grasp.lean) | Say which finger and which button does each action. Find actions of one moment that need the same finger or button |
| [Focus](../Gamelib/Interaction/Focus.lean) | All panel focus controllers and replay proofs |
| [Focus.Basic](../Gamelib/Interaction/Focus/Basic.lean) | Key presses, activation, focus scopes and the first failing required key |
| [Focus.Boundary](../Gamelib/Interaction/Focus/Boundary.lean) | Remove reserved boundary presses from mixed recordings without changing replay |
| [Focus.Extension](../Gamelib/Interaction/Focus/Extension.lean) | Add moves on one screen while preserving existing key bindings and successful replays |
| [Focus.Indexed](../Gamelib/Interaction/Focus/Indexed.lean) | Reuse live widgets and movement bindings across queries and navigation keys |
| [Focus.Mixed](../Gamelib/Interaction/Focus/Mixed.lean) | Interleaved key presses and clicks, reachable states and replay |
| [Focus.MixedReplay](../Gamelib/Interaction/Focus/MixedReplay.lean) | Replay chunks, inspect a rejected key or click and resume before it |
| [Focus.Modal](../Gamelib/Interaction/Focus/Modal.lean) | Save and restore the calling widget across nested dialogs |
| [Focus.Navigation](../Gamelib/Interaction/Focus/Navigation.lean) | Reserve movement keys at menu boundaries |
| [Focus.Outcome](../Gamelib/Interaction/Focus/Outcome.lean) | Key outcomes, projected changes and the first mismatch on one screen |
| [Focus.Priority](../Gamelib/Interaction/Focus/Priority.lean) | Give the first available shortcut priority over existing moves and activation |
| [Focus.Replay](../Gamelib/Interaction/Focus/Replay.lean) | Replay keys, locate the first rejection and project controller runs onto the game |
| [Focus.Restore](../Gamelib/Interaction/Focus/Restore.lean) | Restore focus by position after a widget disappears |
| [FocusScroll.Basic](../Gamelib/Interaction/FocusScroll/Basic.lean) | Resolve the offset and visibility of a focused widget without searching input paths |
| [FocusScroll](../Gamelib/Interaction/FocusScroll.lean) | Shortest focus replays that expose scroll failures and their causes |
| [Heading](../Gamelib/Interaction/Heading.lean) | Eight compass directions and projection scores for analog input and focus navigation |
| [HeldReplay](../Gamelib/Interaction/HeldReplay.lean) | Fresh presses, rest exclusions and complete replay proofs for held inputs |
| [Hold](../Gamelib/Interaction/Hold.lean) | Timed taps, holds, repeat schedules and cancellation across simultaneous keys |
| [Tracking](../Gamelib/Interaction/Tracking.lean) | A fishing minigame, a lock or a radio dial: hold a button to keep a moving target in a ring. Count the wins of weak and strong players with a reaction delay and an unsteady aim, and test an easier ring |
| [Hold.Controller](../Gamelib/Interaction/Hold/Controller.lean) | Track held keys, emit due gestures and isolate one key on the same clock |
| [Hold.Input](../Gamelib/Interaction/Hold/Input.lean) | Build key presses, releases, ticks and cancellations |
| [Hold.Recording](../Gamelib/Interaction/Hold/Recording.lean) | Check timestamp order and remove redundant ticks while preserving the replay result |
| [Hold.Timing](../Gamelib/Interaction/Hold/Timing.lean) | Compute progress, deadlines and repeats in a tick interval |
| [HoldConfirm](../Gamelib/Interaction/HoldConfirm.lean) | Single-owner confirmation, focus loss, live panel checks and progress |
| [HoldTuning](../Gamelib/Interaction/HoldTuning.lean) | Per-key timing ranges, shared repeating rules and conflicting press requirements |
| [Interface](../Gamelib/Interaction/Interface.lean) | Widget visibility, parent clipping, focus, overlapping hit areas and minimum sizes |
| [Input](../Gamelib/Interaction/Input.lean) | Key changes and closed interval queries |
| [InputIndex](../Gamelib/Interaction/InputIndex.lean) | Reuse a recording for partial chart judgments, full reviews and per-key rest checks |
| [Keymap](../Gamelib/Interaction/Keymap.lean) | Rebinding, replay conversion and shortest paths to missing actions |
| [Labels](../Gamelib/Interaction/Labels.lean) | First or all localized label errors and shortest paths to ambiguous controls |
| [Layout](../Gamelib/Interaction/Layout.lean) | Safe areas, timed and moving notices, aligned frames, minimum viewport sizes and spacing for rows and columns |
| [Layout.Frame](../Gamelib/Interaction/Layout/Frame.lean) | Safe insets, aligned frames, minimum dimensions and visible widgets outside the safe area |
| [Layout.Stack](../Gamelib/Interaction/Layout/Stack.lean) | Rows and columns with fixed sizes and adjustable gaps |
| [Layout.Scan](../Gamelib/Interaction/Layout/Scan.lean) | Restrict pair checks to overlapping windows on chronological schedules and preserve diagnostic order on all inputs |
| [Layout.Notice](../Gamelib/Interaction/Layout/Notice.lean) | Notices that stand still or follow a path. Unsafe intervals, collisions, placement and conflicts |
| [Layout.Notice.Geometry](../Gamelib/Interaction/Layout/Notice/Geometry.lean) | Check frames against the safe area and locate collisions without assignment rules |
| [Layout.Notice.Validation](../Gamelib/Interaction/Layout/Notice/Validation.lean) | List safe options and diagnose proposed placements without loading the solver |
| [LaneChart](../Gamelib/Interaction/LaneChart.lean) | All modules for notes that come down in lanes |
| [LaneChart.Chart](../Gamelib/Interaction/LaneChart/Chart.lean) | Taps, flicks, holds and slides on exact beats. Find issues, compare the notes with accents and strain of the song, find pauses, check a menu loop, swap hands and make a version for one finger |
| [LaneChart.Hands](../Gamelib/Interaction/LaneChart/Hands.lean) | Give each note to a finger on a screen in millimeters. Find a plan with the least load, the first note that nobody reaches, the hardest second and notes under a hand |
| [LaneChart.Judge](../Gamelib/Interaction/LaneChart/Judge.lean) | Grades of a touch, delay and rates of a device, calibration, notes that claim one touch and a hint for the settings |
| [LaneChart.Rating](../Gamelib/Interaction/LaneChart/Rating.lean) | Patterns and their first appearance, a difficulty number, shown levels, wrong orders, gaps between charts and rests |
| [LaneChart.Show](../Gamelib/Interaction/LaneChart/Show.lean) | Score, combo, life bar and skills of cards. Find the best team by trying all teams, and simulate players and groups |
| [LightLayer](../Gamelib/Interaction/LightLayer.lean) | Linear-light compositing, threshold crossings and low-contrast intervals for fading layers |
| [Loop](../Gamelib/Interaction/Loop.lean) | Coordinate sustained channels, order commands around game events and compare recordings |
| [Menu](../Gamelib/Interaction/Menu.lean) | Menus of any game: title, pause, shop, inventory and settings, with their pages, buttons, text and motion. Import all modules for bold game interfaces with slanted plates and quick input |
| [Menu.Shape](../Gamelib/Interaction/Menu/Shape.lean) | Convex pieces with exact hit areas, exact turns, tilted text areas and torn edges. Prove that a plate holds each point of its text. `Menu.real` turns an exact fraction (`Rat`) into a `Float` |
| [Menu.Style](../Gamelib/Interaction/Menu/Style.lean) | Tokens for color, type, angle, space, time and sound. Find repeated meanings, colors that color-blind players confuse (`Style.confused`, `Vision.apart`) and text that is too small on a phone or TV (`Device.arcOf`). The color and size checks also work for things in the game picture |
| [Menu.Ring](../Gamelib/Interaction/Menu/Ring.lean) | Put buttons in a ring around a point. The ring leaves the border and other plates by the shortest way |
| [Menu.Screen](../Gamelib/Interaction/Menu/Screen.lean) | One screen of irregular plates. Find text that spills, breaks, lies under a plate or lacks contrast on a color of its ground. Compare selections and whole screens |
| [Menu.Motion](../Gamelib/Interaction/Menu/Motion.lean) | Slides, staggered plates and a flying cut between two screens. Check each tick, interruptions and news that a cut hides |
| [Menu.Flash](../Gamelib/Interaction/Menu/Flash.lean) | Count general and red flashes in the worst second and limit the pictures of fast input |
| [Menu.Flow](../Gamelib/Interaction/Menu/Flow.lean) | Pages, cursors and direct buttons. Find traps, losses by habit, missing prompts, lost presses, the shortest way for a task and its time |
| [MountContrast](../Gamelib/Interaction/MountContrast.lean) | Check an asset against a solid background using inherited opacity along its mount path |
| [Pagination](../Gamelib/Interaction/Pagination.lean) | Page capacity, cyclic navigation, preferred slots, stable ID lookup and list partition proofs |
| [Palette.Reachability](../Gamelib/Interaction/Palette/Reachability.lean) | Find a shortest input sequence that exposes a failed, uncertain or invalid contrast pair |
| [Palette.Basic](../Gamelib/Interaction/Palette/Basic.lean) | List indexed verdicts, find the first pair without a pass, sum prices and track contrast verdicts as precision increases |
| [Palette](../Gamelib/Interaction/Palette.lean) | Minimize edits or prices, bound costs at higher precision, check budgets and isolate conflicts |
| [Pointer](../Gamelib/Interaction/Pointer.lean) | Pointer coverage, sampling, bindings, click outcomes, hit areas and aim tolerance |
| [Pointer.Aim](../Gamelib/Interaction/Pointer/Aim.lean) | Largest square of clicks around a fixed point that preserves the widget and action |
| [Pointer.Areas](../Gamelib/Interaction/Pointer/Areas.lean) | Find hit rectangles shared across screens or reachable states |
| [Pointer.Bindings](../Gamelib/Interaction/Pointer/Bindings.lean) | Identify unreachable actions and rejected bindings |
| [Pointer.Click](../Gamelib/Interaction/Pointer/Click.lean) | Check exact click responses and find shortest setups to mismatches |
| [Pointer.Cover](../Gamelib/Interaction/Pointer/Cover.lean) | Prove replay and shortest path guarantees for representative inputs |
| [Pointer.Outcome](../Gamelib/Interaction/Pointer/Outcome.lean) | Click outcomes and the first mismatch at specified coordinates |
| [Pointer.Sampling](../Gamelib/Interaction/Pointer/Sampling.lean) | Scan pixels or sample region boundaries and prove coverage |
| [PointerArea](../Gamelib/Interaction/PointerArea.lean) | Fixed hit rectangles, shortest pointer replays and unreachable handler regions |
| [Probe](../Gamelib/Interaction/Probe.lean) | Compare independent inputs in list order and report the first unexpected response |
| [Policy](../Gamelib/Interaction/Policy.lean) | Online key selection, shortest replay gaps and cumulative effort budgets |
| [Prompt](../Gamelib/Interaction/Prompt.lean) | Extract fresh presses and assign each input to at most one prompt |
| [Rebinding](../Gamelib/Interaction/Rebinding.lean) | Shared controls, conflicts, missing actions, weighted key changes and minimum distinct key cost |
| [Remap](../Gamelib/Interaction/Remap.lean) | Replay conversion with state-dependent bindings and transition costs |
| [Responsive](../Gamelib/Interaction/Responsive.lean) | Select frames by viewport width and height and interpolate screen edges and opacity |
| [Rest](../Gamelib/Interaction/Rest.lean) | Check closed rest intervals against raw events or a per-key index |
| [Review](../Gamelib/Interaction/Review.lean) | Combine chart judgments, unused presses and per-key timing issues through the final input or chart deadline |
| [Rhythm](../Gamelib/Interaction/Rhythm.lean) | All rhythm modules |
| [Rhythm.Calibration](../Gamelib/Interaction/Rhythm/Calibration.lean) | Find all signed input offsets that fit a set of recorded hits |
| [Rhythm.Cues](../Gamelib/Interaction/Rhythm/Cues.lean) | Beat-based input prompts and mixed cue charts |
| [Rhythm.Playability](../Gamelib/Interaction/Rhythm/Playability.lean) | Beat chart validation, conflicts, deletion costs and replay guarantees |
| [Rhythm.Resources](../Gamelib/Interaction/Rhythm/Resources.lean) | Shared capacity and waiting time for musical cuts |
| [Rhythm.Tempo](../Gamelib/Interaction/Rhythm/Tempo.lean) | Tempo changes, fractional BPM, signed origins and beat grids |
| [Rhythm.Transition](../Gamelib/Interaction/Rhythm/Transition.lean) | Scene preparation and cut timing across tempo changes |
| [ScreenFlow](../Gamelib/Interaction/ScreenFlow.lean) | Check gesture timing and layouts across screen, viewport and device changes |
| [Scroll](../Gamelib/Interaction/Scroll.lean) | Minimum scroll distances, frame trimming, retained focus order and pointer coordinates |
| [ScrollClear](../Gamelib/Interaction/ScrollClear.lean) | Minimum scroll distance for multiple targets and fixed overlays |
| [ScrollMotion](../Gamelib/Interaction/ScrollMotion.lean) | Bounded scroll paths, earliest arrival and minimum speed for a focus deadline |
| [ScrollReplay](../Gamelib/Interaction/ScrollReplay.lean) | Interrupted focus motion, first failed input and shortest deadline misses |
| [ScrollTuning](../Gamelib/Interaction/ScrollTuning.lean) | Least common speed across recordings with interrupted focus changes |
| [SRGB](../Gamelib/Interaction/SRGB.lean) | Byte decoding, luminance bounds, contrast precision, translucent ink and background transitions |
| [SRGB.Channel](../Gamelib/Interaction/SRGB/Channel.lean) | Decode individual bytes to rational linear-light intervals without RGB, contrast or interface imports |
| [SpatialFocus.Basic](../Gamelib/Interaction/SpatialFocus/Basic.lean) | Project widget centers, filter focus frames and build directional moves and plans |
| [SpatialFocus](../Gamelib/Interaction/SpatialFocus.lean) | Eight-way focus by nearest center in a cone or cyclic moves along exact center lines with controller round-trip proofs |
| [SpatialFocus.Beam](../Gamelib/Interaction/SpatialFocus/Beam.lean) | Check projected edge gaps and perpendicular overlap in eight directions |
| [BeamFocus](../Gamelib/Interaction/BeamFocus.lean) | Choose an in-scope widget by edge gap and build directional focus moves |
| [Stick](../Gamelib/Interaction/Stick.lean) | Radial calibration and exclusive direction selection for two-axis controls |
| [StickTuning](../Gamelib/Interaction/StickTuning.lean) | Exact direction margins, nearest valid settings and conflicting transitions |
| [TapPlan](../Gamelib/Interaction/TapPlan.lean) | All tap planning modules in `Gamelib.InputCue` |
| [TapPlan.Basic](../Gamelib/Interaction/TapPlan/Basic.lean) | Timing parameters, trace construction and feasibility conditions |
| [TapPlan.Held](../Gamelib/Interaction/TapPlan/Held.lean) | Plans under hold, recovery and gap rules, the first blocking row, [conflicting rows and every single deletion that repairs a chart](../manual/Guide/Modeling/Taps.lean) |
| [TapPlan.Instant](../Gamelib/Interaction/TapPlan/Instant.lean) | Earliest available taps with `plan`, failing row indices and feasibility proofs |
| [TapPlan.Repair](../Gamelib/Interaction/TapPlan/Repair.lean) | [Repair tick charts](../manual/Guide/Modeling/Taps.lean) by deleting editable presses and rests at minimum cost |
| [TapPlan.Spaced](../Gamelib/Interaction/TapPlan/Spaced.lean) | Taps under a minimum gap per key and the maximum feasible gap |
| [TapPlan.Spaced.Search](../Gamelib/Interaction/TapPlan/Spaced/Search.lean) | Search candidate ticks for out-of-order prompts on a key |
| [TapReplay](../Gamelib/Interaction/TapReplay.lean) | Replay proofs for planned taps, closed rests and press consumption |
| [TextFade](../Gamelib/Interaction/TextFade.lean) | Readable intervals, missed ticks and panel diagnostics for scheduled text |
| [TimedRun](../Gamelib/Interaction/TimedRun.lean) | Prove replay acceptance from a clock bound and chronological input |
| [Timing](../Gamelib/Interaction/Timing.lean) | Minimum hold duration, recovery and press spacing in ticks |
| [TimingAudit](../Gamelib/Interaction/TimingAudit.lean) | Per-key hold, release and press spacing checks for recordings |
| [BodyPlay](../Gamelib/Interaction/BodyPlay.lean) | Games in which the player moves the head, the hands and the body in a headset. `Body` holds the measures of a player: height, seat, hands, reach and ranges |
| [BodyPlay.Audit](../Gamelib/Interaction/BodyPlay/Audit.lean) | Find calls that a body cannot do, before anybody plays. The checks use no dice. They compare each call with the reach, the speed and the ranges of one body, and each pair of calls with the time between them |
| [BodyPlay.Basic](../Gamelib/Interaction/BodyPlay/Basic.lean) | The body of a player with a headset: where the shoulders, the eyes and the hands are, how far and how fast they move, and how an aimed movement errs |
| [BodyPlay.Play](../Gamelib/Interaction/BodyPlay/Play.lean) | Charts of movements for a body, and a simulated player who plays them tick by tick. A chart says when a hand must be where |
| [BodyPlay.Travel](../Gamelib/Interaction/BodyPlay/Travel.lean) | Ways to move through a world with a headset, an estimate of the discomfort, and the distance and the size of things for the eyes |

#### Interaction imports

**Menus, panels and layout**

| You need | Import |
|---|---|
| Pictures, pages and motion of a game menu | `Gamelib.Interaction.Menu` |
| Notes in lanes for a music game | `Gamelib.Interaction.LaneChart` |
| Panels and hit testing | `Gamelib.Interaction.Interface` |
| All layout operations | `Gamelib.Interaction.Layout` |
| Safe margins | `Gamelib.Interaction.Layout.Frame` |
| Notices that stand still or move | `Gamelib.Interaction.Layout.Notice` |
| Bounds and collisions of notices | `Gamelib.Interaction.Layout.Notice.Geometry` |
| Checks of proposed notices without the solver | `Gamelib.Interaction.Layout.Notice.Validation` |
| Contrast from linear light | `Gamelib.Interaction.Contrast.Basic` |
| Contrast of the widgets of a panel | `Gamelib.Interaction.Contrast` |
| Byte colors | `Gamelib.Presentation.RGB` |
| Byte colors with the sRGB decoder | `Gamelib.Interaction.SRGB` |

**Pointer and access**

| You need | Import |
|---|---|
| All checks of panel access | `Gamelib.Interaction.Access` |
| The widget at one point | `Gamelib.Interaction.Access.Target` |
| Unobstructed frames, `pointerGapTest` | `Gamelib.Interaction.Access.Exposure` |
| One action over a rectangle | `Gamelib.Interaction.Access.ActionArea` |
| The largest scale of a target | `Gamelib.Interaction.Access.LargestExposure` |
| The game step after a click | `Gamelib.Interaction.Access.Action` |
| A replay that leads to a failed click | `Gamelib.Interaction.Access.Search` |
| The focus order of live widgets | `Gamelib.Interaction.Access.Focus` |
| All pointer checks | `Gamelib.Interaction.Pointer` |
| Expectations for a click on one screen | `Gamelib.Interaction.Pointer.Outcome` |
| `RegionPanel`, `pointerInputs` | `Gamelib.Interaction.Pointer.Sampling` |
| Shared and reachable rectangles | `Gamelib.Interaction.Pointer.Areas` |

**Focus**

| You need | Import |
|---|---|
| All focus controllers | `Gamelib.Interaction.Focus` |
| Expectations for a key on one screen | `Gamelib.Interaction.Focus.Outcome` |
| `preferFocusMoves` for shortcuts | `Gamelib.Interaction.Focus.Priority` |
| `addFocusMoves` for free keys | `Gamelib.Interaction.Focus.Extension` |
| `reserveNavigation` for direction keys | `Gamelib.Interaction.Focus.Navigation` |
| Focus after a row is deleted | `Gamelib.Interaction.Focus.Restore` |
| The eight directions and their scores | `Gamelib.Interaction.Heading` |
| Stick calibration, with the directions | `Gamelib.Interaction.Stick` |
| `directionalPlan`, `directionalMoves`, `focusFrames` | `Gamelib.Interaction.SpatialFocus.Basic` |
| The targets `cone` and `wrapped` | `Gamelib.Interaction.SpatialFocus` |
| `inBeam`, `beamGap` for two rectangles | `Gamelib.Interaction.SpatialFocus.Beam` |
| The target `beam` | `Gamelib.Interaction.BeamFocus` |

**Input and timing**

| You need | Import |
|---|---|
| Input, bindings, feedback and timed replay together | `Gamelib.Interaction.Basic` |
| `KeyChange`, `during` | `Gamelib.Interaction.Input` |
| `Input` | `Gamelib.Interaction.Controls` |
| `Binding.controller` | `Gamelib.Interaction.Binding` |
| `withFeedback`, `withPresentation` | `Gamelib.Interaction.Feedback` |
| `runFrom_timed_iff` | `Gamelib.Interaction.TimedRun` |
| Levels of a trigger or stick against two thresholds | `Gamelib.Interaction.Analog` |
| All hold controls | `Gamelib.Interaction.Hold` |
| The controller for holds without the rest | `Gamelib.Interaction.Hold.Controller` |
| The compaction of hold recordings | `Gamelib.Interaction.Hold.Recording` |
| All double tap tools | `Gamelib.Interaction.DoubleTap` |
| The fit of double tap times, without a controller | `Gamelib.Interaction.DoubleTapTuning.Trials` |
| The projection of a recording on one key | `Gamelib.Interaction.DoubleTap.Isolation` |
| The compaction of double tap recordings | `Gamelib.Interaction.DoubleTap.Recording` |
| The score of a press | `Gamelib.Interaction.Prompt` |
| Rest checks for one key | `Gamelib.Interaction.Rest` |
| Presses, rests and exclusive input together | `Gamelib.Interaction.Consumption` |
| Several charts or ticks with the same held keys | `Gamelib.Interaction.ChartIndex` |
| Transitions that depend on a judged input | `Gamelib.Interaction.Rhythm.Cues` |
| All tap plans | `Gamelib.Interaction.TapPlan` |
| `plan` for taps | `Gamelib.Interaction.TapPlan.Instant` |
| `planSpaced` | `Gamelib.Interaction.TapPlan.Spaced` |
| `planHeld`, `planHeldChecked` | `Gamelib.Interaction.TapPlan.Held` |
| `HeldFits`, `heldTrace` | `Gamelib.Interaction.TapPlan.Basic` |
| The review of a recording, `InputCue.review` | `Gamelib.Interaction.Review` |
| Proofs about planned traces, `reviewEnd_bounds` | `Gamelib.Interaction.HeldReplay` |
| One recording for several charts and rest queries | `Gamelib.Interaction.InputIndex` |

#### Focus replays
Import `Gamelib.Space.Transitions.Priority` for `Transitions.prioritize preferred fallback`. Keep the first preferred row per source and action, then append all fallback rows for the remaining pairs. Both groups retain declaration order, including duplicates in the remaining fallback rows. A deterministic fallback guarantees a deterministic result. Sources and actions need a hash function. Compiled code looks up each pair in a set.

`Panel.preferFocusMoves` indexes the live IDs and preferred bindings each time it computes a screen’s moves. Looking up an individual move still scans the resulting table.

Use `Panel.replayFocus game plan start keys` from `Gamelib.Interaction.Focus.Replay` to process a recording from a game state and focused widget. It stops at the first rejection. `FocusFailure.index` starts at zero and `before` contains the state, focus and ordered signals after all accepted keys. An empty recording succeeds with no signals, even at an unavailable widget. To validate the panel and starting widget, build a controller first. For a valid controller, `replayFocus_controller` proves agreement with its replay after discarding the error details.

To resume from a successful prefix, pass the prefix length, resulting state and focus pair, reversed signals and remaining keys to `Panel.replayFocusFrom`. The theorem `Panel.replayFocus_append` preserves the absolute error index and the signal order across that boundary.

If you import `Gamelib.Interaction.Focus.Indexed`, compiled `replayFocus` builds one index per uninterrupted sequence of movement keys and reuses it for the next activation. After any successful activation it discards that index. `replayFocus` needs hashable widget IDs and keys, with no equality requirement on game states.

For keys interleaved with clicks, import `Gamelib.Interaction.Focus.MixedReplay`. `Panel.replayMixed` stops at the first failure and returns its zero-based position, the rejected input, the preceding state and signals, and a `MixedIssue`. A click can restore focus even when the starting widget is unavailable. Replay discards cached bindings after a successful click or key activation. It performs a fresh hit test on each click. `Panel.replayMixed_keys` relates key-only recordings to `replayFocus`, including failures.

For recordings that arrive in chunks, bind `cursor := panel.beginMixed game plan start` and use `cursor.feed inputs`. On success pass the returned cursor to the next chunk. It retains the key index across chunk boundaries and shares earlier signals. Read `position` and `current` without traversing the signal history. Call `finish` to return the state, focus and signals in order. The cursor captures its game, panel and plan, so start a new recording if any of them change.

Use `cursor.feedUntil inputs` when you need to correct a rejected event. On failure it returns the cursor immediately before that event and its diagnostic. Feed the replacement followed by the remaining events to that cursor. The failure index counts inputs since the beginning of the recording. Subtract the original chunk cursor’s position to locate the rejected event in the chunk. `Panel.MixedCursor.feedUntil_retry` proves agreement with replaying the accepted prefix and replacement. `Panel.MixedCursor.feed_flatten` covers any number of chunks, including empty ones.

For one event, `Panel.mixedStepChecked` in `Gamelib.Interaction.Focus.Mixed` preserves keyboard errors under `.key`. Clicks check for a front widget, enablement, scope, a binding, acceptance by the game and a live restore target, in that order. A disabled front widget blocks widgets behind it. The `.lostFocus` error identifies both the clicked widget and the intended target.

For repeated queries on one state, import `Gamelib.Interaction.Focus.Indexed` and bind `screen := panel.prepareFocus game plan state`. Each `screen.step id key` or `screen.keyOutcome id key` starts from that state. For a custom input loop, `screen.advance id key` returns the change and an optional index on success. Use the retained index after movement. If the index is absent, prepare a new one from the resulting state before the next key. The index stores live IDs and the first move per source and key. A blocked first move still consumes the key. Activation checks restored focus against the resulting state’s scope. `screen.keyOutcomeBy observe id key` passes a successful action and its change to the observer.

### Logic modules

| Module | Features |
|---|---|
| [BandImpact](../Gamelib/Logic/BandImpact.lean) | Weight changed ranges by an input distribution and compare overall and conditional means. Recover payout totals and recipient counts from exact means and shares. |
| [Bands](../Gamelib/Logic/Bands.lean) | All range operations, setting adjustments and decision tables |
| [Bands.Basic](../Gamelib/Logic/Bands/Basic.lean) | Intersect ranges, find the closest accepted value and identify conflicting rows |
| [Bands.Coverage](../Gamelib/Logic/Bands/Coverage.lean) | Find the least natural number maximizing the count or total weight of covering ranges |
| [Bands.Diff](../Gamelib/Logic/Bands/Diff.lean) | Compare the selected outputs of two tables over all natural numbers |
| [Bands.Fitting](../Gamelib/Logic/Bands/Fitting.lean) | List legal ranges and fit independent settings by hashable key |
| [Bands.Conflict](../Gamelib/Logic/Bands/Conflict.lean) | Find the first row that makes simultaneous fitting impossible |
| [Bands.Optimal](../Gamelib/Logic/Bands/Optimal.lean) | Choose settings that reject the fewest rows and bound every feasible sublist |
| [Bands.Priority](../Gamelib/Logic/Bands/Priority.lean) | Keep required restrictions and maximize the count or total weight of satisfied optional rows |
| [Bands.Repair](../Gamelib/Logic/Bands/Repair.lean) | Find every single row whose deletion restores feasible settings for all keys |
| [Bands.Restrict](../Gamelib/Logic/Bands/Restrict.lean) | Reuse checked intersections for indexed fitting |
| [Bands.Restrict.Basic](../Gamelib/Logic/Bands/Restrict/Basic.lean) | Intersect each candidate range with the required ranges for its key |
| [Bands.Table](../Gamelib/Logic/Bands/Table.lean) | Verify exact coverage and resolve rules at any input |
| [Bands.Thresholds](../Gamelib/Logic/Bands/Thresholds.lean) | Build a partition from sorted thresholds |
| [Bands.Weighted](../Gamelib/Logic/Bands/Weighted.lean) | Choose independent settings that maximize the total weight of satisfied rows |
| [Bands.WeightedFit](../Gamelib/Logic/Bands/WeightedFit.lean) | Fit weighted preferences within required ranges and prove the tie rule |
| [Basic](../Gamelib/Logic/Basic.lean) | Property rules, source and target counts, and checks on every linked node |
| [CheckRevision](../Gamelib/Logic/CheckRevision.lean) | List inputs that a revised check now accepts. Prove refinement with a complete input list. |
| [Contract](../Gamelib/Logic/Contract.lean) | Checks on states before and after a transition, event checks and first-failure reports |
| [Decision](../Gamelib/Logic/Decision.lean) | Ordered decision tables with checks for gaps, overlaps and unused rows. Use [`Decision.agreement`](../manual/Guide/Verification.lean) to compare the first matching outputs for a list of inputs. An empty list cannot establish agreement. A gap or conflict stops the check at the first witness. |
| [DesignDoc](../Gamelib/Logic/DesignDoc.lean) | Attach proofs, sample results and dependencies to design rows and recheck candidate repairs |
| [RuleSuite](../Gamelib/Logic/RuleSuite.lean) | Combine checks across subsystems, report case and rule keys, and select candidates that pass the suite |
| [Leaderboard](../Gamelib/Logic/Leaderboard.lean) | Per-player minima or maxima, competition ranks, inclusive rank ranges, batch updates, personal lookup and pages around tied players |
| [Leaderboard.Basic](../Gamelib/Logic/Leaderboard/Basic.lean) | Personal bests, ranks for sorted scores, tie ordering and direct views |
| [Leaderboard.Index](../Gamelib/Logic/Leaderboard/Index.lean) | Player lookup, neighboring rows, pagination and batch updates |
| [Leaderboard.Range](../Gamelib/Logic/Leaderboard/Range.lean) | Count or list players in inclusive rank intervals with ties |
| [Ranking.Ties](../Gamelib/Logic/Ranking/Ties.lean) | Rank tied rows by a rule that sees the full group |
| [Ranking](../Gamelib/Logic/Ranking.lean) | Select one candidate or rank by ordered keys. Use `plurality` to count votes or `weightedPlurality` to add natural number weights. Both ignore ineligible choices and list tied winners once each in eligibility order. The default minimum is one. If all totals are zero, set the minimum to zero to return all eligible choices. |
| [RankRewards](../Gamelib/Logic/RankRewards.lean) | Personal rewards, grant lists and indexed reward budgets for rank bands with ties and overlapping bonuses |
| [Readings](../Gamelib/Logic/Readings.lean) | Compare the rules that conflicting sources describe. Use [`Readings.verdict`](../manual/Guide/Verification.lean) to find results that do not depend on the choice of source. Use `Readings.firstSeparating?` or `Readings.firstDecisive?` to select an observation and `Readings.consistent` to filter the rules by the results. |
| [Specification](../Gamelib/Logic/Specification.lean) | Composable specifications, reachability goals, invariants and sampled or exhaustive histories |
| [Unlock](../Gamelib/Logic/Unlock.lean) | Hints and permanent prerequisites: the first step of `Unlock.plan?` is a useful next step for a stuck player. Ordered plans, replay against authorized rules, blocked producers and unreachable facts. This module imports `Gamelib.Core.Foundation.Lists`. Use `Unlock.availability` to check a grant against a policy. Use [`Unlock.newlyUsable`](../manual/Guide/Systems/Progress.lean) to list saved grants that become usable, once each in grant order. |

#### Range fitting

Import `Gamelib.Logic.Bands` for the full API. For a smaller import, append the suffix below to `Gamelib.Logic.Bands.`.

| Suffix | Task |
|---|---|
| `Conflict` | Find the first failing row with `Band.firstConflict?`. |
| `Repair` | Find all single deletions that restore feasibility with `Band.singleRemovals`. An empty result can mean the original table already works. |
| `Optimal` | Keep a longest feasible sublist with `Band.maximumFeasible` or get the original zero-based positions to remove with `Band.minimumRemovals`. Apply them together with `eraseIndices`. |
| `Restrict.Basic` | Intersect candidates with required ranges using `Band.restrictBy`. Empty ranges keep their labels and outputs. |
| `Weighted` | Maximize the total weight per key with `Band.bestWeightedSettings` when all rows are optional. |
| `WeightedFit` | Preserve required rows with `Band.fitWeighted`. Reuse their intersections across scenarios with `Band.prepareWeighted`. |
| `Priority` | Use `Band.fitRequired` to count each preference once. This import also includes weighted fitting and deletion helpers. |

`Band.firstConflict?` stops at the first infeasible prefix. The fitters report the first conflicting key in declaration order. Reordering rows can change the reported conflict. Successful weighted and unit-weight fits choose the least value at each key among all optimal assignments, regardless of row order.

Each occurrence contributes its own weight. A zero weight contributes nothing. A required row takes precedence over any optional weight. Use `Band.rejectedIndices optional result.run` to locate unmet preferences in the original optional list. See the [input examples](../manual/Guide/Controls.lean) for comparisons and proofs.

### Physics modules

| Module | Features |
|---|---|
| [BodyConstraints](../Gamelib/Physics/BodyConstraints.lean) | Sample rigid motion, list touching sphere pairs at a chosen fraction and check distances between local anchors |
| [BodyDynamics](../Gamelib/Physics/BodyDynamics.lean) | Apply impulses and forces with isotropic inertia and check pinned anchors after a bounded number of passes |
| [UnitDynamics](../Gamelib/Physics/UnitDynamics.lean) | Apply typed forces and impulses over elapsed clock samples and convert animation durations to exact ticks |
| [TensorDynamics](../Gamelib/Physics/TensorDynamics.lean) | Apply body-frame inverse inertia and solve coupled linear and angular velocity constraints. Singular systems can fail |
| [Shuttle](../Gamelib/Physics/Shuttle.lean) | Split moving surfaces at each turn from an active launch timestamp |
| [BallisticLanding](../Gamelib/Physics/BallisticLanding.lean) | Compare exact descending crossings of moving platforms. Split motion at reversals and pass the segments in tie order. Set `afterTurn` for each segment after a reversal |
| [OrbitContact](../Gamelib/Physics/OrbitContact.lean) | Bracket first contact with a stationary sphere along a fixed-axis orbit with a power-law half-angle tangent |
| [RotationSearch](../Gamelib/Physics/RotationSearch.lean) | Search rotating sphere sweeps for a contact witness, certified separation or an unresolved interval |
| [RotationSearch.Bounds](../Gamelib/Physics/RotationSearch/Bounds.lean) | Bound a moving point on a quaternion arc using rational intervals |
| [Capsule](../Gamelib/Physics/Capsule.lean) | Closest-axis direction and continuous contact for translating 3D capsules |
| [ContactTime](../Gamelib/Physics/ContactTime.lean) | Bracket the first nonpositive quadratic gap at sub-tick precision |
| [Contact](../Gamelib/Physics/Contact.lean) | 2D box normals, overlap depth and axial separation |
| [Drag](../Gamelib/Physics/Drag.lean) | Rational bounds, interval refinement and sufficient orders for exponential damping |
| [Drag.Auto](../Gamelib/Physics/Drag/Auto.lean) | First Taylor order that meets a damping tolerance |
| [Flight](../Gamelib/Physics/Flight.lean) | Solid obstacles along a jump path and clearance before touchdown |
| [Frame](../Gamelib/Physics/Frame.lean) | Integer coordinates, quarter turns and conversions between local and world points |
| [Friction](../Gamelib/Physics/Friction.lean) | Tangential impulses, moving surfaces and simultaneous face limits |
| [Impact](../Gamelib/Physics/Impact.lean) | Restitution, and the time, the offset and the velocities at the first impact with a translating box |
| [JointImpact](../Gamelib/Physics/JointImpact.lean) | Frictionless response of one contact or of simultaneous contacts, separation after impact and incompatible constraints |
| [Jump](../Gamelib/Physics/Jump.lean) | Discrete jump height, ceiling clearance and landing speeds |
| [Landing](../Gamelib/Physics/Landing.lean) | Horizontal steering, end-of-tick and interpolated landings |
| [Motion](../Gamelib/Physics/Motion.lean) | Box overlap on integer coordinates and axis-aligned movement between waypoints |
| [MovingPlatform](../Gamelib/Physics/MovingPlatform.lean) | Relative crossings and first touchdown on translating spans |
| [PID](../Gamelib/Physics/PID.lean) | Sample one axis with exact gains and positive elapsed time. The first derivative defaults to zero. Clipping limits only the command. The integral can keep growing. |
| [Ride](../Gamelib/Physics/Ride.lean) | Exact contact coordinates, carried positions and walking limits |
| [RideCollision](../Gamelib/Physics/RideCollision.lean) | Solid overlap from fractional touchdown through the edge or deadline |
| [Sweep](../Gamelib/Physics/Sweep.lean) | Check box overlap and indexed queries. Find simultaneous contacts between groups of moving boxes |
| [Sweep.Basic](../Gamelib/Physics/Sweep/Basic.lean) | Continuous box overlap, entry axes and elastic reflection |
| [TickMotion](../Gamelib/Physics/TickMotion.lean) | Bounded collision sequences, exact remaining time and resumable motion |
| [Trajectory](../Gamelib/Physics/Trajectory.lean) | First overlap between moving boxes, including ties and changes of direction |
| [Airframe](../Gamelib/Physics/Airframe.lean) | An aircraft that flies as a rigid body in air, over a land, in weather. * `Airframe` holds the surfaces, engines, wheels and weights of one aircraft. `Layout.build` makes a usual one from its span, area and mass |
| [Airframe.Air](../Gamelib/Physics/Airframe/Air.lean) | The air and the land of a flight: density with height, layers of wind, turbulence from a seed, clouds, ice, hills and airfields. Limits: the weather of one flight does not change with time, apart from the gusts |
| [Airframe.Basic](../Gamelib/Physics/Airframe/Basic.lean) | The parts of a rigid aircraft: lifting surfaces, devices that move them, engines with propellers, wheels, fuel and loads. Lengths are meters, masses are kilograms, times are seconds and the angles of the data are degrees |
| [Airframe.Check](../Gamelib/Physics/Airframe/Check.lean) | Checks of a hangar and of flights: a flight test that compares the steps with the formulas, orders that no aircraft can fly, fuel that is too short, a crash without a sign and an assistance that flies alone |
| [Airframe.Numbers](../Gamelib/Physics/Airframe/Numbers.lean) | Closed formulas for an aircraft: stall speed, best glide, turns, climb, ceiling, range and the length of a start and a landing |
| [Airframe.Panel](../Gamelib/Physics/Airframe/Panel.lean) | What a pilot reads and what the game does for a pilot. `Gauges.read` turns the state of a flight into the needles of a panel with their errors. `Assist.apply` changes the stick before a step |
| [Airframe.Pilot](../Gamelib/Physics/Airframe/Pilot.lean) | Computer pilots that fly whole flights: start, climb, a route, approach, landing, a second try and a way to another field. A pilot looks at the panel once per `beat` and then holds the stick still |
| [Airframe.Tick](../Gamelib/Physics/Airframe/Tick.lean) | One step of a flight: forces and moments of all surfaces, engines and wheels, and the motion of a rigid body. `Flight.step` moves the flight by one tick |
| [Chassis](../Gamelib/Physics/Chassis.lean) | Realistic driving and racing: cars on four tires that slip, heat and wear. * `Compound` is a tire, `Car` a car and `Setup` the sheet of the player |
| [Chassis.Car](../Gamelib/Physics/Chassis/Car.lean) | The numbers of a car, the setup sheet of the player and closed formulas for both |
| [Chassis.Driver](../Gamelib/Physics/Chassis/Driver.lean) | Drivers for the cars of `Gamelib.Physics.Chassis.Motion`. A driver sees the line and the greatest speeds of a course and gives pedals and steering |
| [Chassis.Motion](../Gamelib/Physics/Chassis/Motion.lean) | The motion of a car on four tires in small steps. `Car.rig` prepares the numbers of a car and its tires once |
| [Chassis.Race](../Gamelib/Physics/Chassis/Race.lean) | A race of cars on real tires: grid, slipstream, passes, contacts, pit stops, rain, flags and penalties. All cars drive each meter with `Rig.step`. A race runs in ticks |
| [Chassis.Strategy](../Gamelib/Physics/Chassis/Strategy.lean) | Plans for tires and fuel, and a fast race from round times. `Book.of` drives long runs with `Track.laps` and writes down what each round costs on tires of each age |
| [Chassis.Tire](../Gamelib/Physics/Chassis/Tire.lean) | The tire of a car: a slip curve with a shared limit for all directions, load, temperature, wear and water |
| [Chassis.Track](../Gamelib/Physics/Chassis/Track.lean) | A race course from `Gamelib.Simulation.Racing.Course` with real ground: curbs, grass, bumps, slopes, banks and water that dries on the line. `Track.of` reads the road once for each meter |

#### Physics imports

**Motion**

| You need | Import |
|---|---|
| `Body` and discrete motion | `Gamelib.Physics.Motion` |
| `Box.sweepEntry`, `Box.sweepClosed`, `EntryAxis.reflect` | `Gamelib.Physics.Sweep.Basic` |
| Sweeps with frame transforms or a spatial index | `Gamelib.Physics.Sweep` |

### Presentation modules

| Module | Features |
|---|---|
| [Animation](../Gamelib/Presentation/Animation.lean) | Validated keyframes, interpolation, looping, masked offsets and overrides |
| [Assembly](../Gamelib/Presentation/Assembly.lean) | All assembly operations |
| [Assembly.Attachments](../Gamelib/Presentation/Assembly/Attachments.lean) | Enumerate each occupied path once per root occurrence, including paths that share a child. `attachmentPathsFor` preserves repeated roots and returns an empty path list per root for an invalid assembly |
| [Assembly.Audit](../Gamelib/Presentation/Assembly/Audit.lean) | Mount requirements, rule failures and checked payload edits |
| [Assembly.AuditPlan](../Gamelib/Presentation/Assembly/AuditPlan.lean) | Index structural checks and reuse the results across content edits |
| [Assembly.Basic](../Gamelib/Presentation/Assembly/Basic.lean) | Resolve slot paths by first match and edit payloads without changing links |
| [Assembly.Chain](../Gamelib/Presentation/Assembly/Chain.lean) | First missing link or unexpected value along an attachment path |
| [Assembly.Index](../Gamelib/Presentation/Assembly/Index.lean) | Inspect a chain of assets, report path failures and reuse slot indexes |
| [Assembly.Slot](../Gamelib/Presentation/Assembly/Slot.lean) | Distinguish an empty last slot from a missing parent path or dangling child |
| [Assembly.Slots](../Gamelib/Presentation/Assembly/Slots.lean) | Compare optional attachments and return the first failing requirement with its path and diagnostic |
| [Assembly.Pairs](../Gamelib/Presentation/Assembly/Pairs.lean) | Comparisons between two placements or two revisions |
| [Assembly.Paths](../Gamelib/Presentation/Assembly/Paths.lean) | Slot lookup, path folds, inherited opacity and payload maps |
| [Assembly.Quotas](../Gamelib/Presentation/Assembly/Quotas.lean) | Matching paths, counts by asset or key, per-path failures and group details |
| [Assembly.Structure](../Gamelib/Presentation/Assembly/Structure.lean) | Duplicate IDs, occupied slots, missing children, cycles, attachment paths and audit plans |
| [Assembly.Validation](../Gamelib/Presentation/Assembly/Validation.lean) | Check duplicate IDs, occupied slots, missing children and cycles. A clean report implies unique part IDs and unique slot names within each part |
| [Assembly.Variants](../Gamelib/Presentation/Assembly/Variants.lean) | Shared variants, preference costs and conflicting requirements |
| [Attribution](../Gamelib/Presentation/Attribution.lean) | Exclusive cue counts and relative timing across overlapping response windows |
| [Attribution.Adjustment](../Gamelib/Presentation/Attribution/Adjustment.lean) | Early and late changes required by a fixed assignment |
| [Attribution.Basic](../Gamelib/Presentation/Attribution/Basic.lean) | Assignment and synchronization with known or missing cause IDs |
| [Attribution.Completion](../Gamelib/Presentation/Attribution/Completion.lean) | Fill missing IDs only where all feasible assignments agree |
| [Attribution.Cost](../Gamelib/Presentation/Attribution/Cost.lean) | Minimum total changes and directional prices with optional endpoint limits |
| [Attribution.Diagnosis](../Gamelib/Presentation/Attribution/Diagnosis.lean) | Count conflicts for partial cause IDs, conflicting timing constraints, witness assignments and local repairs |
| [Attribution.Eligibility](../Gamelib/Presentation/Attribution/Eligibility.lean) | Check labeled outputs, inspect local cause candidates and validate recording deadlines |
| [Attribution.Evidence](../Gamelib/Presentation/Attribution/Evidence.lean) | Check a proposed list of causes and rule indices against the recording and count bounds |
| [Attribution.Labeled](../Gamelib/Presentation/Attribution/Labeled.lean) | Exclusive rule counts and synchronization for recorded cause IDs |
| [Attribution.Linked](../Gamelib/Presentation/Attribution/Linked.lean) | Check relative timing and offset indices for a proposed explanation |
| [Attribution.Offsets](../Gamelib/Presentation/Attribution/Offsets.lean) | Group and channel timing bounds generated from cue rules |
| [Attribution.Ownership](../Gamelib/Presentation/Attribution/Ownership.lean) | Build owner rows and compare occurrence times for two rules |
| [Attribution.Search](../Gamelib/Presentation/Attribution/Search.lean) | Find, classify and price explanations and list feasible IDs at each position |
| [Attribution.Slack](../Gamelib/Presentation/Attribution/Slack.lean) | Minimum worst-case timing changes under early and late limits |
| [BendBounds](../Gamelib/Presentation/BendBounds.lean) | Transform a symbolic bend into world space and bound each joint coordinate at a chosen precision |
| [BlendMachine](../Gamelib/Presentation/BlendMachine.lean) | Advance both clips during a fade. Check bone availability and local anchor motion |
| [CaptionAlpha](../Gamelib/Presentation/CaptionAlpha.lean) | Convert 8-bit coverage to ordered patches, prove strip order and recover exact pixel values |
| [CaptionDucking](../Gamelib/Presentation/CaptionDucking.lean) | First missing caption per voice across fades, interruptions and ducking intervals |
| [CaptionFade](../Gamelib/Presentation/CaptionFade.lean) | Readable ticks, fade shortfalls and scheduling with uncut ramps |
| [CaptionGain](../Gamelib/Presentation/CaptionGain.lean) | Playback minimums, voice limits and caption coverage after per-voice volume and fades |
| [CaptionGain.Audit](../Gamelib/Presentation/CaptionGain/Audit.lean) | Check coverage and timing margins at a gain threshold on a voice pool or completed playback trace |
| [CaptionGain.Planning](../Gamelib/Presentation/CaptionGain/Planning.lean) | Find the minimum voice count that meets playback and caption requirements |
| [CaptionGain.Playback](../Gamelib/Presentation/CaptionGain/Playback.lean) | Check playback durations and caption timing against gain thresholds |
| [CaptionLayers](../Gamelib/Presentation/CaptionLayers.lean) | Reading time over layered backgrounds, rectangular effects, glyph masks, pixel diagnostics and scheduling rules |
| [CaptionLocaleRepair](../Gamelib/Presentation/CaptionLocaleRepair.lean) | Shared caption choices across translations, reading times and panel widths |
| [CaptionLocale](../Gamelib/Presentation/CaptionLocale.lean) | Translate rows and transfer playback coverage to the translated track |
| [CaptionLocale.Translation](../Gamelib/Presentation/CaptionLocale/Translation.lean) | Translate rows, prepare cues and list failed substitutions in locale and row order |
| [CaptionLayers.Style](../Gamelib/Presentation/CaptionLayers/Style.lean) | Test total and uninterrupted reading time over one or more background stacks |
| [CaptionLayers.Area](../Gamelib/Presentation/CaptionLayers/Area.lean) | Find readable intervals and the first failing pixel across rectangular effects |
| [CaptionLayers.Mask](../Gamelib/Presentation/CaptionLayers/Mask.lean) | Check coverage and report failures for each ink patch |
| [CaptionLayers.Panel](../Gamelib/Presentation/CaptionLayers/Panel.lean) | Check line capacity and contrast and list rows with too little reading time |
| [CaptionMotion](../Gamelib/Presentation/CaptionMotion.lean) | Reading intervals and first contrast or mask failure across timestamped scene changes |
| [CaptionMotion.Basic](../Gamelib/Presentation/CaptionMotion/Basic.lean) | Check timestamped mask changes without constructing pixel paths |
| [CaptionPanel](../Gamelib/Presentation/CaptionPanel.lean) | Minimum panel width, line breaks, overlapping rows and per-caption reading time |
| [Captions](../Gamelib/Presentation/Captions.lean) | Caption timing against audible intervals with lead and linger allowances |
| [Captions.Basic](../Gamelib/Presentation/Captions/Basic.lean) | Compare booking indices and display windows, map content and report reading deficits |
| [Captions.Durations](../Gamelib/Presentation/Captions/Durations.lean) | Audit entire rows and find the first gap per supplied playback duration |
| [Captions.Intervals](../Gamelib/Presentation/Captions/Intervals.lean) | Measure missing and extra display intervals per booking or across a scene |
| [Captions.Playback](../Gamelib/Presentation/Captions/Playback.lean) | Check a completed playback trace or simulate a voice pool |
| [CaptionRepair](../Gamelib/Presentation/CaptionRepair.lean) | Least-cost caption bundles for playback, panel limits or custom durations |
| [CaptionSchedule](../Gamelib/Presentation/CaptionSchedule.lean) | Joint timing, reading time and panel line limits |
| [CaptionSchedule.Audit](../Gamelib/Presentation/CaptionSchedule/Audit.lean) | Measure the least lead and linger for a proposed edit or locate the first incompatible row |
| [CaptionSchedule.Basic](../Gamelib/Presentation/CaptionSchedule/Basic.lean) | Specify timing allowances and apply content lookups to panels and tracks |
| [CaptionSchedule.Bounds](../Gamelib/Presentation/CaptionSchedule/Bounds.lean) | Check mandatory exposure, reading time and custom rules before enumerating placements |
| [CaptionSchedule.Gain](../Gamelib/Presentation/CaptionSchedule/Gain.lean) | Transfer a zero-margin gain audit to a retimed track |
| [CaptionSchedule.Locales](../Gamelib/Presentation/CaptionSchedule/Locales.lean) | Find a common panel width with independent timing per locale |
| [CaptionSchedule.Retime](../Gamelib/Presentation/CaptionSchedule/Retime.lean) | Fit one or more panels at a fixed width, with optional per-row rules |
| [CaptionSchedule.Solver](../Gamelib/Presentation/CaptionSchedule/Solver.lean) | Find the least width and return the adjusted rows for one panel or a synchronized group |
| [CaptionSchedule.Timing](../Gamelib/Presentation/CaptionSchedule/Timing.lean) | Check that two tracks have the same bookings and content with the permitted timing changes |
| [CaptionSync](../Gamelib/Presentation/CaptionSync.lean) | Translation errors by occurrence and minimum width for a common schedule with optional fades |
| [CaptionTiming](../Gamelib/Presentation/CaptionTiming.lean) | Generate caption windows from a voice pool or completed playback trace and prove coverage |
| [CaptionTiming.Window](../Gamelib/Presentation/CaptionTiming/Window.lean) | Extend a mandatory interval within lead and linger limits to minimize the reading deficit |
| [ContentRepair](../Gamelib/Presentation/ContentRepair.lean) | Select replacements that pass every mount rule for each shared ID |
| [ContentRepair.Alternatives](../Gamelib/Presentation/ContentRepair/Alternatives.lean) | Compare the rejected rules for each candidate and check whether existing exceptions cover them |
| [ContentRepair.Colors](../Gamelib/Presentation/ContentRepair/Colors.lean) | Nearest compliant RGB per shared ID and a full audit of all mount paths |
| [ContentRepair.Conflicts](../Gamelib/Presentation/ContentRepair/Conflicts.lean) | Isolate an irreducible set of conflicting rules for each asset that cannot be repaired |
| [ContentRepair.Repair](../Gamelib/Presentation/ContentRepair/Repair.lean) | Choose the first permitted payload that passes every rule for a shared ID |
| [ContentRepair.Rules](../Gamelib/Presentation/ContentRepair/Rules.lean) | Resolve mount specifications and collect rules by asset ID in specification order |
| [ContentRepair.Waivers](../Gamelib/Presentation/ContentRepair/Waivers.lean) | Audit scoped exceptions and classify them as active, satisfied or stale |
| [ContentRepair.WithWaivers](../Gamelib/Presentation/ContentRepair/WithWaivers.lean) | Repair shared payloads under explicit exceptions and verify the resulting assembly |
| [CueIndex](../Gamelib/Presentation/CueIndex.lean) | Reusable asset and occurrence indexes for live and closed cue checks |
| [CuePlayback](../Gamelib/Presentation/CuePlayback.lean) | Match one channel’s cue requests to voice snapshots and report playback shortfalls by recording row |
| [Feedback](../Gamelib/Presentation/Feedback.lean) | Asset channels, closed cue recordings, counts and delays, audio loops, animation pulses and display budgets |
| [Feedback.Alignment](../Gamelib/Presentation/Feedback/Alignment.lean) | Check a closed recording against relative timing limits and identify invalid offsets and offending pairs |
| [Feedback.Animation](../Gamelib/Presentation/Feedback/Animation.lean) | Check key order, frame count and duration and count transitions into visible poses |
| [Feedback.Audio](../Gamelib/Presentation/Feedback/Audio.lean) | Validate loop points and map local ticks inside the clip |
| [Feedback.Catalog](../Gamelib/Presentation/Feedback/Catalog.lean) | Check asset IDs and channel bindings, including duplicate declarations |
| [Feedback.CatalogIndex](../Gamelib/Presentation/Feedback/CatalogIndex.lean) | Reuse an ordered asset index and preserve ambiguous IDs |
| [Feedback.FirstOffset](../Gamelib/Presentation/Feedback/FirstOffset.lean) | Find the first invalid offset or failing pair without constructing the full report |
| [Feedback.Lag](../Gamelib/Presentation/Feedback/Lag.lean) | Check signed lag limits for all matching pairs in two passes over the recording |
| [Feedback.LagCount](../Gamelib/Presentation/Feedback/LagCount.lean) | Count pairs outside a signed lag interval using sorted target ticks |
| [Feedback.LagReport](../Gamelib/Presentation/Feedback/LagReport.lean) | List each out-of-range pair with its original event positions and signed lag |
| [Feedback.OffsetCount](../Gamelib/Presentation/Feedback/OffsetCount.lean) | Count violations by offset and across the whole recording without constructing the report |
| [Feedback.Plan](../Gamelib/Presentation/Feedback/Plan.lean) | Check live and closed recordings for binding, count and deadline errors |
| [Feedback.Rules](../Gamelib/Presentation/Feedback/Rules.lean) | Match a cue to a trigger and check delay ranges, counts and conflicting limits |
| [Feedback.Slack](../Gamelib/Presentation/Feedback/Slack.lean) | Find the least symmetric extension of every lag range that admits a closed recording |
| [Feedback.Timing](../Gamelib/Presentation/Feedback/Timing.lean) | Report early, on-time and late responses with original recording indices |
| [CueCompletion](../Gamelib/Presentation/CueCompletion.lean) | Synthesize a shortest accepted recording or complete a fixed one under overlapping count rules |
| [CueCompletion.Bounds](../Gamelib/Presentation/CueCompletion/Bounds.lean) | Check partial recordings, count unmet requirements and bound the number of additions |
| [CueCompletion.Curve](../Gamelib/Presentation/CueCompletion/Curve.lean) | List the budgets that change the latest feasible start or its schedule |
| [CueCompletion.Search](../Gamelib/Presentation/CueCompletion/Search.lean) | Find shortest additions with or without a limit on their count |
| [CueCompletion.Timing](../Gamelib/Presentation/CueCompletion/Timing.lean) | Find the latest feasible start and a shortest schedule from that tick |
| [CuePool](../Gamelib/Presentation/CuePool.lean) | Check simultaneous cue demand and choose a shortest feasible subsequence of proposed outputs |
| [CuePool.Basic](../Gamelib/Presentation/CuePool/Basic.lean) | Measure simultaneous cost, extra capacity and the earliest overload |
| [CuePool.Choice](../Gamelib/Presentation/CuePool/Choice.lean) | Check labeled limits or choose a shortest feasible subsequence |
| [CuePool.Diagnosis](../Gamelib/Presentation/CuePool/Diagnosis.lean) | Isolate conflicting pool labels and recover a choice after removing a label |
| [CuePool.Sizing](../Gamelib/Presentation/CuePool/Sizing.lean) | Minimize one limit or list minimal pairs of increases for two pools |
| [CuePricing](../Gamelib/Presentation/CuePricing.lean) | Minimize upgrade charges across pools while preserving hard limits |
| [CueConflict](../Gamelib/Presentation/CueConflict.lean) | Diagnose failed completions and produce shortest witnesses after dropping individual rules |
| [Hierarchy](../Gamelib/Presentation/Hierarchy.lean) | All hierarchy and asset selection submodules |
| [Hierarchy.Bindings](../Gamelib/Presentation/Hierarchy/Bindings.lean) | Build instances from paths, resolve individual or repeated path requests and check child slots |
| [Hierarchy.Audit](../Gamelib/Presentation/Hierarchy/Audit.lean) | Check an existing hierarchy against its catalog and slot rules |
| [Hierarchy.Basic](../Gamelib/Presentation/Hierarchy/Basic.lean) | Automatic assembly, layout feasibility and the audit guarantee for successful assemblies |
| [Hierarchy.Diagnosis](../Gamelib/Presentation/Hierarchy/Diagnosis.lean) | All four modules for checking labeled assembly rules |
| [Hierarchy.Diagnosis.Audit](../Gamelib/Presentation/Hierarchy/Diagnosis/Audit.lean) | Audit a claim across layouts, explain a uniform verdict and enforce it while preserving selected cases |
| [Hierarchy.Diagnosis.Comparison](../Gamelib/Presentation/Hierarchy/Diagnosis/Comparison.lean) | Find assemblies gained or lost after a label change and list the rejecting labels |
| [Hierarchy.Diagnosis.Rules](../Gamelib/Presentation/Hierarchy/Diagnosis/Rules.lean) | Check groups, counts and budgets on existing parts and list missed labels in input order |
| [Hierarchy.Diagnosis.Search](../Gamelib/Presentation/Hierarchy/Diagnosis/Search.lean) | Find the first feasible layout, isolate conflicts, minimize missed preferences and preview protected cases |
| [Hierarchy.Groups](../Gamelib/Presentation/Hierarchy/Groups.lean) | Screen relative mount rules and minimize tree cost under group constraints |
| [Hierarchy.Optimization](../Gamelib/Presentation/Hierarchy/Optimization.lean) | Minimum cost across layouts under count and resource limits |
| [Hierarchy.Paths](../Gamelib/Presentation/Hierarchy/Paths.lean) | Layout validity, missing parents, path completion and optional branches under limits |
| [Hierarchy.Changes](../Gamelib/Presentation/Hierarchy/Changes.lean) | Compare resolved sources in request order and list omitted paths in the old assembly's order |
| [Hierarchy.EditCost](../Gamelib/Presentation/Hierarchy/EditCost.lean) | Score candidate bindings and prepare reusable change and removal costs |
| [Hierarchy.Rebuild](../Gamelib/Presentation/Hierarchy/Rebuild.lean) | Find a minimum-cost replacement for one layout or choose among layouts |
| [Hierarchy.Repair](../Gamelib/Presentation/Hierarchy/Repair.lean) | Minimize preference penalties across layouts before pricing edits or other costs |
| [Lifecycle](../Gamelib/Presentation/Lifecycle.lean) | Playback, reusable catalog indexes, one-shot channel gaps, transition contracts, first differing commands and mounted appearance |
| [MotionChain](../Gamelib/Presentation/MotionChain.lean) | Compute a chain’s tip, test swing limits and select the first supplied pose within the tip error budget |
| [FreeIK](../Gamelib/Presentation/FreeIK.lean) | Compute optimal reach and exact local turns for freely jointed chains in a target-aligned frame |
| [GuidedIK](../Gamelib/Presentation/GuidedIK.lean) | Solve pinned spans with independent symbolic bends and rational coordinate bounds |
| [ChainIK](../Gamelib/Presentation/ChainIK.lean) | Refine a joint chain from tip to root and check the squared error against a tolerance |
| [ParticleInteraction](../Gamelib/Presentation/ParticleInteraction.lean) | Compute peer forces in linear time per tick and spawn particles at swept box contacts |
| [RoomAudio](../Gamelib/Presentation/RoomAudio.lean) | Accumulate delay and gain along a supplied route through rooms and compute radial Doppler shifts |
| [EchoSearch](../Gamelib/Presentation/EchoSearch.lean) | Search reflection orders up to a bounce limit and select the earliest echo |
| [SceneLighting](../Gamelib/Presentation/SceneLighting.lean) | Check spotlight occlusion, perspective projection, focus blur and exposure. `RenderLens.project?` gives the place of a 3D point in a camera shot, for points in camera coordinates |
| [AssetMetadata](../Gamelib/Presentation/AssetMetadata.lean) | Check PNG headers, chunk order and checksums. Measure the peak and mean square of integer PCM samples |
| [FluidVolume](../Gamelib/Presentation/FluidVolume.lean) | Project and advect fixed-point velocity and dye in a sealed voxel grid with solid cells |
| [FluidGrid](../Gamelib/Presentation/FluidGrid.lean) | Advect velocity and dye on a periodic 2D grid, apply viscosity and project to zero divergence. Reject unstable steps |
| [Smoke](../Gamelib/Presentation/Smoke.lean) | Transport smoke between connected cells in link order and apply wind to moving particles |
| [Skinning](../Gamelib/Presentation/Skinning.lean) | Blend bone influences after inverse bind transforms and compare surface properties across parts |
| [TimerCue](../Gamelib/Presentation/TimerCue.lean) | Countdown threshold crossings, starting cues and simultaneous event order |
| [Timer](../Gamelib/Presentation/Timer.lean) | Elapsed and remaining time, countdown changes across pauses and character counts |
| [ProbabilityText](../Gamelib/Presentation/ProbabilityText.lean) | Reward label audits and exact character limits for fractions in translated text |
| [Counter](../Gamelib/Presentation/Counter.lean) | Grouped integers, scientific notation, rounding error and character budgets |
| [LiveTimer](../Gamelib/Presentation/LiveTimer.lean) | Incremental countdown cues, restoration and agreement with a recorded pause plan |
| [Localization](../Gamelib/Presentation/Localization.lean) | Translation coverage, slot counts and bounds on formatted text |
| [Text](../Gamelib/Presentation/Text.lean) | Format literal and variable parts, bound the result and check a measured string |
| [LoopMix](../Gamelib/Presentation/LoopMix.lean) | Linear gains and peak voice counts for scene crossfades |
| [LoopPlayback](../Gamelib/Presentation/LoopPlayback.lean) | Local playback positions, pause state, global marker times and indexed branches across interrupted scene fades |
| [LoopPlayback.Basic](../Gamelib/Presentation/LoopPlayback/Basic.lean) | Query gains and playback positions, pause a voice or retarget a fade |
| [LoopPlayback.Events](../Gamelib/Presentation/LoopPlayback/Events.lean) | Read global marker times from a playback snapshot |
| [LoopPlayback.History](../Gamelib/Presentation/LoopPlayback/History.lean) | Replay commands and query or branch indexed histories |
| [LoopPlayback.HistoryEvents](../Gamelib/Presentation/LoopPlayback/HistoryEvents.lean) | Read markers across command histories and indexed branches |
| [Markers](../Gamelib/Presentation/Markers.lean) | Local clip events, crossfade selection, stable playback order and adjacent update windows |
| [Markers.Layer](../Gamelib/Presentation/Markers/Layer.lean) | Clip validation, layer events and counts across update windows |
| [Markers.Loop](../Gamelib/Presentation/Markers/Loop.lean) | Event lists and counts for an intro followed by a repeating window |
| [Markers.Order](../Gamelib/Presentation/Markers/Order.lean) | Declaration order for simultaneous emissions |
| [Markers.Seek](../Gamelib/Presentation/Markers/Seek.lean) | Seek an emission or a slice by index without expanding earlier loops |
| [Markers.Track](../Gamelib/Presentation/Markers/Track.lean) | Marker selection across tracks during crossfades |
| [Merge](../Gamelib/Presentation/Merge.lean) | Three-way assembly merge, conflicting fields and final mount checks |
| [Particles](../Gamelib/Presentation/Particles.lean) | Marker triggers, cancellation, bursts and fractional emission, particle lifetimes, weighted peak demand and the first budget overrun |
| [Particles.Emitter](../Gamelib/Presentation/Particles/Emitter.lean) | Births, lifetimes and cancellation for a single emitter |
| [Particles.Peak](../Gamelib/Presentation/Particles/Peak.lean) | Earliest peak demand and first budget overrun |
| [Particles.Playback](../Gamelib/Presentation/Particles/Playback.lean) | Marker triggers, cancellation and weighted load at one tick |
| [Particles.Schedule](../Gamelib/Presentation/Particles/Schedule.lean) | Birth batches and calendar bookings |
| [ParticleBudget](../Gamelib/Presentation/ParticleBudget.lean) | Priority allocation of initial bursts with fixed streams and protected minimums |
| [ParticlePlayback](../Gamelib/Presentation/ParticlePlayback.lean) | Sample weighted particle demand from looping markers with an optional emission cut |
| [ParticleBounds](../Gamelib/Presentation/ParticleBounds.lean) | Live particle bounds for one emitter and periodic copies |
| [ParticleMotion](../Gamelib/Presentation/ParticleMotion.lean) | Sample particle position, velocity, size, color and opacity by birth tick and ordinal |
| [ParticlePeak](../Gamelib/Presentation/ParticlePeak.lean) | All-time peaks, earliest peaks in a window and interval bounds for looping effects |
| [ParticleReport](../Gamelib/Presentation/ParticleReport.lean) | Copy limits, peak alignment, earliest overloads and per-emitter load before and after emission cutoffs |
| [ParticleReport.Contributions](../Gamelib/Presentation/ParticleReport/Contributions.lean) | Trace live particles to marker and template indices at a tick, including survivors after a cutoff |
| [ParticleReport.Copies](../Gamelib/Presentation/ParticleReport/Copies.lean) | Fit synchronized copies by checking their combined load at coincident ticks |
| [ParticleReport.CopyLimit](../Gamelib/Presentation/ParticleReport/CopyLimit.lean) | Calculate the maximum number of equal-cost copies alongside a fixed load |
| [ParticleReport.Launch](../Gamelib/Presentation/ParticleReport/Launch.lean) | Find peaks, copy limits and first overloads within launch and observation windows |
| [ParticleReport.Layers](../Gamelib/Presentation/ParticleReport/Layers.lean) | Combine independently timed layers and align their peaks |
| [ParticleReport.Overload](../Gamelib/Presentation/ParticleReport/Overload.lean) | Report the first strict excess and contributing emitters over a loop or an observation window |
| [Placement](../Gamelib/Presentation/Placement.lean) | World poses, joint diagnostics, sampled contact ranges, crossings between ticks and closest approach during linear slides |
| [Placement.Contact](../Gamelib/Presentation/Placement/Contact.lean) | Compare mounted points and report the first failed sample |
| [Placement.Paths](../Gamelib/Presentation/Placement/Paths.lean) | Resolve individual and shared mount paths, change root poses and interpolate joints |
| [Placement.Slide](../Gamelib/Presentation/Placement/Slide.lean) | Check continuous contact and compute closest approach for translating joints |
| [Placement.Ticks](../Gamelib/Presentation/Placement/Ticks.lean) | Search sampled contact intervals and detect contact between adjacent ticks |
| [Playback](../Gamelib/Presentation/Playback.lean) | Track changes, playback log audits and peak snapshots |
| [RemoteView](../Gamelib/Presentation/RemoteView.lean) | Loading generations, live and cached results, offline fallback and duplicate callbacks |
| [RGB](../Gamelib/Presentation/RGB.lean) | Byte colors, squared RGB distances, nearest swatches and relative luminance |
| [PoseBlend](../Gamelib/Presentation/PoseBlend.lean) | Blend local bone transforms and solve two-link poses with exact radicals or checked squared-length tolerances |
| [Representation](../Gamelib/Presentation/Representation.lean) | Assets, colors, visual rules, audio, animation and spatial requirements |
| [Representation.Basic](../Gamelib/Presentation/Representation/Basic.lean) | Define assets, visual rules, audio clips and animation frames |
| [Representation.Color](../Gamelib/Presentation/Representation/Color.lean) | Closest RGB satisfying all visual rules with identity, geometry and material fixed |
| [Representation.ColorIssues](../Gamelib/Presentation/Representation/ColorIssues.lean) | Locate failed visual requirements and compute RGB byte edits for individual color rules |
| [Representation.ColorConflict](../Gamelib/Presentation/Representation/ColorConflict.lean) | Irreducible conflicts between visual rules and single-rule deletions that permit recoloring |
| [Revision](../Gamelib/Presentation/Revision.lean) | Batch content edits, reversible part and mount changes, shared asset conflicts and final checks |
| [Revision.Content](../Gamelib/Presentation/Revision/Content.lean) | Edit shared payloads and replay or undo content differences |
| [Revision.Fork](../Gamelib/Presentation/Revision/Fork.lean) | Copy one branch, preserve other placements and undo the copy |
| [Revision.Patch](../Gamelib/Presentation/Revision/Patch.lean) | Reorder or replace parts, minimize payloads and detect stale dependencies |
| [Score](../Gamelib/Presentation/Score.lean) | Write music as text with degrees of a key. Check the length of each bar, the range, foreign tones, rough chords and the seam of a loop |
| [Selection](../Gamelib/Presentation/Selection.lean) | All asset selection submodules |
| [Selection.Model](../Gamelib/Presentation/Selection/Model.lean) | Catalog eligibility, directed slot rules and feasibility predicates |
| [Selection.Basic](../Gamelib/Presentation/Selection/Basic.lean) | Assignment search, viable IDs and direct attachments |
| [Puppet](../Gamelib/Presentation/Puppet.lean) | Import all modules for flat figures that bend |
| [Puppet.Picture](../Gamelib/Presentation/Puppet/Picture.lean) | Flat meshes in drawing order. Find turned triangles, stretched edges, gaps, wrong order, missing paint and the cost of a figure |
| [Puppet.Keyed](../Gamelib/Presentation/Puppet/Keyed.lean) | Forms at the keys of one or two parameters. Find missing corners and bad blends between the keys |
| [Puppet.Hang](../Gamelib/Presentation/Puppet/Hang.lean) | Hair and cloth as a chain of pendulums. Check the time to rest, the largest swing and the effect of the frame rate |
| [Puppet.Track](../Gamelib/Presentation/Puppet/Track.lean) | Keys, curves, clips and events. `Curve.of` makes a soft curve from ticks and values. Check the seam of a loop and events during a change of clips |
| [Puppet.Model](../Gamelib/Presentation/Puppet/Model.lean) | A portrait with parameters, layers and nested deformers |
| [Puppet.Acting](../Gamelib/Presentation/Puppet/Acting.lean) | Motions, faces, blinks, lips and gaze that share parameters |
| [Puppet.Skeleton](../Gamelib/Presentation/Puppet/Skeleton.lean) | Bones, slots, skins, weighted meshes, two-bone reach and copied angles |
| [Puppet.Moves](../Gamelib/Presentation/Puppet/Moves.lean) | Clips of a skeleton. Check sliding feet, changes between clips, hanging bones, outlines and hit boxes against the rules |
| [Selection.Budgets](../Gamelib/Presentation/Selection/Budgets.lean) | Cost objectives, hard limits, flexible budget increases and per-unit count penalties |
| [Selection.Counts](../Gamelib/Presentation/Selection/Counts.lean) | Whole-assembly checks, rule audits with passing and failing witnesses, required counts and conflicting quotas |
| [Selection.Preferences](../Gamelib/Presentation/Selection/Preferences.lean) | Slot preferences, named requests and minimum penalties for missed rules or quotas |
| [Sequence](../Gamelib/Presentation/Sequence.lean) | Expansion and ordering of cues with relative timing |
| [Staging](../Gamelib/Presentation/Staging.lean) | Check the cameras of a dialogue scene: the speaker of each line is in the picture, and no cut swaps the speakers |
| [SpatialAudio](../Gamelib/Presentation/SpatialAudio.lean) | Mounted sources and listeners, distance gain, band-specific barriers, reflections, reverb, stereo and four-channel panning, arrival times and gain windows |
| [SpatialAudio.Acoustics](../Gamelib/Presentation/SpatialAudio/Acoustics.lean) | Apply barriers by frequency band, time a reflection through a supplied point and generate a finite reverb tail |
| [SpatialAudio.Barrier](../Gamelib/Presentation/SpatialAudio/Barrier.lean) | Measure transmission across closed world-space boxes |
| [SpatialAudio.Gain](../Gamelib/Presentation/SpatialAudio/Gain.lean) | Apply linear gain that falls with squared distance |
| [SpatialAudio.Mounted](../Gamelib/Presentation/SpatialAudio/Mounted.lean) | Apply barriers, panning and sound travel to mounted sources and listeners |
| [SpatialAudio.Pan](../Gamelib/Presentation/SpatialAudio/Pan.lean) | Split linear gain across two or four channels. Positive X points right and positive Z points rearward. `QuadGain.stereo` adds front and rear gains on each side |
| [SpatialAudio.Slide](../Gamelib/Presentation/SpatialAudio/Slide.lean) | Find peak distance gain over a continuous joint slide |
| [SpatialAudio.Source](../Gamelib/Presentation/SpatialAudio/Source.lean) | Sample distance gain between two points on a mounted assembly |
| [SpatialAudio.Travel](../Gamelib/Presentation/SpatialAudio/Travel.lean) | Compute direct arrival times for fixed and moving listeners |
| [SpatialAudio.Window](../Gamelib/Presentation/SpatialAudio/Window.lean) | Locate playback ticks that meet a gain threshold |
| [SpellEffect](../Gamelib/Presentation/SpellEffect.lean) | Compare the picture of a skill with the area and the time of its hits. Find late warnings, false areas, faint colors, long remains, plain attacks that look stronger than ultimates and warnings under other effects |
| [SlotRef](../Gamelib/Presentation/SlotRef.lean) | Bind a single asset ID to a channel and keep its catalog proof |
| [SlotBatch](../Gamelib/Presentation/SlotBatch.lean) | Bind mixed-channel requests or report all invalid IDs, channels and original positions |
| [Surface](../Gamelib/Presentation/Surface.lean) | Report material, texture and shader parameter mismatches by rule index |
| [Template](../Gamelib/Presentation/Template.lean) | Inherited edits and parameter sampling. Reexports `SlotRef` for channel-specific references. |
| [Wrapping](../Gamelib/Presentation/Wrapping.lean) | Minimum line counts, token preservation and shared box widths |

`Skill.issues` in `SpellEffect` reads a plan of layers and not a rendered picture, so check the finished effect in the camera of the game too. It compares areas at 81 by 81 grid points. An error below `Demands.tolerance` is allowed. Only `focus` layers count as a warning, and the warning must cover the whole hit area during the last `react` seconds. A layer is louder than another one if it is at least as strong in size, opacity, saturation and value, and more than ten percent stronger in one of them. Other pairs have no order and give no problem. `covered` needs the order in which the game draws the skills. The names of the rules come from the [VFX guide of League of Legends](https://ricocc.github.io/lol-vfx-style-guide/en.html). The default numbers are a start for your own tests and not numbers from that guide.

`Puppet` describes figures that move by bending flat pictures. Use `Puppet.Model` for a portrait with parameters and `Puppet.Skeleton` for a figure with bones. It draws nothing and reads no project files, and it does not repeat the exact math of any animation product.

- `Keyed.issues` covers every blend between the forms of one layer or deformer. It uses exact fractions of the given numbers. The checks of nested deformers, gaps, skeletons and mixes cover only the poses that you pass or that `Model.samples` draws. Add the corners of the parameters that meet, and repeat random checks with other seeds.
- `Picture.audit` reads a grid and treats a layer as solid over its whole mesh. It can miss a gap that is smaller than `Demands.step`, and it does not see transparent pixels.
- `margins` lists the paint that a layer needs under its neighbors in the given poses. Add a reserve.
- `Hang` chains move only by sideways motion and lean of their root, and they do not push back on the body.
- `Skeleton` has no path constraint, and clips hold no free deformation of a mesh. `Way.short` can still turn over if both clips move during the mix. `Motion.mixIssues` reports that as a snap.
- Limits such as the smallest share of a triangle, the latest time to rest or the delay of the lips are choices of the designer. No check judges appeal, style or expression.

#### Presentation imports

**Assets and assembly**

| You need | Import |
|---|---|
| Assets with your own color type | `Gamelib.Presentation.Representation.Basic` |
| Assets with structure and space | `Gamelib.Presentation.Representation` |
| The repair of colors under several rules | `Gamelib.Presentation.Representation.Color` |
| The reason why a color edit is impossible | `Gamelib.Presentation.Representation.ColorConflict` |
| The repair of colors on shared assets | `Gamelib.Presentation.ContentRepair.Colors` |
| Waivers for the review of a state | `Gamelib.Presentation.ContentRepair.Waivers` |
| All content repair | `Gamelib.Presentation.ContentRepair` |
| A catalog and its filters, `AssetPlan.missed` | `Gamelib.Presentation.Selection.Model` |
| The selection of assets | `Gamelib.Presentation.Selection.Basic` |
| Selection with counts, budgets and preferences | `Gamelib.Presentation.Selection` |
| Paths in nested assets | `Gamelib.Presentation.Hierarchy.Paths` |
| Instances from supplied bindings | `Gamelib.Presentation.Hierarchy.Bindings` |
| The check of an existing assembly | `Gamelib.Presentation.Hierarchy.Audit` |
| Automatic assembly, `assembleTree_audit` | `Gamelib.Presentation.Hierarchy.Basic` |
| Labels on existing parts | `Gamelib.Presentation.Hierarchy.Diagnosis.Rules` |
| Audits and comparisons of rules | `Gamelib.Presentation.Hierarchy.Diagnosis` |
| `changes`, `removals`, `retains` | `Gamelib.Presentation.Hierarchy.Changes` |
| The cost of edits | `Gamelib.Presentation.Hierarchy.EditCost` |
| Nested assets with optimization and rebuilding | `Gamelib.Presentation.Hierarchy` |
| `Assembly.mountedItems` | `Gamelib.Presentation.Assembly.Attachments` |

**Captions**

| You need | Import |
|---|---|
| `Caption.slots`, `Caption.firstTimingDifference?`, reading checks | `Gamelib.Presentation.Captions.Basic` |
| Rows with a wrong duration | `Gamelib.Presentation.Captions.Durations` |
| Missing and extra ticks, `timingRuns`, `timingByBooking` | `Gamelib.Presentation.Captions.Intervals` |
| `auditTrace`, `audit` against playback | `Gamelib.Presentation.Captions.Playback` |
| All four and `missing_playing_iff` | `Gamelib.Presentation.Captions` |
| Gain thresholds, coverage and first gaps | `Gamelib.Presentation.CaptionGain.Audit` |
| Captions and playback of a supplied trace | `Gamelib.Presentation.CaptionGain.Playback` |
| The number of voices for captions | `Gamelib.Presentation.CaptionGain.Planning` |
| All gain checks, `mixLimits` | `Gamelib.Presentation.CaptionGain` |
| `Within`, `Retimed` | `Gamelib.Presentation.CaptionSchedule.Timing` |
| The least allowances or the first wrong row | `Gamelib.Presentation.CaptionSchedule.Audit` |
| The content of a panel at a tick | `Gamelib.Presentation.CaptionSchedule.Basic` |
| `checkMandatory`, `checkMandatoryWhere` | `Gamelib.Presentation.CaptionSchedule.Bounds` |
| `retime`, `retimeTogether`, `retimeWhere`, `CanRetime`, `CanSynchronize` | `Gamelib.Presentation.CaptionSchedule.Retime` |
| The least width, such as `minimumRetimed` | `Gamelib.Presentation.CaptionSchedule.Solver` |
| `CanShare` for locales with their own times | `Gamelib.Presentation.CaptionSchedule.Locales` |
| All caption scheduling | `Gamelib.Presentation.CaptionSchedule` |
| `Caption.translate`, `Caption.translationErrors` | `Gamelib.Presentation.CaptionLocale.Translation` |
| `translate_audit_ok` | `Gamelib.Presentation.CaptionLocale` |
| `Fits`, `FitsAll` | `Gamelib.Presentation.CaptionPanel` |
| Captions on uniform backgrounds | `Gamelib.Presentation.CaptionLayers.Style` |
| Captions on rectangular effects | `Gamelib.Presentation.CaptionLayers.Area` |
| Captions on glyph patches | `Gamelib.Presentation.CaptionLayers.Mask` |
| Panels without pixel geometry | `Gamelib.Presentation.CaptionLayers.Panel` |
| All caption layers | `Gamelib.Presentation.CaptionLayers` |
| Timestamped masks | `Gamelib.Presentation.CaptionMotion.Basic` |
| Masks from paths | `Gamelib.Presentation.CaptionMotion` |
| The format of a text | `Gamelib.Presentation.Text` |
| Checks of cues | `Gamelib.Presentation.Feedback` |

**Cues, loops and particles**

| You need | Import |
|---|---|
| Demand in a recorded timeline | `Gamelib.Presentation.CuePool.Basic` |
| A search over offered cues | `Gamelib.Presentation.CuePool.Choice` |
| `minimumPool?` | `Gamelib.Presentation.CuePool.Sizing` |
| Limits in conflict | `Gamelib.Presentation.CuePool.Diagnosis` |
| All cue pools | `Gamelib.Presentation.CuePool` |
| The latest starts of cues | `Gamelib.Presentation.CueCompletion.Timing` |
| Changes of the cue budget | `Gamelib.Presentation.CueCompletion.Curve` |
| All cue completion | `Gamelib.Presentation.CueCompletion` |
| Assignments with labels | `Gamelib.Presentation.Attribution.Labeled` |
| One snapshot of a loop | `Gamelib.Presentation.LoopPlayback.Basic` |
| The replay of loop commands and branches | `Gamelib.Presentation.LoopPlayback.History` |
| Markers on one snapshot | `Gamelib.Presentation.LoopPlayback.Events` |
| Markers across a history | `Gamelib.Presentation.LoopPlayback.HistoryEvents` |
| All loop playback | `Gamelib.Presentation.LoopPlayback` |
| Animation events | `Gamelib.Presentation.Markers.Layer` |
| Markers of crossfades | `Gamelib.Presentation.Markers.Track` |
| All markers | `Gamelib.Presentation.Markers` |
| Bookings of particles | `Gamelib.Presentation.Particles.Schedule` |
| Peak demand of particles, `firstOverload` | `Gamelib.Presentation.Particles.Peak` |
| All particle checks | `Gamelib.Presentation.Particles` |

### Simulation modules

| Module | Features |
|---|---|
| [AttemptEfficiency](../Gamelib/Simulation/AttemptEfficiency.lean) | Optimal success with minimum mean spending |
| [AttemptMenu](../Gamelib/Simulation/AttemptMenu.lean) | Optimal draws after each result and least budget across policies |
| [AttemptMenu.Actions](../Gamelib/Simulation/AttemptMenu/Actions.lean) | Compare opening draws or require a specific first action |
| [AttemptMenu.Basic](../Gamelib/Simulation/AttemptMenu/Basic.lean) | Optimal success, policy legality, monotonicity and probability bounds |
| [AttemptMenu.Budget](../Gamelib/Simulation/AttemptMenu/Budget.lean) | Minimum budgets, minimum attempts and changes in success probability |
| [AttemptMenu.Cache](../Gamelib/Simulation/AttemptMenu/Cache.lean) | Prepare decisions across starting states, balances and attempt limits using a work list. On a miss, `prepare` and `prepareMany` use the direct rule. `prepareOnDemand`, `prepareManyOnDemand` and the policy from `solve` reuse prepared decisions even after a fork and keep missing branch values in a separate temporary table |
| [AttemptMenu.Frontier](../Gamelib/Simulation/AttemptMenu/Frontier.lean) | Minimal pairs of attempts and budget for a target probability |
| [AttemptReplay](../Gamelib/Simulation/AttemptReplay.lean) | Seeded policy runs, unpaid draws, generator state and reachability in the weighted model |
| [AttemptPlan](../Gamelib/Simulation/AttemptPlan.lean) | State-dependent draws, budget-dependent choices, spending and completion costs |
| [Bulletin](../Gamelib/Simulation/Bulletin.lean) | Ordered public notices, game signals with one display batch per input, first batch mismatch and view reconstruction |
| [CaseFile](../Gamelib/Simulation/CaseFile.lean) | Timetables of villagers, suspects or guards: who is at which place at which hour, and who meets whom. Write the truth of a case as a timetable. Check walks, statements with lies and mistakes, what a speaker can know, contradictions, alibis and unwanted witnesses |
| [Bond](../Gamelib/Simulation/Bond.lean) | Friendship, mood, hunger, trust and reputation: points for talk and gifts, limits for each day or week, fading on days without care, hearts and levels. Count the days to each level and find habits that never get there |
| [Chatter](../Gamelib/Simulation/Chatter.lean) | Greetings, barks and other short lines with conditions. Find lines that come back too soon, moments without a line and lines that nobody ever hears |
| [DayLife](../Gamelib/Simulation/DayLife.lean) | Play the days of a farm, a village life or a student: energy and time of a day, opening hours, places, crops, animals, machines that take days, tool upgrades and helpers such as sprinklers. Computer players show the money of a year, the payback of a tool and ways to get stuck |
| [Grower](../Gamelib/Simulation/Grower.lean) | Crops, fruit trees and farm animals: days to the harvest, repeated harvests, water, feed, mood and death at the end of a season. Read the profit of a plot and the last day for a seed |
| [Checkpoint](../Gamelib/Simulation/Checkpoint.lean) | Selective restoration after accepted inputs, saved state origins and cumulative retry costs |
| [Claims](../Gamelib/Simulation/Claims.lean) | Eligibility, atomic reward bundles, blocked inventory grants, retries and payment receipts |
| [Dialogue](../Gamelib/Simulation/Dialogue.lean) | Typed speakers, message keys, guarded replies, effects and state-dependent endings |
| [Clock](../Gamelib/Simulation/Clock.lean) | Silent state changes, countdowns with optional refills, pause modes and pairs of clocks |
| [ClockCues](../Gamelib/Simulation/ClockCues.lean) | Countdown, serial and parallel recharge, and bounded resource signals with composable forecasts |
| [Checked](../Gamelib/Simulation/Checked.lean) | Typed refusals, conditional mode changes and replay policies |
| [CurrencyNetwork](../Gamelib/Simulation/CurrencyNetwork.lean) | Certify a shared cap over any finite list of currencies with fixed conversion rates and new issues. The check is exact for nonnegative rates |
| [Population](../Gamelib/Simulation/Population.lean) | Round a two-strategy forecast to whole players and reuse cycles within a transition budget. This is not the population of a town |
| [StrategyConvergence](../Gamelib/Simulation/StrategyConvergence.lean) | Check convergence for all openings or stop at a limit. Report the first opening that misses the deadline |
| [MarketDynamics](../Gamelib/Simulation/MarketDynamics.lean) | Bound convergence by tolerance-specific progress, certify drift or detect an exact cycle |
| [RoundEconomy](../Gamelib/Simulation/RoundEconomy.lean) | Rewards, bonuses for lost rounds, prices and buying rules of two teams. Measure how much the first round decides and how long a team plays without the best kit |
| [Workshop.Basic](../Gamelib/Simulation/Workshop/Basic.lean) | Describe a team that works against the clock: items, steps at stations, orders with tips and a floor that changes. Find wrong data and measure how long the orders leave out a dish |
| [Workshop.Round](../Gamelib/Simulation/Workshop/Round.lean) | Play rounds with workers who hold one item, share the work, pass items on, block each other and let food burn. Get the score, the use of each worker and a list of all jobs |
| [Workshop.Engine](../Gamelib/Simulation/Workshop/Engine.lean) | Number the items and stations of a workshop, and compute the ticks between all cells and stations of each floor |
| [Workshop.Jobs](../Gamelib/Simulation/Workshop/Jobs.lean) | Choose the jobs that open orders give to simulated workers |
| [Workshop.Limits](../Gamelib/Simulation/Workshop/Limits.lean) | Compute an upper limit for the score from hands, ways, stations and returning plates, and the shortest time for each dish |
| [Workshop.Audit](../Gamelib/Simulation/Workshop/Audit.lean) | Set and check star scores for each size of a team. Find bottlenecks, workers without a use, crowded cells, fixed roles and levels with too many new things |
| [BoardBattle](../Gamelib/Simulation/BoardBattle.lean) | Turn-based battles on cells for tactics games, strategy role-playing games and skirmish board games: hit chance and exact damage, strike back, ready shots (overwatch), groups that wake, goals, reinforcements with a warning, turn order by side or by speed (initiative), enemy intent and mission mistakes |
| [BoardBattle.Classes](../Gamelib/Simulation/BoardBattle/Classes.lean) | Squad tactics as data: classes, range, cover, flanks, ammunition, healing, a readable enemy rule, the threatened area (danger zone), weak points of a map, and captains with different plans for win rates |
| [Siege](../Gamelib/Simulation/Siege.lean) | Import all `Siege` modules. Play a tower defense in whole numbers, one tick at a time: enemies, towers with upgrade trees and auras, waves, money, skills and leaks. Prove that pauses and double speed change nothing, and explain each coin |
| [Siege.Basic](../Gamelib/Simulation/Siege/Basic.lean) | Describe the enemies, towers, skills, waves and maps of a tower defense, and the state of a game |
| [Siege.Tick](../Gamelib/Simulation/Siege/Tick.lean) | Play one tick of a tower defense: orders with their money, enemies that enter, walk and strike, skills and shots |
| [Siege.Run](../Gamelib/Simulation/Siege/Run.lean) | Play a whole tower defense with a player and report each wave. Theorems cover pauses, double speed and each coin |
| [Siege.Ways](../Gamelib/Simulation/Siege/Ways.lean) | Rules for the ways of enemies: fixed roads, walls that change the way, and enemies without a road that hunt towers |
| [Siege.Players](../Gamelib/Simulation/Siege/Players.lean) | Players of a tower defense who follow a list of orders, a sensible player, a careless player and win rates |
| [Siege.Site](../Gamelib/Simulation/Siege/Site.lean) | A tower defense map with real sizes: free ground around the places for towers, the range over the roads, walking times, the power of a stage and the health of each wave |
| [PartyBattle](../Gamelib/Simulation/PartyBattle.lean) | Import all parts of turn-based role-playing battles without a board |
| [PartyBattle.Parts](../Gamelib/Simulation/PartyBattle/Parts.lean) | Describe such battles as data: states (buffs, ailments, traits, guards, side conditions, weather), units, skills, items, kinds with levels, enemy habits, boss phases, pools, gauges, boosts, hooks, exact fractions, blows with an own formula, the rules of trainers and four orders of turns |
| [PartyBattle.Acts](../Gamelib/Simulation/PartyBattle/Acts.lean) | Work out one action: values with stages and states, blows, elements, barriers, effects, states that count and end, falls and new units |
| [PartyBattle.Flow](../Gamelib/Simulation/PartyBattle/Flow.lean) | List the legal orders, hide what a side cannot see, play turns, rounds and whole battles, and report the damage, the falls and the lead |
| [PartyBattle.Players](../Gamelib/Simulation/PartyBattle/Players.lean) | Computer players by chance, by the biggest number, by the best single action, by the best orders of a pair, by a look ahead and by the script of an enemy. Choose the units for a battle |
| [PartyBattle.Journey](../Gamelib/Simulation/PartyBattle/Journey.lean) | Play a series of battles with camps, finds, growth, healing and new tries after a defeat, and find mistakes in the content |
| [Condition](../Gamelib/Simulation/Condition.lean) | Changes of a body for some ticks: percents, holds, pulses of health, stacks, cures and the giver. `Horde` and `Warfront` share it, a turn can take the place of a tick, and a step function of your own can use it |
| [Projectile](../Gamelib/Simulation/Projectile.lean) | Shots as data on a `FlatGround`: motions, walls, passes, chains, pulses, blasts and new shots at the end. `Ball.tick` moves all shots of one tick and lists the hits, and the game decides what a hit does. `Horde` uses the same shots |
| [Momentum](../Gamelib/Simulation/Momentum.lean) | Whole-number vectors, a field with walls, a ball with friction, height and bounces, throws and rolls to a place, bodies that brake and turn with a limited change of speed, and crashes of two disks by their masses. `Pitch` uses it |
| [Turns](../Gamelib/Simulation/Turns.lean) | Steps until the end with a proof that a break changes nothing, the next seat, the soonest clock, and a table of rounds with phases: each seat, all together, or around until all pass. `PartyBattle`, `Masquerade` and `Colony` use it |
| [Supply](../Gamelib/Simulation/Supply.lean) | Bills, purses, recipes with inputs and room, jobs that end at a time, and a line of jobs that share labor. Theorems: a stock has enough for all runs, and no labor is lost. `Colony` and `Warfront.Economy` use it |
| [Horde](../Gamelib/Simulation/Horde.lean) | A few heroes against many enemies and many shots, seen from above: all modules below |
| [Horde.Basic](../Gamelib/Simulation/Horde/Basic.lean) | Data: weapons, powers, heroes, enemies with phases, pickups, upgrades with ranks, gear with affixes, schedules and stages |
| [Horde.World](../Gamelib/Simulation/Horde/World.lean) | State of a game, rules with hooks and the volleys of weapons |
| [Horde.Tick](../Gamelib/Simulation/Horde/Tick.lean) | One tick: arrivals, walks, volleys, hits, pickups, levels, offers and the end of a stage |
| [Horde.Pilot](../Gamelib/Simulation/Horde/Pilot.lean) | Computer players with a time of reaction, limited attention, errors, a style of walking and a plan for upgrades |
| [Horde.Run](../Gamelib/Simulation/Horde/Run.lean) | Whole games with one or more players, reports, samples and the worth of upgrades |
| [Horde.Dodge](../Gamelib/Simulation/Horde/Dodge.lean) | Search for a way through a pattern of shots, with a checked way, a proof that no way exists on a lattice, or no answer |
| [Horde.Check](../Gamelib/Simulation/Horde/Check.lean) | Mistakes in the data of a game, and an order of offers that reaches an upgrade |
| [Warfront](../Gamelib/Simulation/Warfront.lean) | Import all `Warfront` modules: real-time battles of armies with two or more sides, with layers for an economy, a shop, cards and heroes |
| [Warfront.Basic](../Gamelib/Simulation/Warfront/Basic.lean) | Describe kinds of units and buildings, attacks, moods, powers, boosts, orders and the ground of a real-time battle in whole numbers |
| [Warfront.Tick](../Gamelib/Simulation/Warfront/Tick.lean) | Play one tick of a battle: targets, strikes, shots, splashes, powers, ways around rocks and bodies that push each other. All damage of a tick arrives together |
| [Warfront.Battle](../Gamelib/Simulation/Warfront/Battle.lean) | Games for any number of sides, reports that explain a result, clashes for the same price, a counter table and mistakes in the data |
| [Warfront.Economy](../Gamelib/Simulation/Warfront/Economy.lean) | Workers, deposits, buildings, production, studies, room, fog with memory, and players with a build order for a real-time strategy game. With `Realm.Game.arrive`, a body at the end of a walk guards its place |
| [Warfront.Shop](../Gamelib/Simulation/Warfront/Shop.lean) | Rounds of an auto-battler for any number of players: a shop with a shared stock, a bench, pieces that join, traits, interest, streaks and places |
| [Warfront.Cards](../Gamelib/Simulation/Warfront/Cards.lean) | Lane battles with a deck, a hand, points that come back, spells, towers, a time limit and extra time |
| [Warfront.Heroes](../Gamelib/Simulation/Warfront/Heroes.lean) | Lanes with waves, towers and heroes with levels, powers, gold, items and a return after a fall |
| [Warfront.Site](../Gamelib/Simulation/Warfront/Site.lean) | A field for armies with real sizes: solids, equal halves, ways for the widest unit and walking times |
| [OnlineWorld](../Gamelib/Simulation/OnlineWorld.lean) | Import all `OnlineWorld` modules: battles for groups of 5 to 40 players, and a world with thousands of players over months |
| [OnlineWorld.Raid](../Gamelib/Simulation/OnlineWorld/Raid.lean) | Describe classes, skills, enemies and moves with a warning, and the state of a group battle |
| [OnlineWorld.Tick](../Gamelib/Simulation/OnlineWorld/Tick.lean) | Play one tick of a group battle |
| [OnlineWorld.Pilot](../Gamelib/Simulation/OnlineWorld/Pilot.lean) | Play whole battles with players who react late, miss warnings or rest, and fill the table of chances for the world |
| [OnlineWorld.Book](../Gamelib/Simulation/OnlineWorld/Book.lean) | An order book for one good: offers, bids, trades at the price of the older order, and orders that end |
| [OnlineWorld.World](../Gamelib/Simulation/OnlineWorld/World.lean) | Describe goods, works, battles, trades, kinds of players, fees, dues and the finder, and the state of a world |
| [OnlineWorld.Day](../Gamelib/Simulation/OnlineWorld/Day.lean) | Play one day: visits, works, trades, sign-ups, groups and the results of battles |
| [OnlineWorld.Check](../Gamelib/Simulation/OnlineWorld/Check.lean) | Find mistakes in the data, and read prices, pay, coins, waiting times, first groups and the end of the content |
| [Pitch](../Gamelib/Simulation/Pitch.lean) | Import all `Pitch` modules. Play matches of two sides with one ball on a field, one tick at a time |
| [Pitch.Basic](../Gamelib/Simulation/Pitch/Basic.lean) | Describe a sport as data: field, walls, goals, net, players, ball, clocks, races of points, stops and starts of play, energy, contact of bodies, blocks above a net, powers and tactics. Hold the state of a match and what a player sees |
| [Pitch.Motion](../Gamelib/Simulation/Pitch/Motion.lean) | Apply `Momentum` to the ball and the players of a sport: open goals in the walls, pushes that keep players on their side of a net, and the place where a player meets the ball |
| [Pitch.Mind](../Gamelib/Simulation/Pitch/Mind.lean) | Let computer players compare shots, passes and runs by expected points, and give each player without the ball a place |
| [Pitch.Play](../Gamelib/Simulation/Pitch/Play.lean) | Play ticks, matches and trials, and report scores with their causes, shots, expected points, passes by zone, stops, powers and energy |
| [Pitch.Kit](../Gamelib/Simulation/Pitch/Kit.lean) | Ready chances from ratings, distance and pressure, sharper ratings, a chance to withstand a hit, a use of energy, shapes, and teams with other ratings, tactics or thinking |
| [Pitch.Check](../Gamelib/Simulation/Pitch/Check.lean) | Find mistakes in the data of a sport and faults of a trial. Read the spread of scores, draws, comebacks, causes, scorers, pass maps and tables of tactics |
| [Pitch.League](../Gamelib/Simulation/Pitch/League.lean) | Play matches from ratings only, fit them to full matches and measure the gap that remains, and play a league with fixtures, lineups, tired players, transfers, a table and titles |
| [Colony](../Gamelib/Simulation/Colony.lean) | Import all `Colony` modules. Play a management game with people: needs, moods, skills, jobs, buildings, chains, porters, guests, money, seasons, events and technologies |
| [Colony.Basic](../Gamelib/Simulation/Colony/Basic.lean) | Describe the goods, needs, buildings, people, events, levers and goals of a management game with names, and the world that the player sees |
| [Colony.Tick](../Gamelib/Simulation/Colony/Tick.lean) | Play one tick: events, orders, upkeep, the day of each person, hunger, illness, moods, moving and money. Theorems cover bills that a stock can pay and the limits of stocks |
| [Colony.Run](../Gamelib/Simulation/Colony/Run.lean) | Play whole games with a player and report causes of death, bottlenecks, the use of time and shortages that cause each other. A theorem covers pauses. Remove a part of the game to find its worth |
| [Colony.Players](../Gamelib/Simulation/Colony/Players.lean) | Players with a plan, a steward who answers the worst shortage, a player who builds by chance, and three levels of skill |
| [Colony.Check](../Gamelib/Simulation/Colony/Check.lean) | Find unknown names, chains that cannot start, goods that nothing uses, needs that nothing serves and buildings without an effect. Compare the labor for one person with the length of a day |
| [Masquerade](../Gamelib/Simulation/Masquerade.lean) | Import all `Masquerade` modules. Play games with secret roles and teams, and explain their results |
| [Masquerade.Basic](../Gamelib/Simulation/Masquerade/Basic.lean) | Describe teams, roles, cards and goals, structured claims, the view of one seat and its belief over possible deals. A theorem shows that evidence with a positive weight keeps a possible world possible |
| [Masquerade.Night](../Gamelib/Simulation/Masquerade/Night.lean) | Play a night: actions in their order, blocks, protection, investigations and exchanged cards |
| [Masquerade.Talk](../Gamelib/Simulation/Masquerade/Talk.lean) | Play the talk as claims about roles and results, and the public vote with its tie rules |
| [Masquerade.Mission](../Gamelib/Simulation/Masquerade/Mission.lean) | Play missions with secret cards, a last guess of a role, and an elected pair with a pile of decrees |
| [Masquerade.Crew](../Gamelib/Simulation/Masquerade/Crew.lean) | Play a crew on a graph of rooms with work, cooldowns, witnesses and bodies |
| [Masquerade.Run](../Gamelib/Simulation/Masquerade/Run.lean) | Play whole games and report win shares, information, claims, waiting time and the worth of a role. Find mistakes in the data |
| [Masquerade.Bluff](../Gamelib/Simulation/Masquerade/Bluff.lean) | Play a bluffing game with hidden hands, claims, stops and challenges |
| [RoundTable](../Gamelib/Simulation/RoundTable.lean) | Advance simultaneous updates while retaining the previous ordered table for fallback queries |
| [ScoreRace](../Gamelib/Simulation/ScoreRace.lean) | Check points, sets and match results against a target and a required lead |
| [MarketConvergence](../Gamelib/Simulation/MarketConvergence.lean) | Certify geometric convergence of a joint affine price and balance update to a supplied fixed point |
| [StrategyPopulation](../Gamelib/Simulation/StrategyPopulation.lean) | Round cumulative strategy shares to whole players, reuse cycles and certify fixed points of the rounded model |
| [Recording.Basic](../Gamelib/Simulation/Recording/Basic.lean) | Timed inputs, state queries, indexed seeks and forks, and first failure positions |
| [ReadyCheck](../Gamelib/Simulation/ReadyCheck.lean) | Collect or withdraw votes and advance when every roster member agrees and is available |
| [ReadyCheck.Sequenced](../Gamelib/Simulation/ReadyCheck/Sequenced.lean) | Require increasing serials per player and reset them when a new round starts |
| [ReadyCheck.Delivery](../Gamelib/Simulation/ReadyCheck/Delivery.lean) | Replay a batch and prove which vote wins when packets arrive late or share a serial |
| [Recording](../Gamelib/Simulation/Recording.lean) | Read clock and input signals by tick, by range or with a forecast |
| [Dynamics](../Gamelib/Simulation/Dynamics.lean) | All system execution and replay APIs |
| [Dynamics.Basic](../Gamelib/Simulation/Dynamics/Basic.lean) | Transitions, replay, first-step decomposition, signal folds and final states |
| [Dynamics.Audit](../Gamelib/Simulation/Dynamics/Audit.lean) | Records computed from inputs, event audits and receipt histories |
| [Dynamics.Inspection](../Gamelib/Simulation/Dynamics/Inspection.lean) | Inspect the last transition of an accepted path |
| [Dynamics.Pipe](../Gamelib/Simulation/Dynamics/Pipe.lean) | Feed signals to the next system and preserve rejection |
| [Dynamics.Reachability](../Gamelib/Simulation/Dynamics/Reachability.lean) | Reachable states, invariants, induction on successful runs and [replay histories](../manual/Guide/Recordings.lean) |
| [Dynamics.Signals](../Gamelib/Simulation/Dynamics/Signals.lean) | Translate states, actions and event streams across systems |
| [Equilibrium](../Gamelib/Simulation/Equilibrium.lean) | Best-response vertices for finite two-player games and payoff checks at equilibrium |
| [Exchange](../Gamelib/Simulation/Exchange.lean) | Sequential exchanges, missing ingredients, minimum opening stock and participant submission checks |
| [Exchange.Basic](../Gamelib/Simulation/Exchange/Basic.lean) | Pay the costs of one exchange, transfer items between owners and list the missing units |
| [Exchange.Indexed](../Gamelib/Simulation/Exchange/Indexed.lean) | Debit and credit individual rows against a hash map of stock quantities |
| [Exchange.Sequence](../Gamelib/Simulation/Exchange/Sequence.lean) | Replay ordered exchanges, find the first unpaid one and calculate the opening stock. `openingShortfalls` lists missing units once per kind in first cost order |
| [Expansion](../Gamelib/Simulation/Expansion.lean) | Growth by purchases in a factory, a farm or an idle (incremental, clicker) game. It has no places, no people and no roads: income, prices that rise, build order, technology tree, upgrades, seasons and payback. Find the longest wait and offers that nobody can reach |
| [Knockout](../Gamelib/Simulation/Knockout.lean) | Choose who advances after each round with three rules for ties. Find rounds that remove nobody or everybody |
| [LagCompensation](../Gamelib/Simulation/LagCompensation.lean) | Check command sequence numbers and evaluate inputs against authoritative snapshots within a rewind limit |
| [Matchmaking](../Gamelib/Simulation/Matchmaking.lean) | Choose the closest rating within both players’ waiting-time and latency limits |
| [MetaDynamics](../Gamelib/Simulation/MetaDynamics.lean) | Track strategy frequencies as players copy opponents across rounds and balance patches |
| [Milestone](../Gamelib/Simulation/Milestone.lean) | First rewards, re-entry and loss of access at action boundaries |
| [Milestone.Tally](../Gamelib/Simulation/Milestone/Tally.lean) | Check count thresholds with missing results. Use `Milestone.tallyFor?` to reject unknown keys and repeated keys in either list. With `Milestone.tally?`, supply a count and check membership separately. |
| [Outbox](../Gamelib/Simulation/Outbox.lean) | FIFO requests, single and batch insertion by key, timeouts and acknowledgements for saved jobs |
| [Perk](../Gamelib/Simulation/Perk.lean) | Offer the upgrades of one run by chance, with families, tiers, slots and prerequisites. Find upgrades that no order of offers reaches |
| [PointMatch](../Gamelib/Simulation/PointMatch.lean) | Give points for the places of each round. Find when a match is decided, who still has a chance and who led |
| [Policy](../Gamelib/Simulation/Policy.lean) | Finite-horizon optimization and minimax with random outcomes, clear rates and balance histories |
| [Policy.Value](../Gamelib/Simulation/Policy/Value.lean) | An optional action and its rational score |
| [Reaction](../Gamelib/Simulation/Reaction.lean) | Ordered event delivery, exclusive writes and bounded cascades |
| [ReceiptBook](../Gamelib/Simulation/ReceiptBook.lean) | First accepted results by key, ordered replies, retry handling and merge conflicts |
| [Season](../Gamelib/Simulation/Season.lean) | Deadlines of online events and ranked seasons, not the seasons of a year. Play and receipt windows, first valid submissions, grace periods, incremental processing and settlement |
| [Initiative](../Gamelib/Simulation/Initiative.lean) | Order actions by phase and speed. Resolve each action with the opening and current states |
| [Session](../Gamelib/Simulation/Session.lean) | Packet order invariance, rejected turns, replay and checkpoint recovery |
| [SlotBag](../Gamelib/Simulation/SlotBag.lean) | Named slots, per-slot limits, moves, swaps and item conservation across replay |
| [SlotCraft.Basic](../Gamelib/Simulation/SlotCraft/Basic.lean) | Spend ingredients and search for a legal packing of the outputs |
| [SlotCraft.Restricted](../Gamelib/Simulation/SlotCraft/Restricted.lean) | Limit crafting to selected slots and preserve locked cells |
| [SlotCraft.Preview](../Gamelib/Simulation/SlotCraft/Preview.lean) | Distinguish invalid locked cells, missing ingredients and impossible layouts |
| [Belts](../Gamelib/Simulation/Belts.lean) | Conveyor belts, splitters, sorters, bridges, machines, stores and power with back-pressure. Find the exact steady rate of a layout, a deadlock, the bottleneck and the reason why a machine stands still. Place machines and route belts by search |
| [CardFight](../Gamelib/Simulation/CardFight.lean) | Play fights with a deck, energy, relics and enemies that announce their moves. Search each turn, find cards that feed themselves and check the tables |
| [CardDuel.Cards](../Gamelib/Simulation/CardDuel/Cards.lean) | Describe the cards of a duel as data: abilities, costs, lasting effects, recipes, arrows and scales |
| [CardDuel.Basic](../Gamelib/Simulation/CardDuel/Basic.lean) | Hold the rules and the state of a duel between two or more players with own decks, places and events. Find, list and change cards by their names. Add steps, conditions, costs and numbers of your own |
| [CardDuel.Zones](../Gamelib/Simulation/CardDuel/Zones.lean) | Work out lasting effects, prices and free places, and move cards between the zones |
| [CardDuel.Sources](../Gamelib/Simulation/CardDuel/Sources.lean) | Pay costs in colors with cards on the table, and check the colors below a unit |
| [CardDuel.Front](../Gamelib/Simulation/CardDuel/Front.lean) | Keep one unit in front. Work out strikes, weak points, ails, growth and prizes |
| [CardDuel.Ranks](../Gamelib/Simulation/CardDuel/Ranks.lean) | Decide which units can block, and share the damage of an attack with several units |
| [CardDuel.Acts](../Gamelib/Simulation/CardDuel/Acts.lean) | Work out each effect and each cost, and list the cards for a cost |
| [CardDuel.Recipes](../Gamelib/Simulation/CardDuel/Recipes.lean) | Find all sets of cards that a recipe accepts, and bring the card into play with them |
| [CardDuel.Legal](../Gamelib/Simulation/CardDuel/Legal.lean) | List the legal targets and moves of the player who must decide |
| [CardDuel.Chain](../Gamelib/Simulation/CardDuel/Chain.lean) | Go on until a player must decide: waiting effects, a chain of answers, the parts of a fight and the ends of units |
| [CardDuel.Play](../Gamelib/Simulation/CardDuel/Play.lean) | Start a duel, and play its turns by legal moves with limits for each turn |
| [CardDuel.Pilot](../Gamelib/Simulation/CardDuel/Pilot.lean) | Computer players that search their turn and see no hidden card. Test whether the order of a list changes one of their moves |
| [CardDuel.Field](../Gamelib/Simulation/CardDuel/Field.lean) | Compare decks and first players, also at tables of three or more. Measure length, comebacks and the worth of cards. Search for decks, for wins in one turn and for a place for a new card. Compare several orders of one deck list, and play single duels of a long trial |
| [CardDuel.Series](../Gamelib/Simulation/CardDuel/Series.lean) | Play matches of several duels. Change cards from a side deck between them, check these changes and search for a good one |
| [CardDuel.Design](../Gamelib/Simulation/CardDuel/Design.lean) | Hold a whole game with its decks, starting decks, new cards and seeds in one value, so that a faulty version runs through the same checks. Compare skill with cards |
| [CardDuel.Asks](../Gamelib/Simulation/CardDuel/Asks.lean) | Write questions about one duel as data, name goals for the share of duels that say yes, and keep thousands of duels and the worth of cards outside of the build |
| [CardDuel.Review](../Gamelib/Simulation/CardDuel/Review.lean) | Answer the usual questions of a card duel with your limits: legal lists, lists without an order, fair pairs, a fair start, long turns, cards against skill and moved results. Run the same checks on faulty versions |
| [CardDuel.Text](../Gamelib/Simulation/CardDuel/Text.lean) | Write the text of a card from its data. Count words and lines, find equal words with different effects and count new ideas in each lesson |
| [CardDuel.Audit](../Gamelib/Simulation/CardDuel/Audit.lean) | Find broken card tables, a limit for the moves of a turn, cards that can feed each other, and faulty states in duels by chance |
| [DeckRun](../Gamelib/Simulation/DeckRun.lean) | Play a run over a branching map with card fights, rewards, shops, rests and events. Compare players with different routes and card ratings |
| [RecipeBook](../Gamelib/Simulation/RecipeBook.lean) | Recipe ratios: how many machines a production goal needs, with by-products, loops, raw demand and power. Find items without a maker or a use |
| [RangeDuel](../Gamelib/Simulation/RangeDuel.lean) | Play battles of up to three characters with hidden action cards, a distance, skills and dice. Record the exact mean of each roll next to its result |
| [RangeDuel.Basic](../Gamelib/Simulation/RangeDuel/Basic.lean) | Cards, characters, the state, what a player can see and the exact chances of the rules. `Rules.issues` lists wrong rules and teams |
| [RangeDuel.Pilot](../Gamelib/Simulation/RangeDuel/Pilot.lean) | Computer players with simple rules. They are no model of real people |
| [RangeDuel.Play](../Gamelib/Simulation/RangeDuel/Play.lean) | The parts of a round and whole battles |
| [Bout.Basic](../Gamelib/Simulation/Bout/Basic.lean) | Rules for a 2D fighting game, a platform fighter or a duel with one button. Two fighters on one line act at the same time with frame data, hit boxes, guards, throws, projectiles, jumps, walls, meter and knockdowns. The proofs show that both sides and both directions are alike |
| [Bout.Frames](../Gamelib/Simulation/Bout/Frames.lean) | Read frame data from the engine: advantage on hit and on guard, unsafe moves, who can punish at which distance, holes in the reach, and the payoff table of a wake up or another guess |
| [Bout.Combo](../Gamelib/Simulation/Bout/Combo.lean) | Find the strongest combo and an endless combo (infinite) of a fighting game. Check cancels, links, damage scaling, stun decay and the spare ticks for each input |
| [Bout.Pilot](../Gamelib/Simulation/Bout/Pilot.lean) | A computer player for a fighting game with reaction time, mistakes, punishes and combos. Use it with `Lab.Arena` for win rates, matchups and players with one idea |
| [Rating](../Gamelib/Simulation/Rating.lean) | Skill rating of a ladder (Elo): the change after a match, the matches that a new player needs until the rating fits, and a season with many players |
| [Racing.Vehicle](../Gamelib/Simulation/Racing/Vehicle.lean) | Move a kart, a car, a boat or a bike as a point with a direction and a speed, with grip, slides, boosts, slopes, jumps and rails. Formulas give speed, stopping way, turn and jump |
| [Racing.Driver](../Gamelib/Simulation/Racing/Driver.lean) | Find a fast line and a plan of the speed for a road. Drive it with drivers of different skill and read the times |
| [Racing.Course](../Gamelib/Simulation/Racing/Course.lean) | Build a closed course with shortcuts. Measure the price of a shortcut and compare courses. Compare places across the start line |
| [Racing.Race](../Gamelib/Simulation/Racing/Race.lean) | Race many vehicles with items, traps, collisions and help at the back. Compare drivers, vehicles and rules on the same seeds |
| [Racing.Sight](../Gamelib/Simulation/Racing/Sight.lean) | Turn a course into solids. Measure the warning before each corner and search for a way out through a hole in the rail |
| [ClockDuel](../Gamelib/Simulation/ClockDuel.lean) | Play battles of two decks with levels, colors, a clock and climax cards that cancel damage. An attacker can choose half the points that no card stops. Record the exact chance of each attack next to its result |
| [ClockDuel.Basic](../Gamelib/Simulation/ClockDuel/Basic.lean) | Cards, decks, the state and what a player can see. `Rules.issues` lists wrong cards and decks |
| [ClockDuel.Pilot](../Gamelib/Simulation/ClockDuel/Pilot.lean) | Computer players with simple rules that see only their own `View` |
| [ClockDuel.Play](../Gamelib/Simulation/ClockDuel/Play.lean) | The parts of a turn and whole battles |
| [Showdown](../Gamelib/Simulation/Showdown.lean) | Solve rounds in which both players choose at the same time. Each answer has a proved lower and upper limit |
| [Combat](../Gamelib/Simulation/Combat.lean) | Resolve attack phases (startup, active ticks and recovery), legal cancellations and first contact per target. For stun, guards and two fighters, use `Bout.Basic` |
| [Combat.Feedback](../Gamelib/Simulation/Combat/Feedback.lean) | Update the HUD and schedule channel-specific cues with distinct causes across attacks |
| [Combat.Sequence](../Gamelib/Simulation/Combat/Sequence.lean) | Apply overlapping hits to shared HUD state in chronological order and schedule their cues |
| [Prediction.Buffer](../Gamelib/Simulation/Prediction/Buffer.lean) | Append inputs between confirmations and inspect the forecast state without copying the pending log on each tick |
| [Prediction.Confirm](../Gamelib/Simulation/Prediction/Confirm.lean) | Advance an exclusive confirmed boundary and return only newly confirmed events |
| [Prediction.Extend](../Gamelib/Simulation/Prediction/Extend.lean) | Append provisional inputs from the forecast and report absolute rejection ticks |
| [Prediction.Journal](../Gamelib/Simulation/Prediction/Journal.lean) | Keep confirmed inputs and signals across frequent acknowledgements and export a chronological replay |
| [Prediction.Live](../Gamelib/Simulation/Prediction/Live.lean) | Use pending inputs and signals without retaining a confirmed log |
| [Prediction.Live.Basic](../Gamelib/Simulation/Prediction/Live/Basic.lean) | Resume from a supplied checkpoint or discard the confirmed part of a prediction |
| [Prediction.Live.Confirm](../Gamelib/Simulation/Prediction/Live/Confirm.lean) | Release new events and drop the corresponding inputs and signals |
| [Prediction.Live.Update](../Gamelib/Simulation/Prediction/Live/Update.lean) | Append or correct pending inputs and report failures at absolute ticks |
| [Prediction.Recovery](../Gamelib/Simulation/Prediction/Recovery.lean) | Find missing ticks and prove replay convergence. Reconcile a server batch after a reconnect |
| [Prediction.Stream](../Gamelib/Simulation/Prediction/Stream.lean) | Prove that splitting confirmations or appending future inputs first preserves event delivery |
| [Prediction](../Gamelib/Simulation/Prediction.lean) | Apply one correction or a batch of edits and replay once from the confirmed checkpoint |
| [SlotCraft](../Gamelib/Simulation/SlotCraft.lean) | Exact search for legal layouts after crafting, with protected cells and failure diagnostics |
| [StackBag](../Gamelib/Simulation/StackBag.lean) | Slot allocation, per-kind stack limits and capacity after crafting |
| [StackBag.Batch](../Gamelib/Simulation/StackBag/Batch.lean) | Process ordered pickup offers with one report per offer |
| [StackBag.Pickup](../Gamelib/Simulation/StackBag/Pickup.lean) | Capacity for one kind, partial pickups and updated inventory rows |
| [StepCheck](../Gamelib/Simulation/StepCheck.lean) | Compare expected responses in sequence. Continue after an expected rejection |
| [StateAudit](../Gamelib/Simulation/StateAudit.lean) | Report the first invalid state or rejected input along a replay, including the initial state |
| [Standing](../Gamelib/Simulation/Standing.lean) | Relationship axes, per-scene limits, cause history and change reports |
| [StandingIndex](../Gamelib/Simulation/StandingIndex.lean) | All indexed relationship operations and proofs |
| [StandingIndex.Basic](../Gamelib/Simulation/StandingIndex/Basic.lean) | Update relationships by key and rebuild the index from a scene log |
| [StandingIndex.Save](../Gamelib/Simulation/StandingIndex/Save.lean) | Save rows, sort checkpoints, validate entries with `load?` and resume replay |
| [StandingIndex.Checked](../Gamelib/Simulation/StandingIndex/Checked.lean) | Load hashable cause histories and report the first invalid row with `loadChecked` |
| [StockAttempt](../Gamelib/Simulation/StockAttempt.lean) | Success probabilities, minimum opening stock and grants with fixed refunds, final balances and ticket replay with outcome-specific payouts |
| [Strategy](../Gamelib/Simulation/Strategy.lean) | Nash checks, pure equilibria, interior mixtures and private observations |
| [Prediction.Snapshot](../Gamelib/Simulation/Prediction/Snapshot.lean) | Replace a lost prefix with an authoritative state and replay later provisional inputs. Earlier signals are discarded |
| [StreamRecovery](../Gamelib/Simulation/StreamRecovery.lean) | Reject future packets, retire missing serials after a timeout and filter retries after reconnect |
| [Submission](../Gamelib/Simulation/Submission.lean) | Validate simultaneous orders and collect one choice per participant in roster order |
| [TeamRoster](../Gamelib/Simulation/TeamRoster.lean) | Check a single party or exact sizes or seat limits by team. Sum scores in team order. |
| [TileMatch](../Gamelib/Simulation/TileMatch.lean) | Import all `TileMatch` modules |
| [TileMatch.Act](../Gamelib/Simulation/TileMatch/Act.lean) | List the acts of a player and play one to its end: swap, tap, draw or drop. Make start boards and shuffles |
| [TileMatch.Basic](../Gamelib/Simulation/TileMatch/Basic.lean) | Describe levels, powers, pairs of powers, blockers and goals, and find the matches on a board |
| [TileMatch.Cascade](../Gamelib/Simulation/TileMatch/Cascade.lean) | Clear matches, make powers and let the tiles fall until the board is calm |
| [TileMatch.Fall](../Gamelib/Simulation/TileMatch/Fall.lean) | List the motions of falling tiles. A theorem counts each kind of tile |
| [TileMatch.Play](../Gamelib/Simulation/TileMatch/Play.lean) | Play levels with simple players. Find mistakes in a level, goals out of reach, the worth of powers and boosters, and a list of moves that wins |
| [Undo](../Gamelib/Simulation/Undo.lean) | Limit saved edits, undo and redo changes, and discard a branch after a new edit |
| [Workflow](../Gamelib/Simulation/Workflow.lean) | Route selection, retry limits, atomic batches and effects on part of the state |
| [BlockWorld](../Gamelib/Simulation/BlockWorld.lean) | BlockWorld: a world of blocks to dig, build and survive in Use this module for a game in which the player digs blocks, makes tools from them, builds, and lives through nights with creatures |
| [BlockWorld.Basic](../Gamelib/Simulation/BlockWorld/Basic.lean) | The data of a game in which the player digs, places and survives: blocks, items, recipes, creatures, the land and the rules. A designer writes lists with names. `BlockWorld.game` turns the names into numbers |
| [BlockWorld.Check](../Gamelib/Simulation/BlockWorld/Check.lean) | Checks of a world of blocks without a game: names that do not exist, things without a use or a source, ores behind a layer that no tool passes, tools that never pay, goods for nothing, and seeds that cannot be won |
| [BlockWorld.Grid](../Gamelib/Simulation/BlockWorld/Grid.lean) | The ground of a world of blocks: a box of cells with one kind of block in each one, the strength of fluids, and light from the sky and from lamps. A cell is a number: `x + wide*(y + deep*z)`, with `z` upward |
| [BlockWorld.Pilot](../Gamelib/Simulation/BlockWorld/Pilot.lean) | Computer players for a world of blocks. A player has a list of goals and finds the steps by itself: which recipe makes a thing, which tool a block needs, where a station stands and where to look for ore |
| [BlockWorld.Route](../Gamelib/Simulation/BlockWorld/Route.lean) | The cheapest way of the player through a world of blocks, with walking, steps, jumps, falls, digging and stairs of own blocks. Costs are ticks |
| [BlockWorld.Run](../Gamelib/Simulation/BlockWorld/Run.lean) | Whole games of computer players in worlds of blocks, and what they show: how often and when a player wins, what hurt, what the player dug and made, and whether the books agree. `World.faults` compares each state with the first one |
| [BlockWorld.Terrain](../Gamelib/Simulation/BlockWorld/Terrain.lean) | Make a world of blocks from a seed: hills, layers, tunnels, hollows with fluid, lumps of ore, and plants on the ground and in caves. The same seed always gives the same world |
| [BlockWorld.Tick](../Gamelib/Simulation/BlockWorld/Tick.lean) | One tick of a world of blocks: the order of the player, falling bodies and blocks, fluids, creatures, plants that grow, hunger and the look around. An order that the rules do not allow changes nothing and counts in `Book.refused` |
| [Contraption](../Gamelib/Simulation/Contraption.lean) | Games in which the player builds a machine from parts and starts it: carts, gliders, rockets, throwing arms. The machine works, breaks or flies away |
| [Contraption.Basic](../Gamelib/Simulation/Contraption/Basic.lean) | The data of a game in which the player builds a machine: kinds of parts, a build on a grid of square cells, a plan of commands, a world and a mission. All lengths are meters, masses kilograms, times seconds and forces newtons |
| [Contraption.Body](../Gamelib/Simulation/Contraption/Body.lean) | Turn a build into rigid bodies. All parts that hang together by fixed joints are one body, so a stiff machine costs one body and not one for each part. The forces inside of a body come from a table |
| [Contraption.Check](../Gamelib/Simulation/Contraption/Check.lean) | Find mistakes in the parts, in a mission and in a build before any machine starts |
| [Contraption.Players](../Gamelib/Simulation/Contraption/Players.lean) | Computer builders and questions about the missions of a game. A builder starts from a draft, changes it, starts the machine and keeps what comes nearer to the goal, as a person does |
| [Contraption.Run](../Gamelib/Simulation/Contraption/Run.lean) | Start a machine, give it the orders of its plan and judge the mission |
| [Contraption.Tick](../Gamelib/Simulation/Contraption/Tick.lean) | One tick of a machine: forces of the air, engines and motors, then the contacts and the moving joints together, then the load in each fixed joint |
| [Dominion](../Gamelib/Simulation/Dominion.lean) | Dominion: turn-based strategy with towns, research, treaties, wars and ruling houses Use this module for a game in which some powers share a map of hexagons, found towns, study technologies, make treaties, fight and hand the rule from parent to child |
| [Dominion.Audit](../Gamelib/Simulation/Dominion/Audit.lean) | Checks of a `Dominion`: mistakes in the data, samples of many games, and the usual faults of the genre |
| [Dominion.Basic](../Gamelib/Simulation/Dominion/Basic.lean) | The data and the state of a turn-based strategy game with towns, armies, research, treaties and ruling houses. `Dominion.lean` has the introduction and the limits |
| [Dominion.Land](../Gamelib/Simulation/Dominion/Land.lean) | Random maps for `Dominion`: land and water from two smooth fields of chance, rivers from the hills to the sea, starts far from each other, and finds. A map with unequal starts is never returned |
| [Dominion.Minds](../Gamelib/Simulation/Dominion/Minds.lean) | Computer players for `Dominion`. A `Plan` tells what a power wants: gains, towns, an army, wars, treaties and an order of technologies. A `Skill` tells how well it plays |
| [Dominion.Play](../Gamelib/Simulation/Dominion/Play.lean) | Orders, turns, the end of a game and what a player sees in `Dominion` |
| [Dominion.Rules](../Gamelib/Simulation/Dominion/Rules.lean) | The parts of a turn of `Dominion`: sight, ways and supply, fights, towns, wars and treaties, and the ruling house |

#### Simulation imports

For the limits of whole games, see [game simulations](#game-simulations).

**Scores, teams and votes**

| You need | Import |
|---|---|
| A bounded edit history | `Gamelib.Simulation.Undo` |
| Scores of two sides | `Gamelib.Simulation.ScoreRace` |
| Rosters, parties and substitutes | `Gamelib.Simulation.TeamRoster` |
| Choices of a round within a time span | `Gamelib.Simulation.Submission` |
| Votes where the last accepted one wins | `Gamelib.Simulation.ReadyCheck` |
| Delayed votes with serials | `Gamelib.Simulation.ReadyCheck.Sequenced` |
| The replay of a batch of votes | `Gamelib.Simulation.ReadyCheck.Delivery` |
| Updates of relationships | `Gamelib.Simulation.StandingIndex.Basic` |
| Checkpoints of relationships | `Gamelib.Simulation.StandingIndex.Save` |
| Relationship histories with diagnostics | `Gamelib.Simulation.StandingIndex.Checked` |
| All relationship indexes | `Gamelib.Simulation.StandingIndex` |

**Clocks and systems**

| You need | Import |
|---|---|
| All operations on systems | `Gamelib.Simulation.Dynamics` |
| Two systems in a row | `Gamelib.Simulation.Dynamics.Pipe` |
| The projection of signals | `Gamelib.Simulation.Dynamics.Signals` |
| Replay diagnostics | `Gamelib.Simulation.Dynamics.Audit` |
| Clocks without a recording | `Gamelib.Simulation.Clock` |
| Recorded inputs, queries of states and branches | `Gamelib.Simulation.Recording.Basic` |
| `signalsAt`, `signalReader`, `Forecast`, `sparseReader` | `Gamelib.Simulation.Recording` |
| Built-in forecasts | `Gamelib.Simulation.ClockCues` |

**Attempts and policies**

| You need | Import |
|---|---|
| All success and resource queries | `Gamelib.Simulation.AttemptMenu` |
| One decision | `Gamelib.Simulation.AttemptMenu.Basic` |
| `solve`, `solveMany`, `reaches` | `Gamelib.Simulation.AttemptMenu.Cache` |
| `minimumBudget` | `Gamelib.Simulation.AttemptMenu.Budget` |
| `resourceFrontier` | `Gamelib.Simulation.AttemptMenu.Frontier` |
| `startWith?` | `Gamelib.Simulation.AttemptMenu.Actions` |
| The least mean spending at equal success | `Gamelib.Simulation.AttemptEfficiency` |
| `PolicyValue` | `Gamelib.Simulation.Policy.Value` |
| `Process.optimize`, `System.balances`, `difficultyViolations` | `Gamelib.Simulation.Policy` |

#### Exchanges of items

Use `Gamelib.Simulation.Exchange.Basic` for one inventory transaction, `Gamelib.Simulation.Exchange.Sequence` for ordered transactions and `Gamelib.Simulation.Submission` for simultaneous orders. `Gamelib.Simulation.Exchange` imports them. `Session` imports only `Submission`. The bag uses `Exchange.Basic`. The stock attempt, ledger inventory and production modules use `Exchange.Sequence`.

After a successful `Exchange.transfer`, `Exchange.transfer_total` proves that the sum of both endpoint counts stays constant. For a transfer to the same owner, each sum counts that owner twice. Use `Exchange.transfer_other` to check an owner and item pair that differs from both endpoints.

Use `Exchange.transferVia sender recipient stops item quantity` for a shipment through intermediate owners. An empty list gives one direct transfer. Repeated owners stay in the list. Each stop forwards the full amount. Under these conditions, `Exchange.run_transferVia` proves that the final balance and funding requirement match a direct transfer.

`Exchange.canPay costs stock` tests the combined debit for each kind before crediting outputs. It requires only decidable equality. With n rows and d distinct cost kinds, the check takes at most O(n × d) equality tests. The compiled `Exchange.amount` sums matching entries without constructing intermediate lists.

Use `Exchange.runChecked stock steps` for the first unpaid index or the final stock. The compiled checker, `affordablePrefix` and `FirstHit.replayStock` keep one balance per changed resource and look up untouched resources in the opening stock. They move each updated balance to the front of the list. Searches can take time proportional to the number of distinct resources. `Exchange.run` stores earlier exchanges and folds over them when a resource is queried. This avoids computing balances for unused outputs. Repeated charges for the same resource can take quadratic time with `run`. `runChecked_eq` relates both results to `affordablePrefix`.

Use `Gamelib.Simulation.Exchange.Indexed` for a custom loop with hashable keys. To retain the updated balances between calls, start with an empty `Exchange.Balances` map and call `settleInto`. Pass the same opening stock to every call and to `readStock`. A missing key falls back to the opening stock. A shortfall returns `none` without exposing partially paid balances.

Compiled `Exchange.runChecked` performs one lookup and at most one insertion per row, using one map across the sequence. It needs hashable keys. Hash collisions can increase the cost of each operation. `Exchange.run` needs equality alone and returns no failure index.

### Space modules

| Module | Features |
|---|---|
| [FlatGround](../Gamelib/Space/FlatGround.lean) | A flat ground with walls for games seen from above: whole-number directions and lengths, room for a disk, lines of sight, steps along walls, and a grid of bodies with pushes between neighbors. `Horde` uses it |
| [FlatGround.Cells](../Gamelib/Space/FlatGround/Cells.lean) | Ways on open and closed cells for many bodies on a large ground, with diagonal steps and one map of distances for each goal, and pushes that take a crowd apart. `Warfront` uses it |
| [FlatGround.Ways](../Gamelib/Space/FlatGround/Ways.lean) | Ways around walls for bodies with a radius: a map of squares, a flood from the goals, the next place of a walk and floods for moving goals |
| [AreaMap](../Gamelib/Space/AreaMap.lean) | Connect rooms, courses or regions with locks, items and events. Find a complete route and moves that leave the player stuck. State a condition such as two of three clues, a conclusion without a place and the end of the game |
| [AreaMap.Crew](../Gamelib/Space/AreaMap/Crew.lean) | Connect places for several players who hold doors for each other or act together. Search all orders of moves exactly, for a solution, for fewer players and for dead ends |
| [AreaMap.Hint](../Gamelib/Space/AreaMap/Hint.lean) | Tell a stuck player the next useful step that is open now and keeps the goal in reach. Remove a clue or a key and ask what its loss does |
| [AreaMap.Roam](../Gamelib/Space/AreaMap/Roam.lean) | Decide goals and dead ends of a map with many free things, such as clues or collectibles, without a search through every order of pickups |
| [AreaMap.Roam.Tour](../Gamelib/Space/AreaMap/Roam/Tour.lean) | Hold the search behind `AreaMap.Roam` without its proofs |
| [AreaMap.Vital](../Gamelib/Space/AreaMap/Vital.lean) | Add health, damage and cures to an area map. Find moves that leave the player alive but unable to finish |
| [Ascent](../Gamelib/Space/Ascent.lean) | Prove the greatest height that jumps, climbs with stamina and winds can reach |
| [Basic](../Gamelib/Space/Basic.lean) | Rectangle subtraction, grid points, region selection and alignment |
| [Crossing.Basic](../Gamelib/Space/Crossing/Basic.lean) | Locate the exact fraction of a forward crossing and count a shared endpoint once |
| [Crossing.Gate](../Gamelib/Space/Crossing/Gate.lean) | Test oriented two-dimensional checkpoint segments with both endpoints included |
| [Crossing.Leg](../Gamelib/Space/Crossing/Leg.lean) | Compute absolute gate crossing times between two position samples |
| [Crossing.Path](../Gamelib/Space/Crossing/Path.lean) | Check sample times and collect gate crossings along a piecewise linear path |
| [Crossing](../Gamelib/Space/Crossing.lean) | Order triggers by crossing fraction and priority, preserving ties before a strict cutoff |
| [Itinerary](../Gamelib/Space/Itinerary.lean) | Verify every combination of listed routes by checking each branch to its shared exit |
| [Road](../Gamelib/Space/Road.lean) | Lay roads, rails and walking ways from straight pieces and arcs with height, bank and width. Ask for places, near points, travel times, crossings and solids |
| [Sectors](../Gamelib/Space/Sectors.lean) | Build a level from rooms with any outline, floor and ceiling, seen from above. Add doors, lifts, windows, water, ropes, decks for upper floors and thin panels. Find gaps, overlaps, narrow openings and things in walls. Ask what an eye sees, who hears a shot and how long a way is |
| [Sectors.Site](../Gamelib/Space/Sectors/Site.lean) | Prepare a level of `Sectors` for many steps: walls as floats, standing places, the steps, jumps and ropes between them, also on decks and in water, views, noise and the cheapest ways. `route` finds the way to one goal on a large level. `spread` gives the costs of all ways and can end at the nearest one of several places, see `aims`. `Table` holds the costs and takes memory only for the parts that a search reaches |
| [Sectors.Fight](../Gamelib/Space/Sectors/Fight.lean) | Let a computer player fight through a level of `Sectors` tick by tick with your guns, powers, effects, enemies, items and doors. Read the result, the damage from each enemy and in each room, the shots and hits, the supplies and the place. `playSaved` repeats from saved moments. `playCrew` plays with several heroes, together, against each other or in teams |
| [Sectors.Fight.Parts](../Gamelib/Space/Sectors/Fight/Parts.lean) | Describe the parts of such a fight: effects, layers such as an armor or a shield, attacks, guns with or without a magazine, powers with a cooldown, items, enemies, triggers, the skill of a computer player, the rules for several heroes, teams and squads, their goals and the reports |
| [Sectors.Fight.Bodies](../Gamelib/Space/Sectors/Fight/Bodies.lean) | Hold the state of a fight. Give damage, effects, blasts and balls to enemies and heroes, and let the enemies choose, chase and attack a hero |
| [Sectors.Fight.Goals](../Gamelib/Space/Sectors/Fight/Goals.lean) | Hold zones, a cart, flags, the ring, the help on the floor, the calls for dead friends and the plane. Tell each computer player where its team needs it |
| [Sectors.Fight.Check](../Gamelib/Space/Sectors/Fight/Check.lean) | Find mistakes in the rules of a match: lists with the wrong length, heroes without a gun, starts and goals in walls, teams without a start or a way, items that nobody can carry, a boat on land, a turret without a gun, heroes that swim slower in a current than the site assumes, a crate that cannot carry, and jumps, cars or planes on a stage that is not prepared for them |
| [Sectors.Fight.Arms](../Gamelib/Space/Sectors/Fight/Arms.lean) | Let a computer player look, choose a target and a gun, avoid shots, keep out of the line of friends and shoot |
| [Sectors.Fight.Routes](../Gamelib/Space/Sectors/Fight/Routes.lean) | Plan the way of a computer player to items, goals, things to ride and the places of rivals |
| [Sectors.Fight.Powers](../Gamelib/Space/Sectors/Fight/Powers.lean) | Use powers and items in their moments, reload, and bend down behind low walls. `fits` allows a power if all of its acts are possible and at least one of them helps now, for example a heal at a wound |
| [Sectors.Fight.Motion](../Gamelib/Space/Sectors/Fight/Motion.lean) | Walk, jump, fly and swim, and drift in a current |
| [Sectors.Fight.Rides](../Gamelib/Space/Sectors/Fight/Rides.lean) | Drive a thing on roads or water, shoot from it and leave it |
| [Sectors.Fight.Heroes](../Gamelib/Space/Sectors/Fight/Heroes.lean) | Lead a hero through one tick with all of these parts, and wait for friends, climb and dive. `passesBy` lets a hero with a far goal go on past a far rival |
| [Tiles](../Gamelib/Space/Tiles.lean) | Build a world from maps with square steps, gates, ledges, ice, belts and doors. Search what a hero reaches, places without a way back, sight lines, persons in motion and boulders |
| [Blockout.Basic](../Gamelib/Space/Blockout/Basic.lean) | Build a level from solids that turn, swing, follow a path, tilt under players or roll by their weight. Add items, doors with keys, doors with plates, clouds, vines, water, breaking solids, conveyors, warps, portals, flight and animals to ride. Move a player with a real size |
| [Blockout.Bodies](../Gamelib/Space/Blockout/Bodies.lean) | Move free, hinged and pressed solids by one tick |
| [Blockout.Brawl](../Gamelib/Space/Blockout/Brawl.lean) | Fight waves of enemies in a room with announced attacks, dashes with safe time, pits, pushes, traps and curses. Find attacks that nobody can leave and enemies without a way |
| [Blockout.Brawl.Ground](../Gamelib/Space/Blockout/Brawl/Ground.lean) | Read the floor, the pits, the shortest ways and the lines of sight of a room from its solids |
| [Blockout.Brawl.Rules](../Gamelib/Space/Blockout/Brawl/Rules.lean) | Describe attacks, curses, enemies, waves, traps and the result of a fight |
| [Blockout.Contact](../Gamelib/Space/Blockout/Contact.lean) | Place solids at a time. Find contacts, lines of sight, floors and portals |
| [Blockout.Crew](../Gamelib/Space/Blockout/Crew.lean) | Let several players share one level. They stand on each other, push together, hold plates and use own powers that stop, show or hide a solid |
| [Blockout.Crew.Bound](../Gamelib/Space/Blockout/Crew/Bound.lean) | Prove on a finite map that a smaller crew never finishes. Answer impossible, possible with a play, or undecided |
| [Blockout.Crew.Bound.Chart](../Gamelib/Space/Blockout/Crew/Bound/Chart.lean) | Turn a level into the finite map behind `Crew.bound` |
| [Blockout.Crew.Bound.Ground](../Gamelib/Space/Blockout/Crew/Bound/Ground.lean) | Find the ground of each part and the flights between two grounds |
| [Blockout.Crew.Bound.Model](../Gamelib/Space/Blockout/Crew/Bound/Model.lean) | Hold the parts, grounds and cells of this map, with two theorems about flights and strips |
| [Blockout.Crew.Bound.Site](../Gamelib/Space/Blockout/Crew/Bound/Site.lean) | Cut a level into cells and rooms with doors and presses as borders |
| [Blockout.Crew.Compare](../Gamelib/Space/Blockout/Crew/Compare.lean) | Compare the exact map of a crew with the walks that the physics allows |
| [Blockout.Crew.Search](../Gamelib/Space/Blockout/Crew/Search.lean) | Follow a plan of walks and powers, or search all orders of walks between named places. List players and powers that the crew can spare, and states without a found way to the finish |
| [Blockout.Crew.Timing](../Gamelib/Space/Blockout/Crew/Timing.lean) | Replay a solution with all players at the same time. Measure the acts and the waits of each player, how late each walk can begin, and how far repeated runs move a heavy solid |
| [Blockout.Fight](../Gamelib/Space/Blockout/Fight.lean) | Let enemies patrol, chase around walls and fight at real distances, with combos, healing, partners and hiding places. Find how many attacks the player must dodge |
| [Blockout.Limits](../Gamelib/Space/Blockout/Limits.lean) | Compute the limits of a level. Prove that no input leads past a gap, a wall or a storm, and compare the limits with random runs |
| [Blockout.Plan](../Gamelib/Space/Blockout/Plan.lean) | Build a house from rooms and doors in meters. The same data gives walls, shut doors and the links of an area map. Add windows for sight without a way. Test with a walker which rooms are open |
| [Blockout.Play](../Gamelib/Space/Blockout/Play.lean) | Search, replay and time a run, and test checkpoints. Let many players race, survive, carry items or push a ball for a team |
| [Blockout.Player](../Gamelib/Space/Blockout/Player.lean) | Move a player by one tick on solids, ice, belts, vines and in water |
| [Blockout.Rig](../Gamelib/Space/Blockout/Rig.lean) | Join free solids with balls, hinges, slides, ropes and pulleys. Move a soft body that grips with two hands of limited strength |
| [Blockout.Rig.Act](../Gamelib/Space/Blockout/Rig/Act.lean) | Write the planned way as acts of the body and the hands. Replay it, and count how often clumsy players succeed |
| [Blockout.Rig.Explore](../Gamelib/Space/Blockout/Rig/Explore.lean) | Search for other ways, with one hand or without a pull. Test each place of a shaft for a way out, and find out whether a thing can leave its zone |
| [Blockout.Rig.Model](../Gamelib/Space/Blockout/Rig/Model.lean) | Describe joints, the soft body, its hands and the state of a level with joints |
| [Blockout.Rig.Power](../Gamelib/Space/Blockout/Rig/Power.lean) | Measure the highest ledge, the widest gap and the heaviest thing to push, lift or tip |
| [Blockout.Rig.Solver](../Gamelib/Space/Blockout/Rig/Solver.lean) | Build the rows of the solver for contacts, joints and muscles |
| [Blockout.Rumble](../Gamelib/Space/Blockout/Rumble.lean) | Let everybody fight everybody, or teams, on moving solids. Hit, knock out, grab, carry and throw bodies with mass. Use weapons, storms, wind and items |
| [Blockout.Rumble.Contest](../Gamelib/Space/Blockout/Rumble/Contest.lean) | Play matches of several brawls with random arenas and starts. Give the order of the places, and test whether a player who hides wins too often |
| [Blockout.Rumble.Review](../Gamelib/Space/Blockout/Rumble/Review.lean) | Read places, waits, chains of knockouts, ways to leave and the worth of weapons. Find rounds without an end before the first run |
| [Blockout.Rumble.Rules](../Gamelib/Space/Blockout/Rumble/Rules.lean) | Describe fighters, blows, weapons, storms, wind and goals, and compute pushes and sleep without a round |
| [Blockout.Scout](../Gamelib/Space/Blockout/Scout.lean) | Walk through the rooms of a plan: walk times, views from room to room, and things that a player cannot see or sees too small |
| [Blockout.Shape](../Gamelib/Space/Blockout/Shape.lean) | Boxes, cylinders, capsules, balls and curved ground at any angle |
| [Blockout.Skirmish](../Gamelib/Space/Blockout/Skirmish.lean) | Compare the arrival times of two teams, find their first contact and play rounds with guns, smokes and a charge. Search for places of the defenders that hold against all listed plans |
| [Blockout.Solid](../Gamelib/Space/Blockout/Solid.lean) | Describe solids, players, levels and worlds, and list the issues of a level |
| [Blockout.Trek](../Gamelib/Space/Blockout/Trek.lean) | Climb, glide, swim and ride the wind over curved land with stamina. Search for journeys, test sightlines and find when a guard sees the player. `Scene.clear` tests the line of sight between two points of any map of solids |
| [Blockout.Workplace](../Gamelib/Space/Blockout/Workplace.lean) | Read the floor, the ways and the stations of a workshop from solids in meters, with moving counters, rafts and floors that vanish |
| [Viewpoint](../Gamelib/Space/Viewpoint.lean) | Place a camera in a 3D space. Check what is in the picture, how large it is and what a wall hides. Follow a target, find cuts over the line between two speakers and measure the turn of the camera |
| [CameraRoute](../Gamelib/Space/CameraRoute.lean) | Selected shots, full grids and shortest camera paths with pan, zoom and visibility constraints |
| [CameraRoute.Check](../Gamelib/Space/CameraRoute/Check.lean) | Check a single camera leg or an authored path against motion limits and occlusion |
| [CameraShake](../Gamelib/Space/CameraShake.lean) | First visibility failure over a shake schedule and player settings that disable or restore motion |
| [CameraShake.Audit](../Gamelib/Space/CameraShake/Audit.lean) | Find the first tick when a scheduled displacement breaks visibility |
| [CameraShake.Offsets](../Gamelib/Space/CameraShake/Offsets.lean) | Signed screen offsets, fixed layers, peak displacement and first radius violation |
| [CameraShake.Settings](../Gamelib/Space/CameraShake/Settings.lean) | Disable and restore scheduled shake at absolute ticks |
| [CameraShake.Visibility](../Gamelib/Space/CameraShake/Visibility.lean) | Check one displacement against subject windows and fixed panels or list every issue |
| [ShakeTransition](../Gamelib/Space/ShakeTransition.lean) | Panel overlaps, subject windows and map coverage during camera moves with shake. `Crossing` and `Breach` extend `HoldSpan` |
| [ShakeReview](../Gamelib/Space/ShakeReview.lean) | Check a move with `checkMove` or collect movement, endpoint and visibility errors with `review` |
| [ShakeReview.Basic](../Gamelib/Space/ShakeReview/Basic.lean) | Check an authored move with and without shake, including both endpoints |
| [ShakeReview.Settings](../Gamelib/Space/ShakeReview/Settings.lean) | Check a camera move across every schedule of immediate shake toggles |
| [Clearance](../Gamelib/Space/Clearance.lean) | Search for a rectangle that avoids blockers or passes a point test |
| [Climb](../Gamelib/Space/Climb.lean) | Describe a branching map by floors. Find dead ends and crossed links, bound the rooms on every route, count real choices and draw maps from rules |
| [Clearance.Free](../Gamelib/Space/Clearance/Free.lean) | Find a free rectangle using blocker edges |
| [Clearance.Patch](../Gamelib/Space/Clearance/Patch.lean) | Scan for a fixed-size rectangle whose pixels pass a test |
| [Clearance.Largest](../Gamelib/Space/Clearance/Largest.lean) | Maximize patch scale with a point test or a custom fixed-size finder |
| [Clearance.LargestSpace](../Gamelib/Space/Clearance/LargestSpace.lean) | Maximize free space at a fixed aspect ratio using blocker edges |
| [Clearance.Region](../Gamelib/Space/Clearance/Region.lean) | Sample region boundaries, report the first failing pixel and search for patches |
| [Deposits](../Gamelib/Space/Deposits.lean) | Random maps from a seed with ore, trees or wells. Each map has its starter resources near the start |
| [Envelope](../Gamelib/Space/Envelope.lean) | Limit the speed, the jumps and the gravity of a movement. Prove that no movement within the limits reaches a goal |
| [Framing](../Gamelib/Space/Framing.lean) | Fixed-size camera placement, projection and conflicting screen windows |
| [Board](../Gamelib/Space/Board.lean) | Movement range on square, eight-way and hex boards with terrain costs, blocked cells and the way back. Lines of sight, cover by side and flanks, a threat map, chokepoints and ground without cover. Prove that a movement range is exact |
| [Board.Solids](../Gamelib/Space/Board/Solids.lean) | Read the open cells, terrain costs, cover and lines of sight of a board from solids in meters |
| [Hex](../Gamelib/Space/Hex.lean) | Measure distance in steps on an open hex grid. Use `Hex.network` to restrict both ends of each step. Check the start separately if a blocked tile must also exclude a zero-step path. |
| [Placement](../Gamelib/Space/Placement.lean) | Put buildings, machines or furniture on a grid: overlap, turned parts, ports, free cells in front of a part, reach of the player, cover of sprinklers or poles, room for all parts and shortest ways for belts and pipes |
| [PixelPath](../Gamelib/Space/PixelPath.lean) | Strictly timed pixel keys, endpoint holds and sparse updates across turns |
| [PixelSlide](../Gamelib/Space/PixelSlide.lean) | Integer positions and sparse absolute-time updates along a straight path |
| [Interpolation](../Gamelib/Space/Interpolation.lean) | Exact overlap intervals for moving and resizing screen rectangles |
| [Interpolation.Camera](../Gamelib/Space/Interpolation/Camera.lean) | Project edges between camera shots, check endpoint placements and report HUD obstructions |
| [Interpolation.Collisions](../Gamelib/Space/Interpolation/Collisions.lean) | Check half-open animation bookings and report colliding pairs in input order |
| [Interpolation.Geometry](../Gamelib/Space/Interpolation/Geometry.lean) | Sample moving rectangles and solve positive-area overlap for normalized times strictly between 0 and 1 |
| [Interpolation.Timed](../Gamelib/Space/Interpolation/Timed.lean) | Compare two animations on independent clocks and return the open overlap interval in ticks |
| [Navigation](../Gamelib/Space/Navigation.lean) | Select the nearest audible signal, check memory expiry and unlock conditions, and convert transitions to a network |
| [Network](../Gamelib/Space/Network.lean) | Finite paths, bounded searches with lists or hash sets and search completeness on closed networks |
| [Network.Cost](../Gamelib/Space/Network/Cost.lean) | Update state along a directed route, sum edge costs or select the first cheapest valid candidate |
| [Occlusion](../Gamelib/Space/Occlusion.lean) | Frame targets around overlays or hide the fewest panels needed to clear the view |
| [Passage](../Gamelib/Space/Passage.lean) | Shortest routes for rectangular footprints with clearance checks along each move |
| [Passage.Basic](../Gamelib/Space/Passage/Basic.lean) | Check clearance and replay a supplied sequence of rectangular grid moves |
| [Passage.Dash](../Gamelib/Space/Passage/Dash.lean) | Longest clear part of a grid move for a rectangular footprint |
| [Passage.Heading](../Gamelib/Space/Passage/Heading.lean) | Eight headings and two rules for diagonal corners |
| [PhasePlan](../Gamelib/Space/PhasePlan.lean) | Grid routes with waiting, periodic layouts and player-triggered changes |
| [Rect](../Gamelib/Space/Rect.lean) | Use `lot.fits room` to check that a room with positive width and height lies inside the lot. Shared edges are allowed. Use `overlaps` to test for shared pixels. The module also provides intersection, subtraction and uncovered points. [Map a pointer](../manual/Guide/Modeling/HitTesting.lean) with `Rect.mapPoint?`. It rounds each scaled offset down and rejects empty rectangles and points outside the source. |
| [Rows](../Gamelib/Space/Rows.lean) | Clear full rows at the same time and lower the remaining cells |
| [Region](../Gamelib/Space/Region.lean) | Point predicates, coordinate transforms, camera projections and layout bounds |
| [Reverse](../Gamelib/Space/Reverse.lean) | Search backward from all listed goals and keep nodes with no escape in input order |
| [Rigid](../Gamelib/Space/Rigid.lean) | Rigid transforms, socket alignment, relative poses, distance preservation, interpolation bounds, closest points and segment clipping against closed boxes |
| [Rotation](../Gamelib/Space/Rotation.lean) | The products of rational vectors, quaternion rotations, composition, inversion and sign-aligned interpolation |
| [UnitDirection](../Gamelib/Space/UnitDirection.lean) | Rotate directions and compare signed cosines without rounding square roots |
| [Route](../Gamelib/Space/Route.lean) | Find a shortest route, locate the first blocked move and check shared capacity on directed edges |
| [ScreenBox](../Gamelib/Space/ScreenBox.lean) | Unrounded screen edges and positive-area overlap in rational pixels |
| [Space3](../Gamelib/Space/Space3.lean) | 3D boxes, intersections, contact, penetration and attachment points. Use `Vec3.distanceSq_eq_zero_iff` to test whether two positions coincide. |
| [Traffic](../Gamelib/Space/Traffic.lean) | Linear obstacle motion, collision times and shortest safe routes, as for a road that the player crosses. This is not road traffic with a load |
| [Transitions](../Gamelib/Space/Transitions.lean) | First-match replay, available actions, state and device restrictions, duplicate keys and self-loops |
| [Transitions.Priority](../Gamelib/Space/Transitions/Priority.lean) | Merge preferred and fallback transitions by source and action |
| [Zoom](../Gamelib/Space/Zoom.lean) | Rational scales, HUD clearance and minimum camera movement across zoom changes |
| [Zoom.Projection](../Gamelib/Space/Zoom/Projection.lean) | Project world points and rectangles and validate a fixed shot at a rational zoom |
| [Continent](../Gamelib/Space/Continent.lean) | A large open world in meters: land from ridges, rivers and roads, travel with gear, places and quests, views, loading and simulated players. `Continent.Land` builds a grid of heights from data |
| [Continent.Audit](../Gamelib/Space/Continent/Audit.lean) | Questions about a large open world that need no player: which places open with which gear, places without a way back, crowded and empty land, long detours, and what a traveller meets on a way |
| [Continent.Land](../Gamelib/Space/Continent/Land.lean) | The land of a large open world as data: coasts, ridges, plateaus, rivers, passes, roads, ground kinds and closed zones. `Land.build` makes a grid of heights from them. The first axis points east and the second one north |
| [Continent.Sight](../Gamelib/Space/Continent/Sight.lean) | What a traveller sees in a large open world, how a game loads the land around the traveller, and the detailed map of a place. A line of sight looks at one point for each cell. Trees and houses hide what lies behind them |
| [Continent.Travel](../Gamelib/Space/Continent/Travel.lean) | Travel over the land: on foot, in a climb, swimming, on a mount, in a glider and in a boat, with times in tenths of a second. `Ground.flood` finds the quickest ways from some cells to all others |
| [Continent.Walk](../Gamelib/Space/Continent/Walk.lean) | Simulated travellers in a large open world. A traveller looks at all open places and quest steps, takes the one with the greatest worth for its time, goes there and does it |
| [Continent.World](../Gamelib/Space/Continent/World.lean) | The content of a large open world: regions, places and quests on the land of `Continent.Land`. `Continent.build` puts each place on a cell where a traveller can stand |

#### Space imports

For the limits of level checks, see [maps and levels](#maps-and-levels).

**Routes and tables**

| You need | Import |
|---|---|
| The replay of a supplied route | `Gamelib.Space.Passage.Basic` |
| Dashes, such as `FloorPlan.dash` | `Gamelib.Space.Passage.Dash` |
| `FloorPlan.dashHeading` for eight directions | `Gamelib.Space.Passage.Heading` |
| Route search and reachability | `Gamelib.Space.Passage` |
| `Rows.clear?` for full rows of a board | `Gamelib.Space.Rows` |
| Tables of moves, `follow`, `actionsAt` | `Gamelib.Space.Transitions` |
| `prioritize` for preferred rows | `Gamelib.Space.Transitions.Priority` |
| `Transitions.network`, path search, stimuli and gates | `Gamelib.Space.Navigation` |
| Grids and zones | `Gamelib.Space.Basic` |
| All searches for free rectangles | `Gamelib.Space.Clearance` |
| Sample grids for regions | `Gamelib.Space.Clearance.Region` |

**Crossings**

| You need | Import |
|---|---|
| One trigger, `Crossing.reach`, `Crossing.exceed` | `Gamelib.Space.Crossing.Basic` |
| Several triggers in one step, `sweep` | `Gamelib.Space.Crossing` |
| Gates with two ends, `sweepGates` | `Gamelib.Space.Crossing.Gate` |
| Absolute times for one leg, `sweepLeg` | `Gamelib.Space.Crossing.Leg` |
| A path with several legs, `sweepPath` | `Gamelib.Space.Crossing.Path` |

**Cameras and shake**

| You need | Import |
|---|---|
| All interpolation and the choice of a zoom | `Gamelib.Space.Interpolation` |
| The check of a supplied camera path | `Gamelib.Space.CameraRoute.Check` |
| The search for a camera path | `Gamelib.Space.CameraRoute` |
| Shake without camera geometry | `Gamelib.Space.CameraShake.Offsets` |
| `isClear`, `issues` for one displacement | `Gamelib.Space.CameraShake.Visibility` |
| The first failing tick of a fixed shot | `Gamelib.Space.CameraShake.Audit` |
| Shake settings of a player | `Gamelib.Space.CameraShake.Settings` |
| All shake checks of a fixed shot | `Gamelib.Space.CameraShake` |
| A moving camera with shake on and off | `Gamelib.Space.ShakeReview.Basic` |
| `checkAllSettings`, `review_withSettings` | `Gamelib.Space.ShakeReview.Settings` |
| All shake checks with route search | `Gamelib.Space.ShakeReview` |

These modules do not load each other. Add the ones that you need.

| Import under `Gamelib.Space` | You need | Add |
|---|---|---|
| `CameraShake` | `Shot.transition`, `Shot.obstructions`, `checkTransition` | `Gamelib.Space.Interpolation.Camera` |
| `CameraRoute`, `CameraShake` | `Tween.overlapAt`, `Tween.phase`, `Tween.stamp` | `Gamelib.Space.Interpolation.Timed` |
| `CameraRoute`, `CameraShake`, `ShakeTransition`, `ShakeReview` | `Tween.collisionTime?`, `Tween.firstCollision?`, `Tween.collisions` | `Gamelib.Space.Interpolation.Collisions` |
| `CameraShake`, `ShakeTransition`, `Interpolation.Camera` | `autoZoom`, `trackZoom` | `Gamelib.Space.Zoom` |

### Tactic modules

Import one or more groups to choose the rules available to `simp only [game_simps]`. For example, `Gamelib.Tactic.Logic` suffices for a proof about composed specifications. Import `Gamelib.Tactic` for the full set.

`Gamelib.Tactic` and `Gamelib.Verification.Cover` use `Gamelib.Physics.Frame` for coordinate transforms. For collision tests or spatial indexing, import `Gamelib.Physics.Sweep`. It includes the frame API.

| Module | Features |
|---|---|
| [Tactic](../Gamelib/Tactic.lean) | All simplification groups, rule checks and design dependency tracing |
| [Attr](../Gamelib/Tactic/Attr.lean) | Register the empty `game_simps` set |
| [Core](../Gamelib/Tactic/Core.lean) | Inventory limits, validation, rate composition and budget solvency |
| [Brief](../Gamelib/Tactic/Brief.lean) | Match source keys to Lean declarations. Keep manual checks, alternatives and conflicts visible |
| [Brief.Probe](../Gamelib/Tactic/Brief/Probe.lean) | Change the design in many small ways and reject samples that pass every time |
| [Brief.Probe.Edit](../Gamelib/Tactic/Brief/Probe/Edit.lean) | Change one place of a definition and build a sample again with the changed copy |
| [Brief.Probe.Run](../Gamelib/Tactic/Brief/Probe/Run.lean) | Run changed samples in their own threads with a processor clock and a memory limit |
| [Brief.Trace](../Gamelib/Tactic/Brief/Trace.lean) | Track the brief definition, linked local names and their dependencies |
| [Brief.Aims](../Gamelib/Tactic/Brief/Aims.lean) | State what each row is for, give a basis for each limit and record play tests. Keep AI opinions apart from other evidence. Reject a brief that hides an unconfirmed row |
| [Brief.CardBattles](../Gamelib/Tactic/Brief/CardBattles.lean) | Topics for the brief of a card battle with dice and a distance, or with damage that a climax card cancels |
| [Brief.Duels](../Gamelib/Tactic/Brief/Duels.lean) | Topics for the brief of a card duel with decks that players build |
| [Brief.Fighters](../Gamelib/Tactic/Brief/Fighters.lean) | Topics for the brief of a fighting game, with lists for guards, input commands and a ladder over a network |
| [Brief.Factories](../Gamelib/Tactic/Brief/Factories.lean) | Topics for the brief of a factory game, an idle game or another game of growth, with power and with random maps |
| [Brief.Flow](../Gamelib/Tactic/Brief/Flow.lean) | Write the beats of play as data. Find skills without a lesson, sudden strain, long stretches without a reward or a rest, and missing story or art |
| [Brief.Interfaces](../Gamelib/Tactic/Brief/Interfaces.lean) | Topics for the brief of a game interface with a style of its own |
| [Brief.Maps](../Gamelib/Tactic/Brief/Maps.lean) | Topic lists for games with a map, by kind of game |
| [Brief.Whole](../Gamelib/Tactic/Brief/Whole.lean) | Ask for the answers that a programmer or an artist needs. Compare controls, screens and sounds with the rules, and ask for units and for the rules that come from gamelib |
| [Brief.Draft](../Gamelib/Tactic/Brief/Draft.lean) | Run only some rows of a brief, with times and the values of failed samples |
| [Brief.Tables](../Gamelib/Tactic/Brief/Tables.lean) | Topics for a game with cards, dice or pieces on a table, and a flow measured in turns |
| [Brief.Topic](../Gamelib/Tactic/Brief/Topic.lean) | Require topics in a brief with `guardBriefTopics`. Reject a brief that links no solids, links or travel rules |
| [Brief.Mysteries](../Gamelib/Tactic/Brief/Mysteries.lean) | Topics for the brief of a detective story, a story with branches or a visual novel |
| [Brief.Puppets](../Gamelib/Tactic/Brief/Puppets.lean) | Topics for the brief of a portrait with parameters or of a figure with bones |
| [Brief.Puzzles](../Gamelib/Tactic/Brief/Puzzles.lean) | Topics for the brief of a puzzle game with levels, lives and coins |
| [Brief.Racing](../Gamelib/Tactic/Brief/Racing.lean) | Topics for the brief of a racing game, with lists for karts, cups, split screens and races over a network |
| [Brief.Rhythm](../Gamelib/Tactic/Brief/Rhythm.lean) | Topics for the brief of a music game with lanes, cards and shows with others |
| [Brief.Monsters](../Gamelib/Tactic/Brief/Monsters.lean) | Topics for the brief of a game about catching and raising monsters: rules, kinds, journey and screens |
| [Brief.Shooters](../Gamelib/Tactic/Brief/Shooters.lean) | Topics for the brief of a shooter with levels: fights, cover with magazines and powers, levels, screens, matches of two teams and matches of many squads |
| [Brief.Sieges](../Gamelib/Tactic/Brief/Sieges.lean) | Topics for the brief of a tower defense, with walls and with a campaign |
| [Brief.Tactics](../Gamelib/Tactic/Brief/Tactics.lean) | Topics for the brief of a turn-based tactics game, with a roster that stays |
| [Brief.Village](../Gamelib/Tactic/Brief/Village.lean) | Topics for the brief of a farm game or a village life game: days, people, a collection, a home and fishing |
| [Brief.PartyBattles](../Gamelib/Tactic/Brief/PartyBattles.lean) | Topics for the brief of a turn-based role-playing game with a party, a dungeon or duels of creatures |
| [Brief.Hordes](../Gamelib/Tactic/Brief/Hordes.lean) | Topics for a brief of these games: action, runs, patterns, rooms, gear and several players |
| [Brief.Wars](../Gamelib/Tactic/Brief/Wars.lean) | Topics for the brief of a real-time battle, with lists for an economy, a shop, cards and heroes |
| [Brief.Sports](../Gamelib/Tactic/Brief/Sports.lean) | Topics for the brief of a team sport, with powers, contact, blocks at a net and a season |
| [Brief.Colonies](../Gamelib/Tactic/Brief/Colonies.lean) | Topics for the brief of a management game: people and buildings, a town, a park with guests, porters and the screens |
| [Brief.HiddenRoles](../Gamelib/Tactic/Brief/HiddenRoles.lean) | Topics for the brief of a game with secret roles, and extra topics for nights, missions, elections, crews and bluffing |
| [Brief.Measure](../Gamelib/Tactic/Brief/Measure.lean) | Measure the time and the falls of a beat with a search and with computer players |
| [Capture](../Gamelib/Tactic/Capture.lean) | Capture elaborated declarations in selected namespaces, with the bodies of `partial` definitions and `implemented_by` targets. It does not see code behind `extern` or `csimp`. `DesignTrace` imports this module. |
| [DesignTrace](../Gamelib/Tactic/DesignTrace.lean) | Capture dependencies, track rules with shared samples and find declarations by signature |
| [Logic](../Gamelib/Tactic/Logic.lean) | Graph acceptance, design requirements and rulebook audits |
| [Presentation](../Gamelib/Tactic/Presentation.lean) | Template edits, cue plan issues and assembly mounts |
| [RuleSuite](../Gamelib/Tactic/RuleSuite.lean) | Use `game_verify` for proofs and `guardCases` to report a failing case and rule during elaboration |
| [Simulation](../Gamelib/Tactic/Simulation.lean) | Session reconnection and equilibrium conditions |
| [Space](../Gamelib/Tactic/Space.lean) | Coordinate round trips and rectangle placement |
| [Time](../Gamelib/Tactic/Time.lean) | Clock resumption and capacity overloads |
| [Verification](../Gamelib/Tactic/Verification.lean) | Model checking, fairness, balance, invariant laws and covers |
| [Brief.BlockWorlds](../Gamelib/Tactic/Brief/BlockWorlds.lean) | Topics for the brief of a game in a world of blocks. `guardBriefTopics` reads them. Use `worlds` for all such games. Add `dangers` if creatures and hunger threaten the player, and `flows` for a game with fluids or falling ground |
| [Brief.BodyGames](../Gamelib/Tactic/Brief/BodyGames.lean) | Topics for the brief of a game that the player plays with the head, the hands and the body in a headset. `guardBriefTopics` reads them. Use `bodies` for all such games |
| [Brief.Circuits](../Gamelib/Tactic/Brief/Circuits.lean) | Topics for the brief of a realistic racing game on real tires. `guardBriefTopics` reads them. Use `RacingTopic` for arcade races with slides, boosts and items. Use `driving` for each such game |
| [Brief.Continents](../Gamelib/Tactic/Brief/Continents.lean) | Topics for the brief of a game in a large open world. `guardBriefTopics` reads them. Use `worlds` for all such games |
| [Brief.Empires](../Gamelib/Tactic/Brief/Empires.lean) | Topics for the brief of a turn-based strategy game with exploring, settling, research, diplomacy and war. `guardBriefTopics` reads them. Use `empires` for all such games |
| [Brief.Flights](../Gamelib/Tactic/Brief/Flights.lean) | Topics for the brief of a game in which the player flies an aircraft. `guardBriefTopics` reads them. `Airframe` flies the aircraft. Use `flights` for all such games |
| [Brief.Hooks](../Gamelib/Tactic/Brief/Hooks.lean) | Optional: look for common design mistakes behind the reasons to go on playing. You choose the reasons and the limits. The check does not measure fun. A hook is one reason to go on playing, such as a risk that pays or a defeat close to the goal |
| [Brief.Machines](../Gamelib/Tactic/Brief/Machines.lean) | Topics for the brief of a game in which the player builds a machine from parts and starts it. `guardBriefTopics` reads them. Use `machines` for all such games |
| [Brief.OnlineWorlds](../Gamelib/Tactic/Brief/OnlineWorlds.lean) | Topics for the brief of a persistent online world. `guardBriefTopics` reads them. Use `populations` for each world with a market and thousands of players |

### Time modules

| Module | Features |
|---|---|
| [Acquisition](../Gamelib/Time/Acquisition.lean) | Loads, releases, initial resources and rolling load budgets |
| [Admission](../Gamelib/Time/Admission.lean) | Maximum number of complete windows in a shared pool, simultaneous starts, deadline guarantees and selection after mapping |
| [Admission.Index](../Gamelib/Time/Admission/Index.lean) | Index stop ticks for the compiled window selector |
| [Admission.Selection](../Gamelib/Time/Admission/Selection.lean) | Select a maximum number of complete windows and prove the deadline guarantee |
| [Admission.Map](../Gamelib/Time/Admission/Map.lean) | Prove that mapping request payloads preserves selected positions |
| [Admission.Fits](../Gamelib/Time/Admission/Fits.lean) | Capacity under reordering, mapping and removal, plus single-channel compatibility |
| [Agenda](../Gamelib/Time/Agenda.lean) | Timetables of persons: villagers, alibis, appointments and guards. `Agenda.compatible` tells whether one person can be at two places with the travel time between them. Frozen appointments, priority choices and conflict reports |
| [Almanac](../Gamelib/Time/Almanac.lean) | Calendar with seasons, weekdays, festivals and weather. Conditions for shops, fish, events and timetables. Find the next possible day, days without a rule, rules that never apply, the chance of a dry or rainy streak, the earliest day of a thing with its recipe, missed things that come back, and the time to finish a collection |
| [AgendaPlan](../Gamelib/Time/AgendaPlan.lean) | Mandatory and optional appointments, global cost minimization and minimal conflicts |
| [Allocation](../Gamelib/Time/Allocation.lean) | Optimal task selection and reusable cost and value tradeoffs |
| [BookingIndex](../Gamelib/Time/BookingIndex.lean) | Repeated point queries in booking order and distinct endpoints per pool |
| [BookingScan](../Gamelib/Time/BookingScan.lean) | Check pair compatibility and list conflict indices in input order, skipping disjoint windows on chronological input |
| [BookingSearch](../Gamelib/Time/BookingSearch.lean) | Test the first eligible options together before searching for an assignment or isolating a conflict |
| [BoundedRate.Basic](../Gamelib/Time/BoundedRate/Basic.lean) | Fixed rates, clamped levels and inclusive thresholds |
| [BoundedRate](../Gamelib/Time/BoundedRate.lean) | Bounded resource levels under signed rates and resumable updates. This module imports `TimedModifier.Value` and `RateTarget`. Import `Gamelib.Time.TimedModifier.Compilation` for `compile` and `audit`. |
| [Cadence.Trace](../Gamelib/Time/Cadence/Trace.lean) | Check adjacent times in input order. Require at least two times, a positive gap and inclusive bounds. |
| [Cadence](../Gamelib/Time/Cadence.lean) | Exact delay and period ranges for indexed event deadlines |
| [Capacity](../Gamelib/Time/Capacity.lean) | All capacity modules |
| [Capacity.Admission](../Gamelib/Time/Capacity/Admission.lean) | Sum task costs, count shared tasks once and select by priority |
| [Capacity.Audit](../Gamelib/Time/Capacity/Audit.lean) | First failed check from a cut or within a half-open window |
| [Capacity.AuditIndex](../Gamelib/Time/Capacity/AuditIndex.lean) | Reuse task lookups and sorted boundaries across predicates, cuts and windows |
| [Capacity.Calendar](../Gamelib/Time/Capacity/Calendar.lean) | Index active tasks and find booking boundaries for one owner |
| [Capacity.Excess](../Gamelib/Time/Capacity/Excess.lean) | Locate the first strict overload across a schedule, inside a window or from a cut onward |
| [Capacity.Integral](../Gamelib/Time/Capacity/Integral.lean) | Fold constant spans and sum signed or nonnegative rates |
| [Capacity.Limits](../Gamelib/Time/Capacity/Limits.lean) | Check peak limits and report overloaded windows for shared tasks |
| [Capacity.Overload](../Gamelib/Time/Capacity/Overload.lean) | Report overload ticks, spans and active task lists |
| [Capacity.Peak](../Gamelib/Time/Capacity/Peak.lean) | Find the earliest maximum over the whole schedule, after a cut or inside a window |
| [Capacity.Peak.Selection](../Gamelib/Time/Capacity/Peak/Selection.lean) | Select the earliest maximum from unsorted timestamped values |
| [Capacity.Peak.Basic](../Gamelib/Time/Capacity/Peak/Basic.lean) | Peak tick and weighted load across the schedule |
| [Capacity.Peak.Score](../Gamelib/Time/Capacity/Peak/Score.lean) | User-defined scores, the first failed check and `sharedPeak_le_iff` |
| [Capacity.Peak.Window](../Gamelib/Time/Capacity/Peak/Window.lean) | Peak tick and weighted load within a half-open window |
| [Capacity.Peak.After](../Gamelib/Time/Capacity/Peak/After.lean) | Resume bookings and find the peak at or after a cut |
| [Capacity.Profile](../Gamelib/Time/Capacity/Profile.lean) | Sample the load after all starts and stops at each boundary |
| [Capacity.Runs](../Gamelib/Time/Capacity/Runs.lean) | Measure continuous overloads and total ticks above the limit in a window |
| [Channels](../Gamelib/Time/Channels.lean) | Minimum channel assignments for all fixed bookings in a pool |
| [DayGate](../Gamelib/Time/DayGate.lean) | Compare calendar dates and minutes. Deliver a pending item once after a day change |
| [Clock](../Gamelib/Time/Clock.lean) | Independent cursors, pause and resume, loop phase and fades |
| [Coverage](../Gamelib/Time/Coverage.lean) | First uncovered tick across a list of half-open windows |
| [CycleIndices](../Gamelib/Time/CycleIndices.lean) | Exact events, current periods, claims across resets, event counts and indices in a half-open window |
| [CycleIntersection](../Gamelib/Time/CycleIntersection.lean) | Decidable cycle membership and simultaneous starts across cycles |
| [Ducking](../Gamelib/Time/Ducking.lean) | Peak attenuation across playback requests and the first tick outside a required range |
| [EventGrid](../Gamelib/Time/EventGrid.lean) | Next event, wait limits, schedule composition and finite clip windows with coincident events |
| [Fade](../Gamelib/Time/Fade.lean) | Linear gain ramps, matched crossfades and surviving voice levels |
| [Fade.Basic](../Gamelib/Time/Fade/Basic.lean) | Progress, gain and crossfade schedules |
| [Fade.Samples](../Gamelib/Time/Fade/Samples.lean) | Sample fade gains from a trace or playback index |
| [Fade.Thresholds](../Gamelib/Time/Fade/Thresholds.lean) | Tick windows for inclusive and strict gain thresholds |
| [Fade.Voices](../Gamelib/Time/Fade/Voices.lean) | Gain samples, threshold start ticks and qualifying durations for surviving voices |
| [FirstAt](../Gamelib/Time/FirstAt.lean) | First matches, inclusive deadlines, exclusive stops and the earliest of two matches |
| [GainMix](../Gamelib/Time/GainMix.lean) | Peak gain, playback samples and slider ranges with per-voice duration requirements |
| [GainMix.Peak](../Gamelib/Time/GainMix/Peak.lean) | Totals, earliest peaks, budget crossings and master volume limits from played durations |
| [GainMix.Playback](../Gamelib/Time/GainMix/Playback.lean) | Indexed gain totals and agreement with duration sums for valid traces |
| [LiveMix](../Gamelib/Time/LiveMix.lean) | Peak gain, first excess and uninterrupted playback under changing volume settings |
| [LoadIndex](../Gamelib/Time/LoadIndex.lean) | Persistent weighted reservations, earliest peaks and first overloads within a fixed horizon |
| [LoadIndex.Basic](../Gamelib/Time/LoadIndex/Basic.lean) | Add weighted reservations, query earliest peaks and find the first excess within the index horizon |
| [LoadIndex.Bookings](../Gamelib/Time/LoadIndex/Bookings.lean) | Build an index or add a batch of bookings for one owner |
| [LoadIndex.Peak](../Gamelib/Time/LoadIndex/Peak.lean) | Compare indexed peaks with full and clipped calendar windows |
| [MixBalance](../Gamelib/Time/MixBalance.lean) | Foreground gain requirements relative to background gain across fades and settings |
| [Order](../Gamelib/Time/Order.lean) | Find the first timestamp below its bound and sort records without reordering ties |
| [Order.Delivery](../Gamelib/Time/Order/Delivery.lean) | Drain a chronological queue or select records between observations |
| [Order.Distinct](../Gamelib/Time/Order/Distinct.lean) | List the distinct input ticks in increasing order |
| [Order.Index](../Gamelib/Time/Order/Index.lean) | Seek to the last record through a tick, share a suffix or read a half-open range |
| [ParallelRecharge](../Gamelib/Time/ParallelRecharge.lean) | Independent recharge timers, earliest reuse and peak outstanding uses |
| [PausePlan](../Gamelib/Time/PausePlan.lean) | Shared pause windows and indexed lookups for elapsed playback and marker deadlines |
| [Playback](../Gamelib/Time/Playback.lean) | Maximum-value schedules for fixed windows on one resource |
| [PlaybackRate](../Gamelib/Time/PlaybackRate.lean) | Fixed and changing playback speeds, fractional progress, event windows and playback grids |
| [Preparation](../Gamelib/Time/Preparation.lean) | Shared memory limits during preparation, waiting and playback |
| [Preparation.Audit](../Gamelib/Time/Preparation/Audit.lean) | First failing tick, preparation duration and active keys for a custom rule or shared limit |
| [Preparation.Bookings](../Gamelib/Time/Preparation/Bookings.lean) | Phase reservations and the definition of resource feasibility |
| [Preparation.Demand](../Gamelib/Time/Preparation/Demand.lean) | Required capacity and a decision procedure for `Resources.Fits` |
| [Preparation.Minimum](../Gamelib/Time/Preparation/Minimum.lean) | Minimum shared capacity and a plan that achieves it |
| [Preparation.Peak](../Gamelib/Time/Preparation/Peak.lean) | Peak load, tick, duration and active keys |
| [Preparation.Planning](../Gamelib/Time/Preparation/Planning.lean) | Search for feasible request and cut times under storage or phase limits |
| [Pulse.Basic](../Gamelib/Time/Pulse/Basic.lean) | Check activity at a tick, find the next active tick and count active windows |
| [Pulse.Duration](../Gamelib/Time/Pulse/Duration.lean) | Use `Cycle.Pulse.activeTicks` to count active ticks from the start of a window up to its exclusive stop. Count each tick once even when repetitions overlap. |
| [Pulse.Pair](../Gamelib/Time/Pulse/Pair.lean) | Check whether two recurring windows share a tick by an inclusive deadline |
| [Pulse.Residues](../Gamelib/Time/Pulse/Residues.lean) | List the cycles covering one window and prove that their union matches its active ticks |
| [Pulse.Search](../Gamelib/Time/Pulse/Search.lean) | Find the first tick shared by all windows or the next overlap of two windows from a given tick |
| [Pulse.Overlap](../Gamelib/Time/Pulse/Overlap.lean) | Enumerate compatible subsets and bound the simultaneous count |
| [Pulse](../Gamelib/Time/Pulse.lean) | Import `Pulse.Search`, `Pulse.Overlap` and `Pulse.Duration` for recurring windows |
| [RateTarget.Basic](../Gamelib/Time/RateTarget/Basic.lean) | Constant rates, first matches and inclusive deadlines |
| [RateTarget](../Gamelib/Time/RateTarget.lean) | First state matches, inclusive deadlines and cumulative targets under signed rates |
| [Recharge](../Gamelib/Time/Recharge.lean) | Serial recharge, exact wait times, rejected requests and minimum capacity |
| [RechargePeriod](../Gamelib/Time/RechargePeriod.lean) | Exact range of feasible serial and parallel periods for a fixed capacity |
| [RechargeRegions](../Gamelib/Time/RechargeRegions.lean) | Joint feasibility and least-cost changes to period and capacity |
| [RechargeTuning](../Gamelib/Time/RechargeTuning.lean) | Shared periods and capacities for required successes, rejections and first failures |
| [Routing](../Gamelib/Time/Routing.lean) | Eligible channels, stable placement across gaps, fixed pins, conflicts and minimum-cost routing |
| [Routing.Audit](../Gamelib/Time/Routing/Audit.lean) | Check channel assignments with or without a report of ineligible slots, overlaps and moves |
| [Routing.Minimum](../Gamelib/Time/Routing/Minimum.lean) | Find the smallest pool that keeps returning keys on their assigned channels |
| [Routing.Pool](../Gamelib/Time/Routing/Pool.lean) | Find peak occupancy, size interchangeable pools and assign numbered or named channels |
| [Routing.Search](../Gamelib/Time/Routing/Search.lean) | Solve channel assignments, list options under fixed pins and price reassignments |
| [Routing.Search.Basic](../Gamelib/Time/Routing/Search/Basic.lean) | Eligible and stable channel assignments, duplicate channels and conflicting bookings |
| [Runs](../Gamelib/Time/Runs.lean) | Adaptive sampling, interval intersection, coverage gaps, longest runs, onset ticks and rolling counts across layers |
| [Runs.Basic](../Gamelib/Time/Runs/Basic.lean) | Merge and intersect coverage, sample windows, count onsets and find gaps. `Window.coveredTicks` counts each covered tick once inside a half-open window. |
| [Runs.Bookings](../Gamelib/Time/Runs/Bookings.lean) | Merge coverage per key and retain the first appearance order |
| [Runs.Difference](../Gamelib/Time/Runs/Difference.lean) | Subtract one schedule from another inside a review window |
| [Runs.Duration](../Gamelib/Time/Runs/Duration.lean) | Check total and uninterrupted time with `Window.meetsDuration` or find the first or longest run |
| [Runs.Enclosure](../Gamelib/Time/Runs/Enclosure.lean) | Find one original interval that contains the entire query, preferring the latest stop |
| [Runs.Gaps](../Gamelib/Time/Runs/Gaps.lean) | Find uncovered intervals inside a half-open window |
| [Runs.Index](../Gamelib/Time/Runs/Index.lean) | Seek by tick or review window in a fixed schedule of merged runs |
| [Runs.Intersection](../Gamelib/Time/Runs/Intersection.lean) | Intersect two windows, clip coverage to a query or find runs shared by two schedules |
| [Runs.Merge](../Gamelib/Time/Runs/Merge.lean) | Merge coverage, find onsets and compare schedules at their first differing tick |
| [Runs.Onsets](../Gamelib/Time/Runs/Onsets.lean) | Report rolling onset violations and the start ticks responsible |
| [Runs.Sampling](../Gamelib/Time/Runs/Sampling.lean) | Find runs of passing ticks with an optional interval classifier |
| [Runs.Seek](../Gamelib/Time/Runs/Seek.lean) | Look up active runs, whole overlapping runs and the first uncovered tick |
| [SnapshotLog.Basic](../Gamelib/Time/SnapshotLog/Basic.lean) | State updates, batch validation, lookup, restoration and forks |
| [SnapshotLog.Index](../Gamelib/Time/SnapshotLog/Index.lean) | Binary search, indexed updates and branches |
| [SnapshotLog](../Gamelib/Time/SnapshotLog.lean) | Timestamped states, same-tick replacement, event queries and indexed branches |
| [Schedule](../Gamelib/Time/Schedule.lean) | Active tasks by owner, half-open windows, periods, scheduling conflicts, rolling quotas, cooldowns and continuous durations |
| [Schedule.Window](../Gamelib/Time/Schedule/Window.lean) | Test activity and overlap on half-open tick intervals. `Window.strictlyBefore?` compares all pairs of ticks from two windows. A tie fails the strict test. The result is `none` if some pairs pass and others fail. For `Window.mk`, the default proof tries `decide` and then `omega`. If the bound contains a condition, the proof can split once and try `omega` on each branch. Use `Window.firstBurst?` to find the earliest tick that completes a required count. |
| [Schedule.Distinct](../Gamelib/Time/Schedule/Distinct.lean) | Find the first tick with enough distinct labels. Use `Window.firstDistinctBurst?` for a fixed duration or `Window.firstDistinctOverlap?` for individual intervals. |
| [Schedule.DateWindow](../Gamelib/Time/Schedule/DateWindow.lean) | [Check a reward period](../manual/Guide/Timetables.lean) with `Window.ofYmd?` and `Window.activeYmd?`. Use YYYYMMDD dates and minutes 0 through 1439 in UTC or one fixed offset. Include the start and exclude the stop. Invalid inputs and equal or reversed bounds give `none`. A valid time outside the period gives `some false`. |
| [Schedule.Streak](../Gamelib/Time/Schedule/Streak.lean) | Find the first tick when consecutive successes meet a time limit. A failure breaks the run. |
| [Schedule.Booking](../Gamelib/Time/Schedule/Booking.lean) | Assign windows to owners, collect active tasks and check conflicts |
| [Schedule.Debounce](../Gamelib/Time/Schedule/Debounce.lean) | Sort triggers by tick and keep a cooldown per key |
| [Schedule.Debounce.Bounded](../Gamelib/Time/Schedule/Debounce/Bounded.lean) | Vary the cooldown per batch and keep enough history for the maximum gap |
| [Schedule.Debounce.Spacing](../Gamelib/Time/Schedule/Debounce/Spacing.lean) | Prove output order, per-key spacing and idempotence |
| [Schedule.Debounce.Stream](../Gamelib/Time/Schedule/Debounce/Stream.lean) | Carry accepted ticks across batches and reject backward timestamps |
| [Schedule.Loop](../Gamelib/Time/Schedule/Loop.lean) | Play an introduction once and wrap subsequent ticks into a window |
| [Schedule.Cycle](../Gamelib/Time/Schedule/Cycle.lean) | Count periodic events and compute the tick of each occurrence |
| [Schedule.Quota](../Gamelib/Time/Schedule/Quota.lean) | Check event counts in rolling windows or consecutive disjoint blocks |
| [Partition](../Gamelib/Time/Partition.lean) | Split at unsorted or repeated cuts and prove that the half-open pieces occur in order |
| [Settings](../Gamelib/Time/Settings.lean) | Combining and compacting timed assignments, absolute-time interval selection and filtering sustained tasks while their clocks advance |
| [Settings.Basic](../Gamelib/Time/Settings/Basic.lean) | Find the latest assignment, read its value or replay samples |
| [Settings.Bookings](../Gamelib/Time/Settings/Bookings.lean) | Filter sustained bookings while their clocks advance and reuse a setting index across batches |
| [Settings.Compact](../Gamelib/Time/Settings/Compact.lean) | Keep only assignments that change the effective value |
| [Settings.Cursor](../Gamelib/Time/Settings/Cursor.lean) | Start before tick zero and deliver pending setting changes in order |
| [Settings.Index](../Gamelib/Time/Settings/Index.lean) | Seek to a tick and read the current value and remaining assignments |
| [Settings.Replay](../Gamelib/Time/Settings/Replay.lean) | Combine and compact assignments or find the first match or difference |
| [Settings.Sampling](../Gamelib/Time/Settings/Sampling.lean) | Read a batch of ticks, combine tracks or find the first match or difference |
| [Settings.Windows](../Gamelib/Time/Settings/Windows.lean) | Find matching intervals, select runs and stop at the first failure when each hit lies in its own interval |
| [Segments](../Gamelib/Time/Segments.lean) | Local booking windows, exit rules and global indices across segments. Use `segmentBoundaries` for the start of each segment and the exclusive end tick. Empty segments repeat a boundary. Empty input returns `[0]`. For consecutive segments, `segmentAt?` returns the original index, segment and local tick. Empty segments keep their indices. At or after the total duration, the result is `none`. |
| [Spacetime](../Gamelib/Time/Spacetime.lean) | Timestamped events, filtered chronological merges and coordinate transforms |
| [Spacetime.Basic](../Gamelib/Time/Spacetime/Basic.lean) | Timestamped events, timelines and the timestamp comparator |
| [Spacetime.Order](../Gamelib/Time/Spacetime/Order.lean) | Stable sorting, filtering, merging and equality by tick |
| [TimedModifier](../Gamelib/Time/TimedModifier.lean) | Overlapping effects, admission logs, replacement, stack limits and first stat violations |
| [TimedModifier.Admission](../Gamelib/Time/TimedModifier/Admission.lean) | Clip replaced bookings and compile requests in stable start order |
| [TimedModifier.Audit](../Gamelib/Time/TimedModifier/Audit.lean) | Look up decisions by input index and find the first rejection in start order |
| [TimedModifier.Basic](../Gamelib/Time/TimedModifier/Basic.lean) | Effect windows, policies, plans, active counts and original demand |
| [TimedModifier.Compilation](../Gamelib/Time/TimedModifier/Compilation.lean) | Admission, decision logs, active count bounds and optimized execution |
| [TimedModifier.Counts](../Gamelib/Time/TimedModifier/Counts.lean) | Bound active counts and characterize when every request passes its limit |
| [TimedModifier.Limits](../Gamelib/Time/TimedModifier/Limits.lean) | Peak capacity criteria for preserving counts and avoiding rejections |
| [TimedModifier.Payload](../Gamelib/Time/TimedModifier/Payload.lean) | Transform request and plan payloads, attach source indices and recover the original requests |
| [TimedModifier.Peak](../Gamelib/Time/TimedModifier/Peak.lean) | Earliest peak demand and contributing request indices |
| [TimedModifier.Selection](../Gamelib/Time/TimedModifier/Selection.lean) | Per-key selection, original input indices, peak limits and completions by deadline |
| [TimedModifier.Stats](../Gamelib/Time/TimedModifier/Stats.lean) | Stat values, totals, uptime, target times and first failures for single values or closed base ranges |
| [TimedModifier.Sweep](../Gamelib/Time/TimedModifier/Sweep.lean) | Compile plans and logs with a verified sweep over sorted requests |
| [TimedModifier.Value](../Gamelib/Time/TimedModifier/Value.lean) | Read a stat or check a closed range of base values at one tick |
| [TrackBookings](../Gamelib/Time/TrackBookings.lean) | Clip recurring playback to a window and count simultaneous occurrences per bus |
| [TrackBookings.Demand](../Gamelib/Time/TrackBookings/Demand.lean) | Count active copies and per-bus demand at a tick without allocating channels |
| [TrackPeak](../Gamelib/Time/TrackPeak.lean) | Peak channel demand, earliest peak and first overload for tracks with shared or independent periods |
| [TrackPeak.Copies](../Gamelib/Time/TrackPeak/Copies.lean) | Bound simultaneous copies of one clip and characterize the ticks at its peak |
| [TrackPeak.Mix](../Gamelib/Time/TrackPeak/Mix.lean) | Select tracks, convert shared timings with `toMix`, find the first active tick and bound demand |
| [TrackPeak.Load](../Gamelib/Time/TrackPeak/Load.lean) | Split demand into a nondecreasing baseline and one extra window per key |
| [TrackPeak.Pair](../Gamelib/Time/TrackPeak/Pair.lean) | Find threshold crossings for two tracks by combining baseline crossings with window queries |
| [TrackPeak.Overlap](../Gamelib/Time/TrackPeak/Overlap.lean) | Search combinations of overlapping pulses for a peak or the first tick reaching a threshold |
| [TrackPeak.Phases](../Gamelib/Time/TrackPeak/Phases.lean) | Search distinct start phases for a peak or the earliest tick reaching a threshold |
| [TrackPeak.Search](../Gamelib/Time/TrackPeak/Search.lean) | Choose a search strategy for peaks, threshold crossings and overloads, and prove agreement with phase and overlap searches |
| [TrackPeak.Channels](../Gamelib/Time/TrackPeak/Channels.lean) | Relate the peak budget to channel assignments in every finite playback window |
| [TickGrid.Basic](../Gamelib/Time/TickGrid/Basic.lean) | Convert between absolute times and nonnegative tick offsets without rounding |
| [TickGrid.Rate](../Gamelib/Time/TickGrid/Rate.lean) | Find the least positive integer tick rate for a finite list of absolute times |
| [TickGrid](../Gamelib/Time/TickGrid.lean) | Convert event timelines and check frame duration, order and endpoints |
| [TimeTrial.Step](../Gamelib/Time/TimeTrial/Step.lean) | Check ordered crossings and find the exact finish time within a frame |
| [Wave](../Gamelib/Time/Wave.lean) | Schedule delayed groups and look up individual events without building the full schedule |
| [TimeTrial](../Gamelib/Time/TimeTrial.lean) | Ordered gates, lap splits, frozen finish times and personal records |
| [Tracks](../Gamelib/Time/Tracks.lean) | Shared periods, independent first ticks, track conflicts and timed events in a window |
| [Transition](../Gamelib/Time/Transition.lean) | Scene cuts across rolling budgets, cue windows, recurring beats and bounded delays |
| [Transition.Basic](../Gamelib/Time/Transition/Basic.lean) | Cue windows, simultaneous conditions and the earliest allowed cut |
| [Transition.Budget](../Gamelib/Time/Transition/Budget.lean) | Rolling load limits across scene changes and `LoadBudget.earliestTransition?` |
| [Transition.Cycles](../Gamelib/Time/Transition/Cycles.lean) | Cut alignment with one or more recurring cycles |
| [Transition.Delay](../Gamelib/Time/Transition/Delay.lean) | First failure, delay tolerance and longest uninterrupted window |
| [Transition.Grid](../Gamelib/Time/Transition/Grid.lean) | First allowed cut on a custom event grid |
| [Transition.Plan](../Gamelib/Time/Transition/Plan.lean) | Request timing, cut timing and minimum wait for uncertain preparation times |
| [Transition.Timing](../Gamelib/Time/Transition/Timing.lean) | Check a proposed plan against lead times, cycles and waiting limits |
| [TrialClock](../Gamelib/Time/TrialClock.lean) | Wall timestamps, overlapping pauses, rewind detection, finish times and snapshot checks against replay |
| [InputClock](../Gamelib/Time/InputClock.lean) | Replay timestamped controls with one active clock, excluding paused wall time |
| [UnitClock](../Gamelib/Time/UnitClock.lean) | Convert tagged positions across clocks without rounding and compute distance from elapsed units |
| [UnitPlayback](../Gamelib/Time/UnitPlayback.lean) | Convert timelines between tagged clocks, locate off-grid events, validate order and stop time, and apply three-axis velocities |
| [VoiceLimits](../Gamelib/Time/VoiceLimits.lean) | Build capacity checks from priority and replacement policies and diagnose conflicts. For the choice of the sound that stops, use `VoiceStealing` |
| [VoiceLimits.Basic](../Gamelib/Time/VoiceLimits/Basic.lean) | Combine capacity checks, find safe sizes and select the smallest size consistent with recordings |
| [VoiceLimits.Conflict](../Gamelib/Time/VoiceLimits/Conflict.lean) | Isolate a conflict in the first failing prefix and find all single-check repairs |
| [VoiceLimits.Repair](../Gamelib/Time/VoiceLimits/Repair.lean) | Minimize failed scene checks while honoring mandatory limits and a recording |
| [VoicePlan](../Gamelib/Time/VoicePlan.lean) | Mandatory playback and weighted priority selection across scenes |
| [VoiceStealing](../Gamelib/Time/VoiceStealing.lean) | Many sounds at the same time: choose which sound stops, with a limit for all or for each group (`VoicePool.Grouped`). Size a pool under a replacement policy and find the least capacity satisfying a duration check |
| [VoiceStealing.Grouped](../Gamelib/Time/VoiceStealing/Grouped.lean) | Shared and per-group limits with protected incumbents, checked at each tick |
| [VoiceStealing.GroupedLimits](../Gamelib/Time/VoiceStealing/GroupedLimits.lean) | Size a shared bus while keeping group limits and replacement scores fixed |
| [VoiceStealing.Playback](../Gamelib/Time/VoiceStealing/Playback.lean) | Sequential arrivals, protected voices, oldest-first replacement and proofs about the survivors |
| [Voices](../Gamelib/Time/Voices.lean) | Priority admission, interruption, playback durations and snapshots on a shared bus. Start here for sounds with priorities. Use `VoiceStealing` to choose which sound stops, and `VoiceLimits` to find which numbers of voices pass a test |
| [Voices.Accounting](../Gamelib/Time/Voices/Accounting.lean) | Group starts and track every survivor and loss across frames |
| [Voices.Admission](../Gamelib/Time/Voices/Admission.lean) | Process one arrival at a time and prove frame invariants for a custom admission rule |
| [Voices.Allocation](../Gamelib/Time/Voices/Allocation.lean) | Run either priority or replacement rules on a prepared schedule at a fixed capacity |
| [Voices.CapacityMatch](../Gamelib/Time/Voices/CapacityMatch.lean) | Intersect exact counts and lower bounds, preserving the scenes responsible for a conflict |
| [Voices.Durations](../Gamelib/Time/Voices/Durations.lean) | Prove full playback at peak demand and bound capacity searches |
| [Voices.Inference](../Gamelib/Time/Voices/Inference.lean) | Recover all channel counts that reproduce recorded allocation decisions with one replay |
| [Voices.Measurement](../Gamelib/Time/Voices/Measurement.lean) | Measure playback, check minimum durations and report shortfalls |
| [Voices.Planning](../Gamelib/Time/Voices/Planning.lean) | Choose a pool size or priority policy for duration targets |
| [Voices.Playback](../Gamelib/Time/Voices/Playback.lean) | Relate the first loss to peak demand and size a bus |
| [Voices.Scheduling](../Gamelib/Time/Voices/Scheduling.lean) | Prepare batches, schedule by priority and find the first loss |
| [Voices.Trace](../Gamelib/Time/Voices/Trace.lean) | Identify requests and query recorded frames by scan or index |
| [Voices.Validation](../Gamelib/Time/Voices/Validation.lean) | Check voice accounting and compare recorded survivors and losses with a reference policy |
| [WeightedAdmission](../Gamelib/Time/WeightedAdmission.lean) | Weighted scheduling and the unit-score comparison with maximum-count selection |
| [WeightedAdmission.Planning](../Gamelib/Time/WeightedAdmission/Planning.lean) | Maximum total score under a channel limit, score monotonicity and agreement with single-channel playback |
| [WindowPeak](../Gamelib/Time/WindowPeak.lean) | [Find the earliest peak or strict budget excess](../manual/Guide/Assets/Particles.lean) with a proved upper bound for each half-open interval |

#### Time imports

**Clocks and records**

| You need | Import |
|---|---|
| One timestamp as a tick | `Gamelib.Time.TickGrid.Basic` |
| A timeline in ticks, `frame?` | `Gamelib.Time.TickGrid` |
| The clock rate for a recording, `minimumRate?` | `Gamelib.Time.TickGrid.Rate` |
| Marks within a frame, `State.advance`, `State.sweep` | `Gamelib.Time.TimeTrial.Step` |
| `Timed`, `Timeline` | `Gamelib.Time.Spacetime.Basic` |
| Order proofs | `Gamelib.Time.Spacetime.Order` |
| Repeated queries on records, `TimeOrder.prepare` | `Gamelib.Time.Order.Index` |
| Records in order without an index, `TimeOrder.drain` | `Gamelib.Time.Order.Delivery` |
| Stored states and forks | `Gamelib.Time.SnapshotLog.Basic` |
| Repeated seeks in stored states | `Gamelib.Time.SnapshotLog.Index` |
| Stored states with interval events | `Gamelib.Time.SnapshotLog` |

**Schedules and cycles**

| You need | Import |
|---|---|
| The full scheduling API | `Gamelib.Time.Schedule` |
| Rolling counts in a window | `Gamelib.Time.Schedule.Quota` |
| One cycle | `Gamelib.Time.CycleIndices` |
| Tracks and cadence | `Gamelib.Time.Tracks` |
| All scene changes | `Gamelib.Time.Transition` |
| `ValidPlan`, `Buffered` | `Gamelib.Time.Transition.Timing` |
| `tolerate` | `Gamelib.Time.Transition.Delay` |
| Rolling load limits of scene changes | `Gamelib.Time.Transition.Budget` |
| All preparation queries | `Gamelib.Time.Preparation` |
| `Fits` for preparations | `Gamelib.Time.Preparation.Demand` |
| `peakReport` | `Gamelib.Time.Preparation.Peak` |
| `firstFailure?`, `firstOverload?` for preparations | `Gamelib.Time.Preparation.Audit` |

**Capacity and rates**

| You need | Import |
|---|---|
| All capacity checks | `Gamelib.Time.Capacity` |
| `firstFailureAfter?`, `firstFailureDuring?` | `Gamelib.Time.Capacity.Audit` |
| Repeated checks on the same bookings, `auditIndex` | `Gamelib.Time.Capacity.AuditIndex` |
| All peak queries | `Gamelib.Time.Capacity.Peak` |
| The peak of a whole schedule | `Gamelib.Time.Capacity.Peak.Basic` |
| The peak after a cut | `Gamelib.Time.Capacity.Peak.After` |
| Custom scores, `sharedPeak_le_iff` | `Gamelib.Time.Capacity.Peak.Score` |
| `sharedOverloadWindows`, `peak_le_iff` | `Gamelib.Time.Capacity.Limits` |
| The calendar index | `Gamelib.Time.Capacity.Calendar` |
| The first strict excess | `Gamelib.Time.Capacity.Excess` |
| Signed rate totals | `Gamelib.Time.Capacity.Integral` |
| `FirstAt` | `Gamelib.Time.FirstAt` |
| `Capacity.delay?` at a fixed rate | `Gamelib.Time.RateTarget.Basic` |
| `Capacity.firstTotal?` | `Gamelib.Time.RateTarget` |
| A level with limits | `Gamelib.Time.BoundedRate.Basic` |
| `Level.evolve`, `TimedEffect.balance` | `Gamelib.Time.BoundedRate` |
| Modifiers at one tick | `Gamelib.Time.TimedModifier.Value` |
| Totals, uptime and first violations, `timeTo?` | `Gamelib.Time.TimedModifier.Stats` |
| An empty load index | `Gamelib.Time.LoadIndex.Basic` |
| Weighted bookings in a load index | `Gamelib.Time.LoadIndex.Bookings` |
| Indexed and calendar excess together | `Gamelib.Time.LoadIndex` |

**Settings and coverage**

| You need | Import |
|---|---|
| One read of a setting | `Gamelib.Time.Settings.Basic` |
| Repeated seeks, `Timed.prepare` | `Gamelib.Time.Settings.Index` |
| Settings in play order, `Timed.Cursor` | `Gamelib.Time.Settings.Cursor` |
| A batch of reads, two tracks together | `Gamelib.Time.Settings.Sampling` |
| `Timed.compact` | `Gamelib.Time.Settings.Compact` |
| Checks in windows, `firstFailureWithin?` | `Gamelib.Time.Settings.Windows` |
| `selectBy` for held tasks | `Gamelib.Time.Settings.Bookings` |
| All setting operations | `Gamelib.Time.Settings` |
| Merged coverage and onsets | `Gamelib.Time.Runs.Merge` |
| The length of coverage, `totalTicks` | `Gamelib.Time.Runs.Duration` |
| The class of a window | `Gamelib.Time.Runs.Sampling` |
| `clipRuns` | `Gamelib.Time.Runs.Intersection` |
| `gaps` | `Gamelib.Time.Runs.Gaps` |
| `subtractRuns` | `Gamelib.Time.Runs.Difference` |
| All list operations on coverage | `Gamelib.Time.Runs.Basic` |
| Repeated coverage queries, `prepareRuns` | `Gamelib.Time.Runs.Seek` |
| Repeated clipping, gaps and subtraction | `Gamelib.Time.Runs.Index` |
| One input that contains the query, `prepareEnclosures` | `Gamelib.Time.Runs.Enclosure` |
| Coverage of keyed bookings | `Gamelib.Time.Runs.Bookings` |
| Rolling limits of onsets | `Gamelib.Time.Runs.Onsets` |
| All coverage modules | `Gamelib.Time.Runs` |

### Verification modules

| Module | Features |
|---|---|
| [Activation](../Gamelib/Verification/Activation.lean) | Shortest key sequences, expected actions, state changes, ordered signals, focus destinations, intentional rejections and device coverage across screens |
| [Activation.Keys](../Gamelib/Verification/Activation/Keys.lean) | Shortest setups for rejected keys and unexpected responses |
| [Activation.Budget](../Gamelib/Verification/Activation/Budget.lean) | Shortest key sequences against per-action press limits at reachable focus positions |
| [Activation.Path](../Gamelib/Verification/Activation/Path.lean) | Shortest navigation to an action and audits of required actions |
| [Activation.Sequence](../Gamelib/Verification/Activation/Sequence.lean) | Action logs, replay and shortest setups for action sequences |
| [Allocation](../Gamelib/Verification/Allocation.lean) | Conflict-free assignments, backward ranks and exact goal reachability in the last layer of a closed finite network |
| [Ambiguity](../Gamelib/Verification/Ambiguity.lean) | Shortest indistinguishable input lists and uniqueness of successful recordings |
| [AttemptPatch](../Gamelib/Verification/AttemptPatch.lean) | Shortest paths and exact probabilities for changed offers, seeded replay and save compatibility |
| [AttemptPatch.Replay](../Gamelib/Verification/AttemptPatch/Replay.lean) | Prove seeded replay, resume and save validation agree after a clean policy comparison |
| [AttemptPatch.Search](../Gamelib/Verification/AttemptPatch/Search.lean) | Follow ticket logs, find the shortest path to a changed offer and compute its exposure probability |
| [Assignment](../Gamelib/Verification/Assignment.lean) | All assignment submodules |
| [Assignment.Basic](../Gamelib/Verification/Assignment/Basic.lean) | Select compatible rows and isolate conflicts, including requests with no choices |
| [Assignment.Choices](../Gamelib/Verification/Assignment/Choices.lean) | Prove that a solved assignment passes the choice checker |
| [Assignment.Choices.Validation](../Gamelib/Verification/Assignment/Choices/Validation.lean) | Check proposed choices and report the first failure or all failures at the same stage |
| [Assignment.Components](../Gamelib/Verification/Assignment/Components.lean) | Additive optimization across independent groups with a final compatibility check |
| [Assignment.Constraints](../Gamelib/Verification/Assignment/Constraints.lean) | Forced choices, distinct solutions, row filters, supported keys under simultaneous requests and conflict diagnosis |
| [Assignment.CountAudit](../Gamelib/Verification/Assignment/CountAudit.lean) | Enumerate reachable counts and prune partial selections against required bounds. Audit a final selection predicate with forbidden counts |
| [Assignment.Deletion](../Gamelib/Verification/Assignment/Deletion.lean) | [Find minimum-cost deletions](../manual/Guide/Modeling/Placement.lean) with fixed rows, an inclusive budget and deterministic ties |
| [Assignment.Impact](../Gamelib/Verification/Assignment/Impact.lean) | Baseline and constrained costs, requests forcing a price increase and conflicts |
| [Assignment.Isolation](../Gamelib/Verification/Assignment/Isolation.lean) | Isolate a failing sublist and skip prefixes before a request that forces failure |
| [Assignment.Limits](../Gamelib/Verification/Assignment/Limits.lean) | Budget conflicts and least-cost increases to flexible limits |
| [Assignment.Optimization](../Gamelib/Verification/Assignment/Optimization.lean) | All five optimization modules |
| [Assignment.Optimization.Alternatives](../Gamelib/Verification/Assignment/Optimization/Alternatives.lean) | List keys available at minimum cost and classify ties |
| [Assignment.Optimization.Costs](../Gamelib/Verification/Assignment/Optimization/Costs.lean) | Compute count penalties, score selections and check inclusive budgets |
| [Assignment.Optimization.Counts](../Gamelib/Verification/Assignment/Optimization/Counts.lean) | Check count intervals, measure shortages and excesses, and certify implications |
| [Assignment.Optimization.Feasibility](../Gamelib/Verification/Assignment/Optimization/Feasibility.lean) | Find a selection satisfying a final predicate and required or forbidden counts |
| [Assignment.Optimization.Minimum](../Gamelib/Verification/Assignment/Optimization/Minimum.lean) | Minimize a score under hard limits or balance count penalties |
| [Assignment.Path](../Gamelib/Verification/Assignment/Path.lean) | Minimum-cost paths through rows with forbidden transitions |
| [Assignment.Picks](../Gamelib/Verification/Assignment/Picks.lean) | Check a choice per row and pairwise compatibility, with proofs for filtering or dropping rows |
| [Assignment.Prefix](../Gamelib/Verification/Assignment/Prefix.lean) | [Isolate a conflict in the first failing prefix](../manual/Guide/Modeling/Placement.lean) and find single-row repairs for the full input |
| [Assignment.Shared](../Gamelib/Verification/Assignment/Shared.lean) | Shared resource costs, distinct key limits and keys forced by candidate rows |
| [Balance](../Gamelib/Verification/Balance.lean) | Repeatable gains, startup costs, growth limits and payoff comparisons |
| [Balance.Audit](../Gamelib/Verification/Balance/Audit.lean) | Review matchups, builds that players pick or avoid, stretches without growth, jumps in power (`Lab.leaps`), the worth of each upgrade for its price, upgrades without a use, goals of different players, luck, shares of wealth and the flow of money |
| [Balance.Cash](../Gamelib/Verification/Balance/Cash.lean) | Can a player buy, craft and sell for an endless profit? Starting money, profitable cycles, and enough money for each repeat |
| [Balance.Campaign](../Gamelib/Verification/Balance/Campaign.lean) | Follow players through stages in an order over days: tries, stars and gates, lives, coins, help that they buy, and the stage at which they stop |
| [Balance.Career](../Gamelib/Verification/Balance/Career.lean) | Spend the income of many runs on permanent upgrades. Measure wins by run number, runs without a purchase and stretches without progress |
| [Balance.Dial](../Gamelib/Verification/Balance/Dial.lean) | Judge a choice of an amount from measured results and their noise: best at an end, best inside the range, without effect or undecided. Compare the best amount between situations |
| [Balance.Draw](../Gamelib/Verification/Balance/Draw.lean) | Draw entries of a list by their weights with `Lab.Dice.pick` and `Lab.Dice.several` |
| [Balance.Edge](../Gamelib/Verification/Balance/Edge.lean) | Results of players with different cards, weapons or levels, cases in which a weaker player passes a better one, and the shares of skill and equipment |
| [Balance.Field](../Gamelib/Verification/Balance/Field.lean) | Compare characters, starts and items in rounds of everybody against everybody by their places |
| [Balance.Growth](../Gamelib/Verification/Balance/Growth.lean) | First step of a list of rewards at which the reward falls, or rises above a limit |
| [Balance.Roster](../Gamelib/Verification/Balance/Roster.lean) | A campaign with a squad, a crew or a team that stays: permanent loss (permadeath), recruits, growth, rest, pay and upgrades. Measure what a bad loss costs. Prove that no coin and no person gets lost in the books |
| [Balance.Lab](../Gamelib/Verification/Balance/Lab.lean) | Play a game with repeatable seeds. Compare win rates with a target, find useless choices, offers without worth, strong combinations and sensitive parameters, search for better values and compare versions |
| [Balance.Claim](../Gamelib/Verification/Balance/Claim.lean) | Decide a claim about the points of many games in blocks, and stop as soon as no other game can change the answer. A proof shows that the answer is the one of the complete run |
| [Balance.Stored](../Gamelib/Verification/Balance/Stored.lean) | Judge shares of won games, means and differences with 2.5 standard deviations to spare, and count the missing games. Keep the results of long trials with a mark of the design, and play their first games again in the build |
| [Balance.Levels](../Gamelib/Verification/Balance/Levels.lean) | Review a list of levels: new things, threats before their answer, win rates against targets, missing rests, skill, luck, near losses and every limit of moves from one set of games |
| [Balance.Luck](../Gamelib/Verification/Balance/Luck.lean) | Turn the rate of one game into the rate of a series, split it into luck and skill, find early decisions and comebacks, and compare a simulation with exact chances (`Lab.Forecast`) |
| [Balance.Metagame](../Gamelib/Verification/Balance/Metagame.lean) | Find cycles, shares of an equilibrium and choices that rule a field from a table of win rates |
| [Balance.Sample](../Gamelib/Verification/Balance/Sample.lean) | Play many seeds in parallel, mix a list by chance and count shares, means and win rates with draws. Stop a slow count as soon as its answer is certain |
| [Balance.Match](../Gamelib/Verification/Balance/Match.lean) | Compare the records of games between two sides: rate, first player, both seats of a pair, tables of all pairs and matches of several games |
| [Balance.Players](../Gamelib/Verification/Balance/Players.lean) | Computer players (bots, AI opponents, pilots) for any game in steps or ticks: by chance, greedy, one simple idea, look ahead with samples, choice of a plan, mistakes, unsteady aim and reaction delay. Hidden information through a view, two sides at the same time, games for one player, win rates, tables, stopped games, and the simple strategies that beat a sensible player. For exact answers in small games, use the solvers for finite games |
| [Balance.Party](../Gamelib/Verification/Balance/Party.lean) | Play a game in steps with any number of seats, together or in turns, with late players, a course for each seat and shares of wins. `Warfront.Contest` uses it |
| [Balance.Stages](../Gamelib/Verification/Balance/Stages.lean) | Find stages that end too many runs, lengths outside a range and choices that no plan or every plan wants |
| [Balance.Plans](../Gamelib/Verification/Balance/Plans.lean) | Search for a list of moves or a build order, and measure how often a search finds a planted fault |
| [Balance.Timed](../Gamelib/Verification/Balance/Timed.lean) | Rewards that only money reaches in the time, the hours of play for a price, and the exact chance and worst price of a drawn card |
| [Balance.TurnFlow](../Gamelib/Verification/Balance/TurnFlow.lean) | Prove a limit for the moves of a turn that change several resources, or name moves that can feed each other |
| [Balance.TurnPlay](../Gamelib/Verification/Balance/TurnPlay.lean) | Prove a limit for the plays of a turn over every order and every shuffle, or name the cards that can feed each other |
| [Branch](../Gamelib/Verification/Branch.lean) | All six transition modules |
| [Branch.Decision](../Gamelib/Verification/Branch/Decision.lean) | Check whether a decision row wins, loses priority or stays disabled |
| [Branch.Issues](../Gamelib/Verification/Branch/Issues.lean) | Find the shortest accepted trace with a step issue and relate it to the replay log |
| [Branch.Measurement](../Gamelib/Verification/Branch/Measurement.lean) | Score the transitions of a single replay |
| [Branch.Peak](../Gamelib/Verification/Branch/Peak.lean) | Maximize a transition score over reachable plays |
| [Branch.Reports](../Gamelib/Verification/Branch/Reports.lean) | Collect issues up to the first rejection and map diagnostics in order |
| [Branch.Transition](../Gamelib/Verification/Branch/Transition.lean) | Find a shortest path ending in a matching transition |
| [CostRoute](../Gamelib/Verification/CostRoute.lean) | The cheapest path if steps have different prices, such as terrain, time or danger. All cost queries, including minimum cost under a second resource limit |
| [CostRoute.Budget](../Gamelib/Verification/CostRoute/Budget.lean) | Track resource use and check prices under an inclusive cap |
| [CostRoute.Certificate](../Gamelib/Verification/CostRoute/Certificate.lean) | Check costs and lower bounds against a supplied distance table |
| [CostRoute.Replay](../Gamelib/Verification/CostRoute/Replay.lean) | Price a supplied path and resume from its endpoint and balance |
| [CostRoute.Result](../Gamelib/Verification/CostRoute/Result.lean) | Interpret a minimum price, cutoff or unreachable goal |
| [CostRoute.Search](../Gamelib/Verification/CostRoute/Search.lean) | `System.cheapestBy` finds the cheapest path for terrain costs or other prices of a step (Dijkstra search), with a limit on non-goal expansions |
| [Checkpoint](../Gamelib/Verification/Checkpoint.lean) | Shortest retry traces with incorrect saved or retained fields and retained records over searched inputs |
| [Cover](../Gamelib/Verification/Cover.lean) | Rotated footprints, exact covers and inventory packing with optional spare cells |
| [Cover.Basic](../Gamelib/Verification/Cover/Basic.lean) | Validate supplied footprints, check saved packings and compute free cells |
| [Cover.Capacity](../Gamelib/Verification/Cover/Capacity.lean) | Check reachable cells, footprint sizes and required coverage |
| [Cover.Conflict](../Gamelib/Verification/Cover/Conflict.lean) | Isolate incompatible items or required cells |
| [Cover.Overload](../Gamelib/Verification/Cover/Overload.lean) | Find regions where minimum demand exceeds capacity |
| [Cover.Placements](../Gamelib/Verification/Cover/Placements.lean) | Build a rectangular board or item in row order from the origin. A zero dimension gives no cells. Generate footprints from pivots and quarter turns. |
| [Cover.Search](../Gamelib/Verification/Cover/Search.lean) | Enumerate exact covers or find the first packing with optional free cells |
| [Cues.Recording](../Gamelib/Verification/Cues/Recording.lean) | Inspect a supplied recording for trigger and feedback errors without loading route search |
| [Cues](../Gamelib/Verification/Cues.lean) | Recording consistency and feedback audits across game transitions |
| [Cues.Basic](../Gamelib/Verification/Cues/Basic.lean) | Response rules, signal positions and diagnostic causes |
| [CueWindow](../Gamelib/Verification/CueWindow.lean) | Rolling feedback checks, replay audits and failure searches |
| [CueWindow.Tick](../Gamelib/Verification/CueWindow/Tick.lean) | Check one tick, identify duplicate or orphan IDs and retire expired windows |
| [CueWindow.Batch](../Gamelib/Verification/CueWindow/Batch.lean) | Run consecutive ticks, split recordings and inspect simultaneous failures |
| [CueWindow.Monitor](../Gamelib/Verification/CueWindow/Monitor.lean) | Track responses across inputs and bound retained windows by arrival rate and deadline |
| [CueWindow.Search](../Gamelib/Verification/CueWindow/Search.lean) | Find the shortest failing input sequence and verify batch monitor validity |
| [CueWindow.Stall](../Gamelib/Verification/CueWindow/Stall.lean) | Find repeatable pauses and bound consecutive inputs without a tick |
| [CueWindow.Timing](../Gamelib/Verification/CueWindow/Timing.lean) | All failure timing queries and their connection to replay audits |
| [CueWindow.Timing.Earliest](../Gamelib/Verification/CueWindow/Timing/Earliest.lean) | Minimize elapsed ticks to failure with an optional input budget |
| [CueWindow.Timing.Frontier](../Gamelib/Verification/CueWindow/Timing/Frontier.lean) | Compare elapsed time and input count across failing paths |
| [CueWindow.Timing.Replay](../Gamelib/Verification/CueWindow/Timing/Replay.lean) | Locate the first failure in a supplied recording and measure elapsed ticks |
| [Outcome](../Gamelib/Verification/Outcome.lean) | Classify search results for routes, saves, recovery, strategy, repair and other checks |
| [DesignDiff](../Gamelib/Verification/DesignDiff.lean) | Compare design revisions by key, flag broken references and trace dependent rows by distance |
| [DialogueKnowledge](../Gamelib/Verification/DialogueKnowledge.lean) | Find a shortest path to a line or visible reply in which a character knows too much. `auditKnowledgeAt` reads the node too, so it fits `Dialogue.Script.contextual`. Optional indexing for wide menus |
| [DialogueStory](../Gamelib/Verification/DialogueStory.lean) | Measure a branching script: every way, words and reading time, the chance of random replies, choices that change nothing later and the new text of a second play |
| [Dialogue](../Gamelib/Verification/Dialogue.lean) | Shortest paths to empty menus, ambiguous replies and missing inputs |
| [DialogueEndings](../Gamelib/Verification/DialogueEndings.lean) | Ending reachability, lists of ending IDs with playable examples, repeatable choices and shortest and longest conversations |
| [DialogueReward](../Gamelib/Verification/DialogueReward.lean) | Inspect a recorded path or search for the shortest path to a missed or repeated reward or a broken menu |
| [DialogueText](../Gamelib/Verification/DialogueText.lean) | Visible lines, locale and menu order for ambiguous replies, and state-dependent text budgets |
| [Disclosure](../Gamelib/Verification/Disclosure.lean) | Find the first excessive posterior risk on one path or across all supported scenarios |
| [Disclosure.Alternatives](../Gamelib/Verification/Disclosure/Alternatives.lean) | Find the shortest prefix that leaves too few possible secrets |
| [Disclosure.Observations](../Gamelib/Verification/Disclosure/Observations.lean) | Compare histories and list distinct secrets consistent with the clues. `Disclosure.possible` lists the culprits that a set of clues still allows |
| [Disclosure.Output](../Gamelib/Verification/Disclosure/Output.lean) | Check for premature reveals and return the first conflicting scenarios |
| [Disclosure.Posterior](../Gamelib/Verification/Disclosure/Posterior.lean) | Compute a posterior distribution or the conditional probability of one event |
| [Disclosure.Proofs](../Gamelib/Verification/Disclosure/Proofs.lean) | Ask which smallest sets of clues prove the solution, with `Needed` |
| [Economy](../Gamelib/Verification/Economy.lean) | Endless money loops, the steps and the money that lead to them, and the largest balance that a player can reach |
| [Evaluation](../Gamelib/Verification/Evaluation.lean) | Prepare questions and compute a report from external observations |
| [Evaluation.Basic](../Gamelib/Verification/Evaluation/Basic.lean) | Check criteria, evaluator IDs, revisions and evidence |
| [Evaluation.Brief](../Gamelib/Verification/Evaluation/Brief.lean) | Turn each review in a source brief into a separate prediction. Turn weak limits into short questions with decoys |
| [Evaluation.Json](../Gamelib/Verification/Evaluation/Json.lean) | Decode requests and responses and generate JSON schemas |
| [Evaluation.Policy](../Gamelib/Verification/Evaluation/Policy.lean) | Apply a quorum and prove when observations pass, fail or conflict |
| [Flow](../Gamelib/Verification/Flow.lean) | First-match replay, reachable states, duplicate actions, undeclared states and shortest inputs into traps. An empty stranded list proves that accepted traces can reach a goal |
| [Flow.Basic](../Gamelib/Verification/Flow/Basic.lean) | Definitions and proofs of the transition audit without the index that `Flow` gives to compiled code |
| [FlowRepair](../Gamelib/Verification/FlowRepair.lean) | Least-cost additional transitions that preserve accepted traces and restore a route to a goal from every reachable state |
| [FlowRoute](../Gamelib/Verification/FlowRoute.lean) | Shortest destination and trap traces, button availability via `Gamelib.Verification.Observation` and minimal button changes across reachable screens |
| [FlowRoute.Buttons](../Gamelib/Verification/FlowRoute/Buttons.lean) | Apply, retry and batch button edits without a transition table |
| [FlowRoute.Indexed](../Gamelib/Verification/FlowRoute/Indexed.lean) | Index state and input bindings for repeated replays and shortest input searches |
| [FlowRoute.Search](../Gamelib/Verification/FlowRoute/Search.lean) | Shortest inputs to a destination or trap and all states reachable after entry |
| [Focus](../Gamelib/Verification/Focus.lean) | Shortest routes to widgets, exits and opposite-key failures |
| [Focus.Audit](../Gamelib/Verification/Focus/Audit.lean) | Unreachable widgets and focus traps in a device-specific scope, with replay proofs |
| [Focus.Repair](../Gamelib/Verification/Focus/Repair.lean) | Minimum-cost moves that preserve existing bindings and give every reachable widget an escape route |
| [Focus.Basic](../Gamelib/Verification/Focus/Basic.lean) | Single-screen movement and opposite-key checks |
| [Focus.Trap](../Gamelib/Verification/Focus/Trap.lean) | Shortest inputs into a device-specific focus trap, entry widget and remaining destinations |
| [Generation](../Gamelib/Verification/Generation.lean) | Playability checks and weighted content audits |
| [Generation.Audit](../Gamelib/Verification/Generation/Audit.lean) | Count distinct signatures and measure diversity among passing draws |
| [Generation.Screen](../Gamelib/Verification/Generation/Screen.lean) | Check positive-weight rows once and retain accepted rows and rejection reasons |
| [InputParity](../Gamelib/Verification/InputParity.lean) | Shortest mixed key and click sequences exposing input disagreements, exposed button pixels and substitution of matching inputs |
| [InputParity.Basic](../Gamelib/Verification/InputParity/Basic.lean) | Compare individual key and click pairs at one focus position |
| [Inquiry](../Gamelib/Verification/Inquiry.lean) | Adaptive question trees with minimum worst-case depth or cost, as in twenty questions. For clues and suspects use `Disclosure.possible`, and for places to search use `AreaMap` |
| [Inquiry.Ambiguity](../Gamelib/Verification/Inquiry/Ambiguity.lean) | Find scenarios with distinct secrets and identical replies |
| [Inquiry.Audit](../Gamelib/Verification/Inquiry/Audit.lean) | Trace one path or report the first failing scenario in a supplied tree |
| [Inquiry.Bounds](../Gamelib/Verification/Inquiry/Bounds.lean) | Lower bounds on question count and spending |
| [Inquiry.Replay](../Gamelib/Verification/Inquiry/Replay.lean) | Run a fixed tree and specify which scenarios it solves |
| [Inquiry.Search](../Gamelib/Verification/Inquiry/Search.lean) | Search under both limits and minimize worst-case depth or cost |
| [Inspection.Conflict](../Gamelib/Verification/Inspection/Conflict.lean) | Explain why no target tick fits with an empty clip, one impossible constraint or two disjoint windows |
| [Inspection.Evidence](../Gamelib/Verification/Inspection/Evidence.lean) | Check one mounted revision or compare measurements across two mounted revisions |
| [Inspection.Markers](../Gamelib/Verification/Inspection/Markers.lean) | Compare animation, sound and effect markers on different tick grids with exact signed offsets |
| [Inspection.Placement](../Gamelib/Verification/Inspection/Placement.lean) | Find the target ticks that satisfy one or more signed lag intervals and suggest the nearest tick |
| [Inspection](../Gamelib/Verification/Inspection.lean) | Checks on image and mesh measurements |
| [Ledger](../Gamelib/Verification/Ledger.lean) | Ordered exchanges, unexplained item counts and replay balances |
| [Ledger.Inventory](../Gamelib/Verification/Ledger/Inventory.lean) | Compare stock before and after ordered exchanges and identify the first unpaid exchange or mismatched count |
| [LinearTime](../Gamelib/Verification/LinearTime.lean) | LTL counterexamples over finite models with optional fairness assumptions |
| [LoopRoute](../Gamelib/Verification/LoopRoute.lean) | Endless combos, endless turns and other chains without an end: find a loop that can repeat, the longest run of steps, or prove a limit. Check recorded runs |
| [LoopRoute.Basic](../Gamelib/Verification/LoopRoute/Basic.lean) | [Check a recorded loop or run](../manual/Guide/Search.lean) and prove that a loop yields runs of any exact length |
| [LoopRoute.Limit](../Gamelib/Verification/LoopRoute/Limit.lean) | Find a shortest replay exceeding a consecutive input cap |
| [LoopRoute.Longest](../Gamelib/Verification/LoopRoute/Longest.lean) | Find a longest qualifying run or a repeatable loop during state discovery, such as the longest combo, an endless combo or an endless turn |
| [LoopRoute.Search](../Gamelib/Verification/LoopRoute/Search.lean) | Minimize the combined length of a setup and one nonempty loop |
| [Markov](../Gamelib/Verification/Markov.lean) | Competing outcomes, first-hit probabilities by deadline, hitting times and stationary distributions |
| [Markov.Basic](../Gamelib/Verification/Markov/Basic.lean) | Check a proposed stationary law, inspect positive-weight edges or freeze terminal states |
| [Markov.Deadline](../Gamelib/Verification/Markov/Deadline.lean) | Compute cumulative hit probabilities, prove bounds and recover first-hit probabilities and mean elapsed steps |
| [Markov.Passage](../Gamelib/Verification/Markov/Passage.lean) | Solve for first-hit probabilities, passage times and competing terminal outcomes |
| [Markov.Power](../Gamelib/Verification/Markov/Power.lean) | Compute exact transition distributions and first-hit probabilities by repeated squaring |
| [Markov.Stationary](../Gamelib/Verification/Markov/Stationary.lean) | Solve for a unique stationary law and check the balance equations |
| [Matching](../Gamelib/Verification/Matching.lean) | Count bounds, pair constraints, minimum-cost assignments and proofs of infeasibility |
| [Matching.Basic](../Gamelib/Verification/Matching/Basic.lean) | Check eligible owners, counts, pair constraints and certificates of infeasibility |
| [Matching.Minimum](../Gamelib/Verification/Matching/Minimum.lean) | Minimize assignment costs with optional prefix bounds |
| [Matching.Pairs](../Gamelib/Verification/Matching/Pairs.lean) | Find assignments with optional pair constraints and exhaustive fallback |
| [Matching.Solve](../Gamelib/Verification/Matching/Solve.lean) | Find owners or return a shortage or overload certificate |
| [Migration](../Gamelib/Verification/Migration.lean) | Save conversion, progress checks, continuation replay and chained upgrades |
| [Migration.Basic](../Gamelib/Verification/Migration/Basic.lean) | Check one state, translate continuations and compose version upgrades without route search |
| [Modal](../Gamelib/Verification/Modal.lean) | Focus paths, opposite key checks, shortest nesting overflows and proofs of repeatable caller growth |
| [Model](../Gamelib/Verification/Model.lean) | Finite graphs, temporal checks, progress ranks and playability of input recordings |
| [Model.Basic](../Gamelib/Verification/Model/Basic.lean) | State lists, transition closure, dead ends and invariants |
| [Model.CTL](../Gamelib/Verification/Model/CTL.lean) | Branching time evaluation, playability and trap regions |
| [Model.Formula](../Gamelib/Verification/Model/Formula.lean) | CTL syntax and derived operators |
| [Model.Inputs](../Gamelib/Verification/Model/Inputs.lean) | Recover inputs for a state path and replay each prefix |
| [Model.Lasso](../Gamelib/Verification/Model/Lasso.lean) | LTL evaluation and fairness on repeating traces |
| [Model.Predecessors](../Gamelib/Verification/Model/Predecessors.lean) | Backward reachability and its equivalence to paths on closed state lists |
| [Model.Shortest](../Gamelib/Verification/Model/Shortest.lean) | Path replay, shortest paths, minimality and unreachable targets |
| [Model.Softlock](../Gamelib/Verification/Model/Softlock.lean) | Shortest paths to closed traps and agreement with playability |
| [Model.SoftlockInputs](../Gamelib/Verification/Model/SoftlockInputs.lean) | Shortest recordings with no escape under fixed or state-dependent menus |
| [Model.System](../Gamelib/Verification/Model/System.lean) | Graph paths, accepted recordings and safety certificates for fixed or state-dependent menus |
| [VariantBudget](../Gamelib/Verification/VariantBudget.lean) | Live variant strategies with cumulative visit and transition costs |
| [VariantCost](../Gamelib/Verification/VariantCost.lean) | Minimum-cost sequences of variants with required endings |
| [VariantStrategy](../Gamelib/Verification/VariantStrategy.lean) | Opening variants and live responses to every playable branch |
| [VariantPlan](../Gamelib/Verification/VariantPlan.lean) | Allowed variant sequences, surviving choices and shortest conflicting recordings |
| [Mounts](../Gamelib/Verification/Mounts.lean) | All mount checks, replay reports and inventory ledgers |
| [Mounts.Appearance](../Gamelib/Verification/Mounts/Appearance.lean) | Find broken attachment paths and failed visual rules across reachable states |
| [Mounts.Basic](../Gamelib/Verification/Mounts/Basic.lean) | Check one state, required roots or a single transition |
| [Mounts.Slots](../Gamelib/Verification/Mounts/Slots.lean) | Find a shortest route to a broken slot or a mismatch between expected and actual equipment |
| [Mounts.Replay](../Gamelib/Verification/Mounts/Replay.lean) | Inspect first or complete reports and find a shortest failing replay |
| [Mounts.Ledger](../Gamelib/Verification/Mounts/Ledger.lean) | Verify pooled counts, owner handoffs and slot changes against ordered exchanges with list or hash map counts |
| [MountWaivers](../Gamelib/Verification/MountWaivers.lean) | Shared exceptions across listed or reachable states and transition reports |
| [Observation](../Gamelib/Verification/Observation.lean) | All observation and input modules |
| [Observation.Attempts](../Gamelib/Verification/Observation/Attempts.lean) | Check a single input trace through the first rejection |
| [Observation.Availability](../Gamelib/Verification/Observation/Availability.lean) | Shortest rejected button presses and hidden accepted inputs, with optional caching for wide menus |
| [Observation.Coverage](../Gamelib/Verification/Observation/Coverage.lean) | Use bounded exclusions and complete action lists to prove input and availability rules |
| [Observation.Diagnosis](../Gamelib/Verification/Observation/Diagnosis.lean) | Locate the first visible mismatch on a supplied input trace |
| [Observation.Difference](../Gamelib/Verification/Observation/Difference.lean) | Locate the first visible difference on one trace or search for a shortest distinguishing trace |
| [Observation.Inputs](../Gamelib/Verification/Observation/Inputs.lean) | Find shortest failing attempts with fixed or state-dependent choices |
| [Observation.Reconstruction](../Gamelib/Verification/Observation/Reconstruction.lean) | Recover inputs from a recording and check uniqueness |
| [Observation.Recording](../Gamelib/Verification/Observation/Recording.lean) | Project states and signals, record accepted steps and capture complete runs |
| [Observation.Reports](../Gamelib/Verification/Observation/Reports.lean) | Recover the setup, prior state and final response, then transform the diagnostic |
| [Orbit](../Gamelib/Verification/Orbit.lean) | Does a machine, a belt or a factory without player input stop, jam (deadlock) or repeat? Find its steady rate from one repeat, and the first time at which stores run out |
| [Orbit.Basic](../Gamelib/Verification/Orbit/Basic.lean) | `Orbit.scan` runs a fixed rule step by step until it stops or repeats a state. Find a deadlock with its reason, the length of the cycle, and the state at any later time |
| [Orbit.Repeat](../Gamelib/Verification/Orbit/Repeat.lean) | Find the round in which a game repeats itself for ever, such as a deadlock or the steady rate of a factory, with only two states in memory. The proof shows that `Orbit.scan` gives the same answer |
| [Orbit.Totals](../Gamelib/Verification/Orbit/Totals.lean) | Signed totals over successful transitions and complete cycles |
| [Orbit.Reserve](../Gamelib/Verification/Orbit/Reserve.lean) | Minimum opening stock, recurring losses and funding checks for multiple stock levels |
| [Orbit.Shortage](../Gamelib/Verification/Orbit/Shortage.lean) | First negative balance, including shortages after many cycles |
| [Production](../Gamelib/Verification/Production.lean) | Minimal grants, shortest crafting plans, production cycles and inventory bounds |
| [Production.Audit](../Gamelib/Verification/Production/Audit.lean) | Certify inventory bounds or a repeatable production cycle |
| [Production.Planning](../Gamelib/Verification/Production/Planning.lean) | Find shortest plans, minimum grants and tradeoffs between grants and step counts |
| [Production.Requirements](../Gamelib/Verification/Production/Requirements.lean) | Check a fixed recipe sequence and calculate the minimum stock for a final inventory goal |
| [Progress](../Gamelib/Verification/Progress.lean) | Proofs of finite paths from reachable states to a goal |
| [Reachability](../Gamelib/Verification/Reachability.lean) | Route queries, path checks and certificates |
| [Reachability.Alternatives](../Gamelib/Verification/Reachability/Alternatives.lean) | Search for a route other than a specified path |
| [Reachability.Certificate](../Gamelib/Verification/Reachability/Certificate.lean) | Verify a supplied route, cutoff or unreachability claim against a distance table |
| [Reachability.Cover](../Gamelib/Verification/Reachability/Cover.lean) | Transfer search guarantees from representative inputs to the full input set |
| [Reachability.Exclusion](../Gamelib/Verification/Reachability/Exclusion.lean) | Verify distance tables that exclude goals through a depth limit or at every depth |
| [Reachability.Explore](../Gamelib/Verification/Reachability/Explore.lean) | Explore reachable states and recover candidate paths in input order |
| [Reachability.Issues](../Gamelib/Verification/Reachability/Issues.lean) | Find a shortest route to a state with a diagnostic |
| [Reachability.Menu](../Gamelib/Verification/Reachability/Menu.lean) | Shortest setup for an omitted accepted input and proofs of menu coverage |
| [Reachability.Path](../Gamelib/Verification/Reachability/Path.lean) | Replay a path and check the inputs available at each state |
| [Reachability.Permitted](../Gamelib/Verification/Reachability/Permitted.lean) | Per-state input menus, fixed lists and coverage of reachable steps. Re-exported by Reachability.Path |
| [Reachability.Peak](../Gamelib/Verification/Reachability/Peak.lean) | Find a shortest path to the maximum score with fixed or state-dependent inputs, such as the strongest combo or the greatest damage of one turn |
| [Reachability.Result](../Gamelib/Verification/Reachability/Result.lean) | Read route outcomes, extract diagnostics and state path guarantees |
| [Reachability.Resume](../Gamelib/Verification/Reachability/Resume.lean) | Resume breadth-first search after a budget of state expansions and recover a path to a discovered state |
| [Reachability.Search](../Gamelib/Verification/Reachability/Search.lean) | Check shortest routes and exclusions for fixed or state-dependent inputs |
| [RecipeCost](../Gamelib/Verification/RecipeCost.lean) | Sequential recipe costs, inclusive budgets and global cost bounds |
| [Recovery](../Gamelib/Verification/Recovery.lean) | All five recovery modules |
| [Recovery.Analysis](../Gamelib/Verification/Recovery/Analysis.lean) | Find traps or certify recovery from all reachable states or selected triggers |
| [Recovery.Budget](../Gamelib/Verification/Recovery/Budget.lean) | Find a shortest setup that exceeds a state-dependent return budget |
| [Recovery.Certificate](../Gamelib/Verification/Recovery/Certificate.lean) | Check distance tables and extract shortest paths and first actions |
| [Recovery.FromState](../Gamelib/Verification/Recovery/FromState.lean) | Use the answers of `System.recovery` for each state that a run can reach from a given state |
| [Recovery.Paths](../Gamelib/Verification/Recovery/Paths.lean) | Restrict return moves and replay both legs in signal order |
| [Recovery.Worst](../Gamelib/Verification/Recovery/Worst.lean) | Find the longest minimum return and a shortest setup that requires it |
| [Recurrence](../Gamelib/Verification/Recurrence.lean) | Rank certificates that exclude infinite counterexamples |
| [Relocation](../Gamelib/Verification/Relocation.lean) | Ordered subtree moves, grants, consumption, roster changes and item balances |
| [Relocation.Audit](../Gamelib/Verification/Relocation/Audit.lean) | Check mounts, item balances and roster membership across game transitions and replays |
| [Relocation.Diagnostics](../Gamelib/Verification/Relocation/Diagnostics.lean) | Prove which edit first fails and distinguish edit failures from final snapshot differences |
| [Relocation.Loadout](../Gamelib/Verification/Relocation/Loadout.lean) | Expand equipped arrivals and departures in dependency order |
| [Relocation.Moves](../Gamelib/Verification/Relocation/Moves.lean) | Validate ordered subtree moves against complete placements and a fixed roster |
| [Relocation.Path](../Gamelib/Verification/Relocation/Path.lean) | Rebase the paths of a moved attachment and its descendants |
| [Relocation.Placement](../Gamelib/Verification/Relocation/Placement.lean) | Mix moves with item grants and consumption and prove item balances |
| [Relocation.Roster](../Gamelib/Verification/Relocation/Roster.lean) | Check joins, departures and equipment edits in one ordered stream |
| [Repair](../Gamelib/Verification/Repair.lean) | Required requests, weighted preferences and a proof of minimum cost |
| [Repair.Counts](../Gamelib/Verification/Repair/Counts.lean) | Enforce required counts and charge for unmet count preferences |
| [Repair.Preferences](../Gamelib/Verification/Repair/Preferences.lean) | Minimize the penalty of missed preferences with a caller-supplied solver |
| [Repair.Rows](../Gamelib/Verification/Repair/Rows.lean) | Diagnose fixed row requests and minimize the cost of the remaining preferences |
| [Replay](../Gamelib/Verification/Replay.lean) | Proofs that finite loop evaluation agrees with infinite runs at every time |
| [ReplayAudit](../Gamelib/Verification/ReplayAudit.lean) | Opening conditions, ordered transition errors, shortest matching failures and list and hash comparisons of snapshot errors by key with original records |
| [ReplayAudit.Basic](../Gamelib/Verification/ReplayAudit/Basic.lean) | Search for a shortest audit failure. Re-exports ReplayAudit.Inspect |
| [ReplayAudit.Inspect](../Gamelib/Verification/ReplayAudit/Inspect.lean) | Check initial and transition conditions, combine audits and inspect the first stop on a supplied log |
| [ReplayAudit.Changes](../Gamelib/Verification/ReplayAudit/Changes.lean) | Track changes or increases in diagnostic counts across accepted inputs |
| [ReplayAudit.Delta](../Gamelib/Verification/ReplayAudit/Delta.lean) | Compare two diagnostic lists by key without importing a simulation or search |
| [ReplayAudit.Stops](../Gamelib/Verification/ReplayAudit/Stops.lean) | Find the shortest matching stop and trim a recording to that input |
| [ReplayAudit.Timeline](../Gamelib/Verification/ReplayAudit/Timeline.lean) | Collect and filter ordered diagnostics across an entire recording |
| [Residency](../Gamelib/Verification/Residency.lean) | Peak memory, cumulative usage, loading costs, transition conflicts and weighted preferences |
| [Residency.Memory](../Gamelib/Verification/Residency/Memory.lean) | Peak and cumulative memory for shared assets |
| [Residency.Loading](../Gamelib/Verification/Residency/Loading.lean) | Count acquisitions and find peak loading costs across a history |
| [Residency.Transitions](../Gamelib/Verification/Residency/Transitions.lean) | Resolve transition conflicts and compare weighted preferences |
| [Response](../Gamelib/Verification/Response.lean) | Online controller synthesis, safe state sets and inconclusive searches |
| [Rig](../Gamelib/Verification/Rig.lean) | Skeleton, skin, animation clip and keyframe checks |
| [Save](../Gamelib/Verification/Save.lean) | Save restoration, encoding collisions and replay after conversion |
| [Save.Basic](../Gamelib/Verification/Save/Basic.lean) | Save encoders, decoders, exact restoration and single-state diagnostics |
| [Save.Batch](../Gamelib/Verification/Save/Batch.lean) | Convert a list in order or collect all failed record positions and reasons |
| [Save.Chain](../Gamelib/Verification/Save/Chain.lean) | Compare direct conversion with two conversions through a saved intermediate state |
| [Save.Checkpoints](../Gamelib/Verification/Save/Checkpoints.lean) | Try restoration at the initial state and after each accepted input without changing the run |
| [Save.Collision](../Gamelib/Verification/Save/Collision.lean) | Shortest colliding recordings, indexed search and combined length guarantees |
| [Save.Commands](../Gamelib/Verification/Save/Commands.lean) | Interleave inputs and reloads and prove an invariant over their reachable states |
| [Save.Conversion](../Gamelib/Verification/Save/Conversion.lean) | Check retained progress and target decoding before returning upgraded data |
| [Save.Drift](../Gamelib/Verification/Save/Drift.lean) | Visible changes after reloading and their relation to exact restoration failures |
| [Save.Envelope](../Gamelib/Verification/Save/Envelope.lean) | Check the version, payload checksum and decoder result in order |
| [Save.Index](../Gamelib/Verification/Save/Index.lean) | Interleave writes and lookups using a hash table of changed slots |
| [Save.Loss](../Gamelib/Verification/Save/Loss.lean) | Shortest paths to failed checkpoints with fixed or state-dependent inputs |
| [Save.Migration](../Gamelib/Verification/Save/Migration.lean) | Convert old saves and resume play with translated inputs and signals |
| [Save.Recovery](../Gamelib/Verification/Save/Recovery.lean) | Validate the session copy and retain its error when loading the durable record |
| [Save.Reload](../Gamelib/Verification/Save/Reload.lean) | Inspect completion, rejection and restoration failures. Replay reports count from zero and firstLoss counts from one |
| [Save.Repair](../Gamelib/Verification/Save/Repair.lean) | Find individual reloads whose correction restores the observed recording |
| [Save.Restore](../Gamelib/Verification/Save/Restore.lean) | Compare a restored state with the original under caller-defined rules |
| [Save.Slots](../Gamelib/Verification/Save/Slots.lean) | Track independent save locations and restart all slots together |
| [Save.Storage](../Gamelib/Verification/Save/Storage.lean) | Compare the current save with the record that survives a restart |
| [Save.Upgrade](../Gamelib/Verification/Save/Upgrade.lean) | Check the source round trip and prove continuation replay after a successful upgrade |
| [Save.UpgradeSearch](../Gamelib/Verification/Save/UpgradeSearch.lean) | Find the shortest path to a permitted checkpoint that fails conversion |
| [Search](../Gamelib/Verification/Search.lean) | Shared inputs, bounded counterexamples, state checks and contract failures |
| [Search.Trace](../Gamelib/Verification/Search/Trace.lean) | Enumerate accepted input histories, find counterexamples and compare systems |
| [SignalRoute](../Gamelib/Verification/SignalRoute.lean) | Shortest inputs matching an exact signal sequence and final state condition |
| [StateSet](../Gamelib/Verification/StateSet.lean) | State membership and minimum input counts with fixed or state-dependent choices |
| [StateSet.Certificate](../Gamelib/Verification/StateSet/Certificate.lean) | Check a supplied distance table and diagnose invalid rows without importing exploration |
| [Stream](../Gamelib/Verification/Stream.lean) | LTL semantics on infinite runs and consistent temporal annotations |
| [TableAudit](../Gamelib/Verification/TableAudit.lean) | Check supplied rows and choose a missing key by hash traversal or reference order |
| [Temporal](../Gamelib/Verification/Temporal.lean) | Response deadlines and progress on every path |
| [Tradeoffs](../Gamelib/Verification/Tradeoffs.lean) | Search for paths that minimize price and resource use |
| [Tradeoffs.Certificate](../Gamelib/Verification/Tradeoffs/Certificate.lean) | Verify candidate paths and coverage using per-state cost bounds |
| [Tradeoffs.Plans](../Gamelib/Verification/Tradeoffs/Plans.lean) | Compare supplied plans and query a budget index without a transition system |
| [Tradeoffs.Spec](../Gamelib/Verification/Tradeoffs/Spec.lean) | Prove which cost pairs belong on a frontier and which paths minimize price under a budget |
| [Witness.Search](../Gamelib/Verification/Witness/Search.lean) | Find an infinite path that avoids a goal, including cycles with an available exit |
| [Witness](../Gamelib/Verification/Witness.lean) | Infinite goal avoidance. Re-exports Model and Model.Softlock |
| [Balance.Choice](../Gamelib/Verification/Balance/Choice.lean) | Check whether a choice of the player is a real choice, and whether a loop of tries keeps its pull |
| [Balance.Strong](../Gamelib/Verification/Balance/Strong.lean) | Strong computer players, and the question whether a balance result still changes with skill. * `Lab.Thinker.player` searches with tries: chance, any number of seats, moves at the same time and hidden information |
| [Balance.Strong.Learn](../Gamelib/Verification/Balance/Strong/Learn.lean) | Players that improve. Give the numbers of a player as `Knob`s, for example the weights of its features, and a function that plays one game with these numbers |
| [Balance.Strong.Roles](../Gamelib/Verification/Balance/Strong/Roles.lean) | A search for weak spots in a game with roles. A role is a side, a character, a team or an opening. Give a `Roles` with the names, the usual player of each role, its `Knob`s and one game with a seed. Then ask three questions |
| [Balance.Strong.Score](../Gamelib/Verification/Balance/Strong/Score.lean) | Results of many games in points, and a ladder of players with a growing budget. A won game counts 1000 points, a lost game 1000 below zero, and a draw zero. A game for money can count its stake in the same way |
| [Balance.Strong.Search](../Gamelib/Verification/Balance/Strong/Search.lean) | A strong player for any game of `Lab.Party`: turns or moves at the same time, chance, any number of seats and hidden cards. The player imagines a whole state that fits its view, tries a line of moves in it, and repeats this |
| [Balance.Strong.Study](../Gamelib/Verification/Balance/Strong/Study.lean) | Learn a whole small game by play against itself, before the first real game. Each view gets a mix of moves. A move that would have been better than the mix gets more weight |

#### Verification imports

**Search and models**

| You need | Import |
|---|---|
| Bounded search for a counterexample | `Gamelib.Verification.Search.Trace` |
| Search with contracts and shortest breaches | `Gamelib.Verification.Search` |
| Paths without temporal formulas | `Gamelib.Verification.Model.Shortest` |
| `Model.holds`, `Model.satisfying`, `Model.playable` | `Gamelib.Verification.Model.CTL` |
| Infinite runs | `Gamelib.Verification.Model.Lasso` |
| Trap witnesses | `Gamelib.Verification.Model.Softlock` |
| The full API for finite models | `Gamelib.Verification.Model` |
| Witnesses for avoidance | `Gamelib.Verification.Witness` |
| The audit of generated content | `Gamelib.Verification.Generation` |
| Weighted checks of generated content | `Gamelib.Verification.Generation.Screen` |
| Profit cycles, growth and strategy dominance | `Gamelib.Verification.Balance` |
| Simulated games | `Gamelib.Verification.Balance.Lab` |

**Routes, recordings and recovery**

| You need | Import |
|---|---|
| All route queries | `Gamelib.Verification.Reachability` |
| `findRoute`, `findRouteBy` | `Gamelib.Verification.Reachability.Search` |
| `System.peak` | `Gamelib.Verification.Reachability.Peak` |
| All transition queries | `Gamelib.Verification.Branch` |
| Decision rows | `Gamelib.Verification.Branch.Decision` |
| All loop and run checks | `Gamelib.Verification.LoopRoute` |
| `findLoop` | `Gamelib.Verification.LoopRoute.Search` |
| `findRunOver` | `Gamelib.Verification.LoopRoute.Limit` |
| `longestRun` | `Gamelib.Verification.LoopRoute.Longest` |
| `cheapest`, `cheapestBy` | `Gamelib.Verification.CostRoute.Search` |
| Searches with a second resource limit | `Gamelib.Verification.CostRoute` |
| All recovery checks | `Gamelib.Verification.Recovery` |
| The longest minimum return | `Gamelib.Verification.Recovery.Worst` |
| A budget for the return | `Gamelib.Verification.Recovery.Budget` |
| State queries of a routine | `Gamelib.Verification.Orbit.Basic` |
| Cumulative changes of a routine | `Gamelib.Verification.Orbit.Totals` |
| All orbit checks | `Gamelib.Verification.Orbit` |

**Inputs and focus**

| You need | Import |
|---|---|
| All recording and input checks | `Gamelib.Verification.Observation` |
| `InputReport.map` | `Gamelib.Verification.Observation.Reports` |
| Proofs of availability | `Gamelib.Verification.Observation.Coverage` |
| Displayed buttons, `diagnoseAvailabilityByIndexed` | `Gamelib.Verification.Observation.Availability` |
| Inputs from a recording | `Gamelib.Verification.Observation.Reconstruction` |
| The difference of two games, `findDifference` | `Gamelib.Verification.Observation.Difference` |
| A key and a click at one position | `Gamelib.Verification.InputParity.Basic` |
| Mixed replay and exposed pixels | `Gamelib.Verification.InputParity` |
| Click mismatches | `Gamelib.Interaction.Pointer.Click` |
| Keyboard searches and action logs | `Gamelib.Verification.Activation` |
| All stranded widgets | `Gamelib.Verification.Focus.Audit` |
| One focus trap | `Gamelib.Verification.Focus.Trap` |
| `focusPaths`, `findFocusReturnIssue` | `Gamelib.Verification.Focus` |
| Nested dialogs | `Gamelib.Verification.Modal` |
| Clicks and keys in one replay | `Gamelib.Interaction.Focus.Mixed` |
| `followTickets` for ticket logs | `Gamelib.Verification.AttemptPatch.Search` |
| Ticket logs with seeds | `Gamelib.Verification.AttemptPatch` |

**Items, production and mounts**

| You need | Import |
|---|---|
| `firstMissingItem?`, `Exchange.discrepancy?` | `Gamelib.Verification.Ledger.Inventory` |
| Ledgers with replay | `Gamelib.Verification.Ledger` |
| All crafting checks | `Gamelib.Verification.Production` |
| Bounds of the inventory and growth cycles | `Gamelib.Verification.Production.Audit` |
| `MountPlan.findIssue` | `Gamelib.Verification.Mounts.Replay` |
| Inventory audits of mounts | `Gamelib.Verification.Mounts.Ledger` |
| All mount checks | `Gamelib.Verification.Mounts` |

**Assignments and covers**

| You need | Import |
|---|---|
| The full assignment API | `Gamelib.Verification.Assignment` |
| `solve` | `Gamelib.Verification.Assignment.Basic` |
| `solveAt` | `Gamelib.Verification.Assignment.Constraints` |
| The costs of a selection | `Gamelib.Verification.Assignment.Optimization.Costs` |
| `minimizeWithin`, `minimizeWith` | `Gamelib.Verification.Assignment.Optimization.Minimum` |
| `optimalSupport`, `classifyMinimumBy` | `Gamelib.Verification.Assignment.Optimization.Alternatives` |
| All optimization modules | `Gamelib.Verification.Assignment.Optimization` |
| The check of a proposed cover | `Gamelib.Verification.Cover.Basic` |
| Rotations | `Gamelib.Verification.Cover.Placements` |
| The reason why no cover exists | `Gamelib.Verification.Cover.Conflict` |
| All cover checks | `Gamelib.Verification.Cover` |

#### Saves

Use `Gamelib.Verification.Migration.Basic` to check a state with `diagnose` or prove that a compatible update supports a translated continuation. `Gamelib.Verification.Save.Migration` imports this smaller module. Add `Gamelib.Verification.Migration` for `findFailure` or `compatible_of_unreachable`. The full `Gamelib.Verification.Save` import includes the search.

`Gamelib.Verification.Save.Repair` imports `Gamelib.Verification.Observation.Diagnosis` for single-trace comparisons. Add `Gamelib.Verification.Observation.Difference` for `findDifference`, `RouteResult`, `Check` and `Std.HashMap`. The full `Gamelib.Verification.Save` import includes both.

Use `Save.Storage` to model one save slot. Use `SaveSlot.checkWrite` with a loader and a predicate on the outcome and both reads. Each outcome starts from the same slot. Supply the outcome of each write. A `.sessionOnly` write takes precedence over the durable record until a restart or a `.persisted` write. A `.failed` write leaves both records intact. For any finite write history, `read_restart_writes` gives the last durable value or the initial durable record if no write persisted. The model performs no storage I/O.

Use `slot.readOwned? owner` when each record stores its owner first. A record of another owner gives `none`, as does an empty slot. A temporary record of another owner hides the durable record. Use `slot.restart.readOwned? owner` to read only durable data.

Use `SaveSlot.consume` for a single-use suspend record. It returns the visible record and a new empty slot. Continue with the returned slot. Both the temporary and durable copies are absent, even after a restart. This operation models a successful removal and does not delete files.

Use `target.importIfEmpty? source convert outcome` to protect an occupied slot. The converter reads the visible record. Use `source.restart` for durable data only. An occupied target, missing source or rejected conversion returns `none`. A failed write returns `some` of the unchanged target.

Use `Save.Slots` for multiple locations. Each lookup after `slots.writes history` scans the batch once and applies only writes for that key. Restart clears every temporary copy.

Use `slots.latest? keys timestamp` for a Continue command. Supply keys in tie order and use one time unit for all records. The first visible record with the greatest timestamp wins. A temporary copy hides the durable record even when the copy is older. An empty list or a list of empty slots gives `none`. This check does not decode or validate records.

Use `slots.latestValid? keys valid timestamp` to skip saves that fail your test. For example, reject a room that the current map no longer contains. The same tie rule applies. If no visible record passes, the result is `none`. A rejected temporary copy still hides the durable copy. Use `SaveSlot.recover` to try both copies in one slot.

For long streams of individual writes and reads, start with `slots.index` before the first write. Repeated calls to `SaveSlots.write` can exhaust the stack on a later lookup. The index keeps the original slots for untouched keys and one override per successfully written key. Restart visits the overrides and hides temporary data in the original slots. Use `toSlots` to pass a snapshot to existing checks.

For a plain codec, `codec.readChecked` returns the decoded state or the unreadable record. Use `Save.Recovery` to validate a slot with a function such as `codec.readEnvelope version digest`. A fallback returns the session error and the durable state. Rejection reports an error for each present record. Recovery leaves both records intact, so `slot.read` still selects a corrupt session copy until restart or replacement.

Given stored data, use `Save.Conversion` for `migration.checkedConvert source target data`. It reports the first failure in this order. The source decoder must read the record and the loader must accept the state. The progress check must pass, and the target decoder must recover the migrated state exactly. Use `checkedWrite` if you already have the decoded state. `convertSave` stops after encoding and can return a record the new decoder rejects.

Given the original state, use `Save.Upgrade` for `migration.checkpointIssue? source target state`. It checks the old format first, so a lost item in the old save cannot pass unnoticed. `resume_checked` requires a reachable checkpoint and compatible game rules in addition to a clean report. It covers every continuation accepted from that checkpoint and preserves translated signal order.

Use `Save.Batch` for an existing list of records. `checkedBatch` returns all outputs in order or the first failing zero-based index and its reason. `conversionIssues` returns every failure, including duplicates. Neither operation checks whether gameplay can produce those records.

Use `Save.UpgradeSearch` for reachable checkpoints. `findCheckpointIssue` takes a fixed input list and `findCheckpointIssueBy` takes a menu for each state. The depth limit counts actions from the original starting state. The search visits states with saving disabled but tests the upgrade only where saving is allowed. A cutoff leaves deeper states unchecked. To prove a guarantee for every reachable checkpoint from an unreachable result, show that the menus include all enabled inputs.

Use `Save.Chain` for two successive updates. `convertSave_chain` only requires the intermediate format to restore the states the first update loads from the given record. `resume_converted_chain` also requires compatible updates, aligned initial states at the first transition and successful round trips at each relevant save point.

Import `Gamelib.Verification.Save.Restore` to test which state changes a game permits on load. `codec.checkRestore check state` supplies the original state first and the decoded state second. Return `none` from `check` to accept the pair. `SaveCodec.checkExact` requires equal states. Other checks can ignore a timestamp or require a rebuilt icon to match the equipped item. `codec.Restores game canSave check` quantifies over reachable states where the game allows saving.

Use `Save.Envelope` for stored records with a version, payload and checksum. `codec.readEnvelope version digest record` reports the first failure in that order, checking the payload checksum before decoding. `codec.enveloped version digest` turns this reader into a codec whose decoder returns `none` on any failure. A matching checksum can miss edits when the supplied digest maps different payloads to the same value.

Use `Save.Checkpoints` to test each permitted save point in a recording. `firstRestoreIssue?` reports an initial failure separately and counts input positions from zero. The check continues from the original state. Use `Save.Commands` to continue from the restored state with `withReload` instead. Its `withReload_invariant` theorem covers accepted commands, including any number of successful reloads. `Save.Reload` imports `Save.Commands` and provides `firstLoss`, which counts commands from one.

## API behavior and limits

| Task | Limits and checks |
|---|---|
| Update a dependency | [Missing imports](#find-a-missing-import) · [Units and identifiers](#units-and-identifiers) · [Rounding and motion](#rounding-and-motion) · [Hash tables](#hash-tables-and-equality) |
| Handle input | [Time and space boundaries](#time-space-and-input) · [Clocks and sessions](#clocks-and-sessions) · [Pointer and keyboard checks](#pointer-and-keyboard-checks) · [Game menus](#game-menus) · [Lane charts](#lane-charts) · [Focus](#focus-shortcuts-and-directions) · [Range fitting](#range-fitting) · [Queries by tick](#queries-by-tick) |
| Build a map or level | [Rooms](#rooms-and-houses) · [Keys and facts](#area-maps-keys-and-facts) · [Solids](#solids-and-contacts) · [Open land](#open-land) · [Proofs](#proofs-that-nobody-gets-past) · [Several players](#levels-for-several-players) · [Fights](#rooms-with-waves-of-enemies) · [All](#maps-and-levels) |
| Simulate a game | [Rates and seeds](#seeds-rates-and-records) · [Choices and luck](#choices-numbers-and-luck) · [Cards](#decks-and-card-duels) · [Factories](#factories-workshops-and-growth) · [Vehicles](#roads-and-vehicles) · [All](#game-simulations) |
| Check a design | [Source briefs](#source-briefs) · [Revisions and dependencies](#revisions-and-dependencies) · [External observations](#external-observations) |
| Verify a game | [Input rejection](#search-and-transitions) · [Search results](#search-results) · [Bounded searches](#bounded-searches) · [Votes and scores](#votes-scores-and-submissions) · [Assignments](#assignments-and-repairs) · [Replay](#replay-diagnostics) |
| Check routes | [Paths and distances](#paths-and-distances) · [Crossings and shake](#crossings-and-camera-shake) · [Traps and repairs](#transition-tables-and-traps) · [Button changes](#button-changes) |
| Plan resources | [Payments and inventory](#economy-and-timing) · [Probability tables](#probability-tables-and-labels) · [Payments and relationships](#payments-and-relationships) · [Probability and deadlines](#probability-and-deadlines) · [Bookings](#bookings-and-routing) · [Capacity](#timestamps-and-capacity) |
| Plan feedback | [Cue timing](#feedback-and-presentation) · [Animation](#animation-and-playback) · [Audio channels](#voice-scheduling) · [Voice limits](#voice-limits-and-repairs) · [Spatial audio](#spatial-audio) |
| Inspect assets | [File metadata](#asset-checks) · [Evidence](#measurement-evidence) · [Assembly](#assembly-and-slots) · [Contact](#contact-and-sliding) · [Markers](#marker-alignment) |

### Units and identifiers

Use type parameters on `Key`, `Quantity` and `Rate` to distinguish values with different meanings. You can use unit types without defining `DecidableEq` or `Repr` for them. For the numeric type in `Quantity`, supply the instances your operations require.

```lean
import Gamelib.Core.Rate
open Gamelib

inductive Meter
inductive Second

def speed : Rate Meter Second := ⟨3/2⟩
def elapsed : Quantity Second Rat := ⟨3⟩
def distance : Quantity Meter Rat := speed.apply elapsed

#guard distance == ⟨9/2⟩
```

#### Rounding and motion

Use `Precision.quantity` to round without dropping the unit tag. Ties go toward positive infinity. `UnitTensorBody.advanceSamplesRounded?` converts elapsed sample counts to seconds. Supply the force in world axes and the anchor in body-local units. The error bound covers one step from the same starting state. Use `TensorBody.advance` for exact updates when rational growth is acceptable.

Use `TensorBody.audit?` to measure translation drift across a fixed sequence of world forces. It compares each rounded step with the exact linear schedule. Use `TensorBody.auditRotations?` with a reference orientation for each step. The squared axis error is independent of the quaternion sign. For short runs, `referenceRotations` computes an exact reference. These checks cover the supplied steps. They do not bound continuous motion between steps.

Use `MovingPart.earliest` for two groups of boxes. Supply a displacement for each box. The result includes all pairs at the earliest contact time in declaration order. For an animation transition, use `BlendMachine.checkTransition`. Supply a bone inventory and local anchor limits. The check samples integer ticks during the fade.

`OrbitContact.clearThrough` treats negative times as an empty prefix and clamps times above one to the end of the frame. `FluidGrid.valid` and `FluidVolume.valid` reject malformed source grids and invalid dye. Volume projection bounds the sum of squared open-face speeds. The integer correction can damp circulation.

`Gamelib.Motion.RotationSearch.Internal.Range.reciprocal?` accepts an interval only when its lower bound is positive and does not exceed its upper bound.

#### History and score comparisons

Use `streaks accept events` in `Gamelib.Core.History` for the current and longest runs of accepted events. Supply events from oldest to newest. A rejected event resets the current count. Use `StreakCount.step` to add one result. Both counts start at zero. The calculation counts events regardless of elapsed time.

Use `keyStreaks key events` when only consecutive events with the same key count. A different key starts a new run at one. A missing key resets the current count to zero. Keep the result and call `KeyStreak.step` to continue across batches.

Use `weightedStreaks accept weight events` for totals such as distance or points in each run. Give each event a natural number in one unit. A zero weight keeps an accepted run open. A rejection discards its weight and resets the current total. Use `StreakCount.weightedStep` to continue across batches. `weightedStreaks_best_iff` relates a target to the accepted suffix of a prefix.

Use `recent limit values` in `Gamelib.Core.History` to keep the last `limit` entries in chronological order. Equal entries stay separate. A zero limit returns an empty list. After a new batch arrives, append it to the retained entries and apply the same limit again.

Use `recentWithin cost budget values` for a cost limit. Supply nonnegative integer costs and put the oldest entry first. The result is the longest suffix with total cost at most `budget`. A zero budget keeps trailing free entries. An oversized final entry gives an empty result. With fixed costs and budget, `recentWithin_append` lets you discard older entries between batches.

Use `recentMean?` in `Gamelib.Core.History` with valid measurements in chronological order. A zero limit or an empty list gives `none`. A short list uses all available values.

Import `Gamelib.Core.Foundation.Sum` for `sumBy value xs`. It computes `(xs.map value).sum` with a left fold in compiled code. Addition must be associative with zero as its identity. Each duplicate contributes separately. Use `sumBy_eq` in proofs about the list sum. `countTime` in `Gamelib.Core.History` uses this fold to sum duration times count without allocating a list of products.

Use `Gamelib.Core.Minimum` for score comparisons. `minOn?_spec` proves membership and minimality. `minOn?_filter_spec` restricts the comparison to eligible items. `minOn?_first` identifies the first item with the winning score. For a linear order, `minOn?_eq_some_iff` proves that minimality and first occurrence suffice to identify the winner. A preorder can give distinct scores equal priority, so the converse can fail.

Use `rankByTies` to compute secondary scores in a fixed group. With `LawfulBEq` on primary keys, each row sees all rows with the same primary key. Include a final key if the design requires a unique order. For example, use a player ID after the win count. Both keys sort in ascending order.

#### Hash tables and equality

- Theorems that compare a hash-based function with its list definition need lawful equality and a compatible hash. Examples are `countDistinctWhere_eq` and `sumByKey_lookup`. The result stays correct when hashes collide, but the calculation can become slow.
- A hash table gives no order of its keys. Use a function with an ordered result, such as `Standing.Index.saveSorted`, to store reproducible rows.
- Compiled `Distribution.compact` scans a list for the first eight different outcomes. If more rows follow, it moves the weights to a hash table. The outcomes keep the order of their first rows, also for rows with zero weight.
- Compiled `Distribution.plusCost` and `FirstHit.Streak.advance` use the index when a merge has more than 64 input rows.
- `MountPlan.attachmentAudit`, `ownerAudit` and `placementAudit` need hashable item keys. Owner and placement audits also hash the owner IDs. The placement audit hashes the slot keys too.
- `InputBuffer.Bounds.tune`, `Hold.tune`, `DoubleTap.tune` and `DoubleTap.KeyTrack.fit` need `Hashable` in addition to `DecidableEq`. Hash collisions do not change the selected settings or the first conflict. Keys without restrictions keep their current values.

These theorems give the exact result of a function:

| Theorem | Guarantee |
|---|---|
| `countByKey_lookup` | The count of each key, with zero for a missing key |
| `valuesFor_eq` | Agreement with a filter and a map |
| `uniqueRowsBy_eq_filter` | Agreement with a filter on the counts of the keys |
| `System.findTraceResult_eq` | The same trace as a counterexample search for a successful evaluation |
| `Hold.observed_eq` | The count of hold and repeat events in a replay, for any start tick and duration |
| `Quota.violation_iff` | The start of each window that breaks the allowed counts |
| `CameraShake.checkMove_iff` | The Boolean check passes exactly for a `SafeMove` |
| `ReadyCheck.Sequenced.tracked_length` | At most one stored serial for each player in the roster |

#### Probability tables and labels

- `Distribution.auditRates` adds the rates as you state them. Rounded rates can give a total other than one.
- For a rounded label, give `RateLabel.rounded` a count and a positive scale. A display of 9.5% uses 95 and 1000. The lower midpoint belongs to the label, and the upper midpoint belongs to the next label. A match does not identify the table that the game draws from.
- If only labels are missing, `ProbabilityText.audit` reports one of them in the order of its hash table. `ProbabilityText.auditOrdered` reports the first one in label order.
- `expectation_evolve_project` and `probability_evolve_project` replace detailed states with a summary. Prove that one transition preserves the expected value of every score on the summary. They say nothing about ticket numbers or the order of rows. The [ownership example](../manual/Guide/Attempts.lean) uses one flag.
- When rewards depend on the inventory, the summary must also determine the selected table. Both policies must start with the same capped count of misses.
- A distribution of complete histories can need exponentially many states, also with an index.

#### Payments and relationships

- `Budget.statement?` counts every positive change as a receipt, also a refund. Every negative change counts as spending. The opening balance is in neither total.
- `Standing.Index.load?` compares the causes of one history with each other, so a long history takes quadratic time. `Standing.Index.loadChecked` uses a hash set for each history and gives the same result by `loadChecked_toOption`.
- No load check finds a row that is missing from the file. This needs a trusted reference. A stored starting entry stays different from an absent key, even when both give the same reading.

### Time, space and input

For consecutive turns, use adjacent windows such as `[0, 10)` and `[10, 20)`. At tick 10, only the second turn is active. Use `Interval` when both endpoints should count.

| API | Boundary behavior |
|---|---|
| `Interval.contains` | Includes both endpoints. |
| `Window.active` | Includes the start and excludes the end. |
| `Panel.trimToViewport` | Intersects each frame with the viewport and drops empty intersections. Hit IDs and actions stay the same. Check the original panel for duplicate IDs and offscreen frames before trimming. |
| `Panel.clip` | Restricts pointer input to the intersection of two viewports in the same coordinates. Widget frames, focus order and frame conflicts stay unchanged. A partial frame can fail `Panel.valid`. |
| `Rect.intersection` | Returns a rectangle with length zero on each disjoint or touching axis. Its origin is a shared pixel exactly when `Rect.overlaps` holds. |
| `Rect.overlaps_comm` | Swapping the two rectangles preserves the overlap test. Empty rectangles and rectangles that only touch have no shared pixel. |
| `Rect.contains` | Includes the left and top edges and excludes the right and bottom edges. |
| `Motion.overlaps` | Requires positive overlap area. Edge contact and boxes with zero half-width or half-height do not count. |
| `Walker.step` (`Gamelib.Motion`) | Keeps the previous direction if the position stays the same. Drops waypoints the walker has reached. |
| `Box3.touches` / `Box3.penetrates` | Surface contact suffices for `touches`. For `penetrates`, the boxes must overlap by a positive length on all three axes. |
| `Panel.exposed` | Requires a valid panel. Returns a visible enabled hit area of the requested size after accounting for overlays. |
| `Panel.binding` | A disabled widget blocks input to the widgets below it when it is the topmost visible widget at the input position. |

#### Clocks and sessions

Use [one active clock](../manual/Guide/Platforming.lean) for player inputs and platform phases. `InputClock.system` rejects backward times, unmatched pause controls and gameplay inputs during pauses. `Shuttle.legs?` splits a flight at each reversal. Adjacent legs include the turn. Input order breaks ties. Qualify `Motion.Jump.Flight` for discrete jumps and `Motion.Flight` for ballistic crossings.

Use `ScreenFlow.session` to keep the screen and viewport when the input device changes. Use one clock for all devices. Submit simultaneous actions in the order of execution. Use `firstSessionIssue?` to find the first rejection or layout error.

Import `Gamelib.Time.Schedule.Window` for both tick conventions. This module imports `Gamelib.Core.Foundation.Types`. Convert a closed `Interval Nat` with `Interval.toWindow`. The stop tick is one past the last included tick. Use `Window.toInterval` for the reverse conversion. Both conversions preserve membership and each round trip returns the original value. Use `Window.ofBounds?` to validate a start tick and an exclusive stop tick. It returns `none` for equal or reversed bounds.

Import `Gamelib.Time.Schedule.Streak` for `Window.firstStreak? width count events`. Give each event a tick and a Boolean result. A failure ends the current run. The check sorts by tick and keeps input order for ties. The first and last hits must be less than `width` ticks apart. Use width 61 to allow a difference of 60 whole seconds when one tick is one second. A zero width or count gives `none`.

Import `Gamelib.Time.Schedule.Distinct` for `Window.firstDistinctBurst? width count events`. Supply `(tick, label)` pairs in any order. At tick `t`, a label counts once if an occurrence at `s` satisfies `s ≤ t ∧ t < s + width`. Zero width or count gives `none`. Use `BEq`, `Hashable` and `LawfulBEq` on labels for the first-tick guarantee in `Window.firstDistinctBurst?_first`. The search sorts events and tracks the latest expiry per label. It checks changes in coverage without visiting every tick.

For different durations, pass `(window, label)` pairs to `Window.firstDistinctOverlap? count events`. Each window includes its start and excludes its end. Overlapping windows with the same label count once. With the same equality and hash requirements, `Window.firstDistinctOverlap?_first` proves the earliest qualifying tick. A zero count or an unreachable threshold gives `none`.
Use `Window.firstDistinctHold? duration count events` when the same labels must stay active for the full duration. Adjacent and overlapping intervals for one label give continuous coverage. A replacement label cannot complete the hold. Zero duration or zero count gives `none`. Under the same equality and hash requirements, `Window.firstDistinctHold?_first` proves that the result is the earliest start or that no start qualifies.

Use `InputBuffer.firstEligible? window pressed lifetime grace release` for a single press. Give all times in ticks. A press can wait through its deadline. Grace extends the exclusive stop of the window. A release cancels the press before dispatch at that tick. Omit the release for a tap. The result assumes a check on every tick and no competing inputs. `InputBuffer.firstEligible_spec` proves minimality on success and rules out all ticks on failure.

`InputBuffer.dispatch` classifies each request once per dispatch. It reports expired requests first, executes the first eligible live action and reports overflow last. The compiled `InputBuffer.select` and `InputBuffer.recordFrom` traverse long queues and recordings with constant call stack. Each recorded step still retains a queue snapshot. Repeatedly scanning a growing queue can take quadratic time.

Use `DayGate.ordinal?` for local Gregorian dates. Day 1 is January 1 of year 1. Year zero and invalid dates return `none`.
For numeric dates, use `DayGate.ordinalYmd?`. The last four digits encode the month and day. Convert both endpoints before you count days across a month boundary. Supply dates in the same time zone.

For deadlines within a day, use `DayGate.minuteYmd? stamp minute`. Supply minutes since midnight from 0 through 1439. An invalid date or minute gives `none`. The result is the day number times 1440 plus the minute. Midnight on day 1 gives 1440. Use UTC or a fixed offset. The calculation ignores changes to local clocks. Compare successful results with `DayGate.minuteYmd?_lt_iff` to check order by day number and minute.

To compare deadlines across time zones, use `DayGate.utcMinuteYmd? stamp minute offsetMinutes`.
Supply the signed offset in minutes east of UTC at the local time in question.
For UTC+05:45, use 345. For UTC−08:00, use −480.
The function subtracts the offset from the local minute index and returns a signed UTC index.
It rejects the same dates and minutes as `minuteYmd?`. It accepts any integer offset.
The caller must resolve daylight saving changes and ambiguous local times.

Use `DayGate.close?` to store one pending item at the end of a session. Use local calendar day numbers. Pass a payload check to `DayGate.valid` when you load the save. Commit the new state and the result of `openDay` together. The gate does not manage file writes.

Use `Wave.schedule` to expand a sequence of groups. Each delay starts at the last event of the previous nonempty group. The first delay starts at the supplied tick. An empty group adds no delay. Use `Wave.event?` for a zero-based lookup.

Use `TimeTrial.State.finishAt?` with marks in travel order. It returns the time of the first new finish. Use `sweepFinish?` for the exact fraction of a frame before you convert the time to ticks. Compare times on a common clock.

If the audio stops, call `InputCue.judge` through the last audible tick. Apply `Judgments.missPending` to count each open cue as a miss. Extending the recording with silence can award an incomplete rest.

#### Pointer and keyboard checks

Use `Panel.diagnoseMixedMismatch` with `Panel.pointerInputs` or `RegionPanel.pointerInputs` to search all viewport clicks and the listed keys. The setup can alternate devices. The destination checks use only the specified key and click pairs. See the [mixed dialog example](../manual/Guide/Focus.lean).

Use `Panel.firstHitIssue` with `System.findStateIssue` to check every exposed pixel of the focused widget. Supply a hit cover for the destination controls and another for setup. A required key with no exposed click produces `.noHit`. An exposed but unbound pixel produces `.mismatch`. See the [button edge example](../manual/Guide/Focus.lean).

For other state diagnostics, combine `PanelInput.choices` with `System.findStateIssue`. Apply `Panel.HitCover.mixed` to obtain a `System.InputCover` for the mixed controller. Its `replay` theorem preserves length, rejection, final state and signals. Its `findStateIssue_sound` theorem extends shortest routes and exclusion bounds to the covered inputs. A `Panel.PointerCover` alone need only preserve action bindings. Mixed replay also depends on which widget receives the click.

Use `Panel.diagnoseKeyMismatchBy` to compare a controller activation with the expected game response. The callback receives the action and the change for that press. Include the action to catch swapped bindings and the ordered signal list to catch missing or reordered cues. The search depth counts setup keys. See the [sound preview example](../manual/Guide/Focus.lean).

Use `Panel.diagnoseClickMismatch` for expectations at specific pointer coordinates. It compares widget IDs and actions even when they produce identical game changes. A pointer cover extends the shortest setup guarantee to all viewport coordinates for the chosen controls. Destination checks cover only the listed inputs. See the [chest example](../manual/Guide/Pointer.lean).

- `Panel.prepareExposures state` returns `none` for an invalid panel. On a valid panel, reuse the index for several sizes in the same state. `idx.exposed size` and `idx.largestExposed base` keep a row for every focus candidate, including `none` for failures. `idx.pointerGaps size` rejects zero dimensions. Use `Access.LargestExposure` for the maximum-scale query.
- `Panel.prepareExposure state id` returns a size query exactly when the panel is valid and the ID appears in the focus order. A covered target still has a query, but every size fails. Rebuild it after changing the panel, state or target. `Panel.largestExposed state id base` reuses the visible blockers across scales. It returns the same rectangle as `exposed` at the winning size. A missing target, invalid panel, zero dimension or no fit at the base size yields `none`.
- `Rect.largestSpace blockers base` returns the largest positive integer scale and a rectangle at that scale. Zero base dimensions and failure to fit one copy give `none`. Ties follow `findSpace` order. For `largestPatchWith`, supply a finder that succeeds exactly when the given size fits the same pixel test. The theorem `largestPatchWith_spec` requires this guarantee at every size.

#### Game menus

Use `Gamelib.Interaction.Menu` for a game interface with slanted, cut or torn plates. `Interface`, `Layout` and `Focus` stay the right modules for upright widgets that handle real input. `Menu` describes pictures, pages and motion as data, and it draws nothing.

- `Screen.issues` reads only the screens that it gets. Build one for each language, width, text size and state, with the longest names. Its answers are exact for the given corners and font widths. The widths are upper bounds that you must measure. It can reject a text that lies over the seam of two pieces, because one convex piece must hold the whole text.
- `Look.clear` decides contrast from exact bounds of the luminance. An undecided case counts as an issue. The check knows the listed colors of a pattern and no painted picture.
- `Vision` uses rounded matrices for an average observer. `Screen.pull` is a rough number from size, contrast and motion. It cannot tell where a player looks.
- `Change.issues` builds each tick as a screen. Plates slide or pop up. They do not fade, turn or grow. For a flying cut, `share` moves the plate only at whole ticks.
- `Flash.general` and `Flash.red` follow WCAG 2.1, criterion 2.3.1, at sample points. They do not replace a test of the finished video. `Flash.paced_apart` proves the distance between two pictures.
- `Nav.way_back` and `Desk.same_end` hold for all states and all input times. `Nav.quickest` returns a shortest way, or `none` if it finds none within its limit of states.
- `Player.seconds` is a keystroke model of Card, Moran and Newell (1980) for a desktop keyboard. Its two numbers are assumptions for a gamepad. Measure real players.

#### Lane charts

Use `Gamelib.Interaction.LaneChart` for a music game with notes that come down in lanes. `Rhythm` checks when a key is down. `LaneChart` checks which finger plays a note, how hard a chart is and what a player scores.

- `plan?` finds a least load for the numbers in `Hands`. `plan?_least`, `plan?_none` and `stuck?_sound` hold for this model of points with a speed, a reach and a distance. They say nothing about real hands. Supply the hits in the order of time.
- `Plan.hidden` draws a finger as a straight band on parallel lanes and looks each 20 milliseconds. It knows no palm and no perspective.
- `Chart.rate` and `Scale.mislabeled` compare charts with a load model. Use `Lab.agree` to compare the order with real clear rates.
- `Chart.onAccent` and `Chart.against` read the accents and the strain that you state. They hear no music.
- `Player.perform` judges the start of each note and not the end of a held note. Its numbers are assumptions until you replace them with records.
- `Ground.mean` needs one cue for each card, and `ground` needs the length of each skill. A missing length counts without a bonus.

#### Focus shortcuts and directions

- `panel.preferFocusMoves` takes the first shortcut whose two widgets are visible, enabled and in scope. If a shortcut points to a disabled button, the next one for that key can win. In the original plan, a blocked first move still consumes the key.
- `reserveNavigation` also consumes a key that would activate the widget.
- If no widget lies in the beam or cone, the key has no movement edge. It can still activate the current widget. Focus does not wrap or change to another row.
- For `inBeam`, two widgets can share an edge. One shared corner is not enough.
- `beamGap` doubles the forward gap. On a diagonal it adds or subtracts coordinates without normalization, so compare gaps only along one heading.
- `Panel.directionalPlan_step` needs a different ID for each widget and a different key for each direction. Then a bound key moves focus to the selected target, changes no game state and emits no signals.

#### Bookings and routing

`Booking.Segment.compile` validates segments in order and reports the first late start. A segment with no bookings still advances the start time and segment index. The compiled traversal keeps one pending placement per nonempty segment until validation finishes.

`Booking.Compatible` lives in `Gamelib.Time.Schedule.Booking`. The playback import exposes it. Import `Gamelib.Time.Routing.Audit` for checks. It does not load assignment search. Import `Gamelib.Time.Routing` for all routing operations.

`Gamelib.Time.Routing.Minimum` imports `Routing.Search.Basic` for ordinary and stable channel assignments. Add `Gamelib.Time.Routing.Search` for fixed pins, supported alternatives or preference costs. `Booking.channelChoices` keeps the first occurrence of each eligible channel. `Booking.coexistStable` requires one channel per key and rejects overlapping uses of the same channel.

`Booking.channelOptionsWith allowed items fixed i` and `Booking.stableOptions allowed key items fixed i` return `none` for a missing booking. At an existing booking they return `some []` if no assignment honors all pins, including when a pin refers to a missing booking. With no pins, `channelOptionsWith` agrees with `channelOptions`.

#### Crossings and camera shake

- `Crossing.reach` counts the arrival at zero, and `Crossing.exceed` counts the departure from zero. If the mover waits on a gate, `reach` gives the arrival time and `exceed` the time when it continues.
- The crossing functions assume motion in a straight line at constant velocity. Split curves and changes of speed. For `sweepPath`, add a sample at each turn, change of speed, stop and start.
- To continue a path, start the second part at the last sample of the first one. Keep the mode, the gates and the cutoff. Then `sweepPath_append` joins the two lists of hits.
- A cutoff excludes hits at the same time as well as later hits.
- `CameraShake.firstIssue?` checks one plan. `CameraShake.firstSettingIssue?` covers every finite sequence of immediate changes of the shake setting for a fixed shot. `CameraShake.checkAllSettings` does the same for a moving camera.
- The shake clock continues while shake is off. The checks of a move include the offset at the final tick, even if it differs from the last hold before it.
- `Box.sweepEntry` does not resolve an overlap that exists at the start. Resolve it separately.

#### Queries by tick

- `minimumRate?` gives the least integer rate. A rational rate can be smaller. For an offset of 2/3 the least integer rate is 3, while a rate of 3/2 puts the event at tick 1. The least integer rate can be large for coprime denominators, so use `minimumRateWithin?` to cap it.
- `Capacity.delay?` and the threshold queries for a bounded level return elapsed ticks. `some 0` means that the starting value qualifies. `none` rules out every finite delay.
- `Capacity.firstFailure_first`, `CameraShake.firstIssue_first` and `CameraShake.firstExcess_first` use absolute ticks. The proofs `Resources.firstFailure_first` and `Resources.firstOverload_first` cover all allowed preparation durations when the longest preparation finishes by the cut.
- Build a new `Capacity.auditIndex` after a change of the owner or the bookings. A change of the predicate or the time interval does not need one.
- A window excludes its stop. An empty list of tasks can fail a check, even after the last booking ends.
- `Threshold.find?_le` and `GainMix.firstAbove_active` hold without monotonicity or concavity. The proof that a search finds the first crossing needs these conditions.
- `Timeline.debounce` measures the gap from the last accepted event of the key. After `state.prune gap`, only an equal or shorter gap gives the same output. Keep the original state if a later gap can be longer.
- `TimeOrder.drain` stops at the first future record. It leaves earlier records behind it in the queue. Check or sort the queue first.

### Search and transitions

Use `System.recordOnce K seen` from `Gamelib.Simulation.StepCheck` to [record a reward once](../manual/Guide/Modeling/Rules.lean). The initial list defaults to empty. Each accepted input adds a key at the front and emits no signals. A repeat rejects the input. With lawful equality, `System.endpoint_recordOnce_iff` gives the exact result for a sequence from any saved list. The saved list can contain duplicates.

Use `System.ofPartial initial update` for an update of type `S → A → Option S`. The adapter emits no signals. Its endpoint equals the result of `List.foldlM`. Use `System.rejectsAt inputs index` to require a specific rejection. All inputs before the zero-based index must succeed. The check ignores later inputs. It returns false for a missing input. Use `rejectsAtFrom` for a saved state or `rejectsLast` for the final input from the initial state. An empty path fails all three checks.

Use `System.checkSteps` with a list of source keys, inputs and expected observations. A row with `none` requires rejection. The next row starts from the same state. The first mismatch includes the zero-based index and actual response. An empty table returns the starting state. Use `System.checkStepsFrom` to test several branches from one saved state. Each branch starts at index zero. Import `Gamelib.Tactic.RuleSuite` for `System.guardSteps`. This command rejects empty tables.

#### Votes, scores and submissions

- `ScoreRace.winner` checks a pair of scores. It does not check how the score arose. `ScoreRace.game` and `ScoreRace.weightedGame` replay the points and reject points after a win.
- `ScoreRace.series` accepts a sequence that stops before the match ends. Use `matchRule.winner` on the final pair of set counts to see if there is a winner.
- `collectRoundWithin` needs one clock for all players. It does not estimate the network delay.
- A ready check does not authenticate a player. The caller supplies the identity and decides when a vote opens.
- `Undo` stores values. It cannot reverse external effects.

#### Turn order and dialogue

Use `Initiative.resolve` to schedule a turn once from the opening state. Lower phases go first. Within a phase, higher speeds go first. Exact ties keep the input order. Check the opening state for a committed attack or the current state for a cancelable attack.

Use `Dialogue.Script.contextual` when the current state changes a page or an ending. The script stores the state in the node. The dialogue checks that read the node can then distinguish visits to the same page with different state. `auditKnowledge` cannot, because its memory gets the script state, and this is `Unit` here. A constant memory then always gives an answer, but the answer says nothing. Use `auditKnowledgeAt` and read the state from the node with `s.1.2`.

Use `Dialogue.Script.auditEndings actions identify cases limit` to check [all reachable ending IDs](../manual/Guide/Text.lean). The function rejects an empty list, duplicate IDs and the first example that fails to produce its ID. It then searches for a shortest path to a menu error or an unlisted ending. The depth limit applies only to the search. A cutoff or invalid certificate leaves the list unconfirmed. A verified list does not imply termination.

`Unlock.blocked` reports each producer with missing prerequisites. It includes a blocked producer even if another producer grants the same fact. Use `Unlock.plan?` to check whether a fact has a route.

Use `Unlock.chain facts` for stages that open in order. Each fact after the first requires the fact before it. Supply the first fact in the seed. A repeated fact can create a cycle.

`Unlock.replay rules seed steps` checks the submitted order against the supplied rules.
Each step must match one rule exactly, including the order and repetitions in its prerequisite list.
The first failure gives a zero-based index and an unauthorized rule, repeated grant or missing prerequisites.
Success returns the original seed followed by the grants. Check the target separately.
Use `Unlock.replayIndices rules seed indices` when a trace stores zero-based rule indices.
An unknown index fails at its position in the trace. Earlier failures take priority.

- `Dialogue.Script.auditReward` explores visible replies in menu order. The supplied action list checks coverage. `Script.audit` uses the supplied order, so tied shortest paths can differ. Check that `system.replay` succeeds before calling `rewardIssue?` on its result.
- If any operation in `Effect.batch` fails, the batch discards all changes and events. If the selected route's effect fails, `Workflow.dispatch` stops without trying the next route.

#### Search results

Use `Verification.Outcome` to compare search results. Only witnesses and exclusions settle the query. Keep the underlying result for the path, interval or error. For example, `Outcome.trap` asks if a trap exists. An inactive trigger excludes a triggered trap. It gives no example of a successful recovery.

Use `Population.auditSettlement` to set separate limits on rounds and openings. A cutoff leaves the question open. `Outcome.unsettled` treats a missed deadline as a witness. `Population.allSettleBy` stops at the first failing allocation. A passing result still requires every opening. `RoundTable.advance` computes each output from ordered input rows, keeping the last two rounds for fallback queries.

Use `Gamelib.Core.SublistCost` to select a minimum-cost subsequence. Compiled searches on more than 32 entries store pending choices on the heap and keep the selected prefix in reverse order. Predicates still receive entries in their original order. Search depth uses linear working space, and the number of subsequences can grow exponentially. The stack and running time of a caller's predicates depend on their implementations.

For `Threshold.firstIndex test xs`, every element after a passing element must also pass.
The binary search returns the first passing index or the array size if no element passes.
Under this condition, `Threshold.firstIndex_eq_findIdx` proves agreement with a linear scan.

The following searches use `[start, start + count)`. They stop early without building a list.

| Search | Result | Empty range |
|---|---|---|
| `NatRange.find? test start count` | First match | `none` |
| `NatRange.findRev? test start count` | Last match | `none` |
| `NatRange.findSome?` | First computed result | `none` |
| `NatRange.all` | False at the first failure | `true` |
| `NatRange.minCost? cost start count` | Smallest index with minimum cost | `none` |

If the test stays constant from a known bound, scan from zero through that bound.
`find_stable` proves that this scan finds the first success or rules out every success.
The cost search skips `none`, stops at the first zero and returns `none` if no index qualifies.
See `NatRange.minCost_spec` for the tie rule.

`indicesWhere test xs` stores only matching zero-based positions in input order.
Repeated values keep separate positions.

| Theorem | Guarantee |
|---|---|
| `indicesWhere_eq` | Filtering `xs.zipIdx` and taking the indices gives the same result. |
| `mem_indicesWhere` | A reported position corresponds to a passing row at `xs[i]?`. |
| `indicesWhere_length` | The result has length `xs.countP test`. |
| `indicesWhere_sublist` | The result is a sublist of `List.range xs.length`. |

`Matching.itemsWhere` tests each item's list of eligible bins in `choices`.
`TimedEffect.peakSources` returns original request positions for the given key at its earliest peak.
`Booking.auditRouting` reports ineligible assignments by position in `items.zip slots`.
Only paired entries can appear in `ineligible`. Compare `expected` and `supplied` to detect missing or extra slots.

#### Bounded searches

- `game.frontier choices n` lists each accepted history of exactly `n` inputs. If the system accepts every input, the list has `choices.length ^ n` traces. Repeated choices can give equal traces.
- `findTraceResult_none` covers only the supplied choices and the limit.
- `System.diagnoseAvailabilityByIndexed` gives the same report for any list of cached states, by `diagnoseAvailabilityByIndexed_eq`. The same condition on the candidates applies as without an index when you use the result as a guarantee for all play.
- Evaluating future draws in `AttemptMenu` recurses on the number of remaining attempts.

#### Source briefs

The [guide for briefs](../manual/Guide/Briefs.lean) gives the order of the steps and an example of each command. This section holds the limits.

Pass an independent, ordered list of source keys to `DesignDoc.guardBrief`.
Each nonblank key needs one row with a title, at least one declaration and at least one finding.
Give each sample a distinct label within its row.
The command checks declaration names and Boolean samples. One error lists all problems. A reviewer must check the source intent.

| Task | API | Limit |
|---|---|---|
| List rows without executable samples | `Brief.unsampled` | A sample can still omit cases. |
| Require topic coverage | `guardBriefTopics` | Supply a nonempty topic list and the row keys of each topic. Each topic needs a row and a sample. A topic with types also needs a link to the design. Use `guardBrief` to check sample results and links. |
| List failed samples, manual checks, alternatives and conflicts | `Brief.outstanding` | Results follow source order. Set `requireSamplesOnly` on the guard to reject all these entries. |
| Export rows | `Lean.toJson` | The output includes declaration names and results. It excludes test code. |
| Check revisions | `guardBriefRevision` | Save `rows.map Brief.baseline` after review. The check needs the same titles, the same order of the saved rows and all saved sample labels. |
| Add rows to a brief | `guardBriefRevision` with `keys` | Give the full new list of keys. The new rows can stand anywhere between the saved ones. |
| Correct a sample label | `guardBriefRevision` with `changes` | Give the row key, old label, new label and reason. Each change replaces one label in the same row. Other saved labels must stay. The check cannot verify the reason or compare expressions. |
| Reject samples that test nothing | `guardBriefSamples` | Write the samples in the named brief. Name definitions with test settings in `tools`. For a sample that needs a special change, give the statement about a broken version in `broken`, with `Brief.fails` for each entry, or a reason in `fixed`. The check reads the current file and the modules of the same folder that it imports, so a large design can have several files. Rules in an imported file run as compiled code with `precompileModules = true`. A file without a folder stands alone. Use `lake lean` or `lake build`, because `lake env lean` does not know the name of the module. It reports a sample as not decided if the sample also reads a recursive definition or a part that it cannot rebuild. Use each label once. It tries a limited number of changes. A change makes a number larger or zero, removes a list entry, turns a truth value around, repeats a text or a constant such as `Color.red`, or replaces a list entry by a copy of the entry before it. A sample that fails once can still be weak. If a changed list is too short for a read such as `a[i]!`, the check keeps the message quiet. A sample that fails only in this way is not decided. The check waits `patience` seconds, or three times the time of the unchanged sample if that is longer. It counts time on a processor, so a busy computer does not change the result. It stops when the changes need more than `room` gigabytes on Linux, or when eight changes still run. Then it reports the sample as not decided, never as empty. A sample that takes longer than `loud` seconds appears on the error stream at once. |
| Test a slow sample with a faulty design | `guardBriefSamples` with `swaps` | Give the label, the definition and a faulty definition of the same type. The check runs the same sample again, so nobody retypes it. It interprets the changed copies, which is about ten times slower than compiled code. |
| Show the problems of all checks at once | `Brief.together` | Give the checks as a list. Without it, the first failed check hides the others. |
| Run a part of a brief | `Brief.draft` | Give the name of the brief and the keys as texts. It always ends with a warning. It does not look for weak samples. |
| Ask what a builder must guess | `guardBriefWhole` | Give the rows, a list of questions and one answer to each. The check cannot read whether a row answers its question. |
| Compare inputs, screens or sounds with the rules | `guardBriefWires` | Give a list of labels and a structure or an inductive type. Each label needs a field or a constructor, and the other way round, or a reason. |
| Explain numbers | `guardBriefUnits` | Name the structures. Each field with a number needs a unit and a meaning. Fields that hold other structures need their own entry in the list of types. |
| Explain rules of the library | `guardBriefBorrowed` | Name the main functions. The check follows the definitions of the design and lists the modules of `Simulation`, `Space`, `Physics` and `Interaction` that they use. Players and trials in `Verification` do not count. |
| State aims and record play tests | `guardBriefAims` | Supply one `Brief.Aim` per row. Each sample needs a limit with a `Brief.Basis`, and each review needs a play entry. List the unconfirmed rows in `admitted`. The check rejects a list that hides a row or keeps a confirmed one, and it rejects a failed play test. It cannot read an aim or judge a reason. |
| List what is not confirmed | `Brief.unconfirmed` | Each row gives its assumed, advised and fitted limits. It also gives missing or outdated play tests and known gaps. |
| Separate the kinds of evidence | `Brief.standing` | Each row lists linked theorems, passed samples, play tests, AI opinions, outdated opinions and items without support. An AI opinion never removes an item from the last list. |
| Make old play tests outdated | `Brief.version` | Pass all values that a play test depends on. A changed value gives a new version. The version uses the printed form, so a value that prints the same does not count as a change. |
| Find uncited sections | `Brief.auditCitations` | Supply source IDs and one list of references per row in brief order. The result lists uncited IDs in source order. |
| Separate statements from assumptions | `Brief.auditNotes` | Give each source an ID and a nonblank location. Supply one list of notes per brief row in order. The result lists unused IDs. |
| Find rows with conflicts | `Brief.conflictKeys` | After `Brief.auditNotes`, list each row with a conflict finding or an undecided dispute once in brief order. Different issues can share a row. A decision closes only the associated dispute. |
| Require a citation for each source | `guardBriefNotes` | Run after `guardBrief`. Report the first note error or all unused sources in catalog order. Note indices start at zero. |
| Find rows that cite only selected sources | `Brief.rowsCitingOnly` | After `Brief.auditNotes`, pass a predicate on the source ID and locator. The filter returns each row key in input order if at least one report exists and all reports match. Other notes do not affect the result. It does not check the claims. |
| Find citations to specific sections | `Brief.rowsByLocation` | After `Brief.auditNotes`, pass the notes and a list of source ID and locator pairs. Each pair keeps its position and lists matching rows in brief order. Repeated statements in one row count once per pair. An empty list marks an uncited location. |
| Find rows that cite several sections together | `Brief.rowsByReportGroup` | After `Brief.auditNotes`, map each source and locator to an optional key. Each nonempty group needs all its keys in the same row. Empty groups match no rows. Results keep group order, repeated groups and row order. A repeated key needs one report. |
| Check required citations by row | `Brief.missingReports` | After `Brief.auditNotes`, pass the notes and a list of row, source and locator triples. Missing reports keep request order and repeats. One matching report covers repeated requests. The check ignores changes to statement text. |
| Find extra citations | `Brief.unexpectedReports` | After `Brief.auditNotes`, supply one source ID and the allowed pairs of row key and locator. Results keep note order and repeats. The check ignores other sources and statement text. |
| Require both citations | `Brief.missingCitationPairs` | After `Brief.auditNotes`, pass pairs of locations. Expect `(none, pair)` when the first location has no citation. Expect `(some key, pair)` for each row that cites the first location and omits the second. Results keep pair order, repeats and row order. Skip the results without a key if the first location can be absent. The check ignores statement text. |

`guardBriefTopics` checks that each topic has a row, a sample and a link to the required type. A link counts if the declaration has one of these types or gives a value with one of them. It also counts if a field holds such a value, up to three levels deep, as in a list of records with a map each. A library function does not count. The check cannot tell whether the sample tests the topic. The [guide for briefs](../manual/Guide/Briefs.lean) has a table with the topic lists for each kind of game.

`Flow` holds the expected order of play. `Flow.issues` compares the beats with the limits `quiet`, `push` and `rise`. Seconds and strain are estimates of the designer until a person plays. `Flow.clashes` compares them with a simulation.

It needs a different name for each beat and one measure for each beat. It reports a time that nobody can reach, a time above `slack` times the usual time and a time below half of it. It also reports a beat that no weak computer player finishes and an easy beat with more trouble than a hard one.

`Trail.measure` uses patient bots. Set its `time` above twice the seconds of the beat. Otherwise it stops too early to find a slow beat, and `clashes` reports `cut`. A `Bot` with `patient` waits at an edge for a ferry and avoids falls that it foresees. After a dead end it returns to the last mark. Do not put a mark on a solid that moves, because a player can return there and find nothing below.

Computer players do not read, explore or learn, so this check finds contradictions and confirms nothing. The check finds a missing reward and cannot tell whether a reward is good.

`guardBriefFlow` stops a brief whose aim does not list these problems as gaps.

In `guardBriefAims`, a sample without a basis and a review without a play entry keep their row unconfirmed. Use `.unrecorded` if nobody knows whether a limit or its result came first. It counts as fitted.

A revision can add or reorder labels. Duplicate labels within a row fail the check.
Review changes to test expressions, links and manual instructions separately.

Each citation list needs at least one known ID. Two rows can cite the same section.
The audit rejects duplicate catalog IDs, duplicate row keys and repeated references within a row.

`Text.isBlank` from `Gamelib.Core.Blank` detects fields with only spaces, controls or selected invisible marks.
Brief titles, finding labels, focus names, control labels and translations reject these fields.
The check preserves joiners in visible text. Control labels use ASCII trimming for comparison by default.

Use `Brief.Note.reported` for a source ID, a section or time range and a statement. Each row needs at least one such statement. Several statements can use the same source. Record model choices with `assumed` and open questions with `unknown`.

Use `dispute` for two distinct source IDs, the point of disagreement and an optional local decision. Include a statement from each source in that row. Note indices start at zero. The audit checks the references and rejects blank text. Two IDs can refer to sections of the same publication. The audit cannot establish source independence, check a claim or resolve a dispute.

To compare the rules in a dispute, import `Gamelib.Logic.Readings`. Give each `Reading` a source label and a rule with common input and output types. `Readings.verdict` returns `agreed` only when all supplied readings give the same output. Keep the dispute open until a reliable observation or source selects a reading. The list can omit the actual rule, so agreement does not prove the behavior of a build.

Use `disputeWithin` when one source gives conflicting statements. Record both statements with the same source ID in that row. Their text must differ after you remove leading and trailing ASCII whitespace. Changing only the locator does not count. The audit does not decide whether the statements conflict.

After a successful audit, use `Brief.openNotes` to list questions and disputes without a decision in row order. Use `Brief.outstanding` separately for findings. Neither query establishes the truth of a source statement.

#### Revisions and dependencies

`next.newlyAccepted old cases` reports inputs that now pass, in case order with duplicates.
An empty result proves `next.Refines old` only if the cases cover the domain.
Reverse the comparison to detect new rejections.

`DesignDoc.findSignatures` searches for names in the types of definitions and theorems.
`DesignDoc.impactPaths` gives one shortest path from each affected row to a change.

| Snapshot | Input | What Lean checks |
|---|---|---|
| `Brief.snapshot` | Quoted definition name with explicit type `List (Brief K)` and no type alias | Lean reads the rows and links from the same definition. |
| `Review.snapshot` and `Review.guardChanges` | Closed domain type or `[Lean.ToExpr D]` for a generic helper | Named rules and labeled samples must use the declared domain. Lean cannot establish equality of runtime values. |

Include all local helper namespaces. The brief snapshot follows the definition and local links.
It sorts entries by name. A missing declaration or an exhausted budget stops capture.
External definitions and separate commands such as `#guard` stay outside the snapshot.

For a group of rules, define each rule and its shared sample list in separate closed declarations.
Keep the name and declaration context that Lean supplies for `DesignDoc.Tracked.of`.
A different name fails the check. If you override the context, run all checks without a saved snapshot.

Run `DesignDoc.Review.guardChanges` with all relevant namespaces.
Constructor order affects the snapshot. Different declarations can have the same hash.
If the capture code, toolchain, external inputs or namespaces change, run all checks.
Review and save a new baseline only after all checks pass.

`DesignDoc.diff` includes unversioned requirements in `affected` at distance zero.
`edits` lists only observable row changes. A revision with only spaces or invisible formatting marks triggers review.

- For `versionedCheck`, supply a new implementation revision and a distinct encoding for each input.
- For captured declarations, use `Source.checkedRow`. Add dependent sources with `attach`. It preserves duplicate source keys for `diff` to reject.
- `RuleSuite.guardAffected` accepts zero matches in a nonempty suite. It rejects an empty suite or empty cases.

#### External observations

Use `Review.route` from `Gamelib.Verification.Evaluation.Brief` to assign permanent keys.
Supply earlier keys to detect deletions. Send predictions and facts to evaluators.
Check executable results and missing fields locally.
`MusicDirection.missingFields` checks the scene, mood, transition and cue or reason for silence.

For a written design, use `Criterion.designReview` to ask about one decision, reward or cue.
Use `Brief.limitQuestions` to ask whether an assumed, an advised or a fitted limit fits its aim. Each passage holds only the context, the aim, the limit and the `related` limits that you name, so the brief stays local. Send the passages with `--excerpts`. Add wrong limits as `decoys`, and do not trust an evaluator with an entry in `Brief.missedDecoys`. The answers are opinions. They do not change the `Brief.Basis` of a limit and do not replace a play test.

After an evaluation, call `Brief.opinions` once and write its result into the brief. It refuses the answers of an evaluator that accepted a decoy or gave no judgment on it. It also refuses unknown keys and values. `Brief.hear` adds the stored opinions to the aims, and `Brief.standing` with `Brief.askedNow` lists opinions about an older text as outdated. If you change a limit because of an opinion, give it the basis `advised`. `guardBriefAims` rejects a `reported` limit whose source has the name of an evaluator with a stored opinion on that sample. It cannot recognize an evaluator under another name.
Only `favorable` meets the criterion. Inspect the reasons for `mixed` and `unfavorable` ratings.
Use `missing` when the text gives no basis for a prediction. A prediction cannot establish how players responded.

In `Gamelib.Verification.Evaluation`, give each criterion a key, question, choices and accepted choices.
Set the evaluator IDs and the minimum vote count. Change the revision when the artifact or request changes.

| API | Result |
|---|---|
| `Request.indexResponses` | Validates votes and indexes them by evaluator and key. |
| `Request.evaluate` | Returns one result per criterion. Each criterion needs a quorum of accepted observations and no rejected observation to pass. |
| `Report.agreementDistribution` | Counts unanimous choices, splits and incomplete votes independently of acceptance. |

A pass cannot establish that an evaluator saw the artifact correctly.

Build the [optional Lean runner](../tools/evaluation/README.md) with `(cd tools/evaluation && lake build)`.
It sends text, still images or local clip measurements and frame samples to Codex or Claude Code.
Each run saves a `round-0` directory. The library, replay and comparison run offline.

- Start with `--resume` to save each validated answer. Keep the inputs and CLI versions fixed when you resume.
- For text, use `--strict` for single-line citations. Add `--quote-words` to set inclusive word limits.
- Use `cross-check` for independent review. Replay a saved round to check its report.
- Compare independent runs with known answers to check evaluator accuracy.

`evaluate gate` checks two full text rounds. Each key needs the same unanimous passing choice in both rounds.
Every observed claim needs a strict citation and support from a different provider.
Supply reviews for the first round, then the second, in evaluator order. Skip evaluators with no observed claims.
See the [evaluation commands](../tools/evaluation/README.md#check-two-rounds-and-their-evidence).

#### Assignments and repairs

Use `Assignment.solve_isSome_iff` to turn a successful search into a feasibility claim or prove that a feasible request list yields a solution. When proving a property of `Assignment.solveOrConflict`, use `Assignment.solveOrConflict_elim`. Each branch gives the exact results of both `solve` and `conflict`, including the order of choices or failing requests.

`Assignment.solveOrConflict` and `Assignment.conflict` reuse the initial candidate rows when testing smaller queues. `Assignment.isolate_map` proves that preparing the rows first preserves the exact conflict, including the order of repeated requests. The search can still explore exponentially many assignments.

Use `Assignment.isolate_cons` to reason about the first request. If the tail passes, keep the head and include it in each subsequent test. If the tail fails, discard the head and continue with the tail. For a failing input where removing requests preserves success, `Assignment.isolate_spec` proves that every proper sublist of the returned conflict passes. A shorter conflict may exist elsewhere in the input.

Import `Gamelib.Verification.Assignment.Constraints` for row requests. `Assignment.restrictRows` takes a rule, rows and requests. An invalid request index returns `none`. A valid request can leave an empty row. Both `solveWith` and `requestCost` apply the same filters in request order.

Use `Assignment.supportWith` to list distinct keys that extend to a complete solution. Pass the compatibility test, key, rule, rows, requests and zero-based row index. Keys follow their first occurrence after filtering. An invalid index or an unsatisfiable problem gives an empty list. Use `Assignment.diagnose` to identify invalid or conflicting requests.

`Assignment.repair` and `Assignment.repairWithin` keep pending alternatives on an explicit work list in compiled code. They try satisfying each preference first and keep that branch on a tie. The budget is inclusive. Search can still visit exponentially many branches. `Preference.minimize` sums the cost of requests that already conflict with the requirements in one pass.

#### Matching and capacity certificates

Use `decide` on `Assignment.Picks` for one choice per row or `Assignment.Valid` for pairwise compatibility as well. Both require decidable equality on choices. Import `Gamelib.Verification.Matching.Basic` to check a fixed list of owners. Add `Matching.Solve` for count bounds, `Matching.Pairs` for pair constraints or `Matching.Minimum` for costs. The full `Gamelib.Verification.Matching` import includes all three. `Verification.Cover.Overload` imports only the count solver.

Use `Matching.accepts` to check a proposed assignment. It counts owners once and checks each bin against its bounds. Both `Matching.shortage` and `Matching.overload` reject repeated or out-of-range bin indices.

Use `Matching.checkResult` to verify a supplied `MatchResult` without running the solver. Any acceptable assignment can pass. If a choice names a missing bin, only `.invalidInput` passes. The checker always rejects `.invalidCertificate`. A checked shortage or overload rules out every assignment by `Matching.checkResult_impossible`.

Use `Matching.solve` for shortage and overload certificates. The solver fills lower bounds in bin order, taking the first unassigned eligible item in input order. It then assigns remaining items in input order, taking the first eligible bin with room in each item’s choice list. In either phase, it searches for exchanges when no direct choice remains. An exchange can change an earlier assignment.

Use `Matching.solveCounts?` from `Gamelib.Verification.Matching.Pairs` when you need only the owners. It returns `none` for invalid indices or infeasible counts. If the solver cannot certify its answer, the function searches the remaining possibilities exhaustively. `solveCounts_eq` proves that the result, including owner order, equals `solvePairs` with every pair allowed.

#### Replay diagnostics

After a reconnect, call `System.Prediction.reconcile` with the trusted server cursor. Supply one action per serial from the confirmed boundary to the cursor, excluding the cursor. Include the game’s idle action for a timeout. If the batch invalidates a later prediction, the call reports the rejected tick. It returns no partial update. On success, deliver only the returned signals.

Use `Gamelib.Simulation.StateAudit` to check the starting state and each accepted input. `game.firstStateIssue? check actions` distinguishes a failed initial check, a rejected input and an invalid resulting state. Action indices start at zero. A result of `none` means every prefix of this action list reaches a state that passes the check.

Import `Gamelib.Verification.ReplayAudit` for all replay checks. Cue and ledger modules import `ReplayAudit.Basic`. Mount checks import `ReplayAudit.Timeline`. Add `ReplayAudit.Stops` to search by stop type or `ReplayAudit.Changes` to track warning counts.

For two snapshots, import `Gamelib.Verification.ReplayAudit.Delta`. Pass the key, earlier list and later list to `IssueDelta.betweenBy` for both additions and removals. Use `addedBy` for additions alone. Each call cancels the earliest matching occurrences and returns original records in input order. The key must be hashable. For a record without a hash function, use a text such as `reprStr issue` as the key.

#### Paths and distances

`Gamelib.Space.Network` defines `PathTo` and `PathTo.stays`. Both are available through `Gamelib.Verification.Progress`.
Import `Gamelib.Space.Navigation` directly for `perceive`, `Memory` and `Gate`.

If the network is closed over a finite list that includes the start, use its length as the search limit.
Then `Network.mem_unreachable` identifies all unreachable targets.
For first-match tables, `Transitions.stranded_eq_nil_iff` relates the audit to reachability.
The audit reports no stranded states exactly when every reachable state has a path to a goal.
See the [cave example](../manual/Guide/Traps.lean).

- `Network.distance` includes paths whose length equals the limit. Use `Network.distance_eq_some_iff` to obtain a `Network.Walk` of the returned length and a lower bound on every walk to the same destination. `Network.Walk.pathTo` forgets the length. By `Network.distance_eq_none_iff`, a result of `none` rules out exactly the walks within the limit. These results require no finite list of nodes.
- Import `Gamelib.Space.Route` to get the actual steps. `Network.route` accepts a goal predicate and an inclusive edge limit. It breaks ties by neighbor order and omits the start. The search scans each neighbor list in turn and stores a path only when it first discovers a node. Use `Network.follow` to replay the result. For one destination, `Network.route_length_eq_distance` relates the step count to `Network.distance`, including failure. `Model.shortest` uses the same search after checking the model and start.
- Use `Network.returnRoute? start limit` for a shortest nonempty route back to the start. A self-loop takes one step. A zero limit always fails. The returned steps include the final visit to the start.
- Import `Gamelib.Space.Network.Cost` to track a changing load or terrain cost. Call `Network.foldRoute? start steps initial step`. Omit the start from the steps. Each valid edge calls `step state from to` in traversal order. The network stays fixed. A missing edge returns `none`. An empty route returns the start and initial state. Use `Network.foldRoute?_fst` to recover the result of `Network.follow`. Use `Network.foldRoute?_append` to split a route and resume with its endpoint and state.
- To compare proposed routes in the same module, supply a fixed natural number cost for each directed edge. `Network.routeCost?` counts repeated crossings and returns `none` at a missing edge. `Network.cheapestRoute?` checks only the supplied routes. It skips blocked routes and routes that end outside the target set. The first minimum wins. An empty route costs zero and ends at the start.
- Use `Network.failedEdges` from `Gamelib.Space.Route` for a fixed list of routes in one period. It requires hashable node IDs. Count repeated visits separately. Each directed edge appears once in the result if it is missing or its load exceeds capacity. A missing edge fails even at zero load. The result follows first traversal order. Use `Network.edgeLoad` to inspect an edge.
- To check a saved route against a changed map, call `Network.followChecked`. A `Network.BlockedEdge` records the first missing edge and its zero-based index. `Network.followChecked_error_iff` shows that the preceding moves reach its source. Keep those moves and use `Network.follow_replace` to check a detour from that source. The guarantee applies to a single map. If earlier doors have also closed, start from the current room and check only the remaining moves.
- For multiple destinations, `Network.unreachable` runs one breadth-first search and returns the destinations it missed in input order, including duplicates. Nodes need a hash function.

#### Transition tables and traps

- `Transitions.auditNodes` lists states from the start, goals, edge endpoints and declarations in first occurrence order. `closed_auditNodes` proves that every effective move stays in this list. For other networks, `Network.cannotReach` searches only through listed nodes and keeps duplicate results. If every outgoing edge stays in the list, `mem_cannotReach` rules out all finite paths to a goal.
- `Transitions.network` includes every declared edge. If several rows match the same state and action, `Transitions.step` executes the first. Use `Transitions.effective` to follow the first matching row for each action. The theorem `mem_effective` connects each edge to a successful `step`. In `Transitions.audit`, undeclared nodes still participate in the search. A stranded node must be reachable from the start and have no path to any goal.

- Import `Gamelib.Verification.FlowRoute.Indexed` to reuse `edges.index` across queries. The index needs hashable states and actions. Building it scans the table, so a single lookup on a small table can cost less with `edges.step`. Rebuild after editing the table. The index preserves the first binding, action order and exact route result. Use `Transitions.index_system` to transfer proofs about the original system.

- Import `Gamelib.Verification.Flow` for `Transitions.audit`. It indexes the table and searches forward from the start and backward from all goals. States and inputs must be hashable. Use `Transitions.findStranded` for the shortest input sequence into a trap. `diagnoseStranded` also reports the endpoint and reuses the same index to list every state reachable from it. The input limit applies only to entry. A cutoff means no trace within the limit reached a trap. An unreachable result rules out every entry trace. `reachableStates` lists the starting state first, then reachable states in order of first mention in the table.

Import `Gamelib.Verification.FlowRepair` for `Transitions.repairEscapes?`.
The search checks the unchanged table first. It skips proposals over budget or with an existing binding.
The remaining proposals can still yield exponentially many subsequences.

`blockedEscapes` combines all individually affordable proposals for unbound inputs.
It lists originally reachable states that still cannot reach any goal.
One such state rules out a repair. An empty list leaves two risks.
A route can exceed the combined budget or require conflicting choices.

#### Button changes

- Import `Gamelib.Verification.FlowRoute` for button checks. `Transitions.diagnoseAvailability` counts the final attempted input toward the limit. It caches menus on demand for the start and table destinations. `buttonChanges` checks every reachable screen, including screens behind missing buttons. For repeated queries on one table, reuse `edges.index` with `Index.buttonChangesAt`.
- Import `Gamelib.Verification.FlowRoute.Buttons` to apply saved or hand-written edits without importing route search. `Gamelib.Verification.FlowRoute` exposes these declarations under `Gamelib.Transitions`.
- Bind `let layout := Transitions.prepareButtonChanges buttons changes` once, then call `layout.lookup` for each screen. The first edit wins. Every occurrence of a disabled action disappears. Other buttons retain their order and duplicates, and newly enabled actions come last. Applying a complete report to the original layout clears all reachable mismatches by `apply_prepareButtonChanges`.
- To reuse a saved report, convert it once with `Transitions.repeatableButtonChanges`. Applying the converted report twice gives the same lists as applying it once. On the original layout, the first application matches the generated report exactly. For hand-written edits, `ButtonChanges.repeatable` moves already enabled actions to the end and preserves duplicates in the requested list.
- For a sequence of edits, use `Transitions.prepareButtonBatches buttons batches`. Each batch uses its first edit per screen. Later batches see the earlier results. The layout stores the final lists for edited screens and reads other screens from `buttons`. This avoids nesting a lookup function for each batch. The theorem `prepareButtonBatches_eq` gives the same result as `batches.foldl Transitions.applyButtonChanges buttons`.

### Economy and timing

`Almanac` counts days from zero, and `yearDays` and `dates` count from zero too. `When.next?` covers all later days and not only one year. `earliest` ignores amounts, prices and energy, so a real player is later. `depth` limits the length of a recipe chain, and a chain that is too long gives `none`. The weather of a day does not depend on the day before.

`DayLife` pays energy and minutes for each step and refuses a step that does not fit. A day ends if the player has no step, after 200 steps or at `dusk`. A walk costs time and no energy. `Bond` limits start again on fixed days, so a gift on the last day of a week and one on the first day of the next week both count. The results of the computer players hold for their rules and seeds only. Repeat a close comparison on new seeds before you trust it.

Use `Budget.cover` to pay from several funds. Put the funds in debit order. Each row has its own balance and limit. Use `Budget.cover_length` to check a debit index against the list of funds. Repeated keys represent separate balances. Check the shortfall before you commit a payment that requires full coverage.

- Pass signed changes to `Budget.required` in settlement order. The opening balance and every intermediate balance must stay nonnegative. The model assumes no overdraft, interest or storage cap. The compiled scan tracks the largest deficit so far. Use `Budget.required_append` to combine reserves and `Budget.closing_append` to chain final balances. Both are available from `Gamelib.Core.Resources` along with `Budget.solvent_append`.

Import `Gamelib.Simulation.StackBag.Batch` for `bag.applyPickups items offers`. The first offer checks the opening bag and drops rows with zero remaining units. Each later offer uses the preceding inventory. An empty batch returns the original rows and no reports, even for an invalid bag. Compiled code updates only the offered kind’s balance and stack contribution between offers. It packs all accepted additions together at the end.

`StackBag.occupancy` rounds stacks up separately for each kind before summing the slots. The compiled sum uses a left fold.

Import `Gamelib.Simulation.StackBag.Pickup` for `roomFor`, `pickup` and `applyPickup`. The last function checks the opening bag and packs the updated rows, even when the accepted count is zero.

`StackBag.pack`, `occupancy` and `settle` need hashable kinds. Compiled code builds a balance map and keeps first-occurrence order separately. A zero row reserves the position of a kind that later gains units. Settlement debits all costs before crediting outputs and checks capacity last. Each scan performs a bounded number of hash operations per row. Hash collisions can increase lookup time.

For repeated quantity queries, bind `balances := Exchange.indexAmounts items` once. Read a kind with `Exchange.readStock (fun _ => 0) balances kind`. The theorem `Exchange.readStock_indexAmounts` identifies this stock with `Exchange.amount items`.

#### Probability and deadlines

Import `Gamelib.Core.Threshold` for all searches. Modules that use a single search import its submodule. If Lean does not find a name, add the submodule listed above. For an upward-closed test, `Threshold.leastFrom test lo hi` requires a passing upper bound and no hits below the lower bound. `Threshold.probeUpper test cap` tries zero and powers of two below the cap. It returns the cap if every probe fails, even when the cap fails too.

`FirstHit.draw` stops at the first hit or exhaustion.
`Gamelib.Core.FirstHit` imports `Gamelib.Core.Threshold.Basic` for minimum draw counts.
Use `FirstHit.Streak` to reset a schedule after each reward and force a hit after the last allowed miss.
See the [repeated reward example](../manual/Guide/Attempts.lean).

- `FirstHit.Streak.rewards` records every draw, including misses.
- `Guaranteed.check` validates the weighted table after the miss limit.
  The [inventory example](../manual/Guide/Attempts.lean) distinguishes a guaranteed reward class from a specific item.
- `FirstHit.Streak` imports `Probability.Compact` to merge counters.
  It uses `FirstHit.Reach` and `FirstHit.Schedule` for the first-reward probability.
  See `FirstHit.Comparison` for expected step comparisons.

`FirstHit.runUntil` retains elapsed steps and the state at first success or timeout.
It checks step zero through the deadline, inclusive.
`FirstHit.minimumDeadline` finds the earliest step through a supplied cap that meets a probability threshold.

Compiled `FirstHit.reached` and `FirstHit.minimumDeadline` merge completed runs into one outcome.
The deadline search reuses the remaining states at each step.
Lean checks both implementations against the definitions based on `runUntil`.
Import `Gamelib.Verification.Markov.Deadline` for `Chain.within_eq_reached` to relate the two deadline calculations.

For a goal that can disappear, use `FirstHit.reached_project` to compare a full state with a summary. Both states must identify success. Their transitions need to agree on the summary only before success. See the [first key example](../manual/Guide/Attempts.lean). Compiled `expectedSteps` and `minimumDeadline` stop scanning when the ordered distribution of pending states and success weight repeats. A constant visit rate alone cannot rule out a later success.

Import `Gamelib.Verification.Markov` for all five chain modules.
`Markov.Power` computes transition distributions and inclusive first-hit probabilities by repeated squaring.
Exact denominators can grow with the horizon.

The full `Markov` module imports `Model.CTL` through `Markov.Passage`.
Add `Gamelib.Verification.Model` for system certificates or repeating traces.
`Gamelib.Tactic.Verification` imports `Markov.Basic` for the invariant law.
It imports `Model.Basic`, `Model.CTL` and `Model.Lasso` for the model rules.
For `game_simps`, import the chain solvers or `Model.System` separately as needed.

Use `FirstHit.Streak.RewardPolicy` when inventory changes the ordinary or guaranteed table. The miss limit stays fixed. `RewardPolicy.chance_one` bounds the draws needed for a hit count. Use `RewardPolicy.preserves` for collection rules such as receiving a particular item at most once.

#### Recorded input and rhythm

Use `TimingSample.offsets?` for recorded ticks paired with closed target windows. Add the same signed offset to each input tick. A result before zero fails. Supply a closed range of settings in ticks. Empty input keeps that range. Incompatible pairs give `none`. The calculation assumes fixed pairs. It does not assign inputs to prompts or measure device latency.

- `KeyChange.prepare` requires `DecidableEq` and `Hashable` on keys. It records keys in first appearance order and sorts each key’s reports by tick, preserving input order at ties. A missing key has an empty history. `RecordingIndex.audit` starts with all keys released and returns the first issue on each failing key. `RecordingIndex.quiet` checks both endpoints of a closed interval and accepts an initial held state. For one key, `KeyChange.index` needs only decidable equality.
- `RecordingIndex.judge chart now` and `RecordingIndex.review rules chart` assume released keys at the start. The index caches fresh presses on first use. A partial judgment reads through `now` and keeps the original input positions as IDs. A full review includes every input, even after the final prompt. `KeyChange.prepare_judge` and `KeyChange.prepare_review` prove equality with the direct APIs.
- Compiled `Prompt.judge` and `InputCue.judge` accumulate judgments in reverse and restore chart order at the end. This keeps the result list from consuming one stack frame per chart row.
- For a recording that starts with keys held, pass them to `InputCue.judge` or build `KeyChange.prepareChart events held` once and reuse `ChartIndex.judge chart now`. Both treat a repeated down report as a continuation. A held key with no reports breaks any rest on that key once the rest starts. `KeyChange.prepareChart_judge` proves agreement for every initial state. If supplying presses to `InputCue.judgeWith`, keep them in chronological order and use the same initial state for extraction and rest checks. The first future press ends the observed prefix.

#### Timestamps and capacity

- `TimeOrder.check tick xs` accepts nondecreasing timestamps.
  `TimeOrder.checkFrom tick low xs` also requires the first tick to be at least `low`.
  Both accept empty input.
- `TimeOrder.firstViolation? tick low xs` reports the first failure by zero-based source index, lower bound and actual tick.
  The bound starts at `low` and advances to each accepted tick.
- Use `System.runFrom_isSome_iff_checkFrom` if the system accepts exactly the inputs at or after its clock.
  It must set the clock to each accepted tick.
- `TimeOrder.sort` keeps input order at equal ticks.
  The compiled function checks adjacent timestamps first and reuses ordered input.
- `Timed.compact initial xs` keeps the last write at each tick only if the value changes. The compiled function runs in linear time on chronological histories and sorts unordered input once. `Timed.mem_compact` characterizes each retained assignment. `Timed.compact_sublist` proves that ordered input only loses writes. `Timed.compact_sublist_sort` gives the same guarantee after a stable sort for arbitrary input.
- `Timed.latest? changes t` returns the last input assignment at the greatest timestamp at or before `t`. It returns `none` only if all writes are in the future or the input is empty. An explicit write of the initial value still has a timestamp. `Timed.valueAt initial changes t` uses the initial value when no assignment qualifies. Both compiled queries scan once without sorting. For repeated queries, `Timed.prepare` sorts and indexes once.
- `Capacity.overloadRuns` merges adjacent overload spans and clips them to a half-open window. A change of tasks does not interrupt an overload. One tick at or below the limit separates two runs. `overloadTicks` sums their lengths without collecting the active task lists. `overloadTicks_eq_zero` relates a zero count to a passing window peak. Removing bookings cannot increase the count (`overloadTicks_sublist`).
- `Capacity.firstOverload?` returns the first tick above the configured limit. `Capacity.firstExcess` and `Capacity.firstExcessAfter` take an explicit limit and return the tick and load together. Equality passes. The window includes its start and excludes its stop. A cut includes all later ticks and the cut itself. Both queries sample the initial load and search the sorted changes if needed. `LoadIndex.Represents.firstExcess_eq` proves agreement for fully indexed windows. For a shorter index, `firstExcess_filter` drops a hit at or beyond its stop.
- `Capacity.peak_le_iff_forall`, `peakDuring_le_iff` and `peakAfter_le_iff` compare peak demand with any bound over the whole schedule, a half-open window or all ticks starting at the cut. For a fixed owner, removing bookings cannot increase demand at any tick or the peak over any of these ranges. The earliest peak can move. Each occurrence contributes its own cost.

#### Growth and timed modifiers

- `Growth.value` starts at index zero. After the opening list, the first value is the base, followed by the base times successive powers of the factor. `Ramp.sample` uses exact rational time and holds the endpoints outside the interpolation interval. For whole-tick durations, `Ramp.sample_ticks` and `Cursor.sample_ticks` express interpolation in terms of `Ramp.fraction`.
- `Gamelib.Core.Modifier.Basic` provides ordered stat changes without choice tables or policies. `Modifier.runGroups base changes sources` applies the changes in source order without flattening the lists. Both `Modifier.round` and `Rounding.scale` use `Rounding.apply`.
- `Gamelib.Time.TimedModifier.Admission` provides `admit` and `compile`. `clipAt?` cuts one booking at a replacement tick. `TimedModifier.Audit` adds `audit` and `decisionsFrom`. The latter processes an indexed list in the supplied order from an existing plan. `TimedModifier.Counts` adds proofs about limits. For large inputs, import `Gamelib.Time.TimedModifier.Sweep` to enable the compiler rewrites for `compile` and `audit`. The `Gamelib.Time.TimedModifier.Compilation` import includes all four modules.
- `Gamelib.Time.TimedModifier.Stats` imports `Gamelib.Core.Modifier.Basic`. Import `Gamelib.Core.Modifier.Choices` for choices or `Gamelib.Core.Modifier.Policy` for budget rules. Use `Modifier.Endpoints` for attainable extremes under a policy and `Modifier.Tuning` to check them against a tuning row. The full `Gamelib.Core.Modifier` import includes these operations. `TimedEffect.firstRangeFailure?` checks inclusive base and output ranges over the full schedule.
- `proportion? part total` returns the exact share as a rational number. It returns `none` if the total is zero or the part exceeds the total.
- `Ramp.fraction duration elapsed` clamps progress at one for positive durations. At duration zero it returns zero, so `Assembly.slideFraction` keeps the starting pose. `Fade.progress` returns one for an instant fade. `HoldConfirm.progress_pending` uses the positive delay of the captured widget.
- `Gamelib.Time.Clock` imports `Gamelib.Core.Ramp`. Import `Gamelib.Core.Growth` for growth schedules or `Gamelib.Core.Rate` for rates. For voice queries alongside animation, loop mixing, light layers or text fades, import `Gamelib.Time.Fade.Voices` directly. The full `Gamelib.Time.Fade` import includes all fade modules.
- Start `Retry.next` at attempt one. A failure below the limit repeats the stage. Success or exhaustion advances to the next stage at attempt one, or returns `none` at the end.
- `Quota.violations` reports zero-based starts of overlapping blocks of a fixed number of observations. Use `Quota.blocks` for disjoint blocks starting at index zero. A short trace has no complete block. Use `Quota.sumViolations` or `Quota.sumBlocks` when a frame can contain several events. Supply a natural weight per observation. The allowed interval includes both endpoints. A zero weight still uses one position. `Timeline.debounce` sorts by time and keeps the first event per key. The next event qualifies at the exact cooldown boundary. Suppressed events leave the boundary unchanged.

### Feedback and presentation

`Gamelib.Presentation.Feedback` includes text, animation, audio loop and cue checks.
`Animation`, `Template`, `Lifecycle`, cue analysis, verification and tactics do not load it.
For repeated asset lookups, use `Feedback.CatalogIndex` or `CueIndex`.

| Task | Import |
|---|---|
| Check a single response rule | `Gamelib.Presentation.Feedback.Rules` |
| Check a recording | `Gamelib.Presentation.Feedback.Plan` |
| Explain a failed count | `Gamelib.Presentation.Feedback.Timing` |

`rule.timings trace` lists responses with matching cause, channel and asset in recording order.
Each entry gives the original zero-based index and the distance in ticks from the inclusive delay range.
An empty list means no matching response appears. A response can arrive before the trigger.
`CueRule.count_timings_onTime` equates the on-time count with the count in `rule.satisfied`.

For a closed recording, `CuePlan.issues` reports unfinished observation windows, invalid variants, count errors and unexpected outputs. See [presentation checks](../manual/Guide/Systems/Feedback.lean).

Use a distinct trigger ID for each occurrence. `CueRule.satisfied` counts events that match the trigger, channel, asset list and inclusive delay range. Check the full response window before interpreting a missing cue. Other events do not affect the count. Use `Catalog.issue` to catch missing IDs, duplicate IDs and unsupported channels.

`CueRule.conflicts` detects a minimum count above the cap of another rule. That rule covers the same trigger and channel, a superset of the variants and a containing delay range. The theorem `incompatible` proves that such a pair cannot share a satisfying trace. A negative result leaves other causes of inconsistency open.

- `CuePlan.canChooseCuesWithPools` checks whether a subsequence of the offers satisfies the plan and all listed pools when appended to the fixed cues. An empty label list removes pool limits only. Repeating a label repeats the same check. The search can take exponential time.

#### Cue alignment and offsets

Use `Gamelib.Presentation.Feedback.Alignment` when one cue can satisfy multiple rules. `plan.acceptsWithOffsets through trace offsets` checks the closed recording, rejects invalid rule indices and checks every accepted source and target pair for each offset. Each inclusive range applies to the target tick minus the source tick. A negative value means the target came first. A cue that matches both rules pairs with itself. Use `plan.triggerOffsets` with distinct occurrence IDs to keep repeated triggers separate. For one owner per event, use `CuePlan.synchronize` instead.

`plan.offsetIssues trace offsets` reports invalid offsets and offending pairs in offset order. Each pair identifies the original source and target event indices and the signed lag. All indices start at zero. If one side has no accepted cue, there are no pairs to report. Check `plan.issues through trace` for missing responses. `CuePlan.issuesWithOffsets_iff` proves that both reports are empty exactly when the combined check passes.

Choose the result you need for two rules.

- For a Boolean, import `Feedback.Lag`. `CueRule.withinLag` checks the earliest and latest accepted target ticks for each accepted source.
- For individual failures, import `Feedback.LagReport`. `CueRule.lagIssues` lists violations in source order, then target order.
  Compiled code skips sources whose earliest and latest target lags both pass.
  For more than two failing sources, it groups adjacent targets in balanced trees.
  It skips groups whose lag bounds pass. If every pair fails, the output alone takes quadratic space.

- For the failure count, import `Gamelib.Presentation.Feedback.LagCount`.
  `CueRule.lagIssueCount` sorts accepted target ticks.
  For each accepted source, it searches for both endpoints of the allowed interval.

Import `Gamelib.Presentation.Feedback.OffsetCount` for `plan.offsetIssueCounts trace offsets` or its sum, `plan.offsetIssueCount trace offsets`.
Each invalid rule reference counts once. Repeated offsets share a calculation and count once per occurrence.
The sum equals the length of `plan.offsetIssues trace offsets`.

Use `offsetIssueCount_append` to add counts from separate batches of offsets over the same recording.
Splitting the recording can lose pairs that span the split.
Zero means the offsets pass. Check `plan.accepts through trace` as well for missing cues and deadlines.

Import `Feedback.FirstOffset` for `plan.firstOffsetIssue? trace offsets`. It returns the first entry of the full report or `none`. For each valid offset it checks target time bounds, looks for the first failing source and scans for the first offending target only if needed. Use `CueRule.firstLagIssue?` to check a single rule pair.

Import `Feedback.Slack` for `plan.minimumOffsetSlack? through trace offsets`. A result of `some n` means that extending both ends of every offset by `n` ticks works and every smaller allowance fails. A result of `none` means the base recording fails or at least one offset names invalid rule indices. The search leaves cue deadlines and counts unchanged. Use `Offset.extend 0 n` to allow extra delay while keeping the original lower bound.

#### Animation and playback

Use one time unit for `Audio.loopFits` and supply an exclusive loop end.
For a full clip, `Animation.fits` requires a first key at zero and strictly increasing times below the duration.
`Animation.pulses` counts entries into a pose condition in frame order.
For `textFits`, choose a measurement function that matches the budget. `String.length` counts Unicode code points.

`Sequence.fromTime` emits each segment at its start and always emits the final value, even for an empty sequence. Zero durations preserve input order at ties. Negative durations can move the clock backwards. The compiled traversal uses constant call stack and stores one output entry per segment plus the final entry.

The compiled `Animation.fits` and `Animation.pulses` checks scan keys in input order without building lists of adjacent pairs. `fits` rejects an empty clip. `pulses` counts the first visible pose and each later transition from hidden to visible, even if the timestamps fail `fits`.

`Gamelib.Presentation.Lifecycle` imports `Gamelib.Presentation.Feedback.CatalogIndex` for the asset index. Add `Gamelib.Presentation.CueIndex` for indexed recording checks. Use `Presentation.prepare` once per design to share it across transitions. The direct checks work without an order on asset IDs.

`Localization.issues` reports each repeated locale and key after its first occurrence. It lists duplicate locales before duplicate keys and preserves declaration order within each group. Compiled code collects duplicates with a tail-recursive scan.

#### Attribution

Use `Gamelib.Presentation.Attribution.Eligibility` to check one labeled cue with `decide` on `Admissible` or inspect `causeChoices` for a missing ID. Import `Attribution.Evidence` for `Explains` or `Attribution.Linked` for `ExplainsWith`. Both check a supplied assignment in recording order. Import `Attribution.Search` to find assignments and `Attribution.Completion` to fill IDs shared by every assignment. `Attribution.Basic` includes all these operations.

`Attribution.Adjustment` imports `Attribution.Linked`. Add `Attribution.Labeled` for `synchronize` or `Attribution.Search` for `explain?`. `Adjustment`, `Slack`, `Diagnosis` and `Cost` do not load `fillCauses`. For it, import `Attribution.Completion`. `Attribution.Labeled` uses `Matching.Pairs`. Add `Gamelib.Verification.Matching.Minimum` for `minimizePairsWith`.

#### Voice scheduling

Use `Gamelib.Time.Fade.Samples` for per-voice samples from an existing trace. Import `Gamelib.Time.GainMix.Playback` for indexed totals. Compiled `GainMix.total` and `PlaybackIndex.totalGain` accumulate exact rational gains in one pass over the durations or snapshot without building a list of samples. `LiveMix` and `MixBalance` use `Gamelib.Time.GainMix.Peak` for duration calculations. For voice scheduling or volume sliders, import `Gamelib.Time.GainMix`.

Import `Gamelib.Time.Voices` for priority scheduling, playback, validation and capacity inference. Use `Gamelib.Time.VoiceStealing.Playback` for sequential admission without capacity searches. The full `Gamelib.Time.VoiceStealing` import adds `Stealing.minimumFor` and `Stealing.leastForDurations`. Use `Gamelib.Time.Voices.Allocation` to choose between the two policies, `Gamelib.Time.Voices.Inference` to infer capacity from a recording or `Gamelib.Time.VoiceLimits` to simulate a range of pool sizes.

`VoicePool.Admission` in `Gamelib.Time.Voices.Admission` is the one form of a rule for arrivals. `Stealing.rule` and `Grouped.rule` give it. Write `policy.rule.frames`, `policy.rule.durations` and `policy.rule.shortfalls` for both. At each start tick, expire old voices first, then process arrivals in booking order. A later arrival at the same tick can displace an earlier one before it plays. For a custom rule, return the surviving voices and at most one loss per arrival, and prove `perm`: no voice is lost without a report.

`VoicePool.bestAcross` accumulates scene scores in input order and stops scoring a policy at the first rejected scene. Both direct and prepared scoring sum missed bookings with a left fold.

`Voice T` has computable equality when `T` does. Its instance has priority 1 so that existing proofs of `GainMix.total_trace` retain classical membership under `open scoped Classical`. For executable comparisons inside that scope, use `attribute [local instance] Gamelib.VoicePool.instDecidableEqVoice` in a section where the task type has computable equality.

| Task | Import |
|---|---|
| Read recorded frames | `Gamelib.Time.Voices.Trace` |
| Generate frames | `Gamelib.Time.Voices.Scheduling` |
| Check a recording against bookings | `Gamelib.Time.Voices.Validation` |
| Use `VoicePool.required` or `durations_full` | `Gamelib.Time.Voices.Durations` |
| Use `Capacity.peak` or `peakTime` | `Gamelib.Time.Capacity.Peak.Basic` |
| Use `VoicePool.minimumFor`, `bestPriority` or `leastForDurations` | `Gamelib.Time.Voices.Planning` |

Fade and caption playback import `Voices.Measurement`. Add the imports above for other operations.

`Window` has decidable equality. `VoicePool.Voice` and `VoicePool.Frame` inherit it from the task type.
Frame equality preserves list order. `traceIssue` checks membership with multiplicity across both lists.
`allocationIssue` compares the two groups separately against reference frames.

Import `Gamelib.Time.VoiceStealing.Grouped` for shared and per-group limits. Assign each task to one group on the bus. If the incoming group is full, choose a replacement only within that group. Otherwise use the shared pool, which can replace a voice from any group when full. A score of `none` protects a voice. Replace the voice with the lowest eligible score, breaking ties by oldest arrival. If no candidate can yield, reject the request. A group limit can cause a loss while the bus still has room.

`Grouped.frames_valid` and `snapshot_valid` guarantee both limits at recorded starts and at any tick. Use `rule.durations` for uninterrupted playback in booking order. A voice lost on arrival gets zero ticks. Interrupted voices never resume.

Import `Gamelib.Time.VoiceStealing.GroupedLimits` to vary the shared capacity with `policy.withCapacity k`. A larger pool can keep a protected voice that blocks a later request in its group. A duration check can therefore pass at one capacity and fail at the next. Use `Grouped.leastForDurations` for a custom check or `Grouped.minimumFor` for per-voice minimums. A result of `none` means no shared capacity works under the current group limits and scores.

Use `Grouped.frameLimits` to inspect survivors and loss order at each start tick. Two policies can give every voice the same duration but lose voices in a different order. For checks on durations in booking order, use `Grouped.limits`. If you need only the smallest passing size, `leastForDurations` stops at the first success. By `leastForDurations_eq_minimum`, it gives the same answer as `Limits.minimum` on the full duration table.

Both tables cover capacities from zero through peak demand. The `atPeak` field stores the simulated peak verdict. Group limits can still cause failure there. By `frames_stable`, all larger capacities produce the same playback and losses. Use `Limits.safeFrom` for the first size from which all larger pools also pass, and `Limits.shared` to require one size across several scenes.

#### Voice limits and repairs

For previously computed results, `Gamelib.Time.Voices.CapacityMatch` combines recorded constraints and `Gamelib.Time.VoiceLimits.Basic` also checks a table of passing sizes. Neither imports the voice scheduler. The full `Voices.Inference` and `VoiceLimits` imports expose the declarations of all their parts.

Import `Gamelib.Time.VoiceLimits.Conflict` to diagnose a list of `Limits` tables. Each table gives a verdict at index `k` in `below` for capacity `k`, then uses `atPeak` for every size from `below.size` onward. Use `Limits.feasible? checks recorded` for the smallest size that passes every table. Keep the recording constraint fixed throughout diagnosis. Use `.exact k` for a known size, `.atLeast k` for a lower bound or omit it to allow any size.

Use `Limits.conflict?` to find one irreducible conflict in the first failing prefix. The last index identifies the check that made the prefix fail. The search caches intersections for each suffix of that prefix. By `Limits.conflict_eq_prefixConflict`, it returns the same indices in the same order as `Assignment.prefixConflict?`, even when checks repeat.

Removing any member resolves that conflict, though other checks may still fail. Use `Limits.singleRepairs?` to test each reported index against the full list and find every individual deletion that restores feasibility. Both calls return `none` on feasible input. For `singleRepairs?`, `some []` means one deletion cannot suffice.

Import `Gamelib.Time.VoiceLimits.Repair` for `Limits.failedAt checks k`, the indices of all checks that fail at capacity `k`. Count from zero in input order, including repeated checks at separate positions. Any proposed revision list must cover every failing index to leave the other checks passing. Duplicates and out-of-range indices add no coverage.

Use `Limits.bestRepair checks recorded` to minimize the number of revisions across the full list. It returns the permitted capacity with the fewest failures and the indices from `failedAt`. Ties favor the smaller capacity. By `bestRepair_minimal`, no other permitted capacity can pass every check outside a shorter revision list. An empty list of revisions gives the same capacity as `feasible?`.

Use `Limits.bestRepairKeeping checks required recorded` when a rule such as a dialogue minimum must hold. Combine several mandatory tables with `Limits.shared` and pass the result as `required`. The recording and the mandatory table restrict the available capacities. Among those capacities, minimize failures in `checks` and break ties by smaller size. The returned indices refer only to `checks`. A result of `none` means the fixed constraints rule out every capacity, even if you drop all optional checks.

Both repair searches use `NatRange.minCost?` without building a list of candidate capacities.

- For an exact recording, test one candidate.
- For `.atLeast n` with `required.atPeak = false`, scan `[n, required.below.size)`.
  If `n ≥ required.below.size`, no candidate remains.
- If the mandatory table accepts its peak or no mandatory table applies, scan from `n` through the largest peak across all tables.
  If `n` exceeds every peak, test `n` alone.

The search skips forbidden capacities and stops at the first with zero failures.
Only the winning capacity needs a list of failed indices. `failedAt` collects them with `indicesWhere`.

`VoiceLimits.Repair` imports `VoiceLimits.Conflict`, and `VoiceLimits` includes both.

#### Spatial audio

Use `Audio.spatial` to scale clip gain by distance. `DistanceGain` interpolates in squared distance between two radii. `SpatialAudio.peak` returns the peak multiplier and a time that attains it for a linear joint slide. The [tram example](../manual/Guide/SpatialAudio.lean) applies the multiplier to the clip before mixing.

`Gamelib.Presentation.SpatialAudio.Window` imports `Gamelib.Time.Schedule.Window` for `SpatialAudio.gainWindow`. The result uses playback ticks with an exclusive stop. Compare the distance multiplier against a level before applying clip gain. Use strict comparison at zero to exclude silence. See the [tram cue example](../manual/Guide/SpatialAudio.lean).

`Gamelib.Space.Rigid` imports `Gamelib.Core.LinearLimit` for `Box3.clipSegment`. `SpatialAudio.through` multiplies distance gain by the transmission of each world-space box that intersects the direct path. A single touching point counts. Repeated entries stack. See the [door example](../manual/Guide/SpatialAudio.lean).

`SpatialAudio.stereo` splits the attenuated multiplier along the listener’s local X axis. Positive offsets pan right. The channels sum to the mono multiplier. Set `StereoPan.width` to the lateral distance at which a single channel receives the full signal. See the [listener rotation example](../manual/Guide/SpatialAudio.lean).

`Gamelib.Presentation.SpatialAudio` uses `Gamelib.Core.Threshold.Basic` for `SoundTravel.delay`. Supply distance per tick and a nonnegative offset from the listening point to each ear. `SpatialAudio.arrivals` returns absolute ticks for the direct path with both poses fixed at emission, independently of attenuation. See the [chime example](../manual/Guide/SpatialAudio.lean).

`Gamelib.Space.Rigid` and `Gamelib.Presentation.SpatialAudio` import `Gamelib.Core.Quadratic` for closest points and wave arrival times. `SoundTravel.movingDelay` returns an elapsed tick and a rational time in range. `SpatialAudio.movingArrivals` takes a world-space listener velocity and returns absolute ticks for each ear through an inclusive elapsed deadline. See the [moving listener example](../manual/Guide/SpatialAudio.lean).

`GainMix.firstExcessWithValue` and `Duck.firstExcessWithValue` return the first tick strictly above the limit and the exact value there. Equality passes. The original `firstExcess` functions return just the tick.

### Maps and levels

The [map guide](../manual/Guide/Maps.lean) has an example of each module.

#### Rooms and houses

`Plan` builds rooms in the form of boxes on the axes of the world. Rooms that share a wall touch without an overlap. Run `Plan.issues` first. It lists overlaps and doors that do not lie in the shared wall of exactly two rooms. It also lists two doors that share a part of one wall, because the shut one would block the open one.

`Plan.links` gives links in both directions, or in one direction if the door has `into`. `Plan.solids` takes the facts that the player holds and shuts all other doors. A door with `into` stays open in these solids.

`Plan.reached` walks through the house in steps of one meter, so make a door about two meters wide. Compare its result with the links.

`Plan.solidsWith` cuts windows into the walls. Check them with `Plan.badWindows`. A window makes no link. Its opening must be lower than a standing player. The walker of `nav` does not crawl.

#### Area maps, keys and facts

`AreaMap` facts are permanent. Use `without` for a door that a fact closes. Two doors with the same ends act as alternatives. If the second one adds other facts, a route names it with `Act.via` and its number in `doors`.

`walkthrough` counts moves and pickups. Its `unreachable` result covers sequences of every length, and `cutoff` means that the limit was too small. `softlock` gives `trapped` with the moves that lead to the trap. Counted resources and timers are outside this model.

`walkthrough` and `softlock` visit each set of facts. Each more free thing doubles their time: 13 things in one room need seconds, and 30 make a billion positions, which is more than a computer can hold.

For a map with a way back through each door use `AreaMap.reaches?` and `AreaMap.alwaysReaches?` from `Gamelib.Space.AreaMap.Roam`. They take a `Goal` of facts and places and need milliseconds for 30 things.

`none` means that they give no answer: a door shuts or leads one way (see `roams`), or the goal asks for a place or a free fact although a final fact ends the game (see `Goal.clear`). `reaches_agrees` and `alwaysReaches_agrees` prove that they never disagree with the full search. They give no route. The time still grows with each real choice, that is a fact that forbids another one.

`Sectors` from `Gamelib.Space.Sectors` describes a level by the outlines of its rooms with exact fractions. Write the corners of each convex piece against the clock. Rooms that share a part of an edge are open to each other there. `issues` reads the shapes, and `areaMap` gives the ways for `walkthrough` and `softlock`, with a fall as a door in one direction. No room can lie above another one: use a `Deck` for an upper floor. The floor of a room with `Kind.water` is the surface of the water. A `Rope` is a ladder, a rope or a cable between two points, and it counts as a way. No outline can move. `walk` adds straight lines between the middles of the openings, so it can cut a corner of a room that is not convex. `sees` looks along one line to the middle of a body. A lift counts at its upper floor, and an enemy behind a pillar with one free shoulder counts as hidden.

`Fight.play` from `Gamelib.Space.Sectors.Fight` plays one fight on such a level from one seed. The same seed gives the same fight. `Site` holds the level as floats, so read the shapes with the exact checks first. One fight is one trace. Play many seeds and judge the share of wins with `Lab.Band`, and use new seeds after you change a level. The time to react, the aim and the share of good steps in `Player` are your guesses. Without `Stage.air`, bodies move in the plane and aim has no error in the height. A lift takes the hero up after a wait. The computer player knows the map, takes cover, shoots at barrels beside enemies, does not walk through living bodies and stops at edges that its way does not go down. It visits secret rooms only with `seeks`. It does not shut doors as a shield. `playSaved` goes back to a saved moment after a death. Prove the ways with `walkthrough` and `softlock`.

The brief defines all effects, resources and powers of a fight. An `Effect` changes the damage that a body takes or does, its speed or its aim, gives or takes health over time, or stops the body. Items, powers and hits of a `Strike` give it to heroes and enemies. An effect replaces one with the same name. A `Layer` takes a part of each damage before the health, and it can come back after a wait. A gun with a `magazine` needs a reload. A `Power` has uses that come back and a `Moment` in which the computer player uses it. With `Stage.crouch`, a hero bends down behind a low wall, which is a `window` room with a high floor, while it reloads or rests. The body stays down for the whole reload or rest unless a hit or a near enemy ends it.

Compare the wins with and without one part on the same seeds to learn its worth. The computer player uses each power in its moment and does not save it for later. It does not lean around a corner, throw at a place without a target or move while it bends down. Enemies with `covers` look for a place out of view on half of their turns and never bend down.

`Fight.playCrew` plays with one hero for each entry of `players`. `Rules` says whether they are friends or rivals, where and when a dead hero comes back, which items return or stay, and how much a shot of a friend hurts. A fact that a door, a switch or the way asks for counts for all heroes. The heroes act in the order of their numbers, so give equal players all numbers in turn. The computer players do not plan together or share supplies on purpose. In a fight between heroes they know the map and the places of the items, and they find each other only by sight and noise. With `back`, a crew cannot lose, so read the deaths and the time. `late` is the usual end of a match with a limit of time.

`Rules.teams` makes teams of heroes, and `Rules.kits` gives each hero its own guns and powers. A `Goal` is a set of zones to hold, a row of zones to attack, a cart to push or flags to carry home. `Match.victor` is the team that won. For a row of zones, `Match.steps` gives the tick of each taken zone and `Match.near` the greatest part of the next one, so two attacks with the same number of zones can still be compared. For the last squad on an island, give `rings` that get smaller, `lands` for random starts of whole squads, `down` for the help on the floor and `calls` for places that bring dead friends back. `Drop.keep` puts an item into the bag for later use. A gun with `mends` heals friends, `Strike.fades` takes damage away with the distance, and `Kick` opens the aim of a long burst. A `Power` with a `charge` gets its points from damage and healing. An `Effect` can hide a hero.

Read `Game.issues` first. It finds mistakes in the data and says nothing about balance. Test equal teams against each other before you compare two: in 1000 matches of equal teams the share of one side should be near one half. Friends with `Player.plans` shoot at the same rival and know what the others see. They wait for friends before a place with more rivals (`groups`), send one of three around (`rounds`) and set traps on ways that the rivals see late (`lurks`). Turn each habit off to learn its worth in your game. Their worth depends on the game, and it can be near zero. Friends do not talk. With `Rules.waves`, dead heroes come back together. A match of 36 heroes on an island of 384 meters takes about four seconds, and the first preparation of the level with its decks one and a half.

`Deck` hangs a bridge, a balcony or a crate in the rooms of a level, and `Panel` a rail or a wall of an upper floor. Set `Stage.air` for jumps, falls, pushes and shots with a height, and give `Sectors.site` the height of the best jump, or computer players do not find the ways over ledges. Without `air` all fights stay in the plane. `Pack.jumps` allows jumps in the air, `Act.leap` is a great jump, `Effect.soars` a jetpack, `Strike.push` throws bodies, and `Strike.arc` bends the way of a ball. A thing with `Foe.ride` needs `Stage.roads`, the same level prepared for its body. `Rules.flight` needs `lands`. A hero stands on a thing with `Foe.carries`, such as a crate that it builds. Let `Act.build` put the crate at the distance zero with `Moment.ledge`. Then a computer player builds it before a ledge that is too high for its jumps, if no other way is about as short. Give `Sectors.site` the height of the jump plus the crate. The thing cannot move while it carries.

A body swims in water that is at least as deep as its eyes are high, and `Stage.swim` sets the speed, the head above the water, the breath and whether a swimmer shoots. A hero with `breath` dives when a rival sees it, and nobody sees or shoots it there. `Kind.water` also takes a `flow`, the way of the current on each tick. It moves swimmers and boats, but no items. A swimmer steers against it, and the ways of computer players avoid a current that is too strong. Give `Sectors.site` the `pace` of a walking body, because a swimmer has half of it there. `Game.issues` finds heroes that swim slower. `areaMap` ignores the current, so check with `Site.route` that each way back exists. A `Ride` that `sails` stays on deep water, and one with a `turret` lets the driver shoot with that gun of `Stage.guns`. A thing with `Foe.trips` bursts when a rival comes near, and `Foe.veiled` hides it from far rivals. Give a power that builds it `Moment.guard`. `Game.issues` finds a rope that ends in no room, a boat on land and a turret without a gun. The computer player takes a rope only if its way gets shorter, so a cable beside a short way stays empty.

`Find.needsOf 2 clues` asks for two of the clues, and `Find.lacksOf` asks that facts are missing. Each gives a list of finds, one for each choice. `Find.anywhere` offers a conclusion in each place. `AreaMap.ending` stops all finds after one of the given facts.

`AreaMap.hint?` from `Gamelib.Space.AreaMap.Hint` gives the next useful step. `hint_sound` proves that the step is open now, that its fact is new and that the goal stays in reach. `none` can also mean that no step passed the check, so test `AreaMap.unguided` for your map. The test covers the first open room of each position between two choices, after all free finds. `AreaMap.losing` removes facts. A hint can still tell too much, so read the hints.

`AreaMap.Vital` adds one counter for health. Damage applies before a cure, and an action that leaves no health is not possible. The damage of an action is fixed. The model does not play the fight or the trap that causes it. Each health value multiplies the number of positions. All doors between two places have the same cost.

#### Cases, clues and scripts

`CaseFile` compares claims with a timetable. `contradicts` covers one person in two places and ways that take too long. The time of a way from `Plan.paces` can be 1.42 times the real one, so do not build a contradiction on one minute.

`knows` asks whether the speaker could see, hear or learn a claim. It does not ask how a person who tells it knew it. `onlookers` finds people who could watch the deed.

`holds_agree` proves that two true claims never contradict each other, and `chance_of_present` proves that true evidence never frees a person who had the time.

The theorems of `Needed` ask for a `Monotone` rule: more things never hurt. Without it `smallest` can miss sets. `Disclosure.settles_monotone` proves the condition for clues. The number of smallest sets can double with each pair of substitutes.

`Script.plays?` lists every way and gives `none` for a loop. For a large script use `Script.tally?`, which needs no list, or `Script.randomPlays`. Word counts split at spaces, so give another weight for a language without spaces. `Script.idleChoices?` finds replies with the same later texts. It does not read the signals of effects, so a reply that only gives an item counts as idle.

`Blockout.clueIssues` and `Stage.issues?` test lines of view and sizes. They say nothing about light, contrast or attention. A place on foot comes from a grid of one meter.

#### Solids and contacts

`Solid.box` takes the middle and the size of a box. `Solid.slab` takes its ends along the three axes, and without heights it is a floor of one meter whose top lies at zero.

`Blockout` uses meters, seconds, kilograms and degrees in floating-point numbers. A solid with `Drive.spin`, `Drive.swing` or `Drive.path` follows its movement and nothing stops it. A solid with `Drive.hinge` or `Drive.free` reacts to contacts, friction and players.

Two boxes touch with their faces and edges. Other free solids touch with a row of balls. A box touches a cylinder or land with its corners, with points on its edges and with points of the cylinder or the peaks of the land.

A solid with its own movement cannot press a body or a player into a still one. The moving solid then passes through them and does not push them until it has left them. It gives a player no more speed than its own, unless it has `launch`. The same holds for a solid that a power of a crew stops. A solid with `launch` throws a player at most once in each tick. A box throws only from its top and along its own axis, and its sides are walls. Turn the box to throw to the side. A ball or a cylinder throws away from the contact. Walls that hold a player who falls are no ground, so the player cannot climb between them by jumps. A free body returns to its start after each period.

The player is an upright capsule. Two balls test its contacts, or three if it is tall. A fast player and a fast free solid move in several parts in one step, so they do not fall through a thin floor. A fast thin solid takes the bodies and players on its way along. `World.pushes` keeps the impulses of the last step, so a stack at rest needs little time.

Compiled code is much faster than the interpreter. Use `lake build` or `lake lean`, because `lake env lean` runs the interpreter.

Set `hurts` for spikes and enemies. With `launch` the top of the solid is safe, and a stomp throws the player straight up. In the air, speed above `Runner.speed` fades. A stomp removes the enemy for the rest of the run. Set `gone` for a floor that disappears and `wait` for a device that starts later.

For a side-view course, set `Hunt.angles` to 0 and 180 degrees.

A player jumps up through a solid with `Kind.cloud` and stands on it. Only its top holds the player, and other bodies fall through it. In a zone of `pools` and on a `Kind.vine` the jump input lifts the player at `Runner.fly`. Without this input the player sinks slowly. Water has no breath limit and no current.

All searches of movement are samples of runs. `Trail.bars` and `AreaMap.softlock` are different. `Trail.bars` covers all inputs, and `AreaMap.softlock` covers every order of moves between places.

#### Items, doors and portals

An item, a stomp or a breaking solid removes the solid for the rest of the run and for all players. `Solid.needs` lists the solids that must disappear before a door does. A solid whose `gone` time has passed counts too. For `Trail.takes` such an item is lost and not taken. The same applies to an item that disappears with its own needs.

`Trail.takes` lists items that a run must take. Put a mark at each of them. A mark ignores the height of the player. Set `Trail.high` if the player must come down to it, for example to a portal in the floor. In a race, an item that one player takes counts for all players, and nobody finishes before. A bot leaves its lane for an item near the mark.

A player carries a free solid with `toss` while the input has `hold`. A carried solid touches nothing until the throw, and only one player can hold it. Set `Hunt.carry` to search for runs with throws.

A bot with `throws` throws the solid at an enemy or a solid that breaks within nine meters. Bots fly if a flight brings them nearer to the next mark. A bot with `keeper` guards its goal. In tests it halved the goals of one attacker, but a second bot that ran to the ball stopped more.

`rise` and `calm` make the floor rise like slime. Armor absorbs a touch of a solid with `hurts` and does not protect against a fast solid. `nav`, `sees` and `overlaps` ignore items, warps and portals. `Blockout.without` gives the level behind an open door.

A solid with `pressed` is away while each solid named there carries a player or a free solid. `needs` in contrast opens a door for the rest of the run. The door does not shut on a player or a free solid in the doorway. `nav` and `Trail.bars` treat it like other doors that can open.

`Solid.portal` places an opening that leads to another one. A player or a free solid whose center enters from the front leaves the other opening at once. The speed keeps its size and turns with the openings, so a deep fall becomes a long flight. A warp in contrast stops the player. The player stays upright and leaves from the middle of the opening.

Set `Runner.drag` to a small number for such a level. Its default is `airAccel`, which soon removes the extra speed in the air. Keep the place in front of an exit free, because the engine does not test it.

`Trail.bars` answers `unbounded` for a level with a portal, because a player who falls again and again gets any speed. It gives the same answer if `drag` or `airAccel` is zero. To prove that a room needs its portals, ask about the level without them.

#### Heavy solids

A player can touch one free solid at two or three heights in the same step. Each of these contacts pushes the solid, so it gains the momentum that the player loses. Test levels with a heavy crate also for one player, because the pushes add up.

A steady push moves a free solid if `mass*accel` of the player times the grip of the player's ground is more than `0.6*grip*gravity` times the weight in kilograms. This `grip` belongs to the still ground below the solid, and the own grip of the solid does not count there.

With the default runner of 60 kilograms, `accel` 50, gravity 18 and grip 1 on flat ground, the limit is 278 kilograms. In runs of three seconds from a stand, one player moved a crate of 264 kilograms by about two meters and a crate of 300 kilograms by less than a millimeter. Crates of 0.95 times the limit moved more than two meters in four seconds for one, two and three players in a row, and crates of 1.25 times the limit less than 0.3 meters.

Repeated runs also move a crate above the limit. One player moved a crate of 450 kilograms by five meters in less than two minutes. `Stage.creep` tries steady pushes and runs in several rhythms and gives the greatest way. Use it for each solid whose weight must need more players. A belt under the crate that runs back slowly is a brake. A small result is no proof, because the test uses only its list of rhythms.

#### Runs and bots

`Trail.run?` keeps only some runs, so `stuck` does not prove that a level is impossible, and a result is not the fastest run. `Trail.confirms` replays a result with the same physics.

The bots of `Trail.race` look ahead but do not foresee other players. List in `Trail.returns` the solids that a fall brings back, for example a feather or a broken plank. Otherwise a bot that needs them again cannot finish, and the place looks harder than it is. Compare the places in `falls`, `hits` and `places` before you compare times. `Race.finished` and `Race.out` hold the moment between two steps at which a body enters the finish or leaves the level. For equal times `arrivals` uses a lot from the seed. The seed also gives the step of the first decision of each bot, and each step has a new random order for turns, grabs and pushes. So no number of a player or a team gives an advantage over many seeds. One seed can favor a player, so compare several. `Trail.play` runs a race, a survival round or a team round. A grab slows two players for half a second. In a team round it takes the item.

Rigid bodies in an engine can take other paths after a contact. The tests compare rolling, jumps and turns with their formulas.

#### Open land

`Trek` adds stamina, water and wind to `Blockout`. The player climbs every steep surface unless its solid is in `smooth`. `Trek.search` follows your marks, so add a mark for each detour and each place to rest. Set `glider := false` for a player who has not found the glider yet. Set a small `near` if the player must stand on a mark. A result of `stuck` shows the best try and is not a proof. Compare it with the climb time and the stamina, or prove the height with `Trek.sealed`. A climb gives no upward speed, so a player who lets go again and again does not save stamina.

`Shape.ground` makes land from a formula with smooth cells, so use boxes and cylinders for cliffs and caves.

`Trek.seen` tests guards that keep to their path. Set `Guard.facing` for a guard with one stop. `sees` looks at the ground eight times in each cell, so it can miss a peak that is narrower. Use `Trek.clash` for enemies that react.

`Nav.links` gives the steps from a place of `nav`. A thin wall or a high edge between two known places stops a step. `Nav.field`, `Nav.next` and the enemies of `Trek.clash` follow these links. A thin wall stops them also when both sides have another connection.

#### Proofs that nobody gets past

`Envelope.survey` searches all movements within limits: the greatest speed, the upward speed at each place and the gravity. `Envelope.survey_proved` states that `proved` covers every such movement. A start without support gives `unsupported`, because no movement begins there. The answer `found` gives a cell that the limits allow. It does not mean that a player can get there.

`Trail.bars` computes these limits from the solids and gives `proved`, `open_`, `unbounded` or `cutoff`. The answer `unbounded` names the reason, such as a solid with a size of zero, a number that is not finite or a speed that passes too many cells in one tick.

The limits come from floating-point numbers at sample points with a margin, so they can be wrong. `Guarded.run` makes this harmless: it compares each tick of the engine with the limits and sends a player who breaks them back to the start. `Guarded.never_escapes` then states for every list of inputs that the player never stands in the finish. It holds for every physics and every rounding. Build the same guard into your game to get the same guarantee there. Without the guard, the proof covers only runs that keep the limits. `Trail.barred` therefore also plays 100 random runs and the best try of a search. It fails if the guard acts, so in these runs the game with the guard and the game without it are the same.

The proof covers hits, warps, animals and solids that turn or tilt. A hit adds upward speed once, and gravity counts less until the next support. This covers every later hit, because a player is safe for `Runner.down` seconds.

Solids that move, break or open are places to jump from and never walls. Use `Trail.shut` to keep a door closed. Items that give flight are `unbounded`. So are solids with weight, because a player can push them to any speed and to any place. Set `Solid.cap` and `Solid.pen` to give such a solid a greatest speed and an area that it cannot leave. Then the proof covers it. `cap` also gives a seesaw smaller limits. Solids that players carry with `toss` need neither. A solid with `toss` never blocks a player.

The limits are two or three meters wider than a jump, so an obstacle near the limit stays `open_`. Make the obstacle larger or the cells smaller. Small cells take much more time. A movement that leaves the `Region` counts as a success, so include the land around the start. Increase `drop` if players fall far onto an edge.

`Trek.sealed` proves that nobody gets over a smooth wall on open land. A wall that can open is not sealed. Use `Trek.shut` to ask about the time before it opens. `Ascent.below_ceiling` covers every order of climbs, jumps, falls and winds. `Trek.ascent` computes its numbers from the highest solid, the stamina and the winds. `Trek.obeys` compares them with random acts. The check of the ground below the wall uses points around it.

`Trek.steep?` proves that nobody without a glider gets onto a solid. It follows every chain of flights to the solids and the ground around it. The longest flight, the greatest climb and the highest place in this area give the limit. The target of a warp counts as such a place. It answers `none` for a level with a glider or with solids that move, launch or tilt.

#### Levels for several players

`Blockout.Crew` moves two to four players in one `World`. A fall of one player ends the run. A crouch, a carried player and a rope do not exist. The players are upright capsules with a flat head. A head holds a friend only while its owner stands, so nobody jumps from a friend in the air. A push does not move a player into a wall or faster than the own run.

`Crew.pushLimit` gives the weight that some players can push over flat still ground. Keep a margin of a quarter. A power answers within `reach` of the nearest solid, also through a wall.

`Crew.Stage.explore` moves one player or one group at a time from place to place. It gives an `Atlas` of the found states. The search uses a finite set of inputs, so an empty `wins`, `spare` or `unused` says that the search finds no way. It does not prove that no way exists.

Run `Quest.issues` first. Two places that overlap can hide a walk. Look at `short`, which counts walks that a limit stopped. Add places for each idea of a player, because the search never stops at a place without a name. Each time in `Quest.waits` multiplies the work for a power that stops a moving solid.

`Atlas.dead` lists the states from which the search finds no way to the finish. For an exact answer, write an `AreaMap.Crew` and run `softlock`. `walkthrough_unreachable` proves that the answer `unreachable` covers every order of moves on the map. The map can still differ from the level, so run `Stage.compare`. It lists found walks that the map does not allow.

For one player who is alone, `Crew.alone` gives a `Trail` for `Trail.bars`, which covers all inputs. For several players use `Crew.bound`.

`Crew.bound` builds a finite map that allows each move of the engine and often more. It searches the whole map. `impossible` means that the map has no way to the finish, and `bound_impossible` proves this statement about the map. The step from the engine to the map uses floating-point lengths with margins and is not a Lean proof. Random plays in `GamelibTest.BlockoutCrewBound` compare both. `open_` means only that the map has a way.

The bound covers plays in which nobody is hit. It does not cover a heavy solid that players move a little with many runs, so use `Stage.creep` for that. It also does not cover errors of the contacts, for example a way through a wall.

It gives `unknown` for turned solids, solids that carry players, portals, water, launches and maps above the limits. Move a level away from the limits if the answer is `open_` and you expect `impossible`: the bound for one jump lies up to 1.6 meters above the longest gap and up to 0.4 meters above the highest ledge that test players reached.

`Crew.verdict` asks the bound first and then the search. `possible` holds a play that the engine confirms. `undecided` means that the bound allows a way and the search finds none. Treat it as an open question. A common cause is a player in a doorway: a door with plates stays open while somebody stands in it, so the players can pass one after the other.

A power without `walks` acts only while its owner stands still on the ground. If the owner uses it in a run, the owner stops first.

`Stage.tighten` lets the players of a found solution act at the same time. The result is a replay and not the fastest run. `Stage.slack` delays one player while the others do not wait. Real players look at each other, so they have more time. `Stage.windows` counts the moments at which a power can start.

#### Soft bodies

Import `Gamelib.Space.Blockout.Rig` for a soft body with two hands and for joints between free solids. The body is a torso, a foot and two hands. Its arms are muscles with a limited force, so a body that is heavier than the force of one arm needs both hands to pull itself up. Elbows, knees and a body that goes limp are not simulated, and an outside force keeps the torso upright. `Joint` gives balls, hinges, slides, ropes and pulleys. `Rig.issues` reports each feature of a solid that this module does not support, such as items, solids that hurt, portals and pools of water.

`Rig.step` has its own solver. `Blockout.step` moves one capsule and solves contacts only. `Rig.step` solves contacts, joints, muscles and grips together in `parts` short steps for each tick. The two solvers give different answers for the same level, so do not use the limits of `Blockout.Limits` for this body. No limit is proved for it. `Rig.drift` measures the error of the joints and `Rig.energy` the energy. Check both when a joint carries much more than its own mass.

`Rig.play` runs a list of `Act` and `Rig.replay` repeats its input. `Rig.tally` counts how many runs with the mistakes of `Clumsy` succeed. `Rig.way?` searches for a way with one hand or without a pull. An empty answer means only that the search found nothing. Rare tricks need many seeds: in one room only one of 80 searches found the way. Run the same search in a room that has a way, count how many seeds find it and state this rate.

Prefer the systematic checks where they fit. `Rig.leak` moves a thing over a grid as if a hand could carry it anywhere, with all doors open. The answer `closed` means that the thing cannot leave its zones, apart from rounding errors and solids that the solver presses into a wall. `Rig.traps` drops the body at each place of a zone where it fits and searches for a way out of each. `Survey.lost` looks only at the places of one random search, so it can miss a loss. A game engine has other physics. Measure the body there again, and test the feel with people.

#### Enemies on land

`Trek.clash` gives each fighter a basic attack, skills with pauses and weak points for elements. An enemy runs straight to a player whom it sees. Behind a wall it takes the shortest way over the ground. `nav` finds this ground from the still solids, one meter apart, so it misses gaps that are narrow or lie between two points. Enemies ignore moving platforms and know the place of the player until they give up. Enemies give up after `lose` seconds or at `leash` meters.

Fighters do not block each other. A script of `Stance.follow` does not react to an attack. `combo` and `heal` belong to each fighter, a skill ends the row of `combo`, and `allies` attack the nearest enemy. Partners do not help each other in other ways. Walls stop attacks of both sides.

`Reaction` changes the damage of one element after another. `stops` freezes the target for some seconds. A fighter with `shot` sends missiles that stop at walls. `drop` gives them gravity and `lead` aims ahead of a moving target. Use `Stance.visit` for scenes in rooms: the player walks to each place and waits. `hides` lists places where nobody finds a player who entered unseen.

`dodgeNeeded` compares fights by difficulty and does not predict how real players do.

#### Rooms with waves of enemies

Import `Gamelib.Space.Blockout.Brawl` for action rooms with one hero. `Trek.clash` gives each attack a reach. `Brawl` also gives it an area and a place, so a step or a dash can leave it. Call `brawl.ground` once and give the result to `Brawl.issues` and to each `Brawl.fight`. The ground holds the floor around the start and the enemies of this room. Compute it again if one of them moves to another island.

The ground has cells of one meter and ignores heights. Make passages and pits at least two meters wide. A narrower pit counts as floor, and nobody jumps.

`Strike.slack` compares the warning with the way out on foot over free floor. It does not look at walls, at other enemies or at a dash.

The hero of the simulation follows simple rules: it goes to the nearest enemy, strikes and leaves the attacks that it sees. It does not plan, hide or lead enemies into traps. Use the results to compare rooms and versions. They do not predict real players. The start of a fight can decide its result, so repeat each check with starts one meter away.

#### Brawls of many players

Import `Gamelib.Space.Blockout.Rumble.Contest` for brawls of many players. `Rumble` moves the bodies with the physics of `Blockout.stepPlayer`, so ice, belts, vanishing floors, swinging decks and solids with `hurts` act on them. `Brawl` has a flat ground and one hero. A push has the speed `push/mass`. `Blow.shoves` estimates the way of a pushed body, and in the tests a body goes 55 to 90 percent of it.

A fighter sleeps after its `wits` are gone. `Sleep` makes each further sleep longer up to `most` and protects the fighter after it wakes up. A fighter can lift a body up to its `strength` in kilograms.

The bodies are upright and have no limbs. Nobody holds a ledge or climbs back. Blows pass thin walls, a held body ignores ceilings, and the storm does not count while somebody is held. `Exit.beaten` names the last opponent who touched the fighter within `credit` seconds. `Exit.danger` and `Exit.slip` name the other falls.

`Rumble.issues` reports `endless` if no storm closes to zero, no floor disappears and no liquid rises. This is a check of the data. A wind or a train can end a round too, so play a round of peaceful fighters to confirm the result. `Rumble.play` starts each seed with its own dice, so the number of tasks does not change a result.

`Rumble.contests` takes the places from `Round.places`, and only the time in the arena counts there. `rank` sets another order, such as the number of opponents that a player threw out. `Rumble.hidden` gives the part of the matches that player 0 wins, first with its own pilot and then with a pilot who only runs about (`Pilot.hides`). If the second part is not clearly smaller, the points reward a player who avoids each fight. Compare the difference with `Lab.noise`.

The computer players go to the nearest opponent and throw at the nearest edge. They know no routes and do not dodge, bluff or make pacts. Use the rates to compare versions. They do not predict real players, and they do not show whether a wobbly body is fun. Repeat each check with other seeds, starts one meter away and half of the `tick`.

#### Two teams with guns

`Skirmish.play` compares plans and maps. It is not a model of skilled players. Everybody looks in all directions, shoots at the nearest visible enemy and follows a fixed list of stops. If defenders see a crowd near several sites, the alarm names the nearest one. `scatter` moves each stop at random, so that a rate does not depend on one meter. There is no recoil, no grenade damage and no sound. All soldiers use the walking speed of the level.

The map holds only places that the first attacker can reach by steps of one meter, so ladders, jumps and moving solids do not count.

`Skirmish.posts` is a random search. Its answer is a good defense and not the best one. If it fails, the map can still be fair. `Skirmish.contact?` tests each second place, so the real contact can be a little earlier.

`RoundEconomy` gives all players of a team the same money. It has no gifts and no reward for a plant or a kill.

#### Camera pictures

`Viewpoint` uses meters, degrees and a picture from -1 to 1. `Viewpoint.place?` gives the same place as `RenderLens.project?` with exact fractions, if you set the angle with `Viewpoint.lensAngle`. Compute the solids once with `Blockout.Scene.blocks` and test many lines of sight with `Blockout.Scene.clear`, `Viewpoint.sees` or `Viewpoint.issues`.

A subject is one point, so a wall can hide the rest of a body. `Viewpoint.warning` and `Viewpoint.swing` look only at the moments that you give. No number in this module says which turn of a camera is comfortable for a person.

### Game simulations

The [balance guide](../manual/Guide/Balance.lean) has examples. A simulated player follows simple rules, so a rate holds for these players and seeds and does not predict people.

#### Seeds, rates and records

`Lab.trial`, `Lab.sweep`, `Lab.parallel` and `Lab.tune` use at most eight workers, and `tasks` changes this number. `sweep_eq`, `parallel_eq` and `trial_wins` prove that the results are the same as with one thread. If `loss` in `Lab.tune` also plays with `trial`, the workers multiply. Then give one of both a smaller number.

All simulations of games use `Balance.Sample` for seeds, shares and means. A record of a game between two sides needs only an instance of `Lab.Match`. Then `Lab.rate`, `Lab.openers`, `Lab.bothSeats` and `Lab.Pairs` read it. A game without a winner counts one half for each side.

Without a game, `Lab.rate` is one half, but `Lab.share`, `Lab.mean`, `Trial.rate` and `Skirmish.rate` are zero. So an empty list can look like a fair game. Use `Pairs.thin` or `Band.judgeWins` to find it.

`Band.holds` plays in rounds and stops as soon as the answer is clear, so a check with a wide margin needs few games. `CardDuel.inBand` and `Design.poorIn`, `Design.skilledIn`, `Design.beginnersIn` and `Design.slipsIn` use it. They answer yes or no. Use `Design.poor` and its neighbors to read the rates.

`Band.judge` knows only wins and losses. If you give it the number of wins and the number of all games, each draw counts as a loss.

`Pairs.of` gives each pair its own seeds. If one player of a pair changes and the seeds stay the same, the comparison is more exact, but two such rates are not independent.

`Lab.sweep` runs many seeds in parallel tasks. The interpreter builds a definition without arguments of the same file again in each worker that reads it. A compiled function that receives your game function builds it again at each game, unless that function is inline, as `Lab.sweep` is. Give such a value to a function as an argument and call `sweep` inside that function. If all tasks read one large table often, use `Lab.sweepWith` from `Gamelib.Verification.Balance.Sample` and give each task its own copy.

`Lab.verdicts` decides claims such as “side A wins 62 of 100 games or more”. Each claim plays its games in blocks and ends as soon as the answer is certain. `verdicts_eq` proves that the answer is the one of the complete run, if no game gives more than `most` points. The result has no rate, so use `Lab.sweep` for a number that you want to read. A claim with a result near its limit plays almost all games.

`Balance.Stored` needs independent games. With fewer than a hundred games the normal bound is rough, and `Mean` gives no clear verdict for fewer than 30 or without a `range`, the greatest possible distance of two numbers. Choose the number of games before the trial. `Gap.apart` is for two samples with different seeds, and `Gap.paired` for the same seeds. A mark sees changed data and not a changed function. The replay sees a changed function only if one of the first answers changes. `Lab.answers` keeps their sequence as one number. A `head` with only a count is an old form and misses more changes; `StoredTrials.counted` prints the new number. Give large tables to `play` as part of the setup, because the interpreter builds a constant again in each task.

#### Choices, numbers and luck

`Balance.Lab` plays the function that you supply, so its answers are only as good as your rules and your plans for the player. `Band.judge` answers `unsure` if the runs do not separate the rate from an end of the target. The other answers can still be wrong for a small share of samples.

`tune_le` proves that a search never returns a larger loss than its start. The search can stop at a poor design, and it fits the seeds of the loss. Test its result with other seeds through the `first` argument of `trial`.

`stress` tries each knob at both ends, then all low ends and all high ends. It does not try other mixtures.

`mistimed` measures only the moments that you list. `shared` answers `[]` for no set, so check the number of sets too. `misplaced` tests one small step of one knob at a time. The default limits of `Health` and `combos` are starting points, not laws. Set your own.

`Knob.fit` tries the value of the design first. `Health.check` reports a snowball only if the stock grows. `mutate` always changes a knob that can change.

`moved` lists results that changed, results that disappeared and new results without a mark. `trap` finds a choice that is worse than chance in a single situation, which `dead` misses.

`agree` and `drift` compare a prediction with records of real players. Trust the order more than the values, and do not take a random player for a new player.

`spikes` ignores stages with few arrivals. Check `rarely` too. `idle` and `staples` compare the plans that you list, so a card without a plan looks useless.

`Balance.Audit` compares the numbers that you give it. `deadEnds` lists an upgrade if another one is never worse and sometimes better. `dead` asks for a loss in every case, so one case without a difference silences it.

It has no built-in limits, because a good limit depends on the game. `Taste.check` needs picks of real players. Picks of simulated players only repeat your own rule.

`pace` compares times in one unit. Hours of play and days give different answers for a player with little time. `Use.sink` includes all money that the game takes, also for looks. `luck` shows the distance between unlucky and lucky players that a win rate hides.

`Balance.Dial` judges the amounts that you list and nothing between them. Use the same seeds for all amounts with `Dial.paired`, and use other seeds for each dial of `Dial.mix`. `Dial.apart` takes amounts that share no runs.

`verdict_inside` and `shift_moves` prove what the measured means say. They do not prove the true means, because noise can still give a false answer. Before you trust a check, measure its true value once with many more runs. If it lies less than three standard deviations from the limit, change the design or play more games.

`exact_decides` proves that exact results never give `unsure`. A best amount for a computer player with fixed rules can differ from the best one for a person.

`Balance.Edge` compares the players and the kits that you list. `Ladder.overtakes_nil` proves that without an entry no listed kit moves a player up by more than the given number of places. `Ladder.split` depends on the listed players: a wider range of players gives skill a larger share. Check `Ladder.worth` too, because kits without any effect pass `overtakes`.

`Balance.Timed` works with exact numbers. `Visitor.need?_least` proves that one minute less does not suffice, and `Banner.worst_sure` proves that the worst price always gives the card. The income of a visitor is a statement, so measure or simulate it.

#### Searches for plans

Import `Gamelib.Verification.Balance.Plans` for searches. `beam_sound` proves that a found list of moves reaches the goal. `PlanSpace.seek` changes, exchanges, inserts and removes entries, and `seek_le` proves that the result is not worse than the start. Give `enough := some 0` to stop at the first plan with a loss of zero. An empty answer of a search proves nothing. Use `absence` with a broken version of the design to measure the power of the search.

#### Growth over runs and levels

Import `Gamelib.Verification.Balance.Career` for growth between runs. `Career.play` calls your function for each run and then buys permanent upgrades. Your function receives the owned levels and all earlier results, so a player can learn and the difficulty can rise. `play_account` proves that no coin gets lost.

`Shop.stuck` finds items that no player can ever buy. `walls` lists stretches without progress. `walls_nil` proves that an empty answer means progress after each stretch below the goal. This holds for the means that you supply, so use many careers. One shop holds one currency.

Import `Gamelib.Verification.Balance.Roster` if people stay between missions. `Roster.run` calls your function for each mission with the team, the levels of the upgrades and dice. If the money does not cover the pay, the player pays what is there and nobody leaves. `Roster.rob` takes the best members away before one mission, and `sting` compares the finished campaigns.

Import `Gamelib.Verification.Balance.Levels` and `Gamelib.Verification.Balance.Campaign` for a game with levels in an order. `debuts` and `unanswered` read lists of names, so they work for enemies, tiles or tools. `offTarget` needs won and played games. A level with too few games is `unsure` and appears in the list.

`rateIn` gives the rate for any limit from one set of games. This is right only if the player does not look at the limit.

`Campaign.Road.travels` calls your function for each try. `travel_fair` proves that no coin gets lost. A cost above the coins counts as `unpaid`, which shows a mistake in your function. The habits and the chance to stop are guesses until you measure real players.

Import `Gamelib.Simulation.Perk` for the upgrades of one run. `Perk.offer_open` proves that an offer holds only upgrades that the player can take. `Perk.issues` searches for an order that leads to each upgrade. `issues_nil` proves that each order works. The search is limited, so an `unreachable` upgrade is a warning and no proof. Slots and prerequisites count, and the chances of the offers do not. A `Perk` cannot be sold or replaced.

#### Points and knockouts

`Lab.outlast` gives the chance to leave later than another label. A tie counts one half, and labels that never meet also give one half, so check `Lab.unmet` first. `Lab.uneven` compares first places with a band. `PointMatch.settled_sound` proves that nobody reaches a player who is `settled`. `PointMatch.hopeless_sound` proves that a player who is not `hopeful` cannot win alone. `countback` breaks equal totals by the last round, then by the round before it.

`Knockout.cut` ranks lower numbers first. `cut_fair` proves that nobody leaves with a better result than a player who advances. `keep` can advance more players than planned, and `drop` can advance nobody. `counts` and `issues` assume a round without such ties. Give `cut` one row for each player and `teamCut` one score for each team. `play` ignores results of players who are out and needs `DecidableEq` for the players.

#### Decks and card duels

`Climb.span` and `Climb.often` bound the rooms on every route of one map, and `Climb.span_bounds` proves it. They do not play the rooms. `Climb.choices` does not count a fork into equal rooms. `Climb.Spec.draw` keeps the rules `fixed`, `after` and `apart`, except that a fixed floor, the base room and the top room can repeat. Put all other wishes into `drawWith`, and check how many drawn maps pass.

`CardFight` knows the effects in `Effect` and the marks in `Aura`. Another effect needs a new constructor. The draw pile has no order, and a played card is in the discard pile before its draw. The computer player searches one turn at a time and does not know the next cards. Its `worth` is a guess, so tune `price` for your game first. A weak computer player makes good cards look bad.

A fight without a winner ends after `turns`, and `DeckRun` counts it as `stalled` and as a loss. A simulated player values an improvement by the difference of the two card ratings in `Player.cards`, scaled by how often this deck draws the card. Without a rating for the improved card, the player sees no gain. `DeckRun` joins one act with fixed kinds of rooms. It has no potions, no upgrade in a shop and no change of the route during a floor. A relic can appear only once.

`TurnPlay.most_sound` holds for the model of energy and cards in the hand. `Card.turnPlay` reads the energy and the draws of a card and of relics with `every`. It does not see a card that another card adds during the fight. `TurnPlay.bound?` searches small weights only, so `none` does not prove a loop. `TurnPlay.loops` lists suspects. Play a deck with these cards to confirm a turn without an end.

`Pool`, `Deck.Mix` and `Deck.Reveal` give exact numbers for a known pool, deck or pile. A player in a battle knows less. `Deck.Mix.ready` holds for a hand from the full deck, so cards that stay in the hand change the chance later.

`Reveal.through` holds if the attack does not empty the deck. `Reveal.hit` also covers a new deck during the attack. `Reveal.Race` sends all cards of the hand to the used cards at once and uses a fixed list of attacks, so it compares rules and does not predict the length of a battle. Its table grows quickly. Keep it to about eight turns with a deck of fifty cards.

`CardDuel` plays many families of rules from the same parts. Without `chain`, effects resolve at once in the order in which they wait. With `chain`, the other player can answer an arrival, an attack or an effect, and the last answer resolves first. With `Rules.both`, both players answer in turns until both pass, also after an own card. Every new part is off by default, so an old table of cards keeps its rules.

Set `Rules.poses` for units that attack, defend or lie face down. Set `Rules.watch` for lasting effects (`Card.auras`) and for cards that listen (`Moment.when`). `Rules.spots` and `Rules.shared` give places, and `Card.arrows` points from one place to others. `Card.scale` lets a unit stand as a spell, and two scales let units arrive together. With `Rules.choose`, a player chooses the cards for each cost. Otherwise the cards with the lowest `worth` go.

A `Recipe` brings a card into play with other cards. It names the parts, their sum, a fact that all parts share, and the place where the parts go. The same fields describe a fusion of named cards, levels that add up, equal levels below a new unit, a number of units for a unit with arrows, and a rite from the hand. With `key := 0`, the player builds in the main phase. Another key waits for the effect `Effect.build`. A search lists all sets of parts, so keep the number of parts small.

The effects, moments and costs in `CardDuel.Cards` are the ready parts. `Rules.customs` holds parts that a design writes itself as functions, and `Effect.rule`, `Need.rule`, `Pay.rule`, `Count.rule` and `Aura.rule` name them by their position. A `Custom` gives its own words for the card and says with `touches` and `aims` what other cards and the audit need to know. The library cannot check that the function does what the words say. Two versions of the rules count as equal if only such a function differs, so change the words too. A new moment, event or ban still needs a change of the library. Without `Rules.both`, a player cannot answer an own event. An effect that builds does so after the rest of its text. A unit attacks from the next turn on unless it has `traits.swift`. A card has one text for its play, and `Aim.modes` lets that text offer a choice of abilities. An ability cannot start if its first step brings a unit and there is no free place for it, or if a ban stops the unit.

Three more families use the same engine and the same cards. Each one has its own switches:

| Family | Switches | Parts of a card |
|---|---|---|
| Mana from cards on the table, attacks of several units and blocks | `sources`, `ranks`, `mends`, `chain`, `both` | `yields`, `ground`, `hues`, `Pay.tint`, `Pay.tap`, the traits `keen`, `high`, `tall`, `dread`, `watchful`, `meek`, `post` |
| One unit in front, colors below units, growth and prizes | `lead`, `prizes`, `common` | `base`, `weak`, `retreat`, `prize`, `Ability.strike`, `Ability.fuel`, `Effect.smite`, `Effect.ail`, `Effect.toss` |
| Points for one growth of a unit, a leader on the table and cards that count down | `purse`, `secondPurse` | `Deck.table`, `Ability.batch`, `Pay.spend`, `Effect.mark` |

With `sources`, a card with `ground` costs nothing, and a player lays one in each turn. The engine chooses the cards that rest for a cost. It takes a card with one color first and keeps the colors that the hand needs. For a choice by the player, give the card an ability with the cost `Pay.tap` and the effect `Effect.brew`, and no `yields`.

With `ranks`, a player names all attackers with `Move.attack` and starts the fight with `Move.pass`. The other player answers each one with `Move.block`. Then the attacker orders the blockers of each unit with `Move.first`. Damage goes to the blockers in this order, and each one must get enough before the next one gets some. With `mends`, wounds heal at the end of a turn.

With `lead`, a strike comes only from the unit in front, and it ends the turn. A cost in colors stays below the unit unless `Pay.unload` or `Effect.unload` takes it away. `Rules.ails` holds the damage of poison, of burn and of a dazed unit that hits itself. The rest is fixed: between turns a coin can end burn and sleep, a numb unit misses one turn, and a coin decides whether a dazed unit hits itself.

An answer with `Event.link` stops a card that stays on the table only if the card has a text for its arrival. Give a card without one the ability `{moment := .play,source := .hand,does := []}`. `Rules.issues` names each card that needs it.

Set `Rules.players` for a table of three or more, and start it with `CardDuel.startTable`. Raise `Rules.turns` too, because it counts the turns of all players. `Side` is the place of a player in the order of turns, from 0. These rules hold at each larger table:

- An attack and a text about "the enemy" go to the opponent whom the player faces. `CardDuel.foe` names this opponent, and `Move.face` changes it. After this move, the player must make another one before the next change.
- `Whose.foe` means all opponents, and `Whose.rival` means only the faced one. `Effect.each` does a step once against each opponent. In comments, "the other player" is the faced opponent, and "both players" are all players.
- With `chain`, players answer in the order of turns until all pass. In rules with `both`, the active player answers too.
- With `ranks`, one attack can go to several opponents: name an attacker, use `Move.face` and name the next one. Each opponent blocks only the own attackers.
- `Span.round` holds a change until the next turn of its player. `Span.next` still ends with the next turn of any player.
- A player without life leaves with all own cards. Stolen units return to the owners who are still there. The last player wins.
- `Rules.teams` gives a number to each seat. Partners win together and cannot attack each other. Each has an own field, and without `joint` an own turn.
- With `Rules.bond`, partners share one life and leave together. An effect that sets or halves the life works once for each team.
- With `Rules.joint`, partners also share their turns. All of them draw and wake up together, `Move.yield` gives the word to a partner, and `Move.pass` ends the turn of the team. With `ranks`, they attack and block together. Partners need no common life and can sit apart. The team of the first player begins, and the others follow in the order of their first players. With `lead`, a strike ends the part of one partner. A unit with `eager` holds the turn of the whole team until it attacks.
- `Rules.around` puts the grids of all players on one table, with a number of quarter turns for each seat. Then arrows reach other fields, and `Rules.shared` gives places in the middle for all.

`CardDuel.playTableMoves` plays a duel with computer players and keeps its moves. `CardDuel.seatings` plays many duels in which each entry sits in each seat equally often. Then `entryRate` compares decks, `seatRate` compares seats, and `Seating.wait` counts the turns that the first loser only watches. `versus`, `table`, `Report` and `Series` remain for two players. `Rules.turnLimit?` counts the answers of all opponents the turns to another opponent and the partners in a common turn too.

A duel of many players is longer. If an empty deck deals damage, give the computer players a value for `Style.deck`. Without it they draw too many cards and can lose against players who move by chance. With `Style.leader`, a computer player turns against the opponent who has the most. Raise it to see how much worse the lead becomes when others attack it together.

These parts write the usual texts of the two families. [CardDuelKeywords](../GamelibTest/CardDuelKeywords.lean) shows each one in a scene.

| Text | Parts |
|---|---|
| Two units damage each other | `Effect.brawl` |
| One more card that gives mana, and a card that hears it | `Effect.sow`, `Happening.sown` |
| A card that gives mana and rests when it comes | `Moment.when .sown` with `Aim.this` and `Effect.tire` |
| A unit that hears its attack, its block or its damage to a player | `Happening.attacks`, `Happening.blocks`, `Happening.scores` |
| A weapon that goes from unit to unit | `Stay.stands` with `Effect.wear` |
| A text from the grave, or another use of a card in the hand | `Moment.act` with the source `grave` or `hand`, and `Pay.self` |
| A card goes below a chosen unit, or from one unit to another | `Effect.feed`, `Effect.flow` |
| A growth over a missing card | `Effect.raise` |
| Damage for the mana below a unit or for prizes | `Count.fuel`, `Count.prizes`, `Count.taken` |
| A prize by a text, and coins until one fails | `Effect.claim`, `Effect.toss` with 0 coins |
| Cheaper strikes and retreats, and no retreat | `Aura.fuel`, `Aura.retreat`, `Ban.retreat` |
| No strike in the next own turn | `Effect.wait` for one turn, then `Effect.lend` with `still` until `Span.next` |

Two abilities with equal `share` count as one use for a whole card. With `Ability.each`, they count for each unit alone. A card on the table that leaves as its own cost (`Pay.self`) still does its text, and the abilities that follow in it work too.

Four switches of `Rules` give the timing of a game with long chains. Each one is off by default.

- `stages` gives a turn the parts of `Stage`. The active player starts the battle with `Move.battle` and ends it with `Move.pass`. With `both`, players can answer the draw and then the effects of the start.
- `beats` gives a fight the parts of `Beat`, and players can answer in each of them. An answer works there only if `Ability.beats` names the part. A hidden target turns up before the count, and its ability starts after the damage. The losers go to the grave in the last part. Just before the count, players can make only one chain.
- `replay` lets a player choose again if the units of the other player change after an attack began. The new choice is another target or no attack.
- `order` lets a player choose the order of own abilities with `Moment.when` that start at the same time. Abilities that nobody can refuse come first, and those of the active player come before the others.

`Rules.keep` is the most cards that a player keeps at the end of the turn. `Rules.full` still limits the hand at each draw, so set it high if `keep` does the work. An ability with `prompt` is lost if something else happened after its event. In rules with `clash`, units fall after each step of a text, so a later step of the same text also counts. A deck has no order, except for the cards in `Seat.top` and `Seat.bottom`. `Effect.stack`, `peek` and `sink` put cards there, both players know them, and a search shuffles the deck. `Span` says how long a change holds. `Effect.wait` starts another ability of the same card at the end of a turn, and `Aim.kept` gives it the old targets.

With `Rules.solo`, a player can put only one ability on a chain that starts by itself in the hand and brings its own card into play. `Effect.peek` with `secret` shows cards to one player only, and the computer players of the other side do not know them.

A text can do more than change numbers. These parts cover kinds of texts that large card games use.

- `Moment.instead` saves a card from its end. The owner can always refuse it, and the duel asks for each card that is about to fall.
- `Moment.answer` with `.linkDoes` answers what a text does, such as a search, and `.linkFrom` answers the place that it comes from.
- `Aim.every` takes all fitting cards of a zone, `Aim.pair` takes two targets of different kinds, and `Aim.named` names a card.
- `Effect.per` repeats an effect or scales its number by a count, `Effect.on` picks one target of a pair, and `Effect.vow` holds a promise for the rest of the turn.
- `Effect.lock` with a `Ban` stops searches, attacks, damage or a named number of cards. `Effect.outlaw` stops the card that `Aim.named` names.
- `Ability.even` sets the number of targets to the difference of two counts, for example until both players have equally many cards.
- `Effect.dull` silences the spells and traps in one column for a time, in rules with `lanes`.
- `Rules.remote` lets auras work from the grave, the hand and the exile. Without it, `issues` reports such an aura.
- `Card.triumph` ends the duel for a player who holds the listed cards.
- `Aim.modes` with `Effect.chosen` lets a player choose one or more abilities of the card, each with its target. The other player sees the choice before an answer.
- `Ability.blind` leaves the targets to chance. `Effect.discover` shows cards by chance from all cards of the game, and `Effect.clone` makes a copy. A computer player that plans does not know these results.
- `Pay.many` lets a player choose how many cards go, and `Count.paid` reads the number. `Pay.vanish` and `Effect.vanish` remove cards face down. `Pay.force` pays with the attack of the unit.
- `Pay.lot` removes cards face down from the vault or the hand in steps, for example 3 or 6. Chance chooses them, or with `chance := false` the player does. `Count.bundles` counts the groups of cards that the player paid.
- `Need.early` asks for the start of the main phase, before any move of the turn. `Filter.up` leaves out face-down units. `Aim.this` is the card itself, and `Aim.tops` takes the known cards on top of the deck.
- `Effect.build` with `whose := .both` also takes units of the other player as parts.
- `Rules.linger` keeps a spell or a trap on the table until the chain ends. The card then needs a free place and counts as a card on the table. An answer of a spell or a trap from the hand goes to the table too.
- The conditions of an ability hold for the moment of its use. A chain does not test them again. If `Rules.choose` holds, a cost cannot take the target of the same ability away. A cost must also leave the parts for `Effect.build`.
- `Effect.theirs` gives a step to the other player: that player draws, chooses, discards or gets the new unit.
- `Ban.touch` stops all texts that do one thing, such as moving a card from a grave. `Ban.hollow` empties a kind of card, and `Effect.hollow` empties one name that a player can still play.
- `Ban.differ` and `Ban.agree` limit the units of a player by one fact. The player chooses units that go to the grave until the limit holds. `Ban.half` halves all damage to a player.
- `Effect.bind` ties a unit to a card on the table, so one of them does not stay without the other.
- `Aim.support` takes the spells and traps of any player on the table, `Aim.origin` takes the card whose effect you answer, and `Aim.rest` takes all cards except the chosen ones.
- `Traits.rush` and `Traits.gear` give a fast unit and a weapon of the player, in rules without `clash`. `Aura.power` adds to damage by effects, and `Effect.owe` takes mana from the next turn.
- `Stay.secret` lays a paid spell face down. It works by itself in the source `set` with a moment `when`, or with `Moment.brink` before its player loses the last life. `Effect.counter` stops a spell in rules without a chain.
- `Effect.price` changes the cost of cards of a hand as long as they stay there, and `Effect.thrift` that of the next card of the turn. `Aura.floor` is the least cost. The engine knows equal cards of a hand only by their number, so the cheapest copy is played first.
- `Aura.twice` doubles the texts of units at their play, arrival or fall. `Effect.split` deals single points of damage by chance, and `Effect.fix` sets the life of a player.
- Without `Rules.clash`, units keep their wounds. `Filter.wounded` asks for lost health, `Effect.mend` gives health back, and cards can wait for `Happening.hurt` and `Happening.mended`. `Count.event` reads the size of the damage or the healing.
- `Effect.armor` protects the life of a player. `Effect.crystals` changes the most mana. `Need.direct` tells an attack on a player from an attack on a unit.
- `Effect.flank` works on the units beside a unit, and `Reach.beside` does so for a lasting effect. `Effect.splash` hits everybody except the targets.
- `Effect.blank` takes the text, the traits and all changes from a unit, and `Effect.unlearn` only some traits. `Effect.bestow` gives it an ability of another card. `Effect.mimic` turns the source into a copy, and `Effect.invert` swaps attack and health. With the trait `lurk`, the other player can neither aim at a unit nor attack it before its first attack.
- `Aura.keeps` saves units from some causes only. A `Keep` names a fight or an effect, its player and a filter, for example fights against units with at most 1900 attack or effects of traps. With `Keep.all`, such an effect does nothing at all to the unit.
- `Effect.enlist` plays a unit from the hand at once, without the normal summon of the turn. `Card.joins` lets a card be a part of some recipes only.
- `Aura.opens` lets spells and traps answer from the hand. The trait `mirror` sends the damage of a player from a fight to the other player too, and `Happening.stored` tells that a card went to a vault.
- `CardDuel.faults` checks one state: a player without a legal move, a move that is listed two times, two units in one place, a player who is out but still decides or has cards, and a legal move that changes nothing. Call it in duels by chance, above all if `Rules.customs` holds costs of the design. It checks only the states that you give.
- `CardDuel.wander` plays random legal moves until the duel ends and checks each state with a test of your own, for example `CardDuel.faults`. It finds turns without an end and states that break the test. It says nothing about players.
- `CardDuel.follow?` plays a list of moves and answers `none` after a move that is not legal. `CardDuel.followBy?` takes conditions in place of moves and plays the first legal move that fits. Use them for the cases that a rule names.
- `Ban.rule` names a ban of the design. `Custom.bars` says which moves the player cannot make. It does not reach a choice that an effect asks for, and a player can always pass.
- `Happening.rule` names an event of the design. `Custom.tells` finds it in the states before and after a change, such as an attack that an effect stops. A `Cause` tells whether the change was a step of an effect, a fight or a play with its costs. A step in `Custom.act` can also tell it with `CardDuel.note`. The start and the end of a turn have ready happenings and do not ask `Custom.tells`.
- `Happening.turns`, `laid`, `returned` and `moved` tell about a new pose, a card put face down, a card that goes from the table to a hand or a deck, and a unit at a new place. `Effect.shift` moves a unit to another free place.
- `Need.under` counts cards below the source of the ability. `Custom.met` also gets this source.
- `Pay.total` takes cards whose facts add up to a number. A card without the fact counts 1, so one card can stand for two tributes. It offers at most 200 sets. `Pay.summon` spends a normal summon of the turn. For a cost that another card replaces, give two abilities the same `Ability.share` and a condition for the second one.
- `Ability.sure` keeps an effect safe from cancels, and `Card.sure` does the same for an arrival. `Card.hushed` allows no answer to the arrival. `Ability.proven` checks the conditions again when the effect works. `Ability.dormant` works only after `Effect.bestow` gives it to the unit.
- `Custom.fits` checks the parts of a recipe that names it with `Recipe.rule`. Use it when one part can come from another zone only beside a certain card.
- `loyal` keeps a unit with its player. `precious` keeps it out of costs. `rooted` keeps effects from sending it to another zone, but not from destroying it.
- `Ban.set` keeps cards of a kind from lying face down. `Ban.fewer` takes places away. It sets a number and does not say which places. `Recipe.apart` asks for parts that all differ.
- `Effect.twist` gives a waiting effect another text. An answer to `.linkDoes [.deny]` waits for effects that cancel something. To take another card in place of the draw, lock `Ban.turnDraw` at the end of the turn before.
- `Effect.gain` gives a player marks, `Pay.spend` takes them and `Count.purse` counts them. In rules without a chain, `Effect.lure` moves a waiting spell to another unit, and `Aim.newest` finds the unit that has just come. No player can aim at a unit with the trait `elusive`, and damage leaves one health to a unit with `stout`.
- `Need.single` asks for a zone without equal cards, and `Need.fell` for a unit that has just fallen. `Count.short` is how many more cards the other player has.

Import `Gamelib.Simulation.CardDuel.Series` for a match of several duels. A `Kit` is a deck, its side deck and its plans, and each `Siding` says what goes out and in against one deck. `playSeries` plays until one player has won more than half of the duels. The loser of a duel begins the next one unless `Kit.first` is false. A plan depends on the name of the other deck, so the players know which deck they meet. `Kit.plan` tries one card of the side after the other and gives the gain on seeds that the search did not use. It does not find a set of cards that helps only together.

`legal_pass` proves that a duel without a result always has a legal move. An effect without an end stops after 300 steps, and the duel is marked `endless`.

The computer players of `CardDuel.Pilot` see no hidden card, but they follow simple rules. `Style.prize` gives points for a unit that is worth more than its numbers, `Style.below` for cards below a unit, and `Style.fog` for the defense of a unit that lies face down. Their win rates compare versions of a design. They do not predict a field of real players. `improve` and `slotIn` search near the list that you give them and miss small gains. Real players find decks that these searches do not. `knockouts` keeps a limited number of plans, so an empty answer does not prove that no such hand exists. `drawnWorth` needs no extra duels, but cards of long duels appear more often. Confirm a surprise with `cardWorth`.

The order of a list never decides a duel. Before a search chooses between equal options, the computer player compares what the new cards bring now and in the next own turn. Lots decide real ties. `CardDuel.lot` makes them from the dice of the duel and from the thing itself, so one seed always gives one duel. In a plan, `CardDuel.expect?` chooses without the dice, because a plan must not know the next roll. Use `lot`, `pickOne?` and `sortBy` in your own effects too. The library cannot see that a function in `Rules.customs` reads the first card of a list.

Run `Design.orderless` before each claim about balance. `torn` asks the player at each state of a duel two times, once with the decks, hands and vaults turned around. Each different answer is a fault. This test is exact for the duels that it plays, but it does not cover the random picks of `Style.guess` and of mistakes. `orderRates` and `orderFaults` compare the wins of several orders of one list. They also see faults in the rules and in your own effects. The limit is 3.5 standard deviations, and a small difference stays hidden in a small sample. `Design.listReader` is a faulty version for a test of the check.

Keep a claim that needs thousands of duels outside of the build. Write it as a `CardDuel.Goal`: a name, a limit and a list of `Duels`, which hold the question, the rules, the decks and the players as data. Play the rows of `Goal.setups` once in a compiled program with `StoredTrials.measure`, and store the counts. In the build, `StoredTrials.issues` with `Duels.play` plays the first duels of each row again, and the mark tells when a card, a deck or a player changed. `Goal.holds` asks for a clear result, so a rate near the limit fails. Use `Goal.spoiled` with a few duels of a broken design for the opposite answer. `StoredWorth` does the same for the worth of each card.

Before you trust an empty answer, give the same check a broken version of your cards. Write the check as a function of a `CardDuel.Design`, change the design with `Design.change`, and use `Design.again` for other seeds. Then count on how many seed sets the check finds the mistake.

`Design.skilled` and `Design.ladders` compare careful players who have starting decks with careless players who have full decks. A careless player is a player with random moves, and a real beginner makes other mistakes.

`Design.gain` tries each card of the pool once with `refit` before `improve` changes cards by chance.

`Design.dials` plays one deck with several amounts, such as a number of answers. `Design.dialBeside` and `Design.dialField` take the results of the unchanged decks from the table `duels`, so the table serves many checks. `Design.gainOf` does the same for a changed list. `Style.save` keeps an answer for a greater danger.

`TurnFlow.most_sound` proves its limit for each order of the given flows. `CardDuel.Rules.turnLimit?` translates cards into such flows. It gives `none` for a card with parts that these flows do not know, such as a recipe or a card that listens. No theorem says that the engine keeps these flows, so compare the limit with simulated turns too. The answer `none` does not prove a loop. `Rules.loops` names suspects, and a duel with these cards confirms them. `Lab.shares` returns one equilibrium. If several decks are about equal, small changes of the rates change the shares a lot.

`RangeDuel` and `ClockDuel` play fixed rules with the effects in `Effect` and `Act`. Another effect needs a new constructor. The computer players see only `view`, and `view_hidden` proves that hidden cards do not change it. They follow simple rules, so a rate holds for these players and does not predict real players.

[CardDuelPhases](../GamelibTest/CardDuelPhases.lean) shows each rule for the timing in one short scene. [CardDuelCatalog](../GamelibTest/CardDuelCatalog.lean) and [CardDuelStaples](../GamelibTest/CardDuelStaples.lean) do the same for each kind of text. [CardDuelSecrets](../GamelibTest/CardDuelSecrets.lean) does it for duels with mana and without a chain, and [CardDuelWounds](../GamelibTest/CardDuelWounds.lean) for units that keep their wounds. [CardDuelRanks](../GamelibTest/CardDuelRanks.lean), [CardDuelFront](../GamelibTest/CardDuelFront.lean) and [CardDuelLeaders](../GamelibTest/CardDuelLeaders.lean) are small games of the three families in the table above. In these games, computer players that search a whole turn beat moves by chance. In the first two they win no more often than players that look only one move ahead, so do not use `Style.depth` there as a measure of skill. Use `Style.slip`, the percentage of moves by chance. In 400 duels with exchanged seats and decks, a careful player won 224, 266 and 323 duels of the first game against 10, 25 and 50 percent of slips. In the second game it won 256, 326 and 385 duels.

`Forecast.fits` compares results with the exact chances that belong to them. It needs independent battles: give each pair of teams or decks its own seeds. It accepts a small error if there are few battles, so also show that it finds an error that you plant. In `Course`, a tie is no lead.

In `ClockDuel`, `Rules.steady` gives each attack two versions: all points, which a climax card can stop, or half the points for sure. Then many climax cards bring attackers to the steady attack, so more of them protect less. The trigger `drag` lets a climax card weaken an attack of its own player. Without such rules, more climax cards were always better in our example. `Side.dealt` counts the open cards since the last new deck, and `Odds.seen` uses only this public number.

#### Fighting games and guesses

`Bout.Rules.step` plays one tick of a fighting game. All lengths are whole numbers in your unit. Each move has one blow and hits once, each fighter has at most one projectile, and there are no platforms above the ground. `step_swap` and `step_mirror` prove that no side and no direction has an advantage.

The frame data of `Bout.Rules.frame` belongs to one scene, so ask for each distance that matters. An empty `punish` list also comes from a move that does not touch: read `touch` first.

`Bout.Rules.best?` and `Bout.Rules.endless` search only the links that you list. Add links with a later `wait` or a walk if a combo needs them. If a combo search reaches its depth, the answer is `cutoff` or `none` and no result.

`Bout.Pilot` guards moves that it can see and punishes a rival who cannot act. All other choices come from your weights in `mix`. Compare it with players who know only one idea, because a pilot that loses to one of them makes each win rate meaningless.

`CommandInput.found_iff` proves that the recognizer misses no input. The first command of the table wins, so put long commands first and check the table with `CommandInput.mistaken`.

`Rating.elo` uses floating-point numbers and rounds to thousandths. A model player has a fixed strength, so the results say nothing about a player who learns.

`Showdown.solve` proves limits for each state that you list and gives equal limits if the small search of `Contest.equilibria` finds a solution. A state that is not in the list counts by its score. Enter every reachable state, or the limits belong to another game. The two sides choose at the same time and no side can hide a card from an earlier round.

#### Squads and boards

Import `Gamelib.Simulation.BoardBattle.Classes` for squad tactics with the usual rules, and only `Gamelib.Simulation.BoardBattle` if the attack, the turn order and the skills are your own. `Rules.obey?` refuses each order against the rules, and `refused` counts refused orders. A sleeping group that notices a unit wakes and stops its walk on that cell. The act of the order follows if it is possible from there. Otherwise the unit stands ready, if it can. A `captain` does not foresee such a stop. The first side has the number zero, and `Task.judge` reads the goals from its side.

A computer player sees the whole battle. `Rules.dangers` holds each cell on which an enemy hits the unit next turn, unless another unit of its side falls first. It can hold a few more cells, because enemies can block each other.

The captains look at one unit at a time, and a captain with several plans tries each plan for one round with other dice.

`Site.game` and `Site.model` give the mission to the players of `Gamelib.Verification.Balance.Players`: one step is one round, and the move is the captain who leads it. A better player can win more often.

`Board.range` gives one shortest way. `Range.exact` tests an answer, and `exact_real` and `exact_least` prove what a pass means. `Board.line` treats both ends alike, and a line through a corner takes one of the two cells. `Layout.ground` looks at the middle of each cell only, so a thin wall between two middles blocks sight but not a step. Give each parallel task its own `Site.copy`, as `Site.games` does.

#### Tower defense

Import `Gamelib.Simulation.Siege.Site` for a tower defense. Enemies, towers, skills, waves and maps are data, so `Lab.Knob` can change them. With `Field.waits` the first wave waits for the first tower. `Siege.Rules` holds the parts that need a function: the way of an enemy, the damage that passes, how two slows join and which enemy a tower takes. `lanes`, `Maze.rules` and `hunt` give rules for fixed roads, for walls and for enemies without a road. An order that closes the last way is refused.

`run_append` and `run_frames` prove that the number of ticks in a picture does not matter if the player gives the same commands in the same ticks. `account` proves that prices, sales and rewards explain the gold. `pace_pos` proves that no slow stops an enemy.

Damage arrives in the tick of the shot, enemies do not push each other, and no unit of the player walks. A way in a maze has steps to four neighbors only.

`learner` and `careless` are rules and not records of people. Give `play` enough ticks: a game that has not ended counts as no win. Slow towers can make games very long, and a small limit then hides a plan that wins.

#### Factories, workshops and growth

`Belts.rate?`, `Belts.stuck?` and `Belts.round?` are exact for one layout and one start, because the line repeats itself. `none` means that the search ended before. `Belts.bottlenecks` compares the rates with one kind of machine at twice the speed, so two kinds that hold the line back together give an empty list. A part that is no obstacle for a belt in the real game needs its own `Belts.Part`.

`Expansion` plays rules and no people. A tick does the income, then the work and then the purchases. If a rule wants an offer that it cannot pay, it saves and buys nothing else, unless `Rule.first` has another wish.

Do not call `Expansion.run` directly in `Lab.sweep` or as the loss of `PlanSpace.climb` with a rule that you write there. The interpreter then builds the game again on each call. Write a definition that plays one whole game, and pass it.

`Placement.Rules.arrange?`, `Belts.wire?`, `Belts.design?` and `Deposit.Land.make?` return only answers without an issue. Their `none` proves nothing, because each search has a limit. `Placement.route?` finds a shortest way within its limit and crosses nothing. Use `Network.unreachable` to prove that no way exists.

`Orbit.scan` stores each state and tells why a game stops. `Orbit.firstRepeat?` stores two states and gives only a repeat. Use it for large states.

Import `Gamelib.Simulation.Workshop.Audit` and `Gamelib.Space.Blockout.Workplace` for a team that works against the clock, for example in a kitchen. `Workplace.fit` reads the ways and the stations from the solids. Call `Workplace.issues` and `Workshop.issues` first. `Workshop.engine` prepares fast tables. Call it once for each workshop.

The floor has cells of one meter, counted from the first start. Put the sides of counters halfway between two cells. The level is read every half second, so faster changes can get lost.

`Engine.rounds` plays a team that follows simple rules. Its score is a lower limit for the best team, and it does not predict real players. The workers see the whole floor, never talk and plan only for open orders and for the number of further orders in `ahead`. A stronger rule can change which design looks better, so compare more than one `Crew`.

`Engine.bound` is an upper limit for all plans of the model. `most_sound` proves only the last step: no numbers of dishes within the limits are worth more. No theorem shows that each limit is right, so also check that simulated rounds stay below it. The bound can be several times higher than the best known score.

`Engine.bestSplit` tests all fixed splits for a few rounds and the best ones again. It can take minutes for three workers. `fitStars` sets stars after the result, so mark them as `.fitted` and check them with other seeds and `starMisses`. Use `MapTopic.workshops` with `guardBriefTopics`.

#### Roads and vehicles

`Road` measures along the middle line on the ground. Lines and arcs use exact formulas, `time` and `crossings` use steps. `nearest` can jump between two parts of a road at a loop or a bridge. Give it the last distance as `hint`. `rounded` makes a corner tighter if its neighbor is too near, so read `radius?`. `closing` closes a round course with two straight pieces, or tells which turn, height or length is missing. There is no transition curve between a line and an arc.

`Vehicle` is a point with a direction and a speed. It has no wheels and no suspension, and it never spins by bad driving. `Vehicle.step` moves on a `Road.Lane`, and `Vehicle.cruise` moves on an open plane.

A smaller `World.tick` gives nearly the same result for speed, turns and jumps. A driver with slides makes choices at the ticks, so a round can change by some tenths of a second. Test a claim with the tick of the game.

`Vehicle.snake` measures one driver who slides from side to side on a straight. Test many beats, because one beat proves nothing.

`Road.Lane.racing` finds the fastest line among a few lanes at each node. It ignores gas, brakes and slides, so it is not the best possible line.

`Racing.race` repeats exactly on one machine. `exp`, `sin`, `cos` and `atan` can differ in the last digits between two systems, so two machines can get two results. Do not use the model as proof of an equal simulation over a network.

The drivers use items by simple rules. A person can find a use that they do not know. After a fall, `World.over` decides whether the crane puts the vehicle behind the gap. Without it, a weak driver can fall again and again. Look at `Heat.complete` before you read places.

`Course.escape` gives a search with a round body. A search without a result is no proof that nobody leaves the course. Show that the search finds a hole that you make on purpose.

#### Tile puzzles

Import `Gamelib.Simulation.TileMatch` for a puzzle of falling tiles. `Rules` sets the control, the matches, the powers and their pairs. A `Level` sets the board, the blockers, the goals and the limit of moves. Call `Engine.issues` first.

`fall_keeps` proves that a fall neither loses nor doubles a tile. `play?_calm` proves that no match is left if the cascade came to its end. `play?_ends` proves that each cascade ends if no new tiles come. With new tiles nothing proves it, so read `calm`. `shuffle?` answers `none` if it finds no order, and this does not prove that none exists.

`Engine.acts` lists all legal swaps, taps and drops, but only some of the lines that a player can draw. The module does not play hexagons, gravity that turns, tiles that move during a long drag, matching squares of two by two, blockers that grow, or tiles with a countdown. The computer players see one step or a few acts. Compare their rates with real players.

#### Role-playing battles from a menu

Import `Gamelib.Simulation.PartyBattle`. `Rules` holds the values, pools, skills and kinds of a game, and functions for the damage, the elements and the chances. A `State` is a buff, an ailment, a trait, a guard, a condition of a side or the weather. `Rules.tempo` gives the order of the turns: chosen orders for a whole round, turns by speed, sides with shared icons, or a timeline. On a unit, a state counts at the start or the end of the own turn or at the end of the round. On a side or on the field, it counts at the end of the round. A battle ends at the latest after `Rules.limit` rounds with `stopped`.

For duels of creatures, set `Rules.trainer`. Then medicine and a change of places also work for a unit that loses its turn. `Rules.lapses` ends the turns of a round when one side has nobody on the field. `Rules.resort` names the skill for a unit that can use none of its own. `Rules.both` says who wins if the last units fall together. `Rules.parts`, `Rules.luckOf` and `State.whole` replace percentages with other fractions. `Skill.force` computes the power of a blow and `Skill.exact` its damage. A hook at `opens`, `closes` or `round` runs once in each round. If its own state counts at the same moment, the hook runs just before the count and can change the turns that are left.

`issues` reads names, costs and numbers. It does not read your own functions and does not say that a battle is fair.

A computer player gets `Rules.view` and never the battle. By default the view hides elements until the first blow, values, skills that a unit has not used, reserves, orders, items, phases and the dice. Change `Rules.shown` if your game shows more. The view gives the health, the pools and the states of the enemies unless you hide them, and always the number of the reserves and the first skill of a unit. A hidden value counts as the mean of the own side. The damage of real blows corrects what the player expects of that unit. Your own functions (`Act.run`, hooks, `needs`) also run in the thoughts of `Brain.sharp`, so they must not read hidden facts by other ways. `Brain.sharp` plays a few turns on with `Brain.fair` for both sides. It does not plan for later battles. It only puts a price on pools that last and on items. A longer look ahead is not always better, so compare depths.

`State.except` names the skills that a unit can still use while it loses its turns. `Skill.calls` turns a skill into another one by chance, for a sleeper or a copied skill. `Act.trade`, `Act.copy`, `Act.seal` and `Act.encore` hand over the stages, copy a creature, close the last skill and force it again. A hook eats an item at half health or takes the winner along. The tests show each of these.

A trait is a state that belongs to its unit (`Active.innate`), and a thing that a unit carries is one too. `Rules.hooks` says what it does at a `Moment`, for example `enters`, `hurt`, `fells`, `lowered` or `stopped`. `Hook.run` works at once. `Hook.does` holds effects that wait until the running skill is over, and `Hook.spends` ends the state, for a thing that works once. More fields of `State` need no hook: `firm` and `bends` for stages, `pulls` for skills that go to the owner, `ignores` for traits of the target, `holds` for a last point on full health, and `apart` for help that the giver does not feel. A state of a side with `bound` ends when its giver leaves the field. `Rules.stops` stops a skill and names the state that did it. The other side knows that state from then on. `Act.hush`, `Act.barter`, `Act.rob` and `Act.become` put traits away, exchange them, take a thing and change the kind. A trait is back when its owner comes again.

`State.mirrors` sends skills with an element or a tag back to their user, and `State.heals` changes all healing of its owner. With `State.unhurt`, only blows hurt the owner, and not the counts of states, the ground or a recoil. With `State.spent`, a state that saves its owner through `endures` or `holds` is gone then. `Act.part` and `Act.share` take a second number for exact parts, so `Act.part 1 3` is one third. `Battle.debut` tells `Skill.needs` that a unit makes its first turn since it came onto the field. `State.unmoved` closes the stages of the other unit out of a blow. `Act.lift` ends states of a side or of the field, and `Act.exchange` swaps them between the sides. `Act.restage` clears, turns, copies, swaps or steals all stages. `State.layers` and `State.sharp` give the ground more layers and an element.

A state with `State.remains` belongs to the place. When its unit leaves or falls, the next unit that comes to this side gets it, and it counts down while the place is free. If two places of a side are free, the first unit that comes gets the states of the first one that left. With `Hook.giver`, the effects at the end of the state come from the unit that gave it, and `Hook.like` names the skill whose element and values they have. Together they describe a blow that comes two rounds later.

In `Brain.fair` and `Brain.sharp`, dice decide between equal choices, so the place of a creature in its team gives no advantage. `Brain.sharp` looks only a few turns ahead. Set `lead` to the gain that it must expect before it leaves the usual order; otherwise it can play worse than `Brain.fair` in a long battle.

`Act.retype`, `Act.imbue`, `Act.barter` and `Act.hush` hold until the unit leaves the field. `Act.barter` with `lasts` holds for good. `Act.regain` gives back a thing that `Hook.spends` used up. `Act.redo` and `Act.mimic` work a last skill again, the second one without costs. A skill that came in this way cannot start another one, so two units cannot repeat each other for ever. A hook at `watches` runs after a skill of another unit, but not after a skill by `Act.mimic`, so two dancers do not go on for ever. `Act.hurry` moves a waiting turn to the front or to the end. `Rules.turns` changes how long given states last, and `Rules.slips` lets units leave although a state holds them. `State.mimics` shows the unit to the other side as the last one of its bench. [PartyBattleCatalog](../GamelibTest/PartyBattleCatalog.lean) shows each of these with a case that works and a case that does not.

`Rules.recast` gives a unit its own form of a skill, for a trait that changes the element, the tags, the rank, the number of blows or the effects. Orders, turns and computer players read this form, and items do not have one. It must keep the name and `Skill.uses`. `Rules.drain` says how many uses an order costs, for example two against a trait that tires its enemies.

`Lab.bestOf` plays a match of several battles. `Brain.fair` puts a price on stages, on states of a side and on wounds. It counts what the ground takes from each unit of a bench, and that a unit pays when it changes places. It does not plan with a mirror that the view hides.

For two or more units on each side, `Rules.spread` gives the percent of the damage of a skill for more than one target. An order aims at a place, so it hits the unit that came there by a change. Free places at the end of a round fill at the same time, and no side sees the choice of the other one. `Act.retreat` sends the user home, and its player chooses who comes. `Rules.haste` changes the speed that counts, for example for rounds in which the slowest unit begins, and `Rules.live` sorts the waiting turns again after each turn. `Rules.forms` lists forms that a unit takes with its order `Order.shift`, and `Form.uses` limits them for each side.

`Brain.fair` chooses for one unit after the other and seldom guards a friend. `Brain.partners` compares the orders of all units of a side together and needs much more time. `Brain.brings` chooses the units for a battle after a look at both teams.

`Journey.tries` is one by default, so a defeat ends the journey. With more tries, the party stands at the last `Stop.rest` again, or at the start, with the state of that moment. It keeps the elements that it has seen. `Journey.defeat` can change the party after each defeat. `Trip.tries` and `Trip.defeats` count the tries and name the lost battles, and `finishedIn l n` gives the journeys that need at most `n` tries.

There are two sides. Rows are the only positions, and the target of a skill is one unit or a whole group. Nobody can act in the middle of an action, and nothing measures the timing of a button. Compare rates with `Rules.without` on the same seeds to learn the worth of a skill. The rates hold for these players and do not predict people. A function that you write in a test file runs in the interpreter and is slow in a hot place such as `amount`. Use `Blow.ratio`, `Blow.usual`, `Blow.minus` or `Blow.scaled` where they fit.

#### Many enemies, many shots

Import `Gamelib.Simulation.Horde` for a survival run, a bullet-hell screen, rooms with a dash or a hunt for gear, for one hero or a few. Weapons, enemies, upgrades and stages are data. An upgrade is a function on the `Kit` of a hero. `Rules.harm` changes the damage of a hit, for example for two elements that work together, and `Rules.twist` can change the world after each tick. All numbers are whole. Choose a unit of about one hundredth of a pixel, because a speed below fifty units in a tick has a coarse direction. `Enemy.struck_account` proves that the damage in the report is the health that the enemy lost.

A computer player gets a `View` and never the world. It sees a thing only after its time of reaction, looks at a limited number of dangers and expects each of them to fly on in a line. It does not learn a pattern. A win rate belongs to these players and not to people. Compare builds on the same seeds, and repeat a close result on other seeds: 48 games have an error of about seven points. `withPick` gives a late upgrade too high a rate, because only long games reach it. `gifts` does not have this error.

`Pattern.dodge` needs volleys that do not follow the hero. `path` holds a place for each tick, and `dodge_sound` proves that this way touches nothing in the model. It uses the whole future, so a person can still fail. `closed` means that no way exists even with a smaller hero and longer steps. Lean proves that the search misses no way on the lattice. The step from a real way to the lattice is an argument in the docstring. `unknown` says nothing. `weave` handles volleys that follow the hero, and a missing answer proves nothing. The searches know no dash, no bomb and no change of phase. Set `Stage.paths` to the side of a square in a room with walls. Enemies on the ground and computer players then find ways around the walls, and each body needs a passage that is wider than itself by one square. Without it, a body only slides along a wall. The map needs an arena, and `issues` reports an enemy at a fixed place without a way to the first start. An enemy attacks only while it is on the screen of its nearest hero.

#### Battles of armies

Import `Gamelib.Simulation.Warfront.Economy`, `.Shop`, `.Cards` or `.Heroes` for a game of armies in real time, and only `.Battle` for the fights. Lengths are centimeters, and the designer chooses the length of a tick. `Rules.on` joins the rules with a ground. Bodies decide from the same moment, and all damage of a tick arrives together. Acts of powers run in the order of the bodies. `run_append` proves that a run can stop and continue at any tick, and `arrives_pos` proves that armor never stops all damage of a hit that passes. Bodies that overlap move apart and a little to one side, and each second pair takes the other side, so no seat gains by it. Test both seats with the same plan. On a field that is equal after a half turn, two ways around a rock in the middle have the same length, and both armies take the same one. Use a field that is equal in a mirror instead.

Rocks stop walks and no shot or view. Buildings push walkers aside and do not change planned ways. A shot that follows its target misses only by `luck`. A builder that falls ends its work without money back. If another building comes first at the same place, the work ends and the goods come back. A building has one job at a time and no queue, and nobody repairs. In `Heroes`, one player leads all heroes of a side. In `Shop`, nobody acts in a fight. `Cards` has no fog.

`Plan`, `Style`, `Dealer` and `Captain` are rules and no people. They do not dodge, pull back single units or feint. `Plan` makes units before its steps while fighters of a foe stand at its buildings. It attacks from the worth `attack` on or when it has no more room for units, and new units wait for a group. `Plan.spare` names buildings for goods that are left over. A weak plan can hide a strong opening, so read `Report.uses` and the goods that are left before you change a price. `Rules.counters` tests armies of one kind each without commands. A unit that only helps others looks weak there, and a unit that wins there can still be weak in a match, because units come one by one. Test each unit with matches without it. For `matches_`, write a definition that builds its rules and plays one game, so that the workers share nothing. Look at `Report.stopped`, because `Lab.rate` counts a stopped game as a draw.

#### Online worlds

Import `Gamelib.Simulation.OnlineWorld` for a world with a market and group battles. Call `Raid.issues` and `OnlineWorld.issues` first, because a wrong name does nothing in the world. The world reads the chance of a group from a table of `Odds`, so fill this table with `Raid.odds` again after each change of a battle.

A player of the world is a rule with noise. Nobody has friends or a second person on the account, and nobody hides coins. `dues` counts the purse, and with `duesOnBids` also the coins in the own bids. With `lend`, the finder asks waiting players of an early battle to take a missing role. The share who say yes is a guess of the designer, and the trial gives the group the same chance to win. So play several shares, and test the battle itself with players who do not know their role. The module introduction lists all limits.

#### Team sports

Import `Gamelib.Simulation.Pitch`. `Rules` holds the field, the goals, the clocks, the starts after each `Stop` and functions for the chances. A length is a millimeter, a chance is a share of 1000, and you choose the length of a tick. `Rules.strike` is for games in which nobody holds the ball, and `Field.net` is for games with a net. `Rules.races` lists races of points, for example points, games and sets. `Lab` has a class with the name `Match`, so write `Pitch.Match` if both names are open. `issues` reads the data. `faults` reads a trial and finds matches without an end, silent powers, a ball that nobody touches and one kind of stop that takes more than half of all stops. An empty answer does not say that a sport is fair or fun.

A computer player compares shots, passes and runs by the expected points of the own side less those of the other side. It reads a `View`: places, speeds, the score and the clock, and the own energy. `Wits` sets how often it thinks, how large its errors are and how often it misses an option. `Coach.mind` replaces the decisions with the ball, and `Coach.plan` changes the tactic with the lead and the time. The players without the ball follow the `Tactic` and look for a free place near their spot. They do not plan plays, and they do not learn. `Tally.hope` is the estimate of the player before a shot. It does not count a block in the field, so compare it with real points by `finish`. In the tests, the ratio lies between 0.8 and 1.3.

Without `Rules.contact`, players run through each other. With it, bodies are circles with a radius `Pro.girth` and a weight `Pro.mass`. They push each other and exchange speed. A hit is hard if the speed of a player changes by `Contact.hard` in one tick, so light players suffer more. A hard hit makes the player lame, can free the ball and can send the player out for some ticks. `clean` makes a hard hit far from the ball a foul. `Tactic.hunt` lets computer players run through opponents. They look only for legal hits, but they still cause fouls by chance. Contact does not know the direction of a hit from behind, and the walls hurt nobody.

`Net.block` lets players at a net stop a hard ball above it. The ball goes back or jumps up on the own side, and `counts` makes the block a touch. The players see the block before they choose a place for a hard ball. They do not fake a hit, and they do not hit the hands on purpose to send the ball out.

The ball has no spin and no wind. The player who starts play appears at the ball at the end of the wait. A shootout uses the chances and no field. Real time has no part in the results. Each match copies its data first, because eight workers that share one set of data are as slow as one worker. Your own functions still are shared, and in a test file they run in the interpreter. So use `Odds.usual`, `Odds.rally`, `Odds.scaled`, `Odds.sharp` and `Stamina.usual`, or put your functions in a compiled module.

`Match.quick` uses the ratings and chances without a field. It reads no powers, no contact and almost nothing of a tactic. Without a fit, its results can be far from the full match: in the tests, a better side in the disc game wins 83 instead of 58 of 100 matches. `Match.calibrate` plays full matches of two even teams and returns a `Quick` with two factors: `beat` for the number of scores and `sharp` for the effect of the ratings. Write the factors down, and fit again after each change of the rules. `Match.gap` compares both kinds of match on other seeds, and `Gap.within` allows a difference of five points of 100 and the noise of the trial. The fit cannot repair a game that ends by score: there it changes only `sharp`. It does not know that one tactic beats another one, so read `gap` for the real pairs of your league. `League.season` accepts both kinds of match. Its table uses `PointMatch`, and `SeasonReport.settled` counts points only. The champion of equal points has the better difference of scores.

#### Management games with people

Import `Gamelib.Simulation.Colony` for a game in which people live in a place that the player builds. All content is data with names, and `Colony.game` turns the names into numbers. A wrong name does nothing in the game, so check `Colony.issues` first. One tick has `span` minutes. A person first serves the needs below their limit and then works. The job with the highest priority of the player wins, then the better skill and the shorter way. Orders name people by their numbers before the tick, so `dismiss` acts after all other orders. Buildings run in the order of `kinds`, so write a power station before its users. A `flow` such as power is lost over its limit at the end of the tick. A `carried` good stays at its building until a porter brings it to a store.

`Colony` has no rooms, walls or roads. A building fills one site, and `Colony.far` gives the way between two places. People do not block each other. All stores share one stock, and prices and trades take from it at once. A group has one level for each need, one health and one home. An illness spreads between all people, and a raid is a number against a shield. `Report.why` and `Report.spirals` follow the most frequent reason of each period. They give a good hint and no proof. A group that comes to health zero loses a quarter of its people.

In `Game.repair` the second player looks at the world in the tick in which the player takes over, and then at the usual pace. Give `Colony.without` and the plans the same game. A plan that reads another game tries to build the removed part. Each change of the rules also changes the later dice, so a difference of a few games out of 64 is noise. Do not call `Colony.game` inside of a function that runs in each tick, because it reads all names again.

#### Games with secret roles

Import `Gamelib.Simulation.Masquerade` for a game with secret roles. Teams, roles and cards are data with names. A phase, a goal and the effect of a night are functions. Check `Masquerade.issues` first, because a wrong name does nothing in the game. A computer player gets a `View` with the public events, its own card and its own belief, and never the `State`. A belief is a list of possible deals with whole weights. It holds all deals if they fit into `Skill.worlds`, and a sample of them if not. A sample can miss the true deal. If no world explains a piece of evidence, the belief stays and `Memory.lost` counts the event. `Skill.mixes` is the percent of nights in which a hiding liar chooses its target by chance. A fixed choice is easy to guard, so try other values before you trust the win rates.

Talk is a list of structured claims. The engine cannot judge a real conversation, tone, a face, trust between friends or fun. Listeners expect a fixed honesty from each kind of role (`Reading`), and they do not learn the habits of one person. The win shares compare versions of a design for computer players with the same rules of thought. They do not predict people. `CrewRule` models who saw whom. It has no walls, light, speed or controls.

`tells`, `idle` and `hopeless` read finite samples and prove nothing. `hopeless` continues the real table some times and reports a team without a win. It cannot report a table with fewer than `least` more rounds, so also compare the number of rounds: a very short game never appears in this report. More continuations give fewer false reports. `worth` compares two sets of cards on the same seeds, but another card changes the later dice, so a difference of a few games out of 100 is noise. `Bluff` plays one stop and one challenge for each move. Its players do not plan more than the present turn.

### Asset checks

Pass file bytes to `AssetMetadata.audit` to check PNG headers and PCM metadata. A PNG header can pass without any pixel data. Use `pngContainer` to check critical chunk order, gamma placement and checksums. It does not decompress pixels or check other ancillary chunk rules.

Use `AssetMetadata.wavCheckedMask` to check the speaker count in extensible PCM. The default `wav` reader ignores speaker assignments. Both readers allow a zero mask. The strict reader reports the byte offset of a nonzero mask if its bit count differs from the channel count.

Use `levels` for a complete little-endian PCM WAVE file. This function combines all channels. It returns the peak, mean square and number of samples at either digital limit. An empty clip returns zero for each value. Use the frame count to distinguish an empty clip from silence. These measurements do not establish audible clipping.

#### Measurement evidence

Read asset files in your project and pass measurements to `Inspection`. The results apply only to the values you supply.

Use `Assembly.pairEvidenceIssue?` to compare two mounted assets with different measurement types. It checks the left path and report before the right path and report. Each side needs one exact ID and revision match. Supply an `Inspection (F × G)` to compare the facts in that order. Failed rules retain their positions and messages alongside both paths, IDs and revisions. Use `Assembly.Index.pairEvidenceIssue?` with two prepared evidence indexes for repeated comparisons.

- `ImageFacts.consistent` checks that the visible region fits inside the image and the visible pixel count fits the region.
  The opaque count cannot exceed the visible count.
- `ImageFacts.colorCountsFit` checks the opaque histogram alone.
  With no opaque pixels, the dominant color must be absent and its count zero.
  Otherwise, a dominant color must have a count from one through the opaque count. Ties are valid.
  The check rejects `opaqueCount > 256³ * dominantCount` because RGB has only 256³ possible values.
  `ImageFacts.colorCountsFit_iff` proves that the counts admit a histogram exactly when this check passes.
- `transparentMargin` and `color` reject inconsistent measurements. `dimensions` compares width and height alone.
- `RigFacts.skin` rejects invalid weights, empty skeletons, duplicate names, missing parents and cycles. You can list parents and children in either order.
- `RigFacts.clip` and `RigFacts.motion` fail if the clip name occurs more than once. `RigFacts.motion` also requires the bone and exactly one track for it with the given kind. `MeshFacts.component` requires all parts with the name to use the material.
- `RigFacts.motion` compares key times across tracks that change. Each list must contain at least two times in nondecreasing order. The final time must fall within the clip duration. Rounding to milliseconds can give two keys the same time.

#### Assembly and slots

Import `Gamelib.Presentation.Assembly` for the full API. Use `Gamelib.Presentation.Assembly.Basic` for path lookup, `Assembly.Index` for path folds and `Assembly.Paths` for inherited opacity. `Assembly.Structure` adds graph checks, attachment enumeration and indexed audits. `Assembly.Audit` adds mount rules. The `Pairs`, `Quotas` and `Variants` modules each import `Audit` independently.

Import `Gamelib.Presentation.Revision` for all editing operations. `Revision.Content` and `Revision.Patch` each import `Assembly.Audit`. `Revision.Fork` imports `Revision.Patch` for undo. The theorem `Assembly.applyPatch_keep` covers any selection of unchanged parts whose source passes structural checks and whose target passes the requested audit. The selected order determines the result.

`Lifecycle`, `Placement.Paths`, `Selection.Basic`, `Verification.Rig` and `Assembly.Audit` load only a part of the assembly modules. For other operations, import the module that defines them. `Lifecycle` uses `Assembly.Basic`. Placement, selection and rig checks use `Assembly.Validation`. Mount rules use `Assembly.AuditPlan`. Add `Assembly.Attachments` for `attachmentPaths` and `attachmentPathsFor` or `Assembly.Paths` for `checkOpacity`.

For the rest of the assembly, import the assembly modules. This applies to selection, placement, revisions, lifecycle, merge, content repair, rig checks, mount verification and tactics. For example, add `Gamelib.Presentation.Assembly.Pairs` beside `Gamelib.Presentation.Selection.Basic` to compare the assembled slots.

Import `Gamelib.Presentation.Assembly.Slot` for `parts.readSlot parent slot`. The parent path must resolve. A missing final link returns `.ok none`. A link to a missing child returns `.error (.missingPart id)`. Lookup uses the first matching ID and slot. Check `parts.issues` separately with `Assembly.Validation` for duplicate declarations, cycles and broken links outside the selected path.

Use `Assembly.Slots` for `parts.slotIssues project requirements`. Each requirement gives a parent path, a slot and an optional value. To detect swapped assets with the same style and color, include the representation in the projected value. Require a mesh on the model and a sprite on the HUD. This check uses the declared metadata. The report preserves input order and duplicates. `firstSlotIssue?` stops at the first failure. Both operations also work on `parts.index`.

Pass the assembly, rule predicate and asset key in that order to `Assembly.mountCountBy`, `Assembly.auditQuotasBy` and `Assembly.explainQuotaBy`. The last argument is one quota for counting or explanation and a list for the audit. The key groups asset IDs only for `.asset` counts. Reports retain each matching path and its original ID. The versions without `By` use the identity key.

Use `LinkRule` to constrain the number of sources and targets and check every linked target. Use `Assembly.mount` to bind a path to a checked payload after validating the entire assembly. See [link checks](../manual/Guide/Assets/Inventory.lean).

- `Assembly.issues` reports the first cycle it finds. For `1 → 2 → 3 → 2`, the cycle is `[2, 3, 2]`.

#### Contact and sliding

Use `MountContact` to constrain the gap between two model points under one root. `Assembly.firstContactIssue` reports the first failing sample in list order. The maximum gap includes equality. Separation reports use squared distance. Changing the root pose preserves the result. See the [crate example](../manual/Guide/Assets/Animation.lean).

For fixed local orientations and linearly moving sockets and pivots, `Assembly.slideContact_iff` reduces the contact check to the two endpoints. Every `JointSlide` uses the same rational fraction between zero and one. A rotating joint can violate the gap between passing endpoints. See the [rail example](../manual/Guide/Assets/Animation.lean).

Use `Assembly.closestSlide` to find the minimum squared gap and its fraction of the segment. The measurement ignores `MountContact.maxGap`. `Assembly.closestSlide_contact_iff` checks whether the points come within that limit at least once. See the [sensor example](../manual/Guide/Assets/Animation.lean).

`Gamelib.Presentation.Placement` imports `Gamelib.Core.Threshold.Intervals` for `Assembly.slideContactTicks`. Two binary searches find the inclusive range of matching ticks. A zero-duration slide tests only its start. A valid slide can touch between ticks and return `.ok none`. See the [beacon example](../manual/Guide/Assets/Animation.lean).

`Assembly.slideDistanceTicks` accepts a test on squared distance and a proof that smaller distances also pass. It uses the mount paths and local points and ignores the contact limit. The returned tick range includes both endpoints.

Use `Assembly.firstSlideContact` to trigger once on the earliest tick that includes contact, even if the points separate before the tick ends. The returned fraction gives a time in contact within that tick. Initial contact belongs to tick zero. Later ticks exclude their starting boundary. See the [gate example](../manual/Guide/Assets/Animation.lean).

#### Marker alignment

For impact timing, use `MarkerFacts.lagWithin` as a pair rule. Express both grid origins and the inclusive lag interval in the same unit. The rates can differ. `MarkerFacts.lag` returns the target time minus the source time or identifies which report has a missing, repeated or out-of-range marker. Tick zero belongs to a nonempty clip. A tick equal to the duration lies outside the clip.

Import `Gamelib.Verification.Inspection.Placement` to plan a target marker. `MarkerFacts.targetTicks` uses the source marker and the target grid and duration. It rounds the lower bound up and the upper bound down, then clips the range to the target duration. `MarkerFacts.closestTick` keeps a valid request or returns the closest valid tick. Neither function reads the target markers. Both return `.ok none` when the source is valid but no tick fits, and `.error` for a missing, repeated or out-of-range source marker.

To align a target with several sources, build one `MarkerFacts.constraintFor` per source. Use `MarkerFacts.commonTicks` for the intersection or `MarkerFacts.closestCommonTick` for the nearest tick in it. Both report the first invalid source by zero-based constraint index, even if earlier windows have no overlap. An empty list allows every tick in the target clip.

Import `Gamelib.Verification.Inspection.Conflict` for `MarkerFacts.placementConflict`. Source errors take precedence. For valid sources, `.ok none` means a tick fits. Otherwise the result identifies an empty clip, the first constraint that fails on its own, or a pair of disjoint windows. In `.pair i j`, constraint `i` is the first with the latest starting tick. Constraint `j` is the first whose window ends before that tick. Both indices start at zero.
