# Module guide

Read [how a game is put together](#how-a-game-is-put-together), find a [check for a design question](#find-a-check-for-a-design-question), look up an [import](#module-index) or read the [API limits by task](#api-behavior-and-limits). To design a new game, start with the [guide for briefs](../manual/Guide/Briefs.lean).

- [How a game is put together](#how-a-game-is-put-together) · [Limits of a world](#limits-of-a-world)
- [Install or upgrade](#install-or-upgrade) · [Find a missing import](#find-a-missing-import)
- [Build the documentation](#build-the-documentation) · [Verify real bounds](#verify-real-bounds)
- [Manual chapters](#manual-chapters) · [Source briefs](#source-briefs) · [Evaluation](#external-observations)

## How a game is put together

A game is one world, a list of rules and some content. The library has no separate engine for each genre. A ship, a shop, a card table and a fight are things in the same world, so one game can use all of them.

**The world** holds tables that every rule can read. A thing has a place, a body, a side, stats, meters, goods, facts and ties to other things. A thing can be a person, a wall, a ship, a guild or a card. Areas hold water, air or fire. The world also keeps the orders and the events of the last tick. See [World.Basic](../Gamelib/World/Basic.lean).

**A rule** reads the world and returns a list of changes. It never calls another rule. Write `walk ++ fluid ++ ride ++ trade` to join rules. They work together because they read the same words: rules that deal harm empty the meter `health`, and rules that need money read the good `coin`. The world then carries out all changes together. The order of the list makes no difference, as long as each rule has its own name. `Rule.gather_perm` proves this for the changes of one tick.

**The content** is data: things, attacks, recipes, skills, charts and texts. Each rule takes its own list. A new weapon or a new card is a new row and needs no new rule.

**People and computer players** give the same orders, such as `go`, `offer` or `fire`. So a computer player is a rule too.

**The screen and the sound** read the world. The modules of `World.Show` give the camera, the pages, the sounds, the clips and the controls.

**The checks** play the real rules. `World.Check.Game` describes a game with a start for each seed and an end. The same checks work for every mix of rules. They find a word that no rule reads, a goal that nobody can reach, a choice that always wins and a player who waits too long.

This game has a floor, a runner with one order and a goal. The file runs alone.

```lean
import Gamelib.World
import Gamelib.World.Check.Seen
open Gamelib Gamelib.World Gamelib.World.Rules

def runner : Thing where
  name := "runner"
  side := "red"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4,grip := 0}]
  frame := {at_ := ⟨0,0,1.4⟩}
  stats := [("walk",5)]
def ground : Thing := {name := "ground",parts := #[{shape := .box ⟨60,60,1⟩}],frame := {at_ := ⟨0,0,-0.5⟩}}

/-- A player who always goes east. -/
def east : Rule Unit := .of "east" fun _ => #[.order {who := 1,verb := "go",aim := ⟨1,0,0⟩}]
def game : Check.Game (Unit × Unit) where
  rules := walk ++ east
  start := fun _ => {things := #[ground,runner]}
  limit := 10
  over := fun w => if (w.thing? 1).any fun t => 20 < t.at_.x then some ["red"] else none
  sides := ["red"]

#guard (game.play 1).won == some ["red"]
#guard 4 < (game.play 1).seconds && (game.play 1).seconds < 5
```

To write a rule of your own, use `Rule.of`, `Rule.each` or `Rule.keep` for a rule with a memory. Put into the world what other rules may read. Keep the rest in the memory. Each introduction of a module in `World.Rules` names its stats, orders and events.

### Limits of a world

- Lengths are meters, masses are kilograms, times are seconds and angles are degrees. Only the speed of a spin is in radians for each second. Values are floating-point numbers and not exact.
- A change shows in the next tick. An order of this tick moves a body one tick later. The usual tick is 1/40 second.
- Contacts are solved in a fixed number of passes, so a high stack gives way a little.
- A misspelled word is not an error for Lean. A rule just does not find it. Run `Game.faults` and `guardWorldWords` to find such words.
- The result of a run holds for its seed and its computer players. "Never" in a message means: never in the runs that you played. Only the theorems of a module speak about all cases.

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
| `Verification.Balance`, `Verification.Reachability.Breach` | specifications | `Logic.Specification` |
| `Time.Ducking` | fade samples and voice gain measurements | `Time.Fade.Voices` |
| `Time.Runs.Bookings` | calendar indexes, capacity admission and ranking | `Time.Capacity.Calendar` |
| `Space.PixelSlide` | grids and zones | `Space.Basic` |
| `Time.TimedModifier.Limits` | the audit of each admission | `Time.TimedModifier.Compilation` |
| `Verification.Assignment.Path` | `solve` | `Verification.Assignment.Basic` |
| `Verification.Inspection.Rig` | facts and rules for images, meshes and sounds | `Verification.Inspection` |
| `Core.Modifier.Frontier` | modifier tuning | `Core.Modifier` |
| `Logic.BandImpact` | variation bounds | `Core.Variation` |
| `Time.WeightedAdmission.Schedule`, `Time.Settings.Bookings`, `Time.Preparation.Bookings` | calendar admission | `Time.Capacity.Calendar` |
| `Time.WeightedAdmission` | `Window.select_map` | `Time.Admission.Map`. `Time.Admission` includes it |
| `Verification.CueWindow.Timing`, `Verification.ReplayAudit.Stops` | `ReplayAudit.findIssue` | `Verification.ReplayAudit.Basic` |
| `Verification.Save.Repair` | reload checks | `Verification.Save.Reload` |
| `Verification.DialogueKnowledge` | cached functions | `Core.Grouping.Memo` |
| `Simulation.Knockout`, `Verification.Cover.Placements` | keys, quantities and intervals | `Core.Foundation.Types` |
| `Verification.Disclosure.Observations` | list lemmas | `Core.Foundation.Lists` |

Import `Gamelib.Core.Foundation` for all shared declarations. For a smaller import, choose a module below.
Both `Time.Spacetime` and `Verification.Reachability.Breach` expose intervals and checks.

| Import | Declarations |
|---|---|
| `Gamelib.Core.Foundation.Types` | `Key`, `Quantity`, `Interval` |
| `Gamelib.Core.Foundation.Checks` | `Property`, `Requirement`, `Check` |
| `Gamelib.Core.Foundation.Lists` | List lemmas |

`Gamelib.Time.TrackPeak.Copies`, `Mix` and `Phases` use `Gamelib.Time.Pulse.Basic`. When importing these modules individually, add `Gamelib.Time.Pulse.Search` for `firstCommon` or `nextOverlap`, or `Gamelib.Time.Pulse` for all window operations. `TrackPeak.Overlap` includes `Pulse.Overlap` and needs a separate `Pulse.Search` import for common ticks. The full `Gamelib.Time.TrackPeak` import retains both.

For a single recording, use `Gamelib.Verification.Cues.Recording`. The full `Gamelib.Verification.Cues` import adds replay search. For infinite goal avoidance, use `Gamelib.Verification.Model.Witness`. Import `Gamelib.Verification.Model.Witness` to include softlock detection and input reconstruction.

`Gamelib.Space.Region` defines `Camera` and `Layout` alongside `Region` and `Transform`. `Space.Basic` exposes these types. For assets and visuals, import `Gamelib.Presentation.Representation.Basic`. For colors, add `Gamelib.Presentation.Representation.Color`. `Verification.Inspection` imports `Space.Rect` for image bounds. Add `Gamelib.Space.Basic` for grids and zones.

Import `Gamelib.Time.Spacetime` for the full timeline API and coordinate transforms. `Time.Schedule` imports `Time.Spacetime.Basic` for timed events. If Lean does not find a name, add `Gamelib.Time.Spacetime.Order` for sorting proofs, `Gamelib.Time.Order.Delivery` for queues or `Gamelib.Space.Region` for transforms. `Physics.Drag` and `Space.Space3` do not import timeline definitions.

Import `Gamelib.Logic.Bands` for all range operations. Tuning, cadence, framing, rewards, cue pricing and band impact load only the range modules that they need. For other range operations, import their module. For example, `Time.Cadence` imports `Bands.Basic`. Add `Gamelib.Logic.Bands.Table` for `Band.partitioned` or `Gamelib.Logic.Bands.Diff` for `Band.diff`.

Import `Gamelib.Verification.Assignment.Repair` for all preference solvers. Repair, routing, attribution, remapping and residency do not import the full `Gamelib.Verification.Assignment` module. Import the assignment modules you use directly. For example, add `Gamelib.Verification.Assignment.Limits` for `Assignment.diagnoseLimits` alongside residency checks.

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

### Verify roots and contact times

[GamelibProofs.Radical](../proofs/GamelibProofs/Radical.lean) proves that `Radical.sqrtBounds?` returns an interval around the real square root. Its width is at most one divided by the precision.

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

If the verdict is `.uncertain` after `n` bisections at threshold `r`, the distance from the exact contrast to `r` is at most `20 × (1 + r) / 2^n`. The proofs are `contrast_uncertain` and `inkContrast_uncertain`.

The theorems `contrast_eventually` and `inkContrast_eventually` rule out persistent uncertainty when the exact ratio differs from the threshold. At equality, this guarantee does not apply.

## Choose an API by task

In the [built manual](#verso-manual), select a task to open its example. Hover over an API name to inspect its type. To browse the Lean source, open the [task index](../manual/Guide/Tasks.lean) or a chapter below.

### Find a check for a design question

Go to the topic of your game, then find the nearest question. Put `Gamelib.` before each name. The rows with names in `World.` work for every game in one world. Open the module for its limits. Many of these tools play or search only a part of all games, so read what a result means before you call it a proof.

[A world with rules](#a-world-with-rules) · [Win rates and matchups](#win-rates-and-matchups) · [Choices, items and upgrades](#choices-items-and-upgrades) · [Levels, lessons and progress](#levels-lessons-and-progress) · [Fights](#fights) · [Cards and chance](#cards-and-chance) · [Economy and production](#economy-and-production) · [Story and time](#story-and-time) · [Levels in meters](#levels-in-meters) · [Boards, cells and buildings](#boards-cells-and-buildings) · [Roads and vehicles](#roads-and-vehicles) · [Camera](#camera) · [Controls](#controls) · [Menus and screens](#menus-and-screens) · [Look and sound](#look-and-sound) · [Rules, code and briefs](#rules-code-and-briefs)

#### A world with rules

| I want to check … | Use | Module |
|---|---|---|
| play a game of any rules with seeds: who wins, how long it takes, how sure that is | `World.Check.Game.play`, `World.Check.Game.claim`, `World.Check.leaders` | [World.Check.Game](../Gamelib/World/Check/Game.lean) |
| a rule that never acts, an order that nobody hears, a word without use, a lost or stuck body, goods from nothing | `World.Check.Game.look`, `World.Check.Seen.faults`, `World.Check.Game.faults` | [World.Check.Seen](../Gamelib/World/Check/Seen.lean) |
| a game that is too quiet, too crowded, too short or too long, or that shows too little new | `World.Check.Pace.faults`, `World.Check.Tape.quiet`, `World.Check.Tape.crowds` | [World.Check.Pace](../Gamelib/World/Check/Pace.lean) |
| a choice that is always the best or never good, harder levels that are easier, a missed target for a rate | `World.Check.Rates.of`, `World.Check.Rates.faults`, `World.Check.Rates.climbs`, `World.Check.Rates.inside` | [World.Check.Pace](../Gamelib/World/Check/Pace.lean) |
| equal sides, and an early lead that decides everything | `World.Check.Fair.faults` | [World.Check.Pace](../Gamelib/World/Check/Pace.lean) |
| cards, attacks or recipes that nobody takes, chains without an end, a player who only waits, a good that floods the world | `World.Check.Habit.faults`, `World.Check.Chains.faults`, `World.Check.Seats.faults`, `World.Check.Seen.floods` | [World.Check.Habits](../Gamelib/World/Check/Habits.lean) |
| a goal in reach, a place without a way out, goods without an end, with the real rules | `World.Check.Search.explore`, `World.Check.Search.reach?`, `World.Check.Found.trapped`, `World.Check.Found.faults` | [World.Check.Reach](../Gamelib/World/Check/Reach.lean) |
| an order without a key, an event without a picture or a sound, a hit without a warning, a meter on no page | `World.Check.Views`, `World.Check.Views.faults` | [World.Check.Views](../Gamelib/World/Check/Views.lean) |
| two rules with the same name | `World.Rule.doubles`, `World.Rule.gather_perm` | [World.Rule](../Gamelib/World/Rule.lean) |
| what a run told: its events with their times | `World.record`, `World.run` | [World.Rule](../Gamelib/World/Rule.lean) |
| what somebody can see from a place | `World.ray`, `World.sees` | [World.Meet](../Gamelib/World/Meet.lean) |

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
| a campaign over days with stars, lives and gates | `Campaign.Road.travel`, `Campaign.quits`, `Campaign.walls` | [Verification.Balance.Campaign](../Gamelib/Verification/Balance/Campaign.lean) |
| a shop of permanent upgrades: items that nobody can ever buy, and long times without a purchase | `Career.Shop.stuck`, `Career.walls`, `Career.drought` | [Verification.Balance.Career](../Gamelib/Verification/Balance/Career.lean) |
| a squad that stays between missions: permanent loss, recruits, pay and the cost of one bad loss | `Roster.run`, `Roster.rate`, `Roster.sting` | [Verification.Balance.Roster](../Gamelib/Verification/Balance/Roster.lean) |
| the time limit of an event, late results and rewards (not the seasons of a year) | `Season`, `Season.settle` | [Simulation.Season](../Gamelib/Simulation/Season.lean) |
| rounds that remove players: how many advance, and equal results | `Knockout.issues`, `Knockout.cut` | [Simulation.Knockout](../Gamelib/Simulation/Knockout.lean) |

#### Fights

| I want to check … | Use | Module |
|---|---|---|
| a chain of actions that never stops, in a game with rules of your own: the longest run of actions | `System.longestRun`, `System.findRunOver` | [Verification.LoopRoute](../Gamelib/Verification/LoopRoute.lean) |
| the highest value that play can reach, such as the most damage, in a game with rules of your own | `System.peak`, `System.peakBy` | [Verification.Reachability.Peak](../Gamelib/Verification/Reachability/Peak.lean) |
| hit chance, critical hits, a counterattack and the chance to defeat a target in some attacks | `Chances`, `Chances.map`, `Chances.chance` | [Core.Probability.Chances](../Gamelib/Core/Probability/Chances.lean) |
| a flat map with walls, seen from above: room for a body, lines of sight, walks along walls | `FlatGround`, `FlatGround.free`, `FlatGround.sees`, `FlatGround.walk` | [Space.FlatGround](../Gamelib/Space/FlatGround.lean) |
| the way of a body around walls to a goal that moves | `FlatGround.toward`, `FlatGround.Way`, `FlatGround.Maze` | [Space.FlatGround.Ways](../Gamelib/Space/FlatGround/Ways.lean) |
| ways for many bodies on a large ground with rocks, one map for all bodies with the same goal | `FlatGround.Cells.build`, `FlatGround.Cells.steer`, `FlatGround.Cells.distances` | [Space.FlatGround.Cells](../Gamelib/Space/FlatGround/Cells.lean) |
| a crowd in which some bodies stand firm and some pass through others | `FlatGround.jostle` | [Space.FlatGround.Cells](../Gamelib/Space/FlatGround/Cells.lean) |
| near bodies in a crowd, and a push that keeps them apart | `FlatGround.grid`, `FlatGround.Grid.visit`, `FlatGround.Grid.push` | [Space.FlatGround](../Gamelib/Space/FlatGround.lean) |
| a list of attacks with windups, links and combos for any kind of body | `World.Rules.Fight.Attack`, `World.Rules.strikes` | [World.Rules.Strike](../Gamelib/World/Rules/Strike.lean) |
| the frames of each attack, safe and punished moves, the best combo and the table of a guess | `World.Rules.Fight.Bench.frames`, `World.Rules.Fight.Bench.best`, `World.Rules.Fight.Bench.guess` | [World.Rules.FightFrames](../Gamelib/World/Rules/FightFrames.lean) |
| a loss that the body cannot avoid, one move that wins alone, moves without use | `World.Rules.Fight.solos`, `World.Rules.Fight.onlyMove`, `World.Rules.Fight.uselessMoves`, `World.Rules.Fight.counters` | [World.Rules.FightCheck](../Gamelib/World/Rules/FightCheck.lean) |
| whether a body can get away unhurt from shots, blows and burning floors | `World.Rules.Fight.Trial.flee`, `World.Rules.Fight.danger` | [World.Rules.FightDodge](../Gamelib/World/Rules/FightDodge.lean) |
| how near a shot comes, and how a computer player weaves through many | `World.Rules.Fight.approach`, `World.Rules.Fight.Evasion.way` | [World.Rules.FightDanger](../Gamelib/World/Rules/FightDanger.lean) |
| a guard, a parry and a dodge with a safe time | `World.Rules.Fight.guards`, `World.Rules.Fight.parries`, `World.Rules.Fight.dodges` | [World.Rules.FightGuard](../Gamelib/World/Rules/FightGuard.lean) |
| burns, chills, stuns, curses and other effects with a time | `World.Rules.Fight.Effect`, `World.Rules.Fight.effects` | [World.Rules.FightEffect](../Gamelib/World/Rules/FightEffect.lean) |
| magazines, reloads, bursts, recoil and the error of the aim | `World.Rules.Fight.Weapon`, `World.Rules.Fight.arms` | [World.Rules.FightArms](../Gamelib/World/Rules/FightArms.lean) |
| bullets, arrows, grenades, beams, auras and mines | `World.Rules.Fight.Shot`, `World.Rules.Fight.shots` | [World.Rules.FightShots](../Gamelib/World/Rules/FightShots.lean) |
| what an enemy sees, hears and remembers | `World.Rules.Fight.Senses`, `World.Rules.Fight.senses` | [World.Rules.FightSense](../Gamelib/World/Rules/FightSense.lean) |
| computer fighters and turrets that give the orders of a person | `World.Rules.Fight.Pilot`, `World.Rules.Fight.fighters`, `World.Rules.Fight.sentries` | [World.Rules.FightMind](../Gamelib/World/Rules/FightMind.lean) |
| waves of enemies, what they drop and who comes back | `World.Rules.Fight.waves`, `World.Rules.Fight.spoils`, `World.Rules.Fight.comebacks` | [World.Rules.FightWaves](../Gamelib/World/Rules/FightWaves.lean) |
| zones to hold, loads to bring, prizes to carry home and a ring that closes | `World.Rules.Fight.capture`, `World.Rules.Fight.escort`, `World.Rules.Fight.deliver`, `World.Rules.Fight.closing` | [World.Rules.FightGoal](../Gamelib/World/Rules/FightGoal.lean) |
| towers that close the last way, and the place that covers the most of the way | `World.Rules.Fight.passages`, `World.Rules.Fight.covered`, `World.Rules.Fight.spots` | [World.Rules.FightPaths](../Gamelib/World/Rules/FightPaths.lean) |
| a way around walls, over stairs and bridges, and up to a ledge | `World.Rules.Fight.Legs.way` | [World.Rules.FightWay](../Gamelib/World/Rules/FightWay.lean) |
| gear, upgrades, auras and health that comes back | `World.Rules.Fight.perks`, `World.Rules.Fight.upgrades`, `World.Rules.Fight.auras`, `World.Rules.Fight.regrow` | [World.Rules.FightGear](../Gamelib/World/Rules/FightGear.lean) |
| items with random parts | `World.Rules.Fight.Relic`, `World.Rules.Fight.relics` | [World.Rules.FightRelics](../Gamelib/World/Rules/FightRelics.lean) |
| bonuses of a mixed army, units that join, a shop with a common stock and a player who builds up a side | `World.Rules.Fight.families`, `World.Rules.Fight.unions`, `World.Rules.Fight.stalls`, `World.Rules.Fight.marshals` | [World.Rules.FightArmy](../Gamelib/World/Rules/FightArmy.lean) |
| bodies that crouch, slide or lie on the floor until a friend helps | `World.Rules.Fight.stances`, `World.Rules.Fight.downs` | [World.Rules.FightBody](../Gamelib/World/Rules/FightBody.lean) |
| grabs and throws | `World.Rules.Fight.grabs` | [World.Rules.FightGrab](../Gamelib/World/Rules/FightGrab.lean) |
| points for varied fights | `World.Rules.Fight.Style`, `World.Rules.Fight.style` | [World.Rules.FightScore](../Gamelib/World/Rules/FightScore.lean) |
| birds, fish or crowds that move together | `World.Rules.Fight.Flock`, `World.Rules.Fight.flocks` | [World.Rules.FightFlock](../Gamelib/World/Rules/FightFlock.lean) |
| a group against an enemy that warns before its moves | `World.Rules.People.omens`, `World.Rules.People.partners` | [World.Rules.PeopleRaid](../Gamelib/World/Rules/PeopleRaid.lean) |

#### Cards and chance

| I want to check … | Use | Module |
|---|---|---|
| the odds of an opening hand, also after a mulligan | `Deck.probabilityAt`, `Deck.openingChance` | [Core.Deck](../Gamelib/Core/Deck.lean) |
| loot tables and drop rates | `Distribution`, `Distribution.auditRates`, `Distribution.probability` | [Core.Distribution](../Gamelib/Core/Distribution.lean) |
| pity counters and guaranteed drops after bad luck | `FirstHit.guarantee`, `FirstHit.expectedAttempts`, `FirstHit.probabilityWithin` | [Core.FirstHit](../Gamelib/Core/FirstHit.lean) |
| the worst price of a drawn card, and rewards that only money reaches | `Lab.Banner.worst`, `Lab.paywalled` | [Verification.Balance.Timed](../Gamelib/Verification/Balance/Timed.lean) |
| skills and cards as data: costs, targets, answers in a chain and choices in the middle | `World.Rules.Turns.Skill`, `World.Rules.Turns.skills` | [World.Rules.TurnsSkill](../Gamelib/World/Rules/TurnsSkill.lean) |
| poison, stances, traits, traps and stats by level | `World.Rules.Turns.states`, `World.Rules.Turns.reactions`, `World.Rules.Turns.growth` | [World.Rules.TurnsState](../Gamelib/World/Rules/TurnsState.lean) |
| unknown names, cards that nobody can play, reactions without an end and the limits of a deck | `World.Rules.Turns.Content.faults`, `World.Rules.Turns.Content.unusable`, `World.Rules.Turns.Content.loops`, `World.Rules.Turns.deckFaults` | [World.Rules.TurnsCheck](../Gamelib/World/Rules/TurnsCheck.lean) |
| decks against each other, a match with a side deck, the chance of a first hand | `World.Rules.Turns.Bout.table`, `World.Rules.Turns.Kit.series`, `World.Rules.Turns.opening` | [World.Rules.TurnsLab](../Gamelib/World/Rules/TurnsLab.lean) |
| the text on a card that says what the card does | `World.Rules.Turns.Skill.write`, `World.Rules.Turns.Skill.unwritten` | [World.Rules.TurnsWrite](../Gamelib/World/Rules/TurnsWrite.lean) |
| computer players for games in turns, and enemies with a fixed pattern | `World.Rules.Turns.minds`, `World.Rules.Turns.patterns` | [World.Rules.TurnsMind](../Gamelib/World/Rules/TurnsMind.lean) |
| who acts when: one after the other, around the table, by speed, with answers, with a clock or all at once | `World.Rules.Turns.turns`, `World.Rules.Turns.scene` | [World.Rules.Turns](../Gamelib/World/Rules/Turns.lean) |

#### Sports and secret roles

| I want to check … | Use | Module |
|---|---|---|
| votes, secret roles, acts at night and players who suspect | `World.Rules.People.votes`, `World.Rules.People.roles`, `World.Rules.People.nights`, `World.Rules.People.suspicions` | [World.Rules.PeopleVotes](../Gamelib/World/Rules/PeopleVotes.lean) |
| which secret roles are still possible, and who claims a hidden card | `World.Rules.People.casts`, `World.Rules.People.chanceOf`, `World.Rules.People.deductions`, `World.Rules.People.bluffers` | [World.Rules.PeopleBluff](../Gamelib/World/Rules/PeopleBluff.lean) |
| a game with secret roles as data that a language model can play | `World.Rules.People.Table.Party`, `World.Rules.People.Table.Party.issues` | [World.Rules.PeopleTable](../Gamelib/World/Rules/PeopleTable.lean) |
| the laws of a sport or of a new contest as data, and mistakes in them | `World.Rules.Contest.Table`, `World.Rules.Contest.Table.issues` | [World.Rules.ContestTable](../Gamelib/World/Rules/ContestTable.lean) |
| ready laws for football, basketball, volleyball, tennis, golf and baseball | `World.Rules.Contest.football`, `World.Rules.Contest.hoops`, `World.Rules.Contest.volley`, `World.Rules.Contest.court`, `World.Rules.Contest.links`, `World.Rules.Contest.diamond` | [World.Rules.ContestTables](../Gamelib/World/Rules/ContestTables.lean) |
| a judge that plays any contest: points, fouls, clocks, sets and winners | `World.Rules.Contest.judge` | [World.Rules.ContestJudge](../Gamelib/World/Rules/ContestJudge.lean) |
| the flight of a ball with drag and spin, strokes, hands and a dribble | `World.Rules.Contest.flight`, `World.Rules.Contest.shots`, `World.Rules.Contest.hands`, `World.Rules.Contest.dribble` | [World.Rules.ContestBall](../Gamelib/World/Rules/ContestBall.lean) |
| where a ball will land, and the stroke that reaches a place | `World.Rules.Contest.forecast`, `World.Rules.Contest.reachTo` | [World.Rules.ContestField](../Gamelib/World/Rules/ContestField.lean) |
| bounces, touches and runs around bases | `World.Rules.Contest.watch`, `World.Rules.Contest.course` | [World.Rules.ContestWatch](../Gamelib/World/Rules/ContestWatch.lean) |
| tactics, set plays and habits of a side as data | `World.Rules.Contest.Tactic`, `World.Rules.Contest.Play`, `World.Rules.Contest.Coach`, `World.Rules.Contest.Coach.issues` | [World.Rules.ContestPlan](../Gamelib/World/Rules/ContestPlan.lean) |
| computer players for any contest | `World.Rules.Contest.players` | [World.Rules.ContestMind](../Gamelib/World/Rules/ContestMind.lean) |
| a tactic that beats all others, and a player with only one trick | `World.Rules.Contest.grid`, `World.Rules.Contest.unanswered`, `World.Rules.Contest.Coach.tricks` | [World.Rules.ContestCheck](../Gamelib/World/Rules/ContestCheck.lean) |
| where the points come from, and strokes that nobody can reach | `World.Rules.Contest.tries`, `World.Rules.Contest.mix`, `World.Rules.Contest.reached` | [World.Rules.ContestCheck](../Gamelib/World/Rules/ContestCheck.lean) |
| a stroke by presses at the right moment | `World.Rules.Contest.gauge` | [World.Rules.ContestCue](../Gamelib/World/Rules/ContestCue.lean) |
| a contest on a ship, a turning deck or a planet | `World.Rules.Contest.upon` | [World.Rules.ContestGround](../Gamelib/World/Rules/ContestGround.lean) |
| leagues, cups, careers, comebacks and contests that are decided too early | `World.Rules.Contest.League`, `World.Rules.Contest.League.season`, `World.Rules.Contest.League.career`, `World.Rules.Contest.story` | [World.Rules.ContestSeason](../Gamelib/World/Rules/ContestSeason.lean) |

#### Economy and production

| I want to check … | Use | Module |
|---|---|---|
| an endless money loop: buy, craft and sell for a profit | `System.profitable`, `System.opportunity` | [Verification.Balance.Cash](../Gamelib/Verification/Balance/Cash.lean) |
| no recipe loop makes items from nothing | `Exchange.audit` | [Verification.Production](../Gamelib/Verification/Production.lean) |
| the raw materials that an order needs, and the steps to make it | `Exchange.requiredFor`, `Exchange.plan` | [Verification.Production](../Gamelib/Verification/Production.lean) |
| how many machines of each kind a factory needs: exact recipe ratios, also with loops and by-products | `RecipeBook.runs?`, `RecipeBook.machinesFor?`, `RecipeBook.perfect` | [Simulation.RecipeBook](../Gamelib/Simulation/RecipeBook.lean) |
| any fixed machine without a player that jams or repeats: deadlock and steady rate | `Orbit.scan`, `Orbit.firstRepeat?`, `Orbit.after` | [Verification.Orbit](../Gamelib/Verification/Orbit.lean) |
| the value after many levels of growth (compound growth, not crops) | `Growth.value` | [Core.Growth](../Gamelib/Core/Growth.lean) |
| the reserve that a bad season needs | `Budget.required` | [Core.Budget](../Gamelib/Core/Budget.lean) |
| trades between people, shops, ships and guilds | `World.Rules.trade` | [World.Rules.Trade](../Gamelib/World/Rules/Trade.lean) |
| shops, markets with open orders, and auctions | `World.Rules.People.shops`, `World.Rules.People.markets`, `World.Rules.People.auctions`, `World.Rules.People.traders` | [World.Rules.PeopleMarket](../Gamelib/World/Rules/PeopleMarket.lean) |
| work, regular payments and things that one buys for ever | `World.Rules.People.tasks`, `World.Rules.People.dues`, `World.Rules.People.unlocks`, `World.Rules.People.workers` | [World.Rules.PeopleWork](../Gamelib/World/Rules/PeopleWork.lean) |
| loans, promises and the income after a round | `World.Rules.People.loans`, `World.Rules.People.promises`, `World.Rules.People.incomes` | [World.Rules.PeopleMoney](../Gamelib/World/Rules/PeopleMoney.lean) |
| recipes at a station, power for machines and belts | `World.Matter.craft`, `World.Matter.mains`, `World.Matter.convey` | [World.Rules.MatterCraft](../Gamelib/World/Rules/MatterCraft.lean) |
| the most that any team can make, and what holds a line back | `World.Matter.limitsOf`, `World.Matter.mostWithin`, `World.Matter.reliefOf` | [World.Rules.MatterAudit](../Gamelib/World/Rules/MatterAudit.lean) |
| the best split of the work, workers without use and points for a star | `World.Matter.bestSplit`, `World.Matter.useless`, `World.Matter.fitStars` | [World.Rules.MatterAudit](../Gamelib/World/Rules/MatterAudit.lean) |
| a seed that holds too little, the cost of a goal and goods from nothing | `World.Matter.Terrain.fair?`, `World.Matter.costOf`, `World.Matter.payback?` | [World.Rules.MatterAudit](../Gamelib/World/Rules/MatterAudit.lean) |
| machines, raw goods and power for a goal, without a run | `World.Matter.stationsFor?`, `World.Matter.billOf`, `World.Matter.haltsOf` | [World.Rules.MatterCounts](../Gamelib/World/Rules/MatterCounts.lean) |
| a bag with stacks, liters and kilograms | `World.Matter.Good`, `World.Matter.fits` | [World.Rules.MatterGoods](../Gamelib/World/Rules/MatterGoods.lean) |
| goods on the ground, stores and clothes | `World.Matter.piles`, `World.Matter.store`, `World.Matter.wear` | [World.Rules.MatterBag](../Gamelib/World/Rules/MatterBag.lean) |
| customers who wait, pay and leave | `World.Matter.wishes` | [World.Rules.MatterWishes](../Gamelib/World/Rules/MatterWishes.lean) |
| helpers who plan the work of a kitchen or a workshop | `World.Matter.helpers`, `World.Matter.plansOf` | [World.Rules.MatterHelp](../Gamelib/World/Rules/MatterHelp.lean) |
| plants and animals that need care and give a harvest | `World.Matter.Grower`, `World.Matter.grow` | [World.Rules.MatterGrow](../Gamelib/World/Rules/MatterGrow.lean) |
| a computer player that mines, makes tools, eats and hides at night | `World.Matter.Miner`, `World.Matter.miners` | [World.Rules.MatterMine](../Gamelib/World/Rules/MatterMine.lean) |
| goods that are missing for a goal, and the offers that lead to it | `World.Rules.People.missing`, `World.Rules.People.wayTo` | [World.Rules.PeopleOffers](../Gamelib/World/Rules/PeopleOffers.lean) |
| what an offer is worth, and draws by chance with a guarantee | `World.Rules.People.worthsOf`, `World.Rules.People.pulls`, `World.Rules.People.Pull.chanceBy` | [World.Rules.PeopleOffers](../Gamelib/World/Rules/PeopleOffers.lean) |
| prices, money and stocks over a long run | `World.Rules.People.courseOf`, `World.Rules.People.priceOf`, `World.Rules.People.growth?`, `World.Rules.People.priceFaults` | [World.Rules.PeopleCheck](../Gamelib/World/Rules/PeopleCheck.lean) |
| pick up, carry, throw and hand over things | `World.Matter.carry` | [World.Rules.MatterHands](../Gamelib/World/Rules/MatterHands.lean) |
| places for stacks in a bag | `World.Matter.places`, `World.Matter.settle` | [World.Rules.MatterPlaces](../Gamelib/World/Rules/MatterPlaces.lean) |

#### Story and time

| I want to check … | Use | Module |
|---|---|---|
| appointments that must not overlap or need a free person | `Agenda.optimize`, `Agenda.timetable` | [Time.AgendaPlan](../Gamelib/Time/AgendaPlan.lean) |
| a talk uses a fact that the player does not know yet | `Dialogue.Script.auditKnowledge`, `Dialogue.Script.conflict?` | [Verification.DialogueKnowledge](../Gamelib/Verification/DialogueKnowledge.lean) |
| the days on which an event or shop is open | `Window.ofYmd?`, `Window.activeYmd?` | [Time.Schedule.DateWindow](../Gamelib/Time/Schedule/DateWindow.lean) |
| something that repeats every few days or ticks | `Cycle.due`, `Cycle.count` | [Time.Schedule](../Gamelib/Time/Schedule.lean) |
| energy, lives or charges that return with time | `Recharge`, `Recharge.State.waitFor`, `Recharge.replay` | [Time.Recharge](../Gamelib/Time/Recharge.lean) |
| lap times, target times and ghosts | `TimeTrial.run`, `TimeTrial.finish` | [Time.TimeTrial](../Gamelib/Time/TimeTrial.lean) |
| seasons, weekdays, opening hours, weather and festivals: when something is possible, and days without a rule | `Almanac.When`, `Almanac.When.next?`, `Almanac.earliest` | [Time.Almanac](../Gamelib/Time/Almanac.lean) |
| days, seasons, weather and the plans of people for a day | `World.Rules.People.calendar`, `World.Rules.People.routines`, `World.Rules.People.fates` | [World.Rules.PeopleDays](../Gamelib/World/Rules/PeopleDays.lean) |
| hunger, rest, moods and illness | `World.Rules.People.lacks`, `World.Rules.People.moods`, `World.Rules.People.ills` | [World.Rules.PeopleNeeds](../Gamelib/World/Rules/PeopleNeeds.lean) |
| homes, guests, fame, patience, wear and rot | `World.Rules.People.homes`, `World.Rules.People.arrivals`, `World.Rules.People.fames`, `World.Rules.People.endures`, `World.Rules.People.rots` | [World.Rules.PeopleHomes](../Gamelib/World/Rules/PeopleHomes.lean) |
| groups with ranks, treaties, feelings, crowds and queues for a match | `World.Rules.People.groups`, `World.Rules.People.pacts`, `World.Rules.People.regards`, `World.Rules.People.crowd`, `World.Rules.People.queues` | [World.Rules.PeopleGroups](../Gamelib/World/Rules/PeopleGroups.lean) |
| who talks, who saw it and which rumors go around | `World.Rules.People.talk`, `World.Rules.People.witnesses`, `World.Rules.People.rumors`, `World.Rules.People.chatter` | [World.Rules.PeopleTalk](../Gamelib/World/Rules/PeopleTalk.lean) |
| what somebody knows and believes, in exact form | `World.Rules.People.knows?`, `World.Rules.People.believes?`, `World.Rules.People.source?` | [World.Rules.PeopleWords](../Gamelib/World/Rules/PeopleWords.lean) |
| statements that contradict each other | `World.Rules.People.stays`, `World.Rules.People.doubts`, `World.Rules.People.clashes` | [World.Rules.PeopleCase](../Gamelib/World/Rules/PeopleCase.lean) |
| what people copy from each other, and which group they want | `World.Rules.People.fashions`, `World.Rules.People.joiners`, `World.Rules.People.levels` | [World.Rules.PeopleHabits](../Gamelib/World/Rules/PeopleHabits.lean) |
| reports about others, a judge with little time and punishment | `World.Rules.People.justice`, `World.Rules.People.accusers` | [World.Rules.PeopleJustice](../Gamelib/World/Rules/PeopleJustice.lean) |
| a written scene of free talk, with secrets that must stay hidden | `World.Rules.People.Stage.Scene`, `World.Rules.People.Stage.Scene.issues`, `World.Rules.People.Stage.Scene.hidden` | [World.Rules.PeopleStage](../Gamelib/World/Rules/PeopleStage.lean) |
| what a language model can see and answer | `World.Rules.People.Letter.view`, `World.Rules.People.Letter.schema`, `World.Rules.People.Letter.read` | [World.Rules.PeopleLetter](../Gamelib/World/Rules/PeopleLetter.lean) |
| lines that come too often or never | `World.Rules.People.echoes`, `World.Rules.People.unsaid`, `World.Rules.People.lineFaults` | [World.Rules.PeopleCheck](../Gamelib/World/Rules/PeopleCheck.lean) |

#### Levels in meters

| I want to check … | Use | Module |
|---|---|---|
| the top of a jump under a low ceiling, and the speeds that land on a platform | `Motion.Jump.apex`, `Motion.Jump.clears`, `Motion.Jump.speeds?` | [Physics.Jump](../Gamelib/Physics/Jump.lean) |
| places out of reach or without a way back in a very large open world | `Continent.World.rounds`, `Continent.World.lost`, `Continent.World.traps` | [Space.Continent.Audit](../Gamelib/Space/Continent/Audit.lean) |
| empty walks, crowds of places and long detours in a very large open world | `Continent.World.quiet`, `Continent.World.empties`, `Continent.World.crowd`, `Continent.World.detours` | [Space.Continent.Audit](../Gamelib/Space/Continent/Audit.lean) |
| whether a traveller sees a landmark or the next goal | `Continent.World.landmarks`, `Continent.World.sights` | [Space.Continent.Sight](../Gamelib/Space/Continent/Sight.lean) |
| whether a very large world loads in time and fits into the memory | `Continent.World.stream`, `Continent.World.heap`, `Continent.World.loading` | [Space.Continent.Sight](../Gamelib/Space/Continent/Sight.lean) |
| in what time different players finish a very large world | `Continent.World.travel`, `Continent.World.worstGap` | [Space.Continent.Walk](../Gamelib/Space/Continent/Walk.lean) |
| houses from rooms, doors, windows and keys in one world; rooms where the plan and the solids differ | `World.Map.House`, `World.Map.House.issues`, `World.Map.House.reached`, `World.Map.House.differs` | [World.Map.House](../Gamelib/World/Map/House.lean) |
| secret rooms, and keys that lock a player out | `World.Map.House.secrets`, `World.Map.House.areaMap` | [World.Map.House](../Gamelib/World/Map/House.lean) |
| which places a body reaches on the ground, how long the ways are, and what nobody reaches | `World.Map.ground`, `World.Map.Ground.lengths`, `World.Map.Ground.missing` | [World.Map.Ground](../Gamelib/World/Map/Ground.lean) |
| which parts of a map see each other, and when two sides meet first | `World.Map.Ground.views`, `World.Map.Ground.contact?` | [World.Map.Ground](../Gamelib/World/Map/Ground.lean) |
| the fastest run to a goal with the real rules, and a way that no guard notices | `World.Map.Run`, `World.Map.Run.best?`, `World.Map.unseen` | [World.Map.Run](../Gamelib/World/Map/Run.lean) |
| which player or which power a goal needs | `World.Map.crewNeeds`, `World.Map.powerNeeds` | [World.Map.Run](../Gamelib/World/Map/Run.lean) |
| a proof that no input leads past a gap, a wall or a door | `World.Map.Obstacle.bars`, `World.Map.Guarded`, `World.Map.Guarded.never_escapes` | [World.Map.Limits](../Gamelib/World/Map/Limits.lean) |
| who leaves a round when, and waits how long | `World.Map.exits` | [World.Map.Review](../Gamelib/World/Map/Review.lean) |
| which weapon pays, and where defenders should stand | `World.Map.yields`, `World.Map.posts` | [World.Map.Review](../Gamelib/World/Map/Review.lean) |
| which towers to build for a budget | `World.Map.TowerMap.plans`, `World.Map.settle` | [World.Map.Review](../Gamelib/World/Map/Review.lean) |

#### Boards, cells and buildings

| I want to check … | Use | Module |
|---|---|---|
| the movement range on a board of square or hex cells, with cover, chokepoints and areas that are cut off | `Board.range`, `Board.chokepoints`, `Board.cutOff`, `Board.covered` | [Space.Board](../Gamelib/Space/Board.lean) |
| cells, cover and sight for a game on a board, read from solids in meters | `Board.Layout.ground` | [Space.Board.Solids](../Gamelib/Space/Board/Solids.lean) |
| the cells that a unit can reach if each kind of terrain has a price, on a grid of your own | `LeastPath.table`, `LeastPath.cheapest` | [Core.LeastPath](../Gamelib/Core/LeastPath.lean) |
| the shortest way between rooms or cells if all steps have the same price | `Network.route`, `Network.failedEdges` | [Space.Route](../Gamelib/Space/Route.lean) |
| the cheapest way to a goal if each action of the game has another price, such as time or danger | `System.cheapestBy`, `System.cheapest` | [Verification.CostRoute](../Gamelib/Verification/CostRoute.lean) |
| furniture, machines or buildings on a grid: overlap, free way to each piece, reach and one more layout | `Placement.Rules.issues`, `Placement.Rules.unreached`, `Placement.uncovered`, `Placement.Rules.arrange?` | [Space.Placement](../Gamelib/Space/Placement.lean) |
| the cells of a street or a wall that the player drags with the mouse | `Placement.trail` | [Space.Placement](../Gamelib/Space/Placement.lean) |
| random resource patches with a fair start: enough of each kind near the home | `Deposit.Land.make?`, `Deposit.Land.issues`, `Deposit.Land.failing` | [Space.Deposits](../Gamelib/Space/Deposits.lean) |
| more people or goods than a street or a door can hold, for routes that you give | `Network.failedEdges` | [Space.Route](../Gamelib/Space/Route.lean) |
| nations, towns, war and ruling families | `World.Rules.People.deeds`, `World.Rules.People.towns`, `World.Rules.People.wars`, `World.Rules.People.houses` | [World.Rules.PeopleStates](../Gamelib/World/Rules/PeopleStates.lean) |
| new towns, claims to land, heirs and the traits of a ruler | `World.Rules.People.foundings`, `World.Rules.People.claims`, `World.Rules.People.heirs`, `World.Rules.People.reigns` | [World.Rules.PeopleRealm](../Gamelib/World/Rules/PeopleRealm.lean) |
| armies that march, need supplies and fight as whole troops | `World.Rules.People.marches`, `World.Rules.People.supplies`, `World.Rules.People.battles` | [World.Rules.PeopleArmies](../Gamelib/World/Rules/PeopleArmies.lean) |
| a general who plans for all troops of a side | `World.Rules.People.marshals`, `World.Rules.People.force` | [World.Rules.PeoplePlans](../Gamelib/World/Rules/PeoplePlans.lean) |
| people, riders and armies on a large land | `World.Rules.People.Land.world`, `World.Rules.People.Land.tiles`, `World.Rules.People.Land.network` | [World.Rules.PeopleLand](../Gamelib/World/Rules/PeopleLand.lean) |
| blocks that somebody digs, places and breaks, and that fall without a hold | `World.Matter.dig`, `World.Matter.build`, `World.Matter.support` | [World.Rules.MatterBlocks](../Gamelib/World/Rules/MatterBlocks.lean) |
| sand, water, gas and fire in cells, with bodies in them | `World.Matter.Land`, `World.Matter.cells` | [World.Rules.MatterCells](../Gamelib/World/Rules/MatterCells.lean) |
| a land of cells from a seed | `World.Matter.Terrain`, `World.Matter.Terrain.make` | [World.Rules.MatterTerrain](../Gamelib/World/Rules/MatterTerrain.lean) |
| a puzzle of sand, water and fire: solutions, shortcuts, dead ends and how hard it is | `World.Matter.Riddle.explore`, `World.Matter.Riddle.shortcuts`, `World.Matter.Riddle.tries` | [World.Rules.MatterPuzzle](../Gamelib/World/Rules/MatterPuzzle.lean) |
| machines from parts: missions, spare parts and builders that improve by trial | `World.Matter.Mission.search`, `World.Matter.Mission.spare`, `World.Matter.Mission.steady`, `World.Matter.worthless` | [World.Rules.MatterBuild](../Gamelib/World/Rules/MatterBuild.lean) |
| plates, switches, keys, doors and wires | `World.Matter.plates`, `World.Matter.logic`, `World.Matter.doors` | [World.Rules.MatterLogic](../Gamelib/World/Rules/MatterLogic.lean) |
| hinges, ropes and chains between bodies | `World.Matter.Joint`, `World.Matter.joints` | [World.Rules.MatterJoints](../Gamelib/World/Rules/MatterJoints.lean) |
| nets, cloth and pipes | `World.Matter.rope`, `World.Matter.sheet`, `World.Matter.pipes` | [World.Rules.MatterRopes](../Gamelib/World/Rules/MatterRopes.lean) |
| how far a rope stretches, what hangs on it and whether a machine gains energy | `World.Matter.stretchOf`, `World.Matter.carriedBy`, `World.Matter.gainOf` | [World.Rules.MatterMeasure](../Gamelib/World/Rules/MatterMeasure.lean) |
| moves on squares or hexagons, also on the deck of a ship | `World.Rules.Turns.Cells`, `World.Rules.Turns.boards` | [World.Rules.TurnsBoard](../Gamelib/World/Rules/TurnsBoard.lean) |
| a closed game on a table in the world | `World.Rules.Turns.Closed`, `World.Rules.Turns.tables` | [World.Rules.TurnsTable](../Gamelib/World/Rules/TurnsTable.lean) |
| swaps, falling tiles, lines and full rows | `World.Rules.Turns.Tiles.Puzzle`, `World.Rules.Turns.Tiles.game` | [World.Rules.TurnsTiles](../Gamelib/World/Rules/TurnsTiles.lean) |
| a run over a map of rooms, and a player who plans the whole way | `World.Rules.Turns.rooms`, `World.Rules.Turns.guides` | [World.Rules.TurnsRoom](../Gamelib/World/Rules/TurnsRoom.lean) |
| sand, water, gas and fire in cells | `World.Matter.Law.make`, `World.Matter.Law.issues`, `World.Matter.flow` | [World.Rules.MatterFlow](../Gamelib/World/Rules/MatterFlow.lean) |
| a way through a land of blocks for somebody who digs | `World.Matter.Known.way?`, `World.Matter.Known.steps`, `World.Matter.Known.look` | [World.Rules.MatterWay](../Gamelib/World/Rules/MatterWay.lean) |
| creatures that come in the dark, animals that become friends, and sleep | `World.Matter.haunts`, `World.Matter.tame`, `World.Matter.sleeps` | [World.Rules.MatterWild](../Gamelib/World/Rules/MatterWild.lean) |
| rain, fire, warmth, breath and the light on a body | `World.Matter.light`, `World.Matter.wets`, `World.Matter.blaze`, `World.Matter.around` | [World.Rules.MatterSky](../Gamelib/World/Rules/MatterSky.lean) |
| the hour of the sun, and a beam over mirrors | `World.Matter.sunAt`, `World.Matter.beamOf` | [World.Rules.MatterLight](../Gamelib/World/Rules/MatterLight.lean) |

#### Roads and vehicles

| I want to check … | Use | Module |
|---|---|---|
| a road or race track: a closed loop, its length, corners and width | `Road.close?`, `Road.Lane.radius?`, `Road.Lane.total` | [Space.Road](../Gamelib/Space/Road.lean) |
| somebody who gets on a horse, a car, a ship or a gun and steers it | `World.Rules.ride`, `World.Rules.Vehicles.seats`, `World.Rules.Vehicles.engine` | [World.Rules.Ride](../Gamelib/World/Rules/Ride.lean) |
| bodies that swim, float or turn over, and the drag of the air | `World.Rules.fluid` | [World.Rules.Fluid](../Gamelib/World/Rules/Fluid.lean) |
| tires that slip, heat and wear, with gears and a clutch | `World.Rules.Vehicles.wheels`, `World.Rules.Vehicles.stopping`, `World.Rules.Vehicles.cornering` | [World.Rules.VehiclesWheels](../Gamelib/World/Rules/VehiclesWheels.lean) |
| wings, keels, sails, parachutes and the speed of a stall | `World.Rules.Vehicles.foils`, `World.Rules.Vehicles.stallSpeed`, `World.Rules.Vehicles.canvas` | [World.Rules.VehiclesFoils](../Gamelib/World/Rules/VehiclesFoils.lean) |
| propellers, rotors, jets and rockets with the weight of the fuel | `World.Rules.Vehicles.motors`, `World.Rules.Vehicles.weighs`, `World.Rules.Vehicles.jets` | [World.Rules.VehiclesMotors](../Gamelib/World/Rules/VehiclesMotors.lean) |
| top speed, brake way, turning circle and speeds under sail | `World.Rules.Vehicles.speedOf`, `World.Rules.Vehicles.stopOf`, `World.Rules.Vehicles.turnOf`, `World.Rules.Vehicles.polarOf` | [World.Rules.VehiclesBench](../Gamelib/World/Rules/VehiclesBench.lean) |
| gates, laps and races | `World.Rules.Vehicles.race`, `World.Rules.Vehicles.trialOf` | [World.Rules.VehiclesRace](../Gamelib/World/Rules/VehiclesRace.lean) |
| when to stop, for which tire and how much fuel | `World.Rules.Vehicles.Book.plan`, `World.Rules.Vehicles.Book.field`, `World.Rules.Vehicles.stops` | [World.Rules.VehiclesPlans](../Gamelib/World/Rules/VehiclesPlans.lean) |
| computer drivers and chasers | `World.Rules.Vehicles.racers`, `World.Rules.Vehicles.hunters` | [World.Rules.VehiclesDrivers](../Gamelib/World/Rules/VehiclesDrivers.lean) |
| autopilots for aircraft, helicopters, ships and sails | `World.Rules.Vehicles.fly`, `World.Rules.Vehicles.hover`, `World.Rules.Vehicles.helm` | [World.Rules.VehiclesPilots](../Gamelib/World/Rules/VehiclesPilots.lean) |
| whole flights by the computer, with traffic and other strips | `World.Rules.Vehicles.airmen`, `World.Rules.Vehicles.converging` | [World.Rules.VehiclesMissions](../Gamelib/World/Rules/VehiclesMissions.lean) |
| gauges that are wrong, and warnings | `World.Rules.Vehicles.gauges`, `World.Rules.Vehicles.warnings` | [World.Rules.VehiclesGauges](../Gamelib/World/Rules/VehiclesGauges.lean) |
| tricks, grinds, gaps and chains of points | `World.Rules.Vehicles.tricks`, `World.Rules.Vehicles.grinds`, `World.Rules.Vehicles.chains`, `World.Rules.Vehicles.gaps` | [World.Rules.VehiclesBoards](../Gamelib/World/Rules/VehiclesBoards.lean) |
| a computer rider who does tricks | `World.Rules.Vehicles.boarders`, `World.Rules.Vehicles.airTime` | [World.Rules.VehiclesRider](../Gamelib/World/Rules/VehiclesRider.lean) |
| crashes, loads and parts that break off | `World.Rules.Vehicles.impacts`, `World.Rules.Vehicles.strain`, `World.Rules.Vehicles.breakage` | [World.Rules.VehiclesDamage](../Gamelib/World/Rules/VehiclesDamage.lean) |
| holes, flooded rooms, ballast and deep water | `World.Rules.Vehicles.leaks`, `World.Rules.Vehicles.tanks`, `World.Rules.Vehicles.pressure` | [World.Rules.VehiclesHull](../Gamelib/World/Rules/VehiclesHull.lean) |
| sonar and radar | `World.Rules.Vehicles.sonar`, `World.Rules.Vehicles.loudness` | [World.Rules.VehiclesSense](../Gamelib/World/Rules/VehiclesSense.lean) |
| computer captains who search, hide, dive and fire | `World.Rules.Vehicles.captains`, `World.Rules.Vehicles.refuge` | [World.Rules.VehiclesCaptains](../Gamelib/World/Rules/VehiclesCaptains.lean) |
| the depth of the water and the fastest way around coasts and storms | `World.Rules.Vehicles.waterDepth`, `World.Rules.Vehicles.chartWay` | [World.Rules.VehiclesCharts](../Gamelib/World/Rules/VehiclesCharts.lean) |
| wind, waves, rain, tide, ice and stops in a pit | `World.Rules.Vehicles.weather`, `World.Rules.Vehicles.tide`, `World.Rules.Vehicles.icing`, `World.Rules.Vehicles.pits` | [World.Rules.VehiclesWeather](../Gamelib/World/Rules/VehiclesWeather.lean) |
| planets, orbits and the heat of a fall through the air | `World.Rules.Vehicles.planets`, `World.Rules.Vehicles.orbit`, `World.Rules.Vehicles.reentry` | [World.Rules.VehiclesSpace](../Gamelib/World/Rules/VehiclesSpace.lean) |
| a flight to an orbit, and a ship that docks at the right angle | `World.Rules.Vehicles.astro`, `World.Rules.Vehicles.ports` | [World.Rules.VehiclesAstro](../Gamelib/World/Rules/VehiclesAstro.lean) |
| the best days and tours between planets | `World.Rules.Vehicles.windows`, `World.Rules.Vehicles.bestVoyage`, `World.Rules.Vehicles.bestTour` | [World.Rules.VehiclesTours](../Gamelib/World/Rules/VehiclesTours.lean) |
| a ship that cannot come back with its fuel | `World.Rules.Vehicles.FuelChart.best`, `World.Rules.Vehicles.FuelChart.stranded` | [World.Rules.VehiclesFuel](../Gamelib/World/Rules/VehiclesFuel.lean) |
| a jump that lands on a lift or a ferry that goes back and forth | `Motion.Jump.MovingPlatform.shuttle` | [Physics.MovingPlatform](../Gamelib/Physics/MovingPlatform.lean) |
| a timed way past doors, plates and things that cross the way | `PhasePlan.route`, `PhasePlan.conflicts` | [Space.Passage](../Gamelib/Space/Passage.lean) |
| a time trial from a log with pauses | `TimeTrial.crossings` | [Time.TimeTrial.Step](../Gamelib/Time/TimeTrial/Step.lean) |

#### Camera

| I want to check … | Use | Module |
|---|---|---|
| subjects in the picture, their size on the screen and a crossed line | `Viewpoint.issues`, `Viewpoint.fills`, `Viewpoint.jumps` | [Space.Viewpoint](../Gamelib/Space/Viewpoint.lean) |
| a camera that keeps two or more targets in the frame | `CameraRig.frame`, `CameraRig.follow` | [Space.Framing](../Gamelib/Space/Framing.lean) |
| a camera behind a runner or a vehicle: the way ahead stays visible | `Viewpoint.Chase.along`, `Viewpoint.Chase.blind`, `Viewpoint.warning` | [Space.Viewpoint](../Gamelib/Space/Viewpoint.lean) |
| camera shake that hides the player or a target | `CameraShake.firstSettingIssue?` | [Space.CameraShake](../Gamelib/Space/CameraShake.lean) |
| the size of a thing in the picture at a zoom level | `CameraRig.Shot.projectBox` | [Space.Zoom.Projection](../Gamelib/Space/Zoom/Projection.lean) |
| a camera in the world: through the eyes, behind, from the side, from above or over a shoulder | `World.Show.Camera`, `World.Show.camera`, `World.Show.pictures` | [World.Show.Camera](../Gamelib/World/Show/Camera.lean) |
| a camera that makes people in a headset sick | `World.Show.scenes`, `World.Show.signs` | [World.Show.Comfort](../Gamelib/World/Show/Comfort.lean) |

#### Controls

| I want to check … | Use | Module |
|---|---|---|
| two actions of one moment need the same finger | `Grasp.clashes`, `Grasp.missing`, `Grasp.issues` | [Interaction.Grasp](../Gamelib/Interaction/Grasp.lean) |
| a guard against a press by accident, for example when a choice appears during a fight | `Timeline.debounce` | [Time.Schedule.Debounce](../Gamelib/Time/Schedule/Debounce.lean) |
| one press at the right moment: a swing meter, a quick-time event, a parry or a click with a normal error | `LaneChart.grade`, `LaneChart.wobble`, `LaneChart.Rig` | [Interaction.LaneChart](../Gamelib/Interaction/LaneChart.lean) |
| inputs with a direction path or a charge, and an input that gives a wrong move | `CommandInput.moves`, `CommandInput.mistaken` | [Interaction.CommandInput](../Gamelib/Interaction/CommandInput.lean) |
| the notes of a rhythm game: fingers, timing windows and difficulty | `LaneChart.plan?`, `LaneChart.grade`, `LaneChart.Chart.rate` | [Interaction.LaneChart](../Gamelib/Interaction/LaneChart.lean) |
| a hand that meets a wall or a guest | `BodyPlay.Room`, `BodyPlay.Room.clear` | [Interaction.BodyPlay](../Gamelib/Interaction/BodyPlay.lean) |
| an estimate of the discomfort of jumps, glides and turns in a headset | `BodyPlay.journey`, `BodyPlay.Unease` | [Interaction.BodyPlay.Travel](../Gamelib/Interaction/BodyPlay/Travel.lean) |
| a text or a thing too near, too small or too high for the eyes in a headset | `BodyPlay.Optics.issues` | [Interaction.BodyPlay.Travel](../Gamelib/Interaction/BodyPlay/Travel.lean) |
| which control gives which order, a missing key, two orders on one key, and new keys | `World.Show.Scheme`, `World.Show.missing`, `World.Show.Scheme.twice`, `World.Show.Scheme.remap` | [World.Show.Input](../Gamelib/World/Show/Input.lean) |
| the best time for a hold, a double tap or an early press of one player | `World.Show.scores`, `World.Show.advice` | [World.Show.Advice](../Gamelib/World/Show/Advice.lean) |
| hands that follow a tracked controller, get tired and reach only so far | `World.Show.limbs`, `World.Show.hand`, `World.Show.reachable` | [World.Show.Hands](../Gamelib/World/Show/Hands.lean) |
| calls at the right moment: press, strike, hold or duck with the music | `World.Show.Chart`, `World.Show.calls`, `World.Show.performs` | [World.Show.Tune](../Gamelib/World/Show/Tune.lean) |
| a chart that one body cannot play | `World.Show.written`, `World.Show.beyond`, `World.Show.suited`, `World.Show.tried` | [World.Show.Chart](../Gamelib/World/Show/Chart.lean) |
| a pause and a countdown | `World.Show.pauses`, `World.Show.clocks` | [World.Show.Clock](../Gamelib/World/Show/Clock.lean) |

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
| pages whose numbers come from the world, in each language and width | `World.Show.Leaf`, `World.Show.screens`, `World.Show.faults`, `World.Show.unshown` | [World.Show.Screen](../Gamelib/World/Show/Screen.lean) |
| numbers, times and chances as text that do not lie | `World.Show.Form`, `World.Show.Form.say` | [World.Show.Number](../Gamelib/World/Show/Number.lean) |
| texts in several languages, with forms for numbers | `World.Show.Texts`, `World.Show.Texts.issues`, `World.Show.Texts.say` | [World.Show.Text](../Gamelib/World/Show/Text.lean) |

#### Look and sound

| I want to check … | Use | Module |
|---|---|---|
| a talking portrait with parameters: holes, bends that go too far, hair, blinks and lips | `Puppet.Model.issues`, `Puppet.Blink`, `Puppet.Lips` | [Presentation.Puppet](../Gamelib/Presentation/Puppet.lean) |
| a figure with bones: feet that slide, hard joints, and strikes that agree with the rules | `Puppet.Motion.issues`, `Puppet.Attack.issues` | [Presentation.Puppet](../Gamelib/Presentation/Puppet.lean) |
| many sounds at the same time: which sound stops and which one stays | `VoicePool.Stealing.rule`, `VoicePool.Grouped.rule`, `VoicePool.Grouped.minimumFor` | [Time.VoiceStealing](../Gamelib/Time/Voices/Stealing.lean) |
| music that becomes quiet under a voice | `Duck.attenuation`, `Duck.firstUncovered` | [Time.Ducking](../Gamelib/Time/Ducking.lean) |
| a piece of music: bars, range, chords and the end of the loop | `Score.uneven`, `Score.within`, `Score.rough`, `Score.seam` | [Presentation.Score](../Gamelib/Presentation/Score.lean) |
| what the player hears, sees and feels for each event; an event without a cue; a hit without a warning | `World.Show.cues`, `World.Show.uncued`, `World.Show.unwarned` | [World.Show.Cue](../Gamelib/World/Show/Cue.lean) |
| time to read a caption, too many captions and sounds without one | `World.Show.hasty`, `World.Show.crowds`, `World.Show.silent` | [World.Show.Caption](../Gamelib/World/Show/Caption.lean) |
| which music plays and when it changes | `World.Show.music`, `World.Show.changes` | [World.Show.Music](../Gamelib/World/Show/Music.lean) |
| how loud a sound is, its side, walls and echoes | `World.Show.hear`, `World.Show.mix`, `World.Show.unheard` | [World.Show.Sound](../Gamelib/World/Show/Sound.lean) |
| how bright a place looks, smoke and sparks | `World.Show.lit`, `World.Show.Air.smoke`, `World.Show.sparks` | [World.Show.Light](../Gamelib/World/Show/Light.lean) |
| which clip a body plays, and feet that slide | `World.Show.figures`, `World.Show.slides` | [World.Show.Figure](../Gamelib/World/Show/Figure.lean) |
| a body of the world as a flat puppet | `World.Show.doll`, `World.Show.stands` | [World.Show.Doll](../Gamelib/World/Show/Doll.lean) |
| a hand that reaches a handle, and a foot on a step | `World.Show.bend`, `World.Show.chain`, `World.Show.plant` | [World.Show.Reach](../Gamelib/World/Show/Reach.lean) |
| all events of a run with their times, for views that change nothing | `World.reel`, `World.Show.happened` | [World.Show.Watch](../Gamelib/World/Show/Watch.lean) |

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
| a complete brief for any mix of genres | `DesignDoc.guardWorldBrief` | [Tactic.Brief.World.Guard](../Gamelib/Tactic/Brief/World/Guard.lean) |
| a word with a mistake, a word that no rule reads and a word that nobody writes | `DesignDoc.guardWorldWords` | [Tactic.Brief.World.Guard](../Gamelib/Tactic/Brief/World/Guard.lean) |
| which topics a game needs, and why | `DesignDoc.Brief.Ask`, `DesignDoc.Brief.Ask.choose` | [Tactic.Brief.World.Ask](../Gamelib/Tactic/Brief/World/Ask.lean) |
| the time and the falls of one beat, from attempts or from the runs of a world | `DesignDoc.Flow.measured`, `World.Check.Seen.measure` | [Tactic.Brief.Measure](../Gamelib/Tactic/Brief/Measure.lean) |

### Manual chapters

- [Build a game from rules](../manual/Guide/World.lean)
  - [Add fights](../manual/Guide/World/Fights.lean)
  - [Add vehicles](../manual/Guide/World/Vehicles.lean)
  - [Add things to use and build](../manual/Guide/World/Matter.lean)
  - [Add turns, skills and cards](../manual/Guide/World/Turns.lean)
  - [Add people, towns and nations](../manual/Guide/World/People.lean)
  - [Add contests and sports](../manual/Guide/World/Contests.lean)
  - [Build and test a map](../manual/Guide/World/Maps.lean)
  - [Add controls, sounds and screens](../manual/Guide/World/Show.lean)
  - [Check a game](../manual/Guide/World/Checks.lean)
- [Write a brief for a game](../manual/Guide/Briefs.lean)
- [Work on a brief](../manual/Guide/BriefTools.lean)
- [Choose an API by task](../manual/Guide/Tasks.lean)
- [Modeling game systems](../manual/Guide/Modeling.lean)
- [Platform jumps and moving surfaces](../manual/Guide/Platforming.lean)
- [Dashes, contact and clips](../manual/Guide/Motion.lean)
- [Planning routes and AI behavior](../manual/Guide/Planning.lean)
- [Search for plans and costs](../manual/Guide/Search.lean)
- [Traps, dead buttons and recovery](../manual/Guide/Traps.lean)
- [Keys, hints and rounds](../manual/Guide/Locks.lean)
- [Timetables, deadlines and resets](../manual/Guide/Timetables.lean)
- [Recharge and cooldowns](../manual/Guide/Recharge.lean)
- [Checking finite games](../manual/Guide/Finite.lean)
- [Random rewards and drop rates](../manual/Guide/Rewards.lean)
- [Repeated attempts and guarantees](../manual/Guide/Attempts.lean)
- [Cards and shuffled schedules](../manual/Guide/Decks.lean)
- [Economy and production](../manual/Guide/Economy.lean)
- [Simulate a game and test its balance](../manual/Guide/Balance.lean)
- [Verification guide](../manual/Guide/Verification.lean)
- [Traces and recordings](../manual/Guide/Recordings.lean)
- [Event cascades and predicted inputs](../manual/Guide/Network.lean)
- [Stories, clues and mysteries](../manual/Guide/Stories.lean)
- [Dialogue, localization and captions](../manual/Guide/Text.lean)
- [Keys, screens and input areas](../manual/Guide/Controls.lean)
- [Settings, focus and dialogs](../manual/Guide/Focus.lean)
- [Equipment and assets](../manual/Guide/Assets.lean)
- [Sound feedback and beats](../manual/Guide/Audio.lean)
- [Voices and channels](../manual/Guide/Voices.lean)
- [Volume, fades and music](../manual/Guide/Music.lean)
- [Loading and scene transitions](../manual/Guide/Transitions.lean)
- [Checking interacting systems](../manual/Guide/Systems.lean)

## Module index

[World](#world-modules) · [AI](#ai-modules) · [Core](#core-modules) · [Interaction](#interaction-modules) · [Logic](#logic-modules) · [Physics](#physics-modules) · [Presentation](#presentation-modules) · [Simulation](#simulation-modules) · [Space](#space-modules) · [Tactic](#tactic-modules) · [Time](#time-modules) · [Verification](#verification-modules)

Append the linked name to the section name. For example, under **Time modules**, import `Runs.Basic` as `Gamelib.Time.Runs.Basic`. For a row named after its section, use the section name once, as in `Gamelib.Tactic`.

### World modules

Start with `import Gamelib.World`. It loads the world, its laws and the first rules. Import each other rule by its module. The names of a subject are in a namespace of their own, for example `Gamelib.World.Rules.Fight`. Each module names the stats, orders and events that it reads.

#### The world and its laws

| Module | Features |
|---|---|
| [World](../Gamelib/World.lean) | Import the world, its laws and the first rules: walk, water, blows, riding and trade |
| [Basic](../Gamelib/World/Basic.lean) | One world for all kinds of games. It holds tables that every rule can read: things with their places, bodies, sides, meters, goods, ties and knowledge, the areas of water and air, and what happened in the last tick |
| [Laws](../Gamelib/World/Laws.lean) | Carry out the changes of all rules together. Hits empty meters, goods change hands, and forces move bodies |
| [Meet](../Gamelib/World/Meet.lean) | Where bodies meet, and what a ray meets. All shapes of `Blockout.Shape` work with each other |
| [Motion](../Gamelib/World/Motion.lean) | How bodies move in one tick. This is the only place that moves them |
| [Rule](../Gamelib/World/Rule.lean) | Put rules side by side. A rule reads the world and lists the changes that it wants |

#### First rules

| Module | Features |
|---|---|
| [Rules.Fluid](../Gamelib/World/Rules/Fluid.lean) | Water and air lift, slow down and carry every body, from a swimmer to a ship |
| [Rules.Ride](../Gamelib/World/Rules/Ride.lean) | Seats, orders of the person at the wheel, and engines for anything that somebody can get on |
| [Rules.Strike](../Gamelib/World/Rules/Strike.lean) | Attacks as data, with a windup, hits, a recovery and links to the next attack. A list of attacks is a graph of combos |
| [Rules.Trade](../Gamelib/World/Rules/Trade.lean) | Give, buy and sell between any two things that hold goods |
| [Rules.Walk](../Gamelib/World/Rules/Walk.lean) | Walk, jump and climb by orders |

#### Rules for fights

| Module | Features |
|---|---|
| [Rules.FightArms](../Gamelib/World/Rules/FightArms.lean) | Weapons: a magazine, a reload, bursts, pellets, an error of the aim that grows with each shot, a draw, and a recoil that really pushes |
| [Rules.FightArmy](../Gamelib/World/Rules/FightArmy.lean) | Armies: bonuses for a mixed army, units that join into a stronger one, a shop that draws from one common stock, and a computer player who builds up a side and sends its units |
| [Rules.FightBody](../Gamelib/World/Rules/FightBody.lean) | Low bodies, and bodies on the floor that a friend can help up |
| [Rules.FightCheck](../Gamelib/World/Rules/FightCheck.lean) | Checks for games with a fight. `World/Check` asks whether a game ends, stays open and uses its choices |
| [Rules.FightDanger](../Gamelib/World/Rules/FightDanger.lean) | Harm that is on its way, as the table `World.threats` tells it: how near does it come to a body that walks on, and in which direction should the body go? |
| [Rules.FightDodge](../Gamelib/World/Rules/FightDodge.lean) | Can a body get away unhurt? These searches play the real rules, so shots, blows, areas, guards and dodges of any rule count, and the body has its real speed, size and land |
| [Rules.FightEffect](../Gamelib/World/Rules/FightEffect.lean) | Effects with a time, as one rule for all games: a burn, a chill, a stun, a sleep, a curse, a blessing, a broken guard |
| [Rules.FightFlock](../Gamelib/World/Rules/FightFlock.lean) | Birds, fish and crowds that move together. Each one looks only at its neighbors and gives the order `go`, so the rules for walking, swimming or flying carry it |
| [Rules.FightFrames](../Gamelib/World/Rules/FightFrames.lean) | Measure fights with the real rules of a game: frame tables of attacks, a search for combos, and the payoff table of a guess |
| [Rules.FightGear](../Gamelib/World/Rules/FightGear.lean) | Lasting changes: gear, upgrades, auras, meters that fill again, and health from harm |
| [Rules.FightGoal](../Gamelib/World/Rules/FightGoal.lean) | What sides fight for: zones to hold, loads to bring along a way, prizes to take home, and a ring that gets smaller |
| [Rules.FightGrab](../Gamelib/World/Rules/FightGrab.lean) | Take somebody into the arms, carry and throw them |
| [Rules.FightGuard](../Gamelib/World/Rules/FightGuard.lean) | Three ways to meet an attack: a guard that is held, a parry with a short window, and a dodge with a safe time |
| [Rules.FightMind](../Gamelib/World/Rules/FightMind.lean) | Computer fighters and turrets that give the same orders as a person |
| [Rules.FightPaths](../Gamelib/World/Rules/FightPaths.lean) | Ways stay open. After somebody has built, this rule looks whether all places can still be reached |
| [Rules.FightRelics](../Gamelib/World/Rules/FightRelics.lean) | Items with random parts. Such an item is an ordinary good whose name holds the seed of its parts, for example `sword#1234` |
| [Rules.FightScore](../Gamelib/World/Rules/FightScore.lean) | A score for varied fights. Whoever has the meter `style` gets points for blows that land, for a parry and for a late dodge |
| [Rules.FightSense](../Gamelib/World/Rules/FightSense.lean) | What bodies see, hear and remember of each other |
| [Rules.FightShots](../Gamelib/World/Rules/FightShots.lean) | Everything that flies and harms: bullets, arrows, balls of fire, grenades, beams, auras, mines and burning floors |
| [Rules.FightTool](../Gamelib/World/Rules/FightTool.lean) | Small questions that several rules of a fight ask in the same way: how firm is a body, where is its weak place, and where was somebody seen |
| [Rules.FightWaves](../Gamelib/World/Rules/FightWaves.lean) | Waves, births and spoils: who comes, when, and what stays behind |
| [Rules.FightWay](../Gamelib/World/Rules/FightWay.lean) | A search for a way on the real solids of the world: around walls, over stairs, decks and bridges, up to a ledge by a jump, down a drop and through water |

#### Rules for vehicles

| Module | Features |
|---|---|
| [Rules.VehiclesAstro](../Gamelib/World/Rules/VehiclesAstro.lean) | An autopilot for spacecraft. It reads the place, the speed and the planet that pulls most, and it gives the orders `stick`, `gas` and `push` |
| [Rules.VehiclesBench](../Gamelib/World/Rules/VehiclesBench.lean) | Measures of a vehicle: its top speed, its brake way, its turning circle, its climb and its speeds under sail |
| [Rules.VehiclesBoards](../Gamelib/World/Rules/VehiclesBoards.lean) | Tricks with boards, bikes, skis, cars or the own body |
| [Rules.VehiclesCaptains](../Gamelib/World/Rules/VehiclesCaptains.lean) | Captains of ships and submarines. They give the same orders as a player: `go`, `depth`, `ping` and `fire` |
| [Rules.VehiclesCharts](../Gamelib/World/Rules/VehiclesCharts.lean) | Charts: the depth of the water, the height of the land below a line, and the fastest way around coasts, hills and storms |
| [Rules.VehiclesDamage](../Gamelib/World/Rules/VehiclesDamage.lean) | Crashes, loads and parts that break. Each thing can take part: a car, a wing, a door or a person |
| [Rules.VehiclesDrivers](../Gamelib/World/Rules/VehiclesDrivers.lean) | Computer drivers for anything that moves. They give the same orders as a player: `go` and `fire` |
| [Rules.VehiclesFoils](../Gamelib/World/Rules/VehiclesFoils.lean) | Plates in a flow: wings, tails, rudders, keels, diving planes, spoilers, parachutes and sails |
| [Rules.VehiclesFuel](../Gamelib/World/Rules/VehiclesFuel.lean) | A map of places for trips by ship, by aircraft or through space, with the cost of each way, tanks and pumps |
| [Rules.VehiclesGauges](../Gamelib/World/Rules/VehiclesGauges.lean) | Gauges that can be wrong, and warnings |
| [Rules.VehiclesHull](../Gamelib/World/Rules/VehiclesHull.lean) | Water inside a hull: holes, rooms with walls, hatches, pumps, ballast tanks and the pressure of deep water |
| [Rules.VehiclesMissions](../Gamelib/World/Rules/VehiclesMissions.lean) | Computer pilots for whole flights: take off, pass the gates of a course, keep clear of the hills, land, go around after a bad approach, and fly to another strip in need |
| [Rules.VehiclesMotors](../Gamelib/World/Rules/VehiclesMotors.lean) | Engines that push in any place: propellers in air and in water, rotors, jets and rockets, and the wheels and thrusters that turn a body |
| [Rules.VehiclesPilots](../Gamelib/World/Rules/VehiclesPilots.lean) | Autopilots. They turn the simple orders `go`, `land` and `depth` of a player or of a computer driver into the levers of a vehicle |
| [Rules.VehiclesPlans](../Gamelib/World/Rules/VehiclesPlans.lean) | Plans for the stops of a race: which tire, for how many laps, with how much fuel |
| [Rules.VehiclesRace](../Gamelib/World/Rules/VehiclesRace.lean) | Gates, laps and races for anything that moves: runners, cars, ships, riders on a slope or spacecraft |
| [Rules.VehiclesRider](../Gamelib/World/Rules/VehiclesRider.lean) | A computer rider for boards, bikes, skis and other bodies with tricks |
| [Rules.VehiclesSense](../Gamelib/World/Rules/VehiclesSense.lean) | Sonar and radar: who notices whom from far away, and how well they know the place |
| [Rules.VehiclesSpace](../Gamelib/World/Rules/VehiclesSpace.lean) | Planets that pull, orbits, the heat of a fall through the air, and the numbers of space travel |
| [Rules.VehiclesTools](../Gamelib/World/Rules/VehiclesTools.lean) | Tools for the rules of vehicles |
| [Rules.VehiclesTours](../Gamelib/World/Rules/VehiclesTours.lean) | Plans for trips through space: the best days for a start, trips with full turns on the way, and tours with passes by other planets |
| [Rules.VehiclesWeather](../Gamelib/World/Rules/VehiclesWeather.lean) | Weather that moves the air, makes waves, rains and freezes wings, and the tide |
| [Rules.VehiclesWheels](../Gamelib/World/Rules/VehiclesWheels.lean) | Wheels on springs with tires that slip, heat and wear |

#### Rules for goods, land and machines

| Module | Features |
|---|---|
| [Rules.MatterAudit](../Gamelib/World/Rules/MatterAudit.lean) | Questions of a designer about stations, teams and belts: what is the most that any team can make, which station holds the others back, how to split the work, which score deserves a star, where a belt can go, and whether a seed holds enough for the goal |
| [Rules.MatterBag](../Gamelib/World/Rules/MatterBag.lean) | Goods that lie about, bags that run over, stores, and goods that somebody wears |
| [Rules.MatterBlocks](../Gamelib/World/Rules/MatterBlocks.lean) | Blocks and walls that somebody can dig, place and break, and that fall if nothing carries them |
| [Rules.MatterBuild](../Gamelib/World/Rules/MatterBuild.lean) | Machines from parts on a grid, missions for them, and computer builders |
| [Rules.MatterCells](../Gamelib/World/Rules/MatterCells.lean) | Land, water, gas and fire of cells in the world: the steps of `flow`, heat and reactions, and the way from cells to bodies and back |
| [Rules.MatterCounts](../Gamelib/World/Rules/MatterCounts.lean) | Numbers about recipes, growers and machines without a run |
| [Rules.MatterCraft](../Gamelib/World/Rules/MatterCraft.lean) | Jobs that turn goods into other goods or into things, and the power for machines |
| [Rules.MatterFlow](../Gamelib/World/Rules/MatterFlow.lean) | Materials in cubic cells: sand falls, water finds its level, oil floats on it, gas rises, walls without a hold come down |
| [Rules.MatterGoods](../Gamelib/World/Rules/MatterGoods.lean) | What goods are: stacks, weight, room, food and clothes |
| [Rules.MatterGrow](../Gamelib/World/Rules/MatterGrow.lean) | Plants and animals that grow, need care, give a harvest again and again, and spread |
| [Rules.MatterHands](../Gamelib/World/Rules/MatterHands.lean) | Pick up things with the hands, carry them, put them down, throw them, lay them on a shelf and hand them over |
| [Rules.MatterHelp](../Gamelib/World/Rules/MatterHelp.lean) | A computer player for stations: it carries goods, starts jobs and works at them |
| [Rules.MatterJoints](../Gamelib/World/Rules/MatterJoints.lean) | Joints between bodies: machines from parts, ropes, chains, nets and cloth |
| [Rules.MatterLight](../Gamelib/World/Rules/MatterLight.lean) | How bright a place is, and the way of a beam over mirrors |
| [Rules.MatterLogic](../Gamelib/World/Rules/MatterLogic.lean) | Plates, switches, keys, doors and wires. A signal is the fact `on` of a thing, with the value `yes` or `no` |
| [Rules.MatterMeasure](../Gamelib/World/Rules/MatterMeasure.lean) | Measures of ropes, cloth and machines: how far they stretch, how many pieces are left, what hangs on a hook, and whether a run gains energy |
| [Rules.MatterMine](../Gamelib/World/Rules/MatterMine.lean) | A computer player that gets goods out of a land by itself: it digs, makes tools, puts stations down and crafts, until it has what it wants |
| [Rules.MatterPlaces](../Gamelib/World/Rules/MatterPlaces.lean) | The places of the stacks in a bag: a screen shows them, somebody moves stacks between them, and recipes with a pattern read them |
| [Rules.MatterPuzzle](../Gamelib/World/Rules/MatterPuzzle.lean) | A fast search through puzzles of cells: sand, water, ice, stones and fire |
| [Rules.MatterRopes](../Gamelib/World/Rules/MatterRopes.lean) | Ropes, nets and cloth of points, and pipes between tanks |
| [Rules.MatterSky](../Gamelib/World/Rules/MatterSky.lean) | Light, rain, fire and the air around a body. All results are meters and facts of the things, so plants, guards and players read the same light and the same warmth |
| [Rules.MatterTerrain](../Gamelib/World/Rules/MatterTerrain.lean) | Make the cells of a land from a seed: hills, layers, tunnels, hollows with a fluid, lumps of ore, plants on the ground and in caves, and a flat home in the middle |
| [Rules.MatterWay](../Gamelib/World/Rules/MatterWay.lean) | A way through a land of cells for somebody who digs: walking, steps, jumps, falls, tunnels, and stairs and bridges of own blocks |
| [Rules.MatterWild](../Gamelib/World/Rules/MatterWild.lean) | Creatures that come by themselves where it is dark or lonely, animals that become friends, and sleep |
| [Rules.MatterWishes](../Gamelib/World/Rules/MatterWishes.lean) | Customers and contracts: wishes that come one after the other, wait for a time, and pay when somebody brings the good |

#### Rules for people

| Module | Features |
|---|---|
| [Rules.PeopleArmies](../Gamelib/World/Rules/PeopleArmies.lean) | Armies, caravans and other groups that travel as one thing, roads, supply and battles between whole troops |
| [Rules.PeopleBase](../Gamelib/World/Rules/PeopleBase.lean) | Small tools for the rules about people: bills of goods, conditions, the time of day, groups, steps toward a place, and a search for phrases in words |
| [Rules.PeopleBluff](../Gamelib/World/Rules/PeopleBluff.lean) | Hidden roles and hidden cards: which ones are possible, and moves that somebody claims to be allowed to do |
| [Rules.PeopleCase](../Gamelib/World/Rules/PeopleCase.lean) | Evidence: where people were, statements that cannot both be true, and suspicion |
| [Rules.PeopleCheck](../Gamelib/World/Rules/PeopleCheck.lean) | Questions about runs with people: lines that come too often or never, prices and money over a long time, and groups without one of their roles |
| [Rules.PeopleDays](../Gamelib/World/Rules/PeopleDays.lean) | Days, seasons and weather, the plans of people for a day, what holds for some time, and what happens by chance |
| [Rules.PeopleGroups](../Gamelib/World/Rules/PeopleGroups.lean) | Groups with members and ranks, agreements between two, feelings that grow and fade, people who come and go, and queues that form matches |
| [Rules.PeopleHabits](../Gamelib/World/Rules/PeopleHabits.lean) | What people copy from each other, which group they want to be in, and steps of a relation |
| [Rules.PeopleHomes](../Gamelib/World/Rules/PeopleHomes.lean) | Homes, guests, fame, patience, things that break, and goods that rot |
| [Rules.PeopleJustice](../Gamelib/World/Rules/PeopleJustice.lean) | Reports about others, a judge with little time, and punishment |
| [Rules.PeopleLand](../Gamelib/World/Rules/PeopleLand.lean) | Put a large land of `Continent` into the world, so that people, riders and armies walk on it |
| [Rules.PeopleLetter](../Gamelib/World/Rules/PeopleLetter.lean) | Words for a program that asks a language model: what one speaker knows as JSON, the shape of an answer, and the way from an answer to an order |
| [Rules.PeopleMarket](../Gamelib/World/Rules/PeopleMarket.lean) | Shops, markets with open orders, and auctions |
| [Rules.PeopleMoney](../Gamelib/World/Rules/PeopleMoney.lean) | Money and trust over time: loans, promises, and the income of a side after each round |
| [Rules.PeopleNeeds](../Gamelib/World/Rules/PeopleNeeds.lean) | What people, animals and crews need, how they feel, and illness |
| [Rules.PeopleOffers](../Gamelib/World/Rules/PeopleOffers.lean) | What is missing for a goal, what an offer is worth, and draws by chance with a guarantee |
| [Rules.PeoplePlans](../Gamelib/World/Rules/PeoplePlans.lean) | Computer generals who plan for all troops of a side together |
| [Rules.PeopleRaid](../Gamelib/World/Rules/PeopleRaid.lean) | Battles of a group against strong enemies: moves that the enemy warns of, and computer players who leave bad ground, share a hit, heal, protect, take an enemy over and stop a move |
| [Rules.PeopleRealm](../Gamelib/World/Rules/PeopleRealm.lean) | New towns, claims to land, heirs, and the traits of a ruler |
| [Rules.PeopleStage](../Gamelib/World/Rules/PeopleStage.lean) | A written scene in which two or more people talk, as data that a file can hold |
| [Rules.PeopleStates](../Gamelib/World/Rules/PeopleStates.lean) | Nations, towns, land, war and ruling families |
| [Rules.PeopleTable](../Gamelib/World/Rules/PeopleTable.lean) | A table with secret roles as data that a file can hold: night, talk and vote, again and again, until a team wins |
| [Rules.PeopleTalk](../Gamelib/World/Rules/PeopleTalk.lean) | Talk, knowledge and rumors. The free text can come from a person or from a language model outside |
| [Rules.PeopleVotes](../Gamelib/World/Rules/PeopleVotes.lean) | Votes, secret roles and secret acts, and computer players who suspect and vote |
| [Rules.PeopleWords](../Gamelib/World/Rules/PeopleWords.lean) | What somebody says, knows and believes, in an exact form that other rules read |
| [Rules.PeopleWork](../Gamelib/World/Rules/PeopleWork.lean) | Work and use of places, regular payments, and things that one can buy for ever, such as a technology |

#### Rules for turns and cards

| Module | Features |
|---|---|
| [Rules.Turns](../Gamelib/World/Rules/Turns.lean) | Turns inside a world that runs on. A turn scene is a thing without a body |
| [Rules.TurnsBoard](../Gamelib/World/Rules/TurnsBoard.lean) | Cells on any land. A board is a thing with the stat `cell`, the width of a cell in meters, and the stats `columns` and `rows` |
| [Rules.TurnsCheck](../Gamelib/World/Rules/TurnsCheck.lean) | Checks of skills, states, reactions and cards as data, without a run of the game |
| [Rules.TurnsLab](../Gamelib/World/Rules/TurnsLab.lean) | Questions about whole decks. This module holds no rule |
| [Rules.TurnsMind](../Gamelib/World/Rules/TurnsMind.lean) | Strong computer players for everything that happens in turns |
| [Rules.TurnsRoom](../Gamelib/World/Rules/TurnsRoom.lean) | Ways over a map of rooms: the floors of a run, the systems of a star map, or the towns of a land |
| [Rules.TurnsSkill](../Gamelib/World/Rules/TurnsSkill.lean) | Skills as data. An order with the name of a skill as its verb uses it: a person strikes, a ship fires, a player plays a card, and a guild hires |
| [Rules.TurnsState](../Gamelib/World/Rules/TurnsState.lean) | States and reactions as data: poison, a stance, a form, a stage of attack, a passive trait, a trap on the table or a ready shot |
| [Rules.TurnsTable](../Gamelib/World/Rules/TurnsTable.lean) | A closed game inside the world: chess on the deck of a ship, a bet between two guilds, or a puzzle on a wall |
| [Rules.TurnsText](../Gamelib/World/Rules/TurnsText.lean) | The language of skills, cards, states and reactions |
| [Rules.TurnsTiles](../Gamelib/World/Rules/TurnsTiles.lean) | Puzzles of tiles as a closed game for `tables`: swap two neighbors, tap a group, draw a line, drop tiles into a column, or lay whole shapes |
| [Rules.TurnsWrite](../Gamelib/World/Rules/TurnsWrite.lean) | The text of a skill, a state or a reaction in words, written from its data |

#### Rules for contests

| Module | Features |
|---|---|
| [Rules.ContestBall](../Gamelib/World/Rules/ContestBall.lean) | Balls and the bodies that play them. The laws of the world move, bounce and roll a ball |
| [Rules.ContestCheck](../Gamelib/World/Rules/ContestCheck.lean) | Questions of a design about a contest, answered from real runs: which tactic beats which, whether one trick wins against everybody, where the points come from, and which strokes nobody can reach |
| [Rules.ContestCue](../Gamelib/World/Rules/ContestCue.lean) | A stroke by three presses. `gauge` turns them into the power and the error of a stroke, and gives the order of any other rule |
| [Rules.ContestField](../Gamelib/World/Rules/ContestField.lean) | Pure tools for contests with a ball: named zones, the way of a ball through the air, over the ground and off walls, and the throw that brings it to a place |
| [Rules.ContestGround](../Gamelib/World/Rules/ContestGround.lean) | Play on ground that moves, turns, or lies on the side of a planet |
| [Rules.ContestJudge](../Gamelib/World/Rules/ContestJudge.lean) | The judge of a contest. It reads the events of the world, decides by a `Table`, and writes the score into the world |
| [Rules.ContestMind](../Gamelib/World/Rules/ContestMind.lean) | Computer players for any contest of `ContestTable` |
| [Rules.ContestPlan](../Gamelib/World/Rules/ContestPlan.lean) | What a computer player of a contest wants and how a side plays, all as data, and the pure tools that find a pass or a shot |
| [Rules.ContestSeason](../Gamelib/World/Rules/ContestSeason.lean) | Seasons, leagues, cups and careers over the results of any contest |
| [Rules.ContestSense](../Gamelib/World/Rules/ContestSense.lean) | What the computer players of a contest see, remember and tell each other |
| [Rules.ContestTable](../Gamelib/World/Rules/ContestTable.lean) | The laws of a contest as data. A `Table` tells what a judge does when something happens in the world: a ball comes into a goal, bounces twice, leaves the field, a runner comes home, a blow lands, or time is over |
| [Rules.ContestTables](../Gamelib/World/Rules/ContestTables.lean) | Ready tables for known contests. Each one is only data, and a caller can change any field |
| [Rules.ContestWatch](../Gamelib/World/Rules/ContestWatch.lean) | The eyes of a referee. `watch` tells as events what happens to balls and runners, and `course` leads runners through places in an order |

#### Maps

| Module | Features |
|---|---|
| [Map.Ground](../Gamelib/World/Map/Ground.lean) | The ground of a world as a net of places in meters: where somebody can go, how long the ways are, which places see each other, when two sides meet first, and how large a clue is on the screen |
| [Map.House](../Gamelib/World/Map/House.lean) | Build houses, dungeons and towns from rooms and openings with real sizes |
| [Map.Limits](../Gamelib/World/Map/Limits.lean) | Prove that no input leads past an obstacle, such as a gap, a wall or a locked door |
| [Map.Review](../Gamelib/World/Map/Review.lean) | Questions of a designer about the fights on a map: who leaves when and waits how long, which weapon pays, where the defenders should stand, and which towers to build for a budget |
| [Map.Run](../Gamelib/World/Map/Run.lean) | Runs through a map with the real rules: whether somebody can get from the start to a goal, how fast, whether unseen, and who of a crew is needed for it |

#### Checks of a game

| Module | Features |
|---|---|
| [Check.Game](../Gamelib/World/Check/Game.lean) | A game for the checks: any list of rules, a start for each seed, and an end |
| [Check.Habits](../Gamelib/World/Check/Habits.lean) | What the players of some runs do with the choices of a game: which cards, attacks or recipes nobody takes, which one takes the place of all others, chains that do not end, seats that wait, and goods that flood the world |
| [Check.Pace](../Gamelib/World/Check/Pace.lean) | Read the pace of a session from its events, and compare choices with many games |
| [Check.Reach](../Gamelib/World/Check/Reach.lean) | Can the goal be reached, can somebody get stuck, and can somebody make goods without end? |
| [Check.Seen](../Gamelib/World/Check/Seen.lean) | Watch real runs and report what is wrong or never used, for any rules and any world |
| [Check.Views](../Gamelib/World/Check/Views.lean) | Does the player get what the world gives? |

#### Screen, sound and controls

| Module | Features |
|---|---|
| [Show.Advice](../Gamelib/World/Show/Advice.lean) | Find the best value of a setting from recordings of a player: how long a hold is, how near two taps are, how far a stick must go, how long an early press lives |
| [Show.Camera](../Gamelib/World/Show/Camera.lean) | Cameras that look at the world: through the eyes, behind a body, from the side, from above, from fixed places, at all fighters together, and over the shoulder in a talk |
| [Show.Caption](../Gamelib/World/Show/Caption.lean) | Checks for captions. A caption is a cue on the channel `caption` whose asset is a key of the texts |
| [Show.Chart](../Gamelib/World/Show/Chart.lean) | Write charts of calls with the beats of a song, and check them for one body |
| [Show.Clock](../Gamelib/World/Show/Clock.lean) | Two clocks: the time of the players, which never stops, and the time of the game, which stops in a pause |
| [Show.Comfort](../Gamelib/World/Show/Comfort.lean) | The discomfort of a player with a headset, from the camera movement of a recorded run |
| [Show.Cue](../Gamelib/World/Show/Cue.lean) | One table says what the player hears, sees and feels when something happens: sounds, effects, movements of the camera, vibration, captions, animations and changes of the screen |
| [Show.Doll](../Gamelib/World/Show/Doll.lean) | Draw the bodies of the world as flat puppets |
| [Show.Figure](../Gamelib/World/Show/Figure.lean) | Which animation each body shows, read from the body itself: its support, its speed, its orders and what happened to it |
| [Show.Hands](../Gamelib/World/Show/Hands.lean) | Hands and a head that move like those of a person: with a greatest speed, a greatest change of the speed and an arm of a certain length, and an arm that gets tired |
| [Show.Input](../Gamelib/World/Show/Input.lean) | What a player does with a device becomes orders for the body that the player controls |
| [Show.Light](../Gamelib/World/Show/Light.lean) | Light, smoke and sparks for the picture. Lamps, the sun, walls, fires and fans are the things and areas of the world, so a lamp on a cart moves with the cart, a door throws a shadow, and smoke fills a hall below its roof and leaves through a window |
| [Show.Music](../Gamelib/World/Show/Music.lean) | Music that follows the game: which tune plays, when it may change, how the two fade, and which layers sound |
| [Show.Number](../Gamelib/World/Show/Number.lean) | Numbers as text for a screen: whole, in groups, short for idle games, as a clock and as a chance |
| [Show.Reach](../Gamelib/World/Show/Reach.lean) | Bones that reach a place: an arm or a leg with one bend, a longer chain such as a tail, and a foot that stands on the ground |
| [Show.Screen](../Gamelib/World/Show/Screen.lean) | One model of screens for every game: pages with texts, bars, lists and buttons whose values come from the tables of the world |
| [Show.Sound](../Gamelib/World/Show/Sound.lean) | What an ear hears of a source in the world: the loudness after distance, walls and water, the side it comes from, the delay, the change of the pitch by speed, the way around a corner, the echo from a wall and how long a room rings |
| [Show.Text](../Gamelib/World/Show/Text.lean) | The texts of a game in several languages. A text has a key and slots such as `{name}`, and each language has its own order of words |
| [Show.Tune](../Gamelib/World/Show/Tune.lean) | Do the right thing at the right time: press with the music, strike with a hand on the beat, hold, duck, and keep a mark on something that moves |
| [Show.Watch](../Gamelib/World/Show/Watch.lean) | Views that read a run and change nothing, and the state of a body as a condition for cues, clips and music |

### AI modules

| Module | Features |
|---|---|
| [Belief](../Gamelib/AI/Belief.lean) | Combine teammates’ observations, predict hidden moves and choose a joint plan that handles all listed rival replies |
| [TeamLearning](../Gamelib/AI/TeamLearning.lean) | Update a shared belief from noisy reports, optimize legal joint plans and learn from observed team rewards |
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
| [FirstHit.Completion](../Gamelib/Core/FirstHit/Completion.lean) | Independent reward schedules, completion costs and minimum budgets |
| [Modifier.Conditional](../Gamelib/Core/Modifier/Conditional.lean) | Stat-dependent choices, transition tests and minimum reachable targets |
| [Deck](../Gamelib/Core/Deck.lean) | Import hand probabilities, ordered draw replay and indexed encoding |
| [Deck.Encoding](../Gamelib/Core/Deck/Encoding.lean) | Encode requested cards as tickets, choose the first remaining copy and state when a request fails |
| [Deck.Groups](../Gamelib/Core/Deck/Groups.lean) | Exact chances for hands with several kinds of cards at once, also after a replacement of cards and more draws |
| [Deck.Index](../Gamelib/Core/Deck/Index.lean) | Draw by remaining position, search partitioned decks and retain earlier versions |
| [Deck.Probability](../Gamelib/Core/Deck/Probability.lean) | Exact match counts and probabilities for uniform hands without replacement |
| [Deck.Replay](../Gamelib/Core/Deck/Replay.lean) | Replay logs with automatic indexing, and report the first invalid ticket. [Exchange cards](../manual/Guide/Decks.lean) with `Deck.redraw?`. Supply equal numbers of valid tickets for the shrinking hand and reserve. Draw replacements before returning cards. |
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
| [Pareto.Basic](../Gamelib/Core/Pareto/Basic.lean) | Keep the choices that no other choice beats in every measure, in input order |
| [Pareto.Pairs](../Gamelib/Core/Pareto/Pairs.lean) | Indexed selection of incomparable pairs with input order and tie guarantees |
| [Grouping](../Gamelib/Core/Grouping.lean) | Duplicate removal, ordered groups, conflicting values and prepared lookups |
| [Grouping.Completion](../Gamelib/Core/Grouping/Completion.lean) | Use `missingDistinct required seen` to list missing IDs once in first requirement order. Use `completedAll required seen` when the required list must contain at least one ID. Use [`completedCatalog? total required seen`](../manual/Guide/Transitions.lean) when the catalog can hide IDs. A zero total or a different distinct count gives `none`. Check catalog membership separately. Use `completionRatio? required seen` for the exact fraction of distinct required IDs found. An empty requirement list gives `none`. The module imports `Gamelib.Core.Ramp` for the fraction. |
| [Grouping.ConflictSpec](../Gamelib/Core/Grouping/ConflictSpec.lean) | Characterize the first disagreement by its consistent prefix and prove that appending rows preserves the reported pair |
| [Grouping.Conflicts](../Gamelib/Core/Grouping/Conflicts.lean) | Check consistency per key or list every pair of positions with conflicting values |
| [Grouping.Distinct](../Gamelib/Core/Grouping/Distinct.lean) | Use `allDistinct` for uniqueness or `firstDuplicate?` for the first repeated value and its zero-based position. Keep the [first row per key](../manual/Guide/Transitions.lean) or the first occurrence of each value. Use `takeDistinctBy key limit rows` to stop after the first `limit` distinct keys. Zero skips all rows. Use `distinctFirstBy_cons` to remove later rows with the first key. Use `eraseDups_flatMap` to skip repeated inputs before expanding and deduplicating outputs. Use `countDistinct` to count different IDs without building a list of them. |
| [Grouping.FirstConflict](../Gamelib/Core/Grouping/FirstConflict.lean) | [Find the first disagreement](../manual/Guide/Text.lean) in one pass with a hash map |
| [Grouping.Hashed](../Gamelib/Core/Grouping/Hashed.lean) | Sum amounts, count rows or count distinct values per key. Keep duplicate values in input order with `groupValuesByKey`. |
| [Grouping.Lookup](../Gamelib/Core/Grouping/Lookup.lean) | Read the values of a key with `valuesFor`. Use `lookupUnique?` or `lookupExclusive?` when one row must match. Use `uniqueBest?` or `agreedBest?` for the sole best row or value. |
| [Grouping.Memo](../Gamelib/Core/Grouping/Memo.lean) | [Index the first row per key](../manual/Guide/Text.lean) or cache computations that agree on equal keys. Prepare a lookup using decidable equality, evaluate unlisted inputs directly and query any prepared lookup with `Memoized.runMany` |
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
| [Modifier](../Gamelib/Core/Modifier.lean) | Ordered stat changes, state-dependent choices, shared budgets and attainable extremes |
| [Needed](../Gamelib/Core/Needed.lean) | Find all smallest sets of clues, keys, skills or parts that suffice for a goal, the things that each way needs and the things that no way needs. Prove that no smallest set is missing |
| [Modifier.Basic](../Gamelib/Core/Modifier/Basic.lean) | Apply ordered changes, fold groups and bound results over a closed range of base stats |
| [Modifier.Choices](../Gamelib/Core/Modifier/Choices.lean) | Ordered choices, traces and stat bounds without policy constraints |
| [Modifier.Policy](../Gamelib/Core/Modifier/Policy.lean) | Allowed choices, shared budgets and reference outcomes |
| [Modifier.Endpoints](../Gamelib/Core/Modifier/Endpoints.lean) | Search for attainable extremes under a modifier policy |
| [Modifier.Tuning](../Gamelib/Core/Modifier/Tuning.lean) | Check tuning constraints with or without a policy |
| [Modifier.Frontier](../Gamelib/Core/Modifier/Frontier.lean) | Shared choice traces, secondary stats and Pareto frontiers |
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
| [Resources](../Gamelib/Core/Resources.lean) | Resource spending, balance conservation, batch settlement, minimum reserves and distributions with integer weights. Check and deduct costs by resource kind |
| [Precision](../Gamelib/Core/Precision.lean) | Round tagged rational values and bound absolute error and denominator size |
| [Rounding](../Gamelib/Core/Rounding.lean) | Floor and ceiling of signed rational values and scaled counts. `Rounding.ceilDiv` gives the minimum whole count for a positive unit size. `ceilDiv?` rejects zero size. |
| [Scale](../Gamelib/Core/Scale.lean) | Rates with units, ramps, geometric growth, rounding, clamping, expected values and probabilities |
| [StableSort](../Gamelib/Core/StableSort.lean) | Prove that filtering before or after a stable sort preserves the same sequence |
| [Spawn](../Gamelib/Core/Spawn.lean) | Start a task as `Task.spawn` does, but send its error messages to the error stream of the caller. A check can then keep the messages of a bad version quiet. `anew` copies a value into new memory. Give each task or each long game its own copy, because tasks that share one object wait for each other. Texts and functions stay shared. `stopped` tells a long search that its caller needs no answer any more. Each task has a thread of its own, because the shared pool of Lean can leave many long tasks to a few threads |
| [Structure](../Gamelib/Core/Structure.lean) | Composition of relations, and requirements that a relation carries from one type to another |
| [SublistCost](../Gamelib/Core/SublistCost.lean) | Minimum-cost accepted subsequence, filtering with `cheapest_filter`, coverage and capacity pruning, ties and budget changes |
| [SublistCost.Length](../Gamelib/Core/SublistCost/Length.lean) | Compare total cost, then item count, and preserve the inclusive budget |
| [NatRange](../Gamelib/Core/NatRange.lean) | Find a match, minimize cost or check every value in a range without building a list |
| [Threshold](../Gamelib/Core/Threshold.lean) | All threshold searches |
| [Threshold.Basic](../Gamelib/Core/Threshold/Basic.lean) | Least and greatest passing inputs, known bounds and exponential probes |
| [Threshold.Candidates](../Gamelib/Core/Threshold/Candidates.lean) | Greatest passing value in an unsorted list with duplicates |
| [Threshold.Changes](../Gamelib/Core/Threshold/Changes.lean) | Change points on constant intervals |
| [Threshold.Intervals](../Gamelib/Core/Threshold/Intervals.lean) | Equal-value ranges and the first hit across resets |
| [Threshold.Pairs](../Gamelib/Core/Threshold/Pairs.lean) | Minimal passing pairs in two dimensions |
| [Threshold.Prefix](../Gamelib/Core/Threshold/Prefix.lean) | Return a full solution or locate the first failing prefix for a solver that preserves success on shorter prefixes |
| [Threshold.Witness](../Gamelib/Core/Threshold/Witness.lean) | Least and greatest successful inputs with their results, including reuse of a known passing upper bound |
| [TicketSource.Wide](../Gamelib/Core/TicketSource/Wide.lean) | Run and resume a list of draws. Each draw reads as many words as its table needs. Trace of all words |
| [TicketSource](../Gamelib/Core/TicketSource.lean) | One draw from a source of words by bounded rejection, generator state and replay differences. Use `TicketSource.Wide` to run a list of draws |
| [Tickets](../Gamelib/Core/Tickets.lean) | All three ticket modules |
| [Tickets.Count](../Gamelib/Core/Tickets/Count.lean) | Count event tickets and characterize probabilities zero and one on positive-weight rows |
| [Tickets.Rank](../Gamelib/Core/Tickets/Rank.lean) | Read zero-based tickets, find the first ticket of each row and locate ranked matches |
| [Tickets.Replay](../Gamelib/Core/Tickets/Replay.lean) | Compare two tables and find the first change or replay failure |
| [Dice](../Gamelib/Core/Dice.lean) | Repeatable random numbers from a seed for simulations |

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
| Quantities by kind | `Gamelib.Core.Resources` |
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

### Interaction modules

| Module | Features |
|---|---|
| [Binding](../Gamelib/Interaction/Binding.lean) | Resolve each input against the current game state |
| [CommandInput](../Gamelib/Interaction/CommandInput.lean) | Recognize motion inputs of a fighting game, such as a quarter circle, a zigzag or a double tap, held charge inputs and gestures. Find commands that hide each other, wrong moves after a walk and the slowest pace that still works |
| [Controls](../Gamelib/Interaction/Controls.lean) | Actor inputs, contextual bindings and direct action mapping |
| [Grasp](../Gamelib/Interaction/Grasp.lean) | Say which finger and which button does each action. Find actions of one moment that need the same finger or button |
| [Focus.Basic](../Gamelib/Interaction/Focus/Basic.lean) | Key presses, activation, focus scopes and the first failing required key |
| [Focus.Extension](../Gamelib/Interaction/Focus/Extension.lean) | Add moves on one screen while preserving existing key bindings and successful replays |
| [Focus.Mixed](../Gamelib/Interaction/Focus/Mixed.lean) | Interleaved key presses and clicks, reachable states and replay |
| [Focus.Modal](../Gamelib/Interaction/Focus/Modal.lean) | Save and restore the calling widget across nested dialogs |
| [Focus.Outcome](../Gamelib/Interaction/Focus/Outcome.lean) | Key outcomes, projected changes and the first mismatch on one screen |
| [Focus.Replay](../Gamelib/Interaction/Focus/Replay.lean) | Replay keys, locate the first rejection and project controller runs onto the game |
| [Heading](../Gamelib/Interaction/Heading.lean) | Eight compass directions and projection scores for analog input and focus navigation |
| [Interface](../Gamelib/Interaction/Interface.lean) | Widget visibility, parent clipping, focus, overlapping hit areas and minimum sizes |
| [LaneChart](../Gamelib/Interaction/LaneChart.lean) | All modules for notes that come down in lanes |
| [LaneChart.Chart](../Gamelib/Interaction/LaneChart/Chart.lean) | Taps, flicks, holds and slides on exact beats. Find issues, compare the notes with accents and strain of the song, find pauses, check a menu loop, swap hands and make a version for one finger |
| [LaneChart.Hands](../Gamelib/Interaction/LaneChart/Hands.lean) | Give each note to a finger on a screen in millimeters. Find a plan with the least load, the first note that nobody reaches, the hardest second and notes under a hand |
| [LaneChart.Judge](../Gamelib/Interaction/LaneChart/Judge.lean) | Grades of a touch, delay and rates of a device, calibration, notes that claim one touch and a hint for the settings |
| [LaneChart.Rating](../Gamelib/Interaction/LaneChart/Rating.lean) | Patterns and their first appearance, a difficulty number, shown levels, wrong orders, gaps between charts and rests |
| [LaneChart.Show](../Gamelib/Interaction/LaneChart/Show.lean) | Score, combo, life bar and skills of cards. Find the best team by trying all teams, and simulate players and groups |
| [Menu](../Gamelib/Interaction/Menu.lean) | Menus of any game: title, pause, shop, inventory and settings, with their pages, buttons, text and motion. Import all modules for bold game interfaces with slanted plates and quick input |
| [Menu.Shape](../Gamelib/Interaction/Menu/Shape.lean) | Convex pieces with exact hit areas, exact turns, tilted text areas and torn edges. Prove that a plate holds each point of its text. `Menu.real` turns an exact fraction (`Rat`) into a `Float` |
| [Menu.Style](../Gamelib/Interaction/Menu/Style.lean) | Tokens for color, type, angle, space, time and sound. Find repeated meanings, colors that color-blind players confuse (`Style.confused`, `Vision.apart`) and text that is too small on a phone or TV (`Device.arcOf`). The color and size checks also work for things in the game picture |
| [Menu.Ring](../Gamelib/Interaction/Menu/Ring.lean) | Put buttons in a ring around a point. The ring leaves the border and other plates by the shortest way |
| [Menu.Screen](../Gamelib/Interaction/Menu/Screen.lean) | One screen of irregular plates. Find text that spills, breaks, lies under a plate or lacks contrast on a color of its ground. Compare selections and whole screens |
| [Menu.Motion](../Gamelib/Interaction/Menu/Motion.lean) | Slides, staggered plates and a flying cut between two screens. Check each tick, interruptions and news that a cut hides |
| [Menu.Flash](../Gamelib/Interaction/Menu/Flash.lean) | Count general and red flashes in the worst second and limit the pictures of fast input |
| [Menu.Flow](../Gamelib/Interaction/Menu/Flow.lean) | Pages, cursors and direct buttons. Find traps, losses by habit, missing prompts, lost presses, the shortest way for a task and its time |
| [Pointer.Cover](../Gamelib/Interaction/Pointer/Cover.lean) | Prove replay and shortest path guarantees for representative inputs |
| [Pointer.Outcome](../Gamelib/Interaction/Pointer/Outcome.lean) | Click outcomes and the first mismatch at specified coordinates |
| [Probe](../Gamelib/Interaction/Probe.lean) | Compare independent inputs in list order and report the first unexpected response |
| [SRGB](../Gamelib/Interaction/SRGB.lean) | Byte decoding, luminance bounds, contrast precision, translucent ink and background transitions |
| [BodyPlay](../Gamelib/Interaction/BodyPlay.lean) | Games in which the player moves the head, the hands and the body in a headset. `Body` holds the measures of a player: height, seat, hands, reach and ranges |
| [BodyPlay.Basic](../Gamelib/Interaction/BodyPlay/Basic.lean) | The body of a player with a headset: where the shoulders, the eyes and the hands are, how far and how fast they move, and how an aimed movement errs |
| [BodyPlay.Comfort](../Gamelib/Interaction/BodyPlay/Comfort.lean) | Follow the discomfort of a person in a headset over a whole session |
| [BodyPlay.Travel](../Gamelib/Interaction/BodyPlay/Travel.lean) | Ways to move through a world with a headset, an estimate of the discomfort, and the distance and the size of things for the eyes |

#### Interaction imports

**Menus, panels and layout**

| You need | Import |
|---|---|
| Pictures, pages and motion of a game menu | `Gamelib.Interaction.Menu` |
| Notes in lanes for a music game | `Gamelib.Interaction.LaneChart` |
| Panels and hit testing | `Gamelib.Interaction.Interface` |
| Byte colors | `Gamelib.Presentation.RGB` |
| Byte colors with the sRGB decoder | `Gamelib.Interaction.SRGB` |

**Pointer and access**

| You need | Import |
|---|---|
| Expectations for a click on one screen | `Gamelib.Interaction.Pointer.Outcome` |

**Focus**

| You need | Import |
|---|---|
| Expectations for a key on one screen | `Gamelib.Interaction.Focus.Outcome` |
| `addFocusMoves` for free keys | `Gamelib.Interaction.Focus.Extension` |
| The eight directions and their scores | `Gamelib.Interaction.Heading` |

**Input and timing**

| You need | Import |
|---|---|
| `Input` | `Gamelib.Interaction.Controls` |
| `Binding.controller` | `Gamelib.Interaction.Binding` |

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
| [RuleSuite](../Gamelib/Logic/RuleSuite.lean) | List inputs that a revised check now accepts. Prove refinement with a complete input list. Combine checks across subsystems, report case and rule keys, and select candidates that pass the suite |
| [Contract](../Gamelib/Logic/Contract.lean) | Checks on states before and after a transition, event checks and first-failure reports |
| [Decision](../Gamelib/Logic/Decision.lean) | Ordered decision tables with checks for gaps, overlaps and unused rows. Use [`Decision.agreement`](../manual/Guide/Verification.lean) to compare the first matching outputs for a list of inputs. An empty list cannot establish agreement. A gap or conflict stops the check at the first witness. |
| [DesignDoc](../Gamelib/Logic/DesignDoc.lean) | Attach proofs, sample results and dependencies to design rows and recheck candidate repairs |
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
| [TensorDynamics](../Gamelib/Physics/TensorDynamics.lean) | Apply body-frame inverse inertia and solve coupled linear and angular velocity constraints. Singular systems can fail |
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
| [Assembly.Attachments](../Gamelib/Presentation/Assembly/Attachments.lean) | Enumerate each occupied path once per root occurrence, including paths that share a child. `attachmentPathsFor` preserves repeated roots and returns an empty path list per root for an invalid assembly |
| [Assembly.Audit](../Gamelib/Presentation/Assembly/Audit.lean) | Mount requirements, rule failures and checked payload edits |
| [Assembly.AuditPlan](../Gamelib/Presentation/Assembly/AuditPlan.lean) | Index structural checks and reuse the results across content edits |
| [Assembly.Basic](../Gamelib/Presentation/Assembly/Basic.lean) | Resolve slot paths by first match and edit payloads without changing links |
| [Assembly.Index](../Gamelib/Presentation/Assembly/Index.lean) | Inspect a chain of assets, report path failures and reuse slot indexes |
| [Assembly.Slot](../Gamelib/Presentation/Assembly/Slot.lean) | Distinguish an empty last slot from a missing parent path or dangling child |
| [Assembly.Slots](../Gamelib/Presentation/Assembly/Slots.lean) | Compare optional attachments and return the first failing requirement with its path and diagnostic |
| [Assembly.Pairs](../Gamelib/Presentation/Assembly/Pairs.lean) | Comparisons between two placements or two revisions |
| [Assembly.Validation](../Gamelib/Presentation/Assembly/Validation.lean) | Check duplicate IDs, occupied slots, missing children and cycles. A clean report implies unique part IDs and unique slot names within each part |
| [ContentRepair.Rules](../Gamelib/Presentation/ContentRepair/Rules.lean) | Resolve mount specifications and collect rules by asset ID in specification order |
| [ContentRepair.Waivers](../Gamelib/Presentation/ContentRepair/Waivers.lean) | Audit scoped exceptions and classify them as active, satisfied or stale |
| [Feedback.Catalog](../Gamelib/Presentation/Feedback/Catalog.lean) | Check asset IDs and channel bindings, including duplicate declarations |
| [Feedback.Plan](../Gamelib/Presentation/Feedback/Plan.lean) | Check live and closed recordings for binding, count and deadline errors |
| [Feedback.Rules](../Gamelib/Presentation/Feedback/Rules.lean) | Match a cue to a trigger and check delay ranges, counts and conflicting limits |
| [AssetMetadata](../Gamelib/Presentation/AssetMetadata.lean) | Check PNG headers, chunk order and checksums. Measure the peak and mean square of integer PCM samples |
| [Localization](../Gamelib/Presentation/Localization.lean) | Translation coverage, slot counts and bounds on formatted text |
| [RGB](../Gamelib/Presentation/RGB.lean) | Byte colors, squared RGB distances, nearest swatches and relative luminance |
| [Representation.Basic](../Gamelib/Presentation/Representation/Basic.lean) | Define assets, visual rules, audio clips and animation frames |
| [Representation.Color](../Gamelib/Presentation/Representation/Color.lean) | Closest RGB satisfying all visual rules with identity, geometry and material fixed |
| [Representation.ColorIssues](../Gamelib/Presentation/Representation/ColorIssues.lean) | Locate failed visual requirements and compute RGB byte edits for individual color rules |
| [Score](../Gamelib/Presentation/Score.lean) | Write music as text with degrees of a key. Check the length of each bar, the range, foreign tones, rough chords and the seam of a loop |
| [Puppet](../Gamelib/Presentation/Puppet.lean) | Import all modules for flat figures that bend |
| [Puppet.Picture](../Gamelib/Presentation/Puppet/Picture.lean) | Flat meshes in drawing order. Find turned triangles, stretched edges, gaps, wrong order, missing paint and the cost of a figure |
| [Puppet.Keyed](../Gamelib/Presentation/Puppet/Keyed.lean) | Forms at the keys of one or two parameters. Find missing corners and bad blends between the keys |
| [Puppet.Hang](../Gamelib/Presentation/Puppet/Hang.lean) | Hair and cloth as a chain of pendulums. Check the time to rest, the largest swing and the effect of the frame rate |
| [Puppet.Track](../Gamelib/Presentation/Puppet/Track.lean) | Keys, curves, clips and events. `Curve.of` makes a soft curve from ticks and values. Check the seam of a loop and events during a change of clips |
| [Puppet.Model](../Gamelib/Presentation/Puppet/Model.lean) | A portrait with parameters, layers and nested deformers |
| [Puppet.Acting](../Gamelib/Presentation/Puppet/Acting.lean) | Motions, faces, blinks, lips and gaze that share parameters |
| [Puppet.Skeleton](../Gamelib/Presentation/Puppet/Skeleton.lean) | Bones, slots, skins, weighted meshes, two-bone reach and copied angles |
| [Puppet.Moves](../Gamelib/Presentation/Puppet/Moves.lean) | Clips of a skeleton. Check sliding feet, changes between clips, hanging bones, outlines and hit boxes against the rules |
| [SpellEffect](../Gamelib/Presentation/SpellEffect.lean) | Compare the picture of a skill with the area and the time of its hits. Find late warnings, false areas, faint colors, long remains, plain attacks that look stronger than ultimates and warnings under other effects |
| [SlotRef](../Gamelib/Presentation/SlotRef.lean) | Bind a single asset ID to a channel and keep its catalog proof |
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
| The repair of colors under several rules | `Gamelib.Presentation.Representation.Color` |
| Waivers for the review of a state | `Gamelib.Presentation.ContentRepair.Waivers` |
| `Assembly.mountedItems` | `Gamelib.Presentation.Assembly.Attachments` |

### Simulation modules

| Module | Features |
|---|---|
| [AttemptMenu.Efficiency](../Gamelib/Simulation/AttemptMenu/Efficiency.lean) | Optimal success with minimum mean spending |
| [AttemptMenu](../Gamelib/Simulation/AttemptMenu.lean) | Optimal draws after each result and least budget across policies |
| [AttemptMenu.Actions](../Gamelib/Simulation/AttemptMenu/Actions.lean) | Compare opening draws or require a specific first action |
| [AttemptMenu.Basic](../Gamelib/Simulation/AttemptMenu/Basic.lean) | Optimal success, policy legality, monotonicity and probability bounds |
| [AttemptMenu.Budget](../Gamelib/Simulation/AttemptMenu/Budget.lean) | Minimum budgets, minimum attempts and changes in success probability |
| [AttemptMenu.Cache](../Gamelib/Simulation/AttemptMenu/Cache.lean) | Prepare decisions across starting states, balances and attempt limits using a work list. On a miss, `prepare` and `prepareMany` use the direct rule. `prepareOnDemand`, `prepareManyOnDemand` and the policy from `solve` reuse prepared decisions even after a fork and keep missing branch values in a separate temporary table |
| [AttemptMenu.Frontier](../Gamelib/Simulation/AttemptMenu/Frontier.lean) | Minimal pairs of attempts and budget for a target probability |
| [AttemptReplay](../Gamelib/Simulation/AttemptReplay.lean) | Seeded policy runs, unpaid draws, generator state and reachability in the weighted model |
| [AttemptPlan](../Gamelib/Simulation/AttemptPlan.lean) | State-dependent draws, budget-dependent choices, spending and completion costs |
| [Bulletin](../Gamelib/Simulation/Bulletin.lean) | Ordered public notices, game signals with one display batch per input, first batch mismatch and view reconstruction |
| [Checkpoint](../Gamelib/Simulation/Checkpoint.lean) | Selective restoration after accepted inputs, saved state origins and cumulative retry costs |
| [Claims](../Gamelib/Simulation/Claims.lean) | Eligibility, atomic reward bundles, blocked inventory grants, retries and payment receipts |
| [Dialogue](../Gamelib/Simulation/Dialogue.lean) | Typed speakers, message keys, guarded replies, effects and state-dependent endings |
| [Clock](../Gamelib/Simulation/Clock.lean) | Silent state changes, countdowns with optional refills, pause modes and pairs of clocks |
| [ClockCues](../Gamelib/Simulation/ClockCues.lean) | Countdown, serial and parallel recharge, and bounded resource signals with composable forecasts |
| [Checked](../Gamelib/Simulation/Checked.lean) | Typed refusals, conditional mode changes and replay policies |
| [CurrencyNetwork](../Gamelib/Simulation/CurrencyNetwork.lean) | Certify a shared cap over any finite list of currencies with fixed conversion rates and new issues. The check is exact for nonnegative rates |
| [StrategyConvergence](../Gamelib/Simulation/StrategyConvergence.lean) | Check convergence for all openings or stop at a limit. Report the first opening that misses the deadline |
| [MarketDynamics](../Gamelib/Simulation/MarketDynamics.lean) | Bound convergence by tolerance-specific progress, certify drift or detect an exact cycle |
| [RoundTable](../Gamelib/Simulation/RoundTable.lean) | Advance simultaneous updates while retaining the previous ordered table for fallback queries |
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
| [Knockout](../Gamelib/Simulation/Knockout.lean) | Choose who advances after each round with three rules for ties. Find rounds that remove nobody or everybody |
| [LagCompensation](../Gamelib/Simulation/LagCompensation.lean) | Check command sequence numbers and evaluate inputs against authoritative snapshots within a rewind limit |
| [MetaDynamics](../Gamelib/Simulation/MetaDynamics.lean) | Track strategy frequencies as players copy opponents across rounds and balance patches |
| [Milestone](../Gamelib/Simulation/Milestone.lean) | First rewards, re-entry and loss of access at action boundaries |
| [Milestone.Tally](../Gamelib/Simulation/Milestone/Tally.lean) | Check count thresholds with missing results. Use `Milestone.tallyFor?` to reject unknown keys and repeated keys in either list. With `Milestone.tally?`, supply a count and check membership separately. |
| [Outbox](../Gamelib/Simulation/Outbox.lean) | FIFO requests, single and batch insertion by key, timeouts and acknowledgements for saved jobs |
| [Perk](../Gamelib/Simulation/Perk.lean) | Offer the upgrades of one run by chance, with families, tiers, slots and prerequisites. Find upgrades that no order of offers reaches |
| [Policy](../Gamelib/Simulation/Policy.lean) | Finite-horizon optimization and minimax with random outcomes, clear rates and balance histories |
| [Policy.Value](../Gamelib/Simulation/Policy/Value.lean) | An optional action and its rational score |
| [Reaction](../Gamelib/Simulation/Reaction.lean) | Ordered event delivery, exclusive writes and bounded cascades |
| [ReceiptBook](../Gamelib/Simulation/ReceiptBook.lean) | First accepted results by key, ordered replies, retry handling and merge conflicts |
| [Season](../Gamelib/Simulation/Season.lean) | Deadlines of online events and ranked seasons, not the seasons of a year. Play and receipt windows, first valid submissions, grace periods, incremental processing and settlement |
| [Session](../Gamelib/Simulation/Session.lean) | Packet order invariance, rejected turns, replay and checkpoint recovery |
| [RecipeBook](../Gamelib/Simulation/RecipeBook.lean) | Recipe ratios: how many machines a production goal needs, with by-products, loops, raw demand and power. Find items without a maker or a use |
| [Rating](../Gamelib/Simulation/Rating.lean) | Skill rating of a ladder (Elo): the change after a match, the matches that a new player needs until the rating fits, and a season with many players |
| [Showdown](../Gamelib/Simulation/Showdown.lean) | Solve rounds in which both players choose at the same time. Each answer has a proved lower and upper limit |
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
| [StepCheck](../Gamelib/Simulation/StepCheck.lean) | Compare expected responses in sequence. Continue after an expected rejection |
| [StateAudit](../Gamelib/Simulation/StateAudit.lean) | Report the first invalid state or rejected input along a replay, including the initial state |
| [AttemptPlan.Basic](../Gamelib/Simulation/AttemptPlan/Basic.lean) | Plan repeated attempts whose price and chance depend on the current state |
| [AttemptPlan.Stock](../Gamelib/Simulation/AttemptPlan/Stock.lean) | Success probabilities, minimum opening stock and grants with fixed refunds, final balances and ticket replay with outcome-specific payouts |
| [Strategy](../Gamelib/Simulation/Strategy.lean) | Nash checks, pure equilibria, interior mixtures and private observations |
| [Prediction.Snapshot](../Gamelib/Simulation/Prediction/Snapshot.lean) | Replace a lost prefix with an authoritative state and replay later provisional inputs. Earlier signals are discarded |
| [StreamRecovery](../Gamelib/Simulation/StreamRecovery.lean) | Reject future packets, retire missing serials after a timeout and filter retries after reconnect |
| [Submission](../Gamelib/Simulation/Submission.lean) | Validate simultaneous orders and collect one choice per participant in roster order |
| [TeamRoster](../Gamelib/Simulation/TeamRoster.lean) | Check a single party or exact sizes or seat limits by team. Sum scores in team order. |
| [Undo](../Gamelib/Simulation/Undo.lean) | Limit saved edits, undo and redo changes, and discard a branch after a new edit |
| [Workflow](../Gamelib/Simulation/Workflow.lean) | Route selection, retry limits, atomic batches and effects on part of the state |

#### Simulation imports

For the limits of whole games, see [game simulations](#game-simulations).

**Scores, teams and votes**

| You need | Import |
|---|---|
| A bounded edit history | `Gamelib.Simulation.Undo` |
| Rosters, parties and substitutes | `Gamelib.Simulation.TeamRoster` |
| Choices of a round within a time span | `Gamelib.Simulation.Submission` |
| Votes where the last accepted one wins | `Gamelib.Simulation.ReadyCheck` |
| Delayed votes with serials | `Gamelib.Simulation.ReadyCheck.Sequenced` |
| The replay of a batch of votes | `Gamelib.Simulation.ReadyCheck.Delivery` |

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
| The least mean spending at equal success | `Gamelib.Simulation.AttemptMenu.Efficiency` |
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
| [Basic](../Gamelib/Space/Basic.lean) | Rectangle subtraction, grid points, region selection and alignment |
| [Crossing.Basic](../Gamelib/Space/Crossing/Basic.lean) | Locate the exact fraction of a forward crossing and count a shared endpoint once |
| [Crossing.Gate](../Gamelib/Space/Crossing/Gate.lean) | Test oriented two-dimensional checkpoint segments with both endpoints included |
| [Crossing.Leg](../Gamelib/Space/Crossing/Leg.lean) | Compute absolute gate crossing times between two position samples |
| [Crossing.Path](../Gamelib/Space/Crossing/Path.lean) | Check sample times and collect gate crossings along a piecewise linear path |
| [Crossing](../Gamelib/Space/Crossing.lean) | Order triggers by crossing fraction and priority, preserving ties before a strict cutoff |
| [Itinerary](../Gamelib/Space/Itinerary.lean) | Verify every combination of listed routes by checking each branch to its shared exit |
| [Road](../Gamelib/Space/Road.lean) | Lay roads, rails and walking ways from straight pieces and arcs with height, bank and width. Ask for places, near points, travel times, crossings and solids |
| [Blockout.Shape](../Gamelib/Space/Blockout/Shape.lean) | Boxes, cylinders, capsules, balls and curved ground at any angle |
| [Blockout.Solid](../Gamelib/Space/Blockout/Solid.lean) | Describe solids in meters as things of a world: boxes, slabs, groups of boxes and any other shape. List the mistakes in a list of things |
| [Viewpoint](../Gamelib/Space/Viewpoint.lean) | Place a camera in a 3D space. Check what is in the picture, how large it is and what a wall hides. Follow a target, find cuts over the line between two speakers and measure the turn of the camera |
| [CameraRoute](../Gamelib/Space/CameraRoute.lean) | Selected shots, full grids and shortest camera paths with pan, zoom and visibility constraints |
| [CameraRoute.Check](../Gamelib/Space/CameraRoute/Check.lean) | Check a single camera leg or an authored path against motion limits and occlusion |
| [CameraShake](../Gamelib/Space/CameraShake.lean) | First visibility failure over a shake schedule and player settings that disable or restore motion |
| [CameraShake.Audit](../Gamelib/Space/CameraShake/Audit.lean) | Find the first tick when a scheduled displacement breaks visibility |
| [CameraShake.Offsets](../Gamelib/Space/CameraShake/Offsets.lean) | Signed screen offsets, fixed layers, peak displacement and first radius violation |
| [CameraShake.Settings](../Gamelib/Space/CameraShake/Settings.lean) | Disable and restore scheduled shake at absolute ticks |
| [CameraShake.Visibility](../Gamelib/Space/CameraShake/Visibility.lean) | Check one displacement against subject windows and fixed panels or list every issue |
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
| [Placement](../Gamelib/Space/Placement.lean) | Put buildings, machines or furniture on a grid: overlap, turned parts, ports, free cells in front of a part, reach of the player, cover of sprinklers or poles, room for all parts and shortest ways for belts and pipes |
| [PixelPath](../Gamelib/Space/PixelPath.lean) | Strictly timed pixel keys, endpoint holds and sparse updates across turns |
| [PixelSlide](../Gamelib/Space/PixelSlide.lean) | Integer positions and sparse absolute-time updates along a straight path |
| [Interpolation](../Gamelib/Space/Interpolation.lean) | Exact overlap intervals for moving and resizing screen rectangles |
| [Interpolation.Camera](../Gamelib/Space/Interpolation/Camera.lean) | Project edges between camera shots, check endpoint placements and report HUD obstructions |
| [Interpolation.Collisions](../Gamelib/Space/Interpolation/Collisions.lean) | Check half-open animation bookings and report colliding pairs in input order |
| [Interpolation.Geometry](../Gamelib/Space/Interpolation/Geometry.lean) | Sample moving rectangles and solve positive-area overlap for normalized times strictly between 0 and 1 |
| [Interpolation.Timed](../Gamelib/Space/Interpolation/Timed.lean) | Compare two animations on independent clocks and return the open overlap interval in ticks |
| [Network](../Gamelib/Space/Network.lean) | Finite paths, bounded searches with lists or hash sets and search completeness on closed networks |
| [Network.Cost](../Gamelib/Space/Network/Cost.lean) | Update state along a directed route, sum edge costs or select the first cheapest valid candidate |
| [Occlusion](../Gamelib/Space/Occlusion.lean) | Frame targets around overlays or hide the fewest panels needed to clear the view |
| [Passage](../Gamelib/Space/Passage.lean) | Shortest routes for rectangular footprints with clearance checks along each move |
| [Passage.Basic](../Gamelib/Space/Passage/Basic.lean) | Check clearance and replay a supplied sequence of rectangular grid moves |
| [Passage.Dash](../Gamelib/Space/Passage/Dash.lean) | Longest clear part of a grid move for a rectangular footprint |
| [Passage.Heading](../Gamelib/Space/Passage/Heading.lean) | Eight headings and two rules for diagonal corners |
| [Rect](../Gamelib/Space/Rect.lean) | Use `lot.fits room` to check that a room with positive width and height lies inside the lot. Shared edges are allowed. Use `overlaps` to test for shared pixels. The module also provides intersection, subtraction and uncovered points. Map a pointer with `Rect.mapPoint?`. It rounds each scaled offset down and rejects empty rectangles and points outside the source. |
| [Region](../Gamelib/Space/Region.lean) | Point predicates, coordinate transforms, camera projections and layout bounds |
| [Reverse](../Gamelib/Space/Reverse.lean) | Search backward from all listed goals and keep nodes with no escape in input order |
| [Rigid](../Gamelib/Space/Rigid.lean) | Rigid transforms, socket alignment, relative poses, distance preservation, interpolation bounds, closest points and segment clipping against closed boxes |
| [Rotation](../Gamelib/Space/Rotation.lean) | The products of rational vectors, quaternion rotations, composition, inversion and sign-aligned interpolation |
| [UnitDirection](../Gamelib/Space/UnitDirection.lean) | Rotate directions and compare signed cosines without rounding square roots |
| [Route](../Gamelib/Space/Route.lean) | Find a shortest route, locate the first blocked move and check shared capacity on directed edges |
| [ScreenBox](../Gamelib/Space/ScreenBox.lean) | Unrounded screen edges and positive-area overlap in rational pixels |
| [Space3](../Gamelib/Space/Space3.lean) | 3D boxes, intersections, contact, penetration and attachment points. Use `Vec3.distanceSq_eq_zero_iff` to test whether two positions coincide. |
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
| Tables of moves, `follow`, `actionsAt` | `Gamelib.Space.Transitions` |
| `prioritize` for preferred rows | `Gamelib.Space.Transitions.Priority` |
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

These modules do not load each other. Add the ones that you need.

| Import under `Gamelib.Space` | You need | Add |
|---|---|---|
| `CameraShake` | `Shot.transition`, `Shot.obstructions`, `checkTransition` | `Gamelib.Space.Interpolation.Camera` |
| `CameraRoute`, `CameraShake` | `Tween.overlapAt`, `Tween.phase`, `Tween.stamp` | `Gamelib.Space.Interpolation.Timed` |

### Tactic modules

Import one or more groups to choose the rules available to `simp only [game_simps]`. For example, `Gamelib.Tactic.Logic` suffices for a proof about composed specifications. Import `Gamelib.Tactic` for the full set.

`Gamelib.Tactic` and `Gamelib.Verification.Cover` use `Gamelib.Physics.Frame` for coordinate transforms. For collision tests or spatial indexing, import `Gamelib.Physics.Sweep`. It includes the frame API.

| Module | Features |
|---|---|
| [Tactic](../Gamelib/Tactic.lean) | All simplification groups, rule checks and design dependency tracing |
| [Attr](../Gamelib/Tactic/Attr.lean) | Register the empty `game_simps` set |
| [Core](../Gamelib/Tactic/Core.lean) | Inventory limits, validation, rate composition and budget solvency. Template edits, cue plan issues and assembly mounts. Session reconnection and equilibrium conditions. Clock resumption and capacity overloads. Model checking, fairness, balance, invariant laws and covers |
| [Brief](../Gamelib/Tactic/Brief.lean) | Match source keys to Lean declarations. Keep manual checks, alternatives and conflicts visible |
| [Brief.Export](../Gamelib/Tactic/Brief/Export.lean) | Turn a complete brief into text for a reader who does not run Lean |
| [Brief.FreeTalk](../Gamelib/Tactic/Brief/FreeTalk.lean) | A check that keeps opinions of readers apart from samples |
| [Brief.Probe](../Gamelib/Tactic/Brief/Probe.lean) | Change the design in many small ways and reject samples that pass every time |
| [Brief.Probe.Edit](../Gamelib/Tactic/Brief/Probe/Edit.lean) | Change one place of a definition and build a sample again with the changed copy |
| [Brief.Probe.Run](../Gamelib/Tactic/Brief/Probe/Run.lean) | Run changed samples in their own threads with a processor clock and a memory limit |
| [Brief.Trace](../Gamelib/Tactic/Brief/Trace.lean) | Track the brief definition, linked local names and their dependencies |
| [Brief.Aims](../Gamelib/Tactic/Brief/Aims.lean) | State what each row is for, give a basis for each limit and record play tests. Keep AI opinions apart from other evidence. Reject a brief that hides an unconfirmed row |
| [Brief.Flow](../Gamelib/Tactic/Brief/Flow.lean) | Write the beats of play as data. Find skills without a lesson, sudden strain, long stretches without a reward or a rest, and missing story or art |
| [Brief.Whole](../Gamelib/Tactic/Brief/Whole.lean) | Ask for the answers that a programmer or an artist needs. Compare controls, screens and sounds with the rules, and ask for units and for the rules that come from gamelib |
| [Brief.Draft](../Gamelib/Tactic/Brief/Draft.lean) | Run only some rows of a brief, with times and the values of failed samples |
| [Brief.Tables](../Gamelib/Tactic/Brief/Tables.lean) | Topics for a game with cards, dice or pieces on a table, and a flow measured in turns |
| [Brief.Topic](../Gamelib/Tactic/Brief/Topic.lean) | Require topics in a brief with `guardBriefTopics`. Reject a brief that links no solids, links or travel rules |
| [Brief.Measure](../Gamelib/Tactic/Brief/Measure.lean) | Measure the time and the falls of a beat with a search and with computer players |
| [Capture](../Gamelib/Tactic/Capture.lean) | Capture elaborated declarations in selected namespaces, with the bodies of `partial` definitions and `implemented_by` targets. It does not see code behind `extern` or `csimp`. `DesignTrace` imports this module. |
| [DesignTrace](../Gamelib/Tactic/DesignTrace.lean) | Capture dependencies, track rules with shared samples and find declarations by signature |
| [Logic](../Gamelib/Tactic/Logic.lean) | Graph acceptance, design requirements and rulebook audits |
| [RuleSuite](../Gamelib/Tactic/RuleSuite.lean) | Use `game_verify` for proofs and `guardCases` to report a failing case and rule during elaboration |
| [Space](../Gamelib/Tactic/Space.lean) | Coordinate round trips and rectangle placement |
| [Brief.Hooks](../Gamelib/Tactic/Brief/Hooks.lean) | Optional: look for common design mistakes behind the reasons to go on playing. You choose the reasons and the limits. The check does not measure fun. A hook is one reason to go on playing, such as a risk that pays or a defeat close to the goal |
| [Brief.World.Ask](../Gamelib/Tactic/Brief/World/Ask.lean) | One list of topics for every game in one world |
| [Brief.World.Guard](../Gamelib/Tactic/Brief/World/Guard.lean) | One check for the whole brief of a game in one world |
| [Brief.World.Topics](../Gamelib/Tactic/Brief/World/Topics.lean) | The topics of all games in one world, sorted by what they ask about |
| [Brief.World.Words](../Gamelib/Tactic/Brief/World/Words.lean) | Find the words that the rules and the tables of a design share, in the source of the definitions |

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
| [Capacity.BookingIndex](../Gamelib/Time/Capacity/BookingIndex.lean) | Repeated point queries in booking order and distinct endpoints per pool |
| [Routing.BookingScan](../Gamelib/Time/Routing/BookingScan.lean) | Check pair compatibility and list conflict indices in input order, skipping disjoint windows on chronological input |
| [Routing.BookingSearch](../Gamelib/Time/Routing/BookingSearch.lean) | Test the first eligible options together before searching for an assignment or isolating a conflict |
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
| [Routing.Channels](../Gamelib/Time/Routing/Channels.lean) | Minimum channel assignments for all fixed bookings in a pool |
| [DayGate](../Gamelib/Time/DayGate.lean) | Compare calendar dates and minutes. Deliver a pending item once after a day change |
| [Clock](../Gamelib/Time/Clock.lean) | Independent cursors, pause and resume, loop phase and fades |
| [Runs.Coverage](../Gamelib/Time/Runs/Coverage.lean) | First uncovered tick across a list of half-open windows |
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
| [GainMix.Live](../Gamelib/Time/GainMix/Live.lean) | Peak gain, first excess and uninterrupted playback under changing volume settings |
| [GainMix.Balance](../Gamelib/Time/GainMix/Balance.lean) | Foreground gain requirements relative to background gain across fades and settings |
| [Order](../Gamelib/Time/Order.lean) | Find the first timestamp below its bound and sort records without reordering ties |
| [Order.Delivery](../Gamelib/Time/Order/Delivery.lean) | Drain a chronological queue or select records between observations |
| [Order.Distinct](../Gamelib/Time/Order/Distinct.lean) | List the distinct input ticks in increasing order |
| [Order.Index](../Gamelib/Time/Order/Index.lean) | Seek to the last record through a tick, share a suffix or read a half-open range |
| [Recharge.Basic](../Gamelib/Time/Recharge/Basic.lean) | Charges that come back one after the other: what is left at a tick, and when the next one is ready |
| [Recharge.Parallel](../Gamelib/Time/Recharge/Parallel.lean) | Independent recharge timers, earliest reuse and peak outstanding uses |
| [PausePlan](../Gamelib/Time/PausePlan.lean) | Shared pause windows and indexed lookups for elapsed playback and marker deadlines |
| [WeightedAdmission.Schedule](../Gamelib/Time/WeightedAdmission/Schedule.lean) | Maximum-value schedules for fixed windows on one resource |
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
| [Recharge.Period](../Gamelib/Time/Recharge/Period.lean) | Exact range of feasible serial and parallel periods for a fixed capacity |
| [Recharge.Regions](../Gamelib/Time/Recharge/Regions.lean) | Joint feasibility and least-cost changes to period and capacity |
| [Recharge.Tuning](../Gamelib/Time/Recharge/Tuning.lean) | Shared periods and capacities for required successes, rejections and first failures |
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
| [TrackPeak.Bookings](../Gamelib/Time/TrackPeak/Bookings.lean) | Clip recurring playback to a window and count simultaneous occurrences per bus |
| [TrackPeak.Demand](../Gamelib/Time/TrackPeak/Demand.lean) | Count active copies and per-bus demand at a tick without allocating channels |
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
| [InputClock](../Gamelib/Time/InputClock.lean) | Replay timestamped controls with one active clock, excluding paused wall time |
| [UnitClock](../Gamelib/Time/UnitClock.lean) | Convert tagged positions across clocks without rounding and compute distance from elapsed units. Convert timelines between tagged clocks, locate off-grid events, validate order and stop time, and apply three-axis velocities |
| [Voices.Limits](../Gamelib/Time/Voices/Limits.lean) | Build capacity checks from priority and replacement policies and diagnose conflicts. For the choice of the sound that stops, use `Voices.Stealing` |
| [Voices.Limits.Basic](../Gamelib/Time/Voices/Limits/Basic.lean) | Combine capacity checks, find safe sizes and select the smallest size consistent with recordings |
| [Voices.Limits.Conflict](../Gamelib/Time/Voices/Limits/Conflict.lean) | Isolate a conflict in the first failing prefix and find all single-check repairs |
| [Voices.Limits.Repair](../Gamelib/Time/Voices/Limits/Repair.lean) | Minimize failed scene checks while honoring mandatory limits and a recording |
| [Voices.Scenarios](../Gamelib/Time/Voices/Scenarios.lean) | Mandatory playback and weighted priority selection across scenes |
| [Voices.Stealing](../Gamelib/Time/Voices/Stealing.lean) | Many sounds at the same time: choose which sound stops, with a limit for all or for each group (`VoicePool.Grouped`). Size a pool under a replacement policy and find the least capacity satisfying a duration check |
| [Voices.Stealing.Grouped](../Gamelib/Time/Voices/Stealing/Grouped.lean) | Shared and per-group limits with protected incumbents, checked at each tick |
| [Voices.Stealing.GroupedLimits](../Gamelib/Time/Voices/Stealing/GroupedLimits.lean) | Size a shared bus while keeping group limits and replacement scores fixed |
| [Voices.Stealing.Playback](../Gamelib/Time/Voices/Stealing/Playback.lean) | Sequential arrivals, protected voices, oldest-first replacement and proofs about the survivors |
| [Voices](../Gamelib/Time/Voices.lean) | Priority admission, interruption, playback durations and snapshots on a shared bus. Start here for sounds with priorities. Use `Voices.Stealing` to choose which sound stops, and `Voices.Limits` to find which numbers of voices pass a test |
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
| [WindowPeak](../Gamelib/Time/WindowPeak.lean) | Find the earliest peak or strict budget excess with a proved upper bound for each half-open interval |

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
| [Ambiguity](../Gamelib/Verification/Ambiguity.lean) | Shortest indistinguishable input lists and uniqueness of successful recordings |
| [AttemptPatch](../Gamelib/Verification/AttemptPatch.lean) | Shortest paths and exact probabilities for changed offers, seeded replay and save compatibility |
| [AttemptPatch.Replay](../Gamelib/Verification/AttemptPatch/Replay.lean) | Prove seeded replay, resume and save validation agree after a clean policy comparison |
| [AttemptPatch.Search](../Gamelib/Verification/AttemptPatch/Search.lean) | Follow ticket logs, find the shortest path to a changed offer and compute its exposure probability |
| [Assignment](../Gamelib/Verification/Assignment.lean) | All assignment submodules |
| [Assignment.All](../Gamelib/Verification/Assignment/All.lean) | List every placement of items in slots, with one item for each slot |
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
| [Balance.Party](../Gamelib/Verification/Balance/Party.lean) | Play a game in steps with any number of seats, together or in turns, with late players, a course for each seat and shares of wins. |
| [Balance.Stages](../Gamelib/Verification/Balance/Stages.lean) | Find stages that end too many runs, lengths outside a range and choices that no plan or every plan wants |
| [Balance.Plans](../Gamelib/Verification/Balance/Plans.lean) | Search for a list of moves or a build order, and measure how often a search finds a planted fault |
| [Balance.Timed](../Gamelib/Verification/Balance/Timed.lean) | Rewards that only money reaches in the time, the hours of play for a price, and the exact chance and worst price of a drawn card |
| [Balance.TurnFlow](../Gamelib/Verification/Balance/TurnFlow.lean) | Prove a limit for the moves of a turn that change several resources, or name moves that can feed each other |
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
| [Save.Retry](../Gamelib/Verification/Save/Retry.lean) | Shortest retry traces with incorrect saved or retained fields and retained records over searched inputs |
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
| [Flow.Route](../Gamelib/Verification/Flow/Route.lean) | Shortest destination and trap traces, button availability via `Gamelib.Verification.Observation` and minimal button changes across reachable screens |
| [Flow.Route.Buttons](../Gamelib/Verification/Flow/Route/Buttons.lean) | Apply, retry and batch button edits without a transition table |
| [Flow.Route.Indexed](../Gamelib/Verification/Flow/Route/Indexed.lean) | Index state and input bindings for repeated replays and shortest input searches |
| [Flow.Route.Search](../Gamelib/Verification/Flow/Route/Search.lean) | Shortest inputs to a destination or trap and all states reachable after entry |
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
| [Model.LinearTime](../Gamelib/Verification/Model/LinearTime.lean) | LTL counterexamples over finite models with optional fairness assumptions |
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
| [VariantPlan.Basic](../Gamelib/Verification/VariantPlan/Basic.lean) | Find a plan of variants whose changes fit each step of the game |
| [VariantPlan.Budget](../Gamelib/Verification/VariantPlan/Budget.lean) | Live variant strategies with cumulative visit and transition costs |
| [VariantPlan.Cost](../Gamelib/Verification/VariantPlan/Cost.lean) | Minimum-cost sequences of variants with required endings |
| [VariantPlan.Strategy](../Gamelib/Verification/VariantPlan/Strategy.lean) | Opening variants and live responses to every playable branch |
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
| [Model.Progress](../Gamelib/Verification/Model/Progress.lean) | Proofs of finite paths from reachable states to a goal |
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
| [Production.Cost](../Gamelib/Verification/Production/Cost.lean) | Sequential recipe costs, inclusive budgets and global cost bounds |
| [Recovery](../Gamelib/Verification/Recovery.lean) | All five recovery modules |
| [Recovery.Analysis](../Gamelib/Verification/Recovery/Analysis.lean) | Find traps or certify recovery from all reachable states or selected triggers |
| [Recovery.Budget](../Gamelib/Verification/Recovery/Budget.lean) | Find a shortest setup that exceeds a state-dependent return budget |
| [Recovery.Certificate](../Gamelib/Verification/Recovery/Certificate.lean) | Check distance tables and extract shortest paths and first actions |
| [Recovery.FromState](../Gamelib/Verification/Recovery/FromState.lean) | Use the answers of `System.recovery` for each state that a run can reach from a given state |
| [Recovery.Paths](../Gamelib/Verification/Recovery/Paths.lean) | Restrict return moves and replay both legs in signal order |
| [Recovery.Worst](../Gamelib/Verification/Recovery/Worst.lean) | Find the longest minimum return and a shortest setup that requires it |
| [Model.Recurrence](../Gamelib/Verification/Model/Recurrence.lean) | Rank certificates that exclude infinite counterexamples |
| [Relocation](../Gamelib/Verification/Relocation.lean) | Ordered subtree moves, grants, consumption, roster changes and item balances |
| [Relocation.Audit](../Gamelib/Verification/Relocation/Audit.lean) | Check mounts, item balances and roster membership across game transitions and replays |
| [Relocation.Diagnostics](../Gamelib/Verification/Relocation/Diagnostics.lean) | Prove which edit first fails and distinguish edit failures from final snapshot differences |
| [Relocation.Loadout](../Gamelib/Verification/Relocation/Loadout.lean) | Expand equipped arrivals and departures in dependency order |
| [Relocation.Moves](../Gamelib/Verification/Relocation/Moves.lean) | Validate ordered subtree moves against complete placements and a fixed roster |
| [Relocation.Path](../Gamelib/Verification/Relocation/Path.lean) | Rebase the paths of a moved attachment and its descendants |
| [Relocation.Placement](../Gamelib/Verification/Relocation/Placement.lean) | Mix moves with item grants and consumption and prove item balances |
| [Relocation.Roster](../Gamelib/Verification/Relocation/Roster.lean) | Check joins, departures and equipment edits in one ordered stream |
| [Assignment.Repair](../Gamelib/Verification/Assignment/Repair.lean) | Required requests, weighted preferences and a proof of minimum cost |
| [Assignment.Repair.Counts](../Gamelib/Verification/Assignment/Repair/Counts.lean) | Enforce required counts and charge for unmet count preferences |
| [Assignment.Repair.Preferences](../Gamelib/Verification/Assignment/Repair/Preferences.lean) | Minimize the penalty of missed preferences with a caller-supplied solver |
| [Assignment.Repair.Rows](../Gamelib/Verification/Assignment/Repair/Rows.lean) | Diagnose fixed row requests and minimize the cost of the remaining preferences |
| [Model.Replay](../Gamelib/Verification/Model/Replay.lean) | Proofs that finite loop evaluation agrees with infinite runs at every time |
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
| [Inspection.Rig](../Gamelib/Verification/Inspection/Rig.lean) | Skeleton, skin, animation clip and keyframe checks |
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
| [Reachability.Breach](../Gamelib/Verification/Reachability/Breach.lean) | Shared inputs, bounded counterexamples, state checks and contract failures |
| [Reachability.Trace](../Gamelib/Verification/Reachability/Trace.lean) | Enumerate accepted input histories, find counterexamples and compare systems |
| [Observation.SignalRoute](../Gamelib/Verification/Observation/SignalRoute.lean) | Shortest inputs matching an exact signal sequence and final state condition |
| [Reachability.StateSet](../Gamelib/Verification/Reachability/StateSet.lean) | State membership and minimum input counts with fixed or state-dependent choices |
| [Reachability.StateSet.Certificate](../Gamelib/Verification/Reachability/StateSet/Certificate.lean) | Check a supplied distance table and diagnose invalid rows without importing exploration |
| [Model.Stream](../Gamelib/Verification/Model/Stream.lean) | LTL semantics on infinite runs and consistent temporal annotations |
| [TableAudit](../Gamelib/Verification/TableAudit.lean) | Check supplied rows and choose a missing key by hash traversal or reference order |
| [Temporal](../Gamelib/Verification/Temporal.lean) | Response deadlines and progress on every path |
| [CostRoute.Tradeoffs](../Gamelib/Verification/CostRoute/Tradeoffs.lean) | Search for paths that minimize price and resource use |
| [CostRoute.Tradeoffs.Certificate](../Gamelib/Verification/CostRoute/Tradeoffs/Certificate.lean) | Verify candidate paths and coverage using per-state cost bounds |
| [CostRoute.Tradeoffs.Plans](../Gamelib/Verification/CostRoute/Tradeoffs/Plans.lean) | Compare supplied plans and query a budget index without a transition system |
| [CostRoute.Tradeoffs.Spec](../Gamelib/Verification/CostRoute/Tradeoffs/Spec.lean) | Prove which cost pairs belong on a frontier and which paths minimize price under a budget |
| [Model.Witness](../Gamelib/Verification/Model/Witness.lean) | Find an infinite path that avoids a goal, including cycles with an available exit. Infinite goal avoidance. Re-exports Model and Model.Softlock |
| [Balance.Choice](../Gamelib/Verification/Balance/Choice.lean) | Check whether a choice of the player is a real choice, and whether a loop of tries keeps its pull |
| [Balance.Strong](../Gamelib/Verification/Balance/Strong.lean) | Strong computer players, and the question whether a balance result still changes with skill. * `Lab.Thinker.player` searches with tries: chance, any number of seats, moves at the same time and hidden information |
| [Balance.Strong.Learn](../Gamelib/Verification/Balance/Strong/Learn.lean) | Players that improve. Give the numbers of a player as `Knob`s, for example the weights of its features, and a function that plays one game with these numbers |
| [Balance.Strong.Roles](../Gamelib/Verification/Balance/Strong/Roles.lean) | A search for weak spots in a game with roles. A role is a side, a character, a team or an opening. Give a `Roles` with the names, the usual player of each role, its `Knob`s and one game with a seed. Then ask three questions |
| [Balance.Strong.Score](../Gamelib/Verification/Balance/Strong/Score.lean) | Results of many games in points, and a ladder of players with a growing budget. A won game counts 1000 points, a lost game 1000 below zero, and a draw zero. A game for money can count its stake in the same way |
| [Balance.Strong.Search](../Gamelib/Verification/Balance/Strong/Search.lean) | A strong player for any game of `Lab.Party`: turns or moves at the same time, chance, any number of seats and hidden cards. The player imagines a whole state that fits its view, tries a line of moves in it, and repeats this |
| [Balance.Strong.Study](../Gamelib/Verification/Balance/Strong/Study.lean) | Learn a whole small game by play against itself, before the first real game. Each view gets a mix of moves. A move that would have been better than the mix gets more weight |
| [Evaluation.Reading](../Gamelib/Verification/Evaluation/Reading.lean) | Import the scenes for readers, their questions, the results and played talks |
| [Evaluation.Reading.Json](../Gamelib/Verification/Evaluation/Reading/Json.lean) | Sets and results of readings as JSON, and the questions as an `Evaluation.Request` with one passage for each key |
| [Evaluation.Reading.Result](../Gamelib/Verification/Evaluation/Reading/Result.lean) | Turn the answers of readers into opinions. The answers of a reader count for a theme only if this reader found every planted version of the theme, in both orders and in each round |
| [Evaluation.Reading.Set](../Gamelib/Verification/Evaluation/Reading/Set.lean) | Scenes for readers, as data. A reader compares two versions of a scene in both orders |
| [Evaluation.Reading.Talk](../Gamelib/Verification/Evaluation/Reading/Talk.lean) | Give a played scene of free talk to readers. The planted versions come from the record itself, so nobody must write them |
| [Evaluation.Reading.Theme](../Gamelib/Verification/Evaluation/Reading/Theme.lean) | Questions for readers of a scene, sorted by theme |
| [Evaluation.Review](../Gamelib/Verification/Evaluation/Review.lean) | Ask a language model for a review of a complete brief, as data |

#### Verification imports

**Search and models**

| You need | Import |
|---|---|
| Bounded search for a counterexample | `Gamelib.Verification.Reachability.Trace` |
| Search with contracts and shortest breaches | `Gamelib.Verification.Reachability.Breach` |
| Paths without temporal formulas | `Gamelib.Verification.Model.Shortest` |
| `Model.holds`, `Model.satisfying`, `Model.playable` | `Gamelib.Verification.Model.CTL` |
| Infinite runs | `Gamelib.Verification.Model.Lasso` |
| Trap witnesses | `Gamelib.Verification.Model.Softlock` |
| The full API for finite models | `Gamelib.Verification.Model` |
| Witnesses for avoidance | `Gamelib.Verification.Model.Witness` |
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

`Gamelib.Verification.Save.Repair` imports `Gamelib.Verification.Observation.Diagnosis` for single-trace comparisons. The full `Gamelib.Verification.Save` import includes both.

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
| Handle input | [Time and space boundaries](#time-space-and-input) · [Clocks and sessions](#clocks-and-sessions) · [Pointer and keyboard checks](#pointer-and-keyboard-checks) · [Game menus](#game-menus) · [Lane charts](#lane-charts) · [Range fitting](#range-fitting) · [Queries by tick](#queries-by-tick) |
| Build a map or level | [Houses](#houses-and-rooms) · [Keys and facts](#area-maps-keys-and-facts) · [Solids and ground](#solids-and-the-ground) · [Proofs](#proofs-that-nobody-gets-past) · [Runs](#runs-through-a-map) · [All](#maps-and-levels) |
| Simulate a game | [A game in one world](#how-a-game-is-put-together) · [Limits of a world](#limits-of-a-world) · [Rates and seeds](#seeds-rates-and-records) · [Choices and luck](#choices-numbers-and-luck) · [All](#game-simulations) |
| Check a design | [Source briefs](#source-briefs) · [Revisions and dependencies](#revisions-and-dependencies) · [External observations](#external-observations) |
| Verify a game | [Input rejection](#search-and-transitions) · [Search results](#search-results) · [Bounded searches](#bounded-searches) · [Votes and scores](#votes-scores-and-submissions) · [Assignments](#assignments-and-repairs) · [Replay](#replay-diagnostics) |
| Check routes | [Paths and distances](#paths-and-distances) · [Crossings and shake](#crossings-and-camera-shake) · [Traps and repairs](#transition-tables-and-traps) · [Button changes](#button-changes) |
| Plan resources | [Payments and inventory](#economy-and-timing) · [Probability tables](#probability-tables-and-labels) · [Payments and relationships](#payments-and-relationships) · [Probability and deadlines](#probability-and-deadlines) · [Bookings](#bookings-and-routing) · [Capacity](#timestamps-and-capacity) |
| Plan feedback | [Cue timing](#feedback-and-presentation) · [Audio channels](#voice-scheduling) · [Voice limits](#voice-limits-and-repairs) |
| Inspect assets | [File metadata](#asset-checks) · [Evidence](#measurement-evidence) · [Assembly](#assembly-and-slots) · [Markers](#marker-alignment) |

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

Use `Precision.quantity` to round without dropping the unit tag. Ties go toward positive infinity. Use `TensorBody.advance` for exact updates when rational growth is acceptable.

Use `TensorBody.audit?` to measure translation drift across a fixed sequence of world forces. It compares each rounded step with the exact linear schedule. Use `TensorBody.auditRotations?` with a reference orientation for each step. The squared axis error is independent of the quaternion sign. For short runs, `referenceRotations` computes an exact reference. These checks cover the supplied steps. They do not bound continuous motion between steps.

Use `MovingPart.earliest` for two groups of boxes. Supply a displacement for each box. The result includes all pairs at the earliest contact time in declaration order.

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
- A hash table gives no order of its keys.
- Compiled `Distribution.compact` scans a list for the first eight different outcomes. If more rows follow, it moves the weights to a hash table. The outcomes keep the order of their first rows, also for rows with zero weight.
- Compiled `Distribution.plusCost` and `FirstHit.Streak.advance` use the index when a merge has more than 64 input rows.
- `MountPlan.attachmentAudit`, `ownerAudit` and `placementAudit` need hashable item keys. Owner and placement audits also hash the owner IDs. The placement audit hashes the slot keys too.

These theorems give the exact result of a function:

| Theorem | Guarantee |
|---|---|
| `countByKey_lookup` | The count of each key, with zero for a missing key |
| `valuesFor_eq` | Agreement with a filter and a map |
| `uniqueRowsBy_eq_filter` | Agreement with a filter on the counts of the keys |
| `System.findTraceResult_eq` | The same trace as a counterexample search for a successful evaluation |
| `Quota.violation_iff` | The start of each window that breaks the allowed counts |
| `ReadyCheck.Sequenced.tracked_length` | At most one stored serial for each player in the roster |

#### Probability tables and labels

- `Distribution.auditRates` adds the rates as you state them. Rounded rates can give a total other than one.
- `expectation_evolve_project` and `probability_evolve_project` replace detailed states with a summary. Prove that one transition preserves the expected value of every score on the summary. They say nothing about ticket numbers or the order of rows. The [ownership example](../manual/Guide/Attempts.lean) uses one flag.
- When rewards depend on the inventory, the summary must also determine the selected table. Both policies must start with the same capped count of misses.
- A distribution of complete histories can need exponentially many states, also with an index.

#### Payments and relationships

- `Budget.statement?` counts every positive change as a receipt, also a refund. Every negative change counts as spending. The opening balance is in neither total.
- No load check finds a row that is missing from the file. This needs a trusted reference. A stored starting entry stays different from an absent key, even when both give the same reading.

### Time, space and input

For consecutive turns, use adjacent windows such as `[0, 10)` and `[10, 20)`. At tick 10, only the second turn is active. Use `Interval` when both endpoints should count.

| API | Boundary behavior |
|---|---|
| `Interval.contains` | Includes both endpoints. |
| `Window.active` | Includes the start and excludes the end. |
| `Panel.clip` | Restricts pointer input to the intersection of two viewports in the same coordinates. Widget frames, focus order and frame conflicts stay unchanged. A partial frame can fail `Panel.valid`. |
| `Rect.intersection` | Returns a rectangle with length zero on each disjoint or touching axis. Its origin is a shared pixel exactly when `Rect.overlaps` holds. |
| `Rect.overlaps_comm` | Swapping the two rectangles preserves the overlap test. Empty rectangles and rectangles that only touch have no shared pixel. |
| `Rect.contains` | Includes the left and top edges and excludes the right and bottom edges. |
| `Motion.overlaps` | Requires positive overlap area. Edge contact and boxes with zero half-width or half-height do not count. |
| `Box3.touches` / `Box3.penetrates` | Surface contact suffices for `touches`. For `penetrates`, the boxes must overlap by a positive length on all three axes. |
| `Panel.binding` | A disabled widget blocks input to the widgets below it when it is the topmost visible widget at the input position. |

#### Clocks and sessions

Use [one active clock](../manual/Guide/Platforming.lean) for player inputs and platform phases. `InputClock.system` rejects backward times, unmatched pause controls and gameplay inputs during pauses. Input order breaks ties.

Import `Gamelib.Time.Schedule.Window` for both tick conventions. This module imports `Gamelib.Core.Foundation.Types`. Convert a closed `Interval Nat` with `Interval.toWindow`. The stop tick is one past the last included tick. Use `Window.toInterval` for the reverse conversion. Both conversions preserve membership and each round trip returns the original value. Use `Window.ofBounds?` to validate a start tick and an exclusive stop tick. It returns `none` for equal or reversed bounds.

Import `Gamelib.Time.Schedule.Streak` for `Window.firstStreak? width count events`. Give each event a tick and a Boolean result. A failure ends the current run. The check sorts by tick and keeps input order for ties. The first and last hits must be less than `width` ticks apart. Use width 61 to allow a difference of 60 whole seconds when one tick is one second. A zero width or count gives `none`.

Import `Gamelib.Time.Schedule.Distinct` for `Window.firstDistinctBurst? width count events`. Supply `(tick, label)` pairs in any order. At tick `t`, a label counts once if an occurrence at `s` satisfies `s ≤ t ∧ t < s + width`. Zero width or count gives `none`. Use `BEq`, `Hashable` and `LawfulBEq` on labels for the first-tick guarantee in `Window.firstDistinctBurst?_first`. The search sorts events and tracks the latest expiry per label. It checks changes in coverage without visiting every tick.

For different durations, pass `(window, label)` pairs to `Window.firstDistinctOverlap? count events`. Each window includes its start and excludes its end. Overlapping windows with the same label count once. With the same equality and hash requirements, `Window.firstDistinctOverlap?_first` proves the earliest qualifying tick. A zero count or an unreachable threshold gives `none`.
Use `Window.firstDistinctHold? duration count events` when the same labels must stay active for the full duration. Adjacent and overlapping intervals for one label give continuous coverage. A replacement label cannot complete the hold. Zero duration or zero count gives `none`. Under the same equality and hash requirements, `Window.firstDistinctHold?_first` proves that the result is the earliest start or that no start qualifies.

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

Use `TimeTrial.State.finishAt?` with marks in travel order. It returns the time of the first new finish. Use `sweepFinish?` for the exact fraction of a frame before you convert the time to ticks. Compare times on a common clock.

#### Pointer and keyboard checks

Use `Panel.firstHitIssue` with `System.findStateIssue` to check every exposed pixel of the focused widget. Supply a hit cover for the destination controls and another for setup. A required key with no exposed click produces `.noHit`. An exposed but unbound pixel produces `.mismatch`. See the [button edge example](../manual/Guide/Focus.lean).

For other state diagnostics, combine `PanelInput.choices` with `System.findStateIssue`. Apply `Panel.HitCover.mixed` to obtain a `System.InputCover` for the mixed controller. Its `replay` theorem preserves length, rejection, final state and signals. Its `findStateIssue_sound` theorem extends shortest routes and exclusion bounds to the covered inputs. A `Panel.PointerCover` alone need only preserve action bindings. Mixed replay also depends on which widget receives the click.

Use `Panel.diagnoseKeyMismatchBy` to compare a controller activation with the expected game response. The callback receives the action and the change for that press. Include the action to catch swapped bindings and the ordered signal list to catch missing or reordered cues. The search depth counts setup keys. See the [sound preview example](../manual/Guide/Focus.lean).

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

Use `Gamelib.Interaction.LaneChart` for a music game with notes that come down in lanes. `LaneChart` checks which finger plays a note, how hard a chart is and what a player scores.

- `plan?` finds a least load for the numbers in `Hands`. `plan?_least`, `plan?_none` and `stuck?_sound` hold for this model of points with a speed, a reach and a distance. They say nothing about real hands. Supply the hits in the order of time.
- `Plan.hidden` draws a finger as a straight band on parallel lanes and looks each 20 milliseconds. It knows no palm and no perspective.
- `Chart.rate` and `Scale.mislabeled` compare charts with a load model. Use `Lab.agree` to compare the order with real clear rates.
- `Chart.onAccent` and `Chart.against` read the accents and the strain that you state. They hear no music.
- `Player.perform` judges the start of each note and not the end of a held note. Its numbers are assumptions until you replace them with records.
- `Ground.mean` needs one cue for each card, and `ground` needs the length of each skill. A missing length counts without a bonus.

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
- `CameraShake.firstIssue?` checks one plan. `CameraShake.firstSettingIssue?` covers every finite sequence of immediate changes of the shake setting for a fixed shot.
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

Use `System.ofPartial initial update` for an update of type `S → A → Option S`. The adapter emits no signals. Use `System.rejectsAt inputs index` to require a specific rejection. All inputs before the zero-based index must succeed. The check ignores later inputs. It returns false for a missing input. Use `rejectsAtFrom` for a saved state or `rejectsLast` for the final input from the initial state. An empty path fails all three checks.

Use `System.checkSteps` with a list of source keys, inputs and expected observations. A row with `none` requires rejection. The next row starts from the same state. The first mismatch includes the zero-based index and actual response. An empty table returns the starting state. Use `System.checkStepsFrom` to test several branches from one saved state. Each branch starts at index zero. Import `Gamelib.Tactic.RuleSuite` for `System.guardSteps`. This command rejects empty tables.

#### Votes, scores and submissions

- `collectRoundWithin` needs one clock for all players. It does not estimate the network delay.
- A ready check does not authenticate a player. The caller supplies the identity and decides when a vote opens.
- `Undo` stores values. It cannot reverse external effects.

#### Turn order and dialogue

Use `Dialogue.Script.contextual` when the current state changes a page or an ending. The script stores the state in the node. The dialogue checks that read the node can then distinguish visits to the same page with different state. `auditKnowledge` cannot, because its memory gets the script state, and this is `Unit` here. A constant memory then always gives an answer, but the answer says nothing.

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
| Check the brief of a game in one world | `guardWorldBrief` | Give the game, its runs, the rows and the row keys for each topic. The words of the world choose the topics. Say in `shown` which parts the game has outside of the world, such as sound or a network. The check reads words, links and numbers, and not the meaning of a sentence. |
| Find misspelled words and words without use | `guardWorldWords` | Name the main definitions. The check reads the source of the rules. It stays quiet about a word whose place serves several tables. Excuse a word with its key and a reason. |
| Measure a beat | `Flow.measured`, `Seen.measure` | Give one attempt for each weak player, or the runs of a world. An attempt without a finish counts with the whole `time`. A player who is out counts as one fall and has no time. Set `time` above twice the seconds of the beat. |
| Explain numbers | `guardBriefUnits` | Name the structures. Each field with a number needs a unit and a meaning. Fields that hold other structures need their own entry in the list of types. |
| Explain rules of the library | `guardBriefBorrowed` | Name the main functions. The check follows the definitions of the design and lists the modules of `World`, `Simulation`, `Space`, `Physics` and `Interaction` that they use. Players and trials in `Verification` do not count. |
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

`guardBriefTopics` checks that each topic has a row, a sample and a link to the required type. A link counts if the declaration has one of these types or gives a value with one of them. It also counts if a field holds such a value, up to three levels deep, as in a list of records with a map each. A library function does not count. The check cannot tell whether the sample tests the topic. Write your own list of topics, or let `guardWorldBrief` choose them from the words of the world.

`Flow` holds the expected order of play. `Flow.issues` compares the beats with the limits `quiet`, `push` and `rise`. Seconds and strain are estimates of the designer until a person plays. `Flow.clashes` compares them with a simulation.

It needs a different name for each beat and one measure for each beat. It reports a time that nobody can reach, a time above `slack` times the usual time and a time below half of it. It also reports a beat that no weak computer player finishes and an easy beat with more trouble than a hard one.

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

`Gamelib.Space.Network` defines `PathTo` and `PathTo.stays`. Both are available through `Gamelib.Verification.Model.Progress`.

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

- Import `Gamelib.Verification.Flow.Route.Indexed` to reuse `edges.index` across queries. The index needs hashable states and actions. Building it scans the table, so a single lookup on a small table can cost less with `edges.step`. Rebuild after editing the table. The index preserves the first binding, action order and exact route result. Use `Transitions.index_system` to transfer proofs about the original system.

- Import `Gamelib.Verification.Flow` for `Transitions.audit`. It indexes the table and searches forward from the start and backward from all goals. States and inputs must be hashable. Use `Transitions.findStranded` for the shortest input sequence into a trap. `diagnoseStranded` also reports the endpoint and reuses the same index to list every state reachable from it. The input limit applies only to entry. A cutoff means no trace within the limit reached a trap. An unreachable result rules out every entry trace. `reachableStates` lists the starting state first, then reachable states in order of first mention in the table.

Import `Gamelib.Verification.FlowRepair` for `Transitions.repairEscapes?`.
The search checks the unchanged table first. It skips proposals over budget or with an existing binding.
The remaining proposals can still yield exponentially many subsequences.

`blockedEscapes` combines all individually affordable proposals for unbound inputs.
It lists originally reachable states that still cannot reach any goal.
One such state rules out a repair. An empty list leaves two risks.
A route can exceed the combined budget or require conflicting choices.

#### Button changes

- Import `Gamelib.Verification.Flow.Route` for button checks. `Transitions.diagnoseAvailability` counts the final attempted input toward the limit. It caches menus on demand for the start and table destinations. `buttonChanges` checks every reachable screen, including screens behind missing buttons. For repeated queries on one table, reuse `edges.index` with `Index.buttonChangesAt`.
- Import `Gamelib.Verification.Flow.Route.Buttons` to apply saved or hand-written edits without importing route search. `Gamelib.Verification.Flow.Route` exposes these declarations under `Gamelib.Transitions`.
- Bind `let layout := Transitions.prepareButtonChanges buttons changes` once, then call `layout.lookup` for each screen. The first edit wins. Every occurrence of a disabled action disappears. Other buttons retain their order and duplicates, and newly enabled actions come last. Applying a complete report to the original layout clears all reachable mismatches by `apply_prepareButtonChanges`.
- To reuse a saved report, convert it once with `Transitions.repeatableButtonChanges`. Applying the converted report twice gives the same lists as applying it once. On the original layout, the first application matches the generated report exactly. For hand-written edits, `ButtonChanges.repeatable` moves already enabled actions to the end and preserves duplicates in the requested list.
- For a sequence of edits, use `Transitions.prepareButtonBatches buttons batches`. Each batch uses its first edit per screen. Later batches see the earlier results. The layout stores the final lists for edited screens and reads other screens from `buttons`. This avoids nesting a lookup function for each batch. The theorem `prepareButtonBatches_eq` gives the same result as `batches.foldl Transitions.applyButtonChanges buttons`.

### Economy and timing

`Almanac` counts days from zero, and `yearDays` and `dates` count from zero too. `When.next?` covers all later days and not only one year. `earliest` ignores amounts, prices and energy, so a real player is later. `depth` limits the length of a recipe chain, and a chain that is too long gives `none`. The weather of a day does not depend on the day before.

Use `Budget.cover` to pay from several funds. Put the funds in debit order. Each row has its own balance and limit. Use `Budget.cover_length` to check a debit index against the list of funds. Repeated keys represent separate balances. Check the shortfall before you commit a payment that requires full coverage.

- Pass signed changes to `Budget.required` in settlement order. The opening balance and every intermediate balance must stay nonnegative. The model assumes no overdraft, interest or storage cap. The compiled scan tracks the largest deficit so far. Use `Budget.required_append` to combine reserves and `Budget.closing_append` to chain final balances. Both are available from `Gamelib.Core.Resources` along with `Budget.solvent_append`.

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
`Gamelib.Tactic.Core` imports `Markov.Basic` for the invariant law.
It imports `Model.Basic`, `Model.CTL` and `Model.Lasso` for the model rules.
For `game_simps`, import the chain solvers or `Model.System` separately as needed.

Use `FirstHit.Streak.RewardPolicy` when inventory changes the ordinary or guaranteed table. The miss limit stays fixed. `RewardPolicy.chance_one` bounds the draws needed for a hit count. Use `RewardPolicy.preserves` for collection rules such as receiving a particular item at most once.

#### Timestamps and capacity

- `TimeOrder.check tick xs` accepts nondecreasing timestamps.
  `TimeOrder.checkFrom tick low xs` also requires the first tick to be at least `low`.
  Both accept empty input.
- `TimeOrder.firstViolation? tick low xs` reports the first failure by zero-based source index, lower bound and actual tick.
  The bound starts at `low` and advances to each accepted tick.
  It must set the clock to each accepted tick.
- `TimeOrder.sort` keeps input order at equal ticks.
  The compiled function checks adjacent timestamps first and reuses ordered input.
- `Timed.compact initial xs` keeps the last write at each tick only if the value changes. The compiled function runs in linear time on chronological histories and sorts unordered input once. `Timed.mem_compact` characterizes each retained assignment. `Timed.compact_sublist` proves that ordered input only loses writes. `Timed.compact_sublist_sort` gives the same guarantee after a stable sort for arbitrary input.
- `Timed.latest? changes t` returns the last input assignment at the greatest timestamp at or before `t`. It returns `none` only if all writes are in the future or the input is empty. An explicit write of the initial value still has a timestamp. `Timed.valueAt initial changes t` uses the initial value when no assignment qualifies. Both compiled queries scan once without sorting. For repeated queries, `Timed.prepare` sorts and indexes once.
- `Capacity.overloadRuns` merges adjacent overload spans and clips them to a half-open window. A change of tasks does not interrupt an overload. One tick at or below the limit separates two runs. `overloadTicks` sums their lengths without collecting the active task lists. `overloadTicks_eq_zero` relates a zero count to a passing window peak. Removing bookings cannot increase the count (`overloadTicks_sublist`).
- `Capacity.firstOverload?` returns the first tick above the configured limit. `Capacity.firstExcess` and `Capacity.firstExcessAfter` take an explicit limit and return the tick and load together. Equality passes. The window includes its start and excludes its stop. A cut includes all later ticks and the cut itself. Both queries sample the initial load and search the sorted changes if needed.
- `Capacity.peak_le_iff_forall`, `peakDuring_le_iff` and `peakAfter_le_iff` compare peak demand with any bound over the whole schedule, a half-open window or all ticks starting at the cut. For a fixed owner, removing bookings cannot increase demand at any tick or the peak over any of these ranges. The earliest peak can move. Each occurrence contributes its own cost.

#### Growth and timed modifiers

- `Growth.value` starts at index zero. After the opening list, the first value is the base, followed by the base times successive powers of the factor. `Ramp.sample` uses exact rational time and holds the endpoints outside the interpolation interval. For whole-tick durations, `Ramp.sample_ticks` and `Cursor.sample_ticks` express interpolation in terms of `Ramp.fraction`.
- `Gamelib.Core.Modifier.Basic` provides ordered stat changes without choice tables or policies. `Modifier.runGroups base changes sources` applies the changes in source order without flattening the lists. Both `Modifier.round` and `Rounding.scale` use `Rounding.apply`.
- `Gamelib.Time.TimedModifier.Admission` provides `admit` and `compile`. `clipAt?` cuts one booking at a replacement tick. `TimedModifier.Audit` adds `audit` and `decisionsFrom`. The latter processes an indexed list in the supplied order from an existing plan. `TimedModifier.Counts` adds proofs about limits. For large inputs, import `Gamelib.Time.TimedModifier.Sweep` to enable the compiler rewrites for `compile` and `audit`. The `Gamelib.Time.TimedModifier.Compilation` import includes all four modules.
- `Gamelib.Time.TimedModifier.Stats` imports `Gamelib.Core.Modifier.Basic`. Import `Gamelib.Core.Modifier.Choices` for choices or `Gamelib.Core.Modifier.Policy` for budget rules. Use `Modifier.Endpoints` for attainable extremes under a policy and `Modifier.Tuning` to check them against a tuning row. The full `Gamelib.Core.Modifier` import includes these operations. `TimedEffect.firstRangeFailure?` checks inclusive base and output ranges over the full schedule.
- `proportion? part total` returns the exact share as a rational number. It returns `none` if the total is zero or the part exceeds the total.
- `Ramp.fraction duration elapsed` clamps progress at one for positive durations. `Fade.progress` returns one for an instant fade.
- `Gamelib.Time.Clock` imports `Gamelib.Core.Ramp`. Import `Gamelib.Core.Growth` for growth schedules or `Gamelib.Core.Rate` for rates. For voice queries alongside animation, loop mixing, light layers or text fades, import `Gamelib.Time.Fade.Voices` directly. The full `Gamelib.Time.Fade` import includes all fade modules.
- Start `Retry.next` at attempt one. A failure below the limit repeats the stage. Success or exhaustion advances to the next stage at attempt one, or returns `none` at the end.
- `Quota.violations` reports zero-based starts of overlapping blocks of a fixed number of observations. Use `Quota.blocks` for disjoint blocks starting at index zero. A short trace has no complete block. Use `Quota.sumViolations` or `Quota.sumBlocks` when a frame can contain several events. Supply a natural weight per observation. The allowed interval includes both endpoints. A zero weight still uses one position. `Timeline.debounce` sorts by time and keeps the first event per key. The next event qualifies at the exact cooldown boundary. Suppressed events leave the boundary unchanged.

### Feedback and presentation

The modules of `Presentation/Feedback` check recorded responses of a game to its events. For the cues of a world, use `World.Show.Cue`.

| Task | Import |
|---|---|
| Check a single response rule | `Gamelib.Presentation.Feedback.Rules` |
| Check a recording | `Gamelib.Presentation.Feedback.Plan` |

For a closed recording, `CuePlan.issues` reports unfinished observation windows, invalid variants, count errors and unexpected outputs. See [presentation checks](../manual/Guide/Systems/Feedback.lean).

Use a distinct trigger ID for each occurrence. `CueRule.satisfied` counts events that match the trigger, channel, asset list and inclusive delay range. Check the full response window before interpreting a missing cue. Other events do not affect the count. Use `Catalog.issue` to catch missing IDs, duplicate IDs and unsupported channels.

`CueRule.conflicts` detects a minimum count above the cap of another rule. That rule covers the same trigger and channel, a superset of the variants and a containing delay range. The theorem `incompatible` proves that such a pair cannot share a satisfying trace. A negative result leaves other causes of inconsistency open.

`Localization.issues` reports each repeated locale and key after its first occurrence. It lists duplicate locales before duplicate keys and preserves declaration order within each group. Compiled code collects duplicates with a tail-recursive scan.

#### Voice scheduling

Use `Gamelib.Time.Fade.Samples` for per-voice samples from an existing trace. Import `Gamelib.Time.GainMix.Playback` for indexed totals. Compiled `GainMix.total` and `PlaybackIndex.totalGain` accumulate exact rational gains in one pass over the durations or snapshot without building a list of samples. For voice scheduling or volume sliders, import `Gamelib.Time.GainMix`.

Import `Gamelib.Time.Voices` for priority scheduling, playback, validation and capacity inference. Use `Gamelib.Time.Voices.Stealing.Playback` for sequential admission without capacity searches. The full `Gamelib.Time.Voices.Stealing` import adds `Stealing.minimumFor` and `Stealing.leastForDurations`. Use `Gamelib.Time.Voices.Allocation` to choose between the two policies, `Gamelib.Time.Voices.Inference` to infer capacity from a recording or `Gamelib.Time.Voices.Limits` to simulate a range of pool sizes.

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

Import `Gamelib.Time.Voices.Stealing.Grouped` for shared and per-group limits. Assign each task to one group on the bus. If the incoming group is full, choose a replacement only within that group. Otherwise use the shared pool, which can replace a voice from any group when full. A score of `none` protects a voice. Replace the voice with the lowest eligible score, breaking ties by oldest arrival. If no candidate can yield, reject the request. A group limit can cause a loss while the bus still has room.

`Grouped.frames_valid` and `snapshot_valid` guarantee both limits at recorded starts and at any tick. Use `rule.durations` for uninterrupted playback in booking order. A voice lost on arrival gets zero ticks. Interrupted voices never resume.

Import `Gamelib.Time.Voices.Stealing.GroupedLimits` to vary the shared capacity with `policy.withCapacity k`. A larger pool can keep a protected voice that blocks a later request in its group. A duration check can therefore pass at one capacity and fail at the next. Use `Grouped.leastForDurations` for a custom check or `Grouped.minimumFor` for per-voice minimums. A result of `none` means no shared capacity works under the current group limits and scores.

Use `Grouped.frameLimits` to inspect survivors and loss order at each start tick. Two policies can give every voice the same duration but lose voices in a different order. For checks on durations in booking order, use `Grouped.limits`. If you need only the smallest passing size, `leastForDurations` stops at the first success. By `leastForDurations_eq_minimum`, it gives the same answer as `Limits.minimum` on the full duration table.

Both tables cover capacities from zero through peak demand. The `atPeak` field stores the simulated peak verdict. Group limits can still cause failure there. By `frames_stable`, all larger capacities produce the same playback and losses. Use `Limits.safeFrom` for the first size from which all larger pools also pass, and `Limits.shared` to require one size across several scenes.

#### Voice limits and repairs

For previously computed results, `Gamelib.Time.Voices.CapacityMatch` combines recorded constraints and `Gamelib.Time.Voices.Limits.Basic` also checks a table of passing sizes. Neither imports the voice scheduler.

Import `Gamelib.Time.Voices.Limits.Conflict` to diagnose a list of `Limits` tables. Each table gives a verdict at index `k` in `below` for capacity `k`, then uses `atPeak` for every size from `below.size` onward. Use `Limits.feasible? checks recorded` for the smallest size that passes every table. Keep the recording constraint fixed throughout diagnosis. Use `.exact k` for a known size, `.atLeast k` for a lower bound or omit it to allow any size.

Use `Limits.conflict?` to find one irreducible conflict in the first failing prefix. The last index identifies the check that made the prefix fail. The search caches intersections for each suffix of that prefix. By `Limits.conflict_eq_prefixConflict`, it returns the same indices in the same order as `Assignment.prefixConflict?`, even when checks repeat.

Removing any member resolves that conflict, though other checks may still fail. Use `Limits.singleRepairs?` to test each reported index against the full list and find every individual deletion that restores feasibility. Both calls return `none` on feasible input. For `singleRepairs?`, `some []` means one deletion cannot suffice.

Import `Gamelib.Time.Voices.Limits.Repair` for `Limits.failedAt checks k`, the indices of all checks that fail at capacity `k`. Count from zero in input order, including repeated checks at separate positions. Any proposed revision list must cover every failing index to leave the other checks passing. Duplicates and out-of-range indices add no coverage.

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

### Maps and levels

The [map guide](../manual/Guide/World/Maps.lean) builds and tests a map.

#### Area maps, keys and facts

`AreaMap` facts are permanent. Use `without` for a door that a fact closes. Two doors with the same ends act as alternatives. If the second one adds other facts, a route names it with `Act.via` and its number in `doors`.

`walkthrough` counts moves and pickups. Its `unreachable` result covers sequences of every length, and `cutoff` means that the limit was too small. `softlock` gives `trapped` with the moves that lead to the trap. Counted resources and timers are outside this model.

`walkthrough` and `softlock` visit each set of facts. Each more free thing doubles their time: 13 things in one room need seconds, and 30 make a billion positions, which is more than a computer can hold.

For a map with a way back through each door use `AreaMap.reaches?` and `AreaMap.alwaysReaches?` from `Gamelib.Space.AreaMap.Roam`. They take a `Goal` of facts and places and need milliseconds for 30 things.

`none` means that they give no answer: a door shuts or leads one way (see `roams`), or the goal asks for a place or a free fact although a final fact ends the game (see `Goal.clear`). `reaches_agrees` and `alwaysReaches_agrees` prove that they never disagree with the full search. They give no route. The time still grows with each real choice, that is a fact that forbids another one.

`Find.needsOf 2 clues` asks for two of the clues, and `Find.lacksOf` asks that facts are missing. Each gives a list of finds, one for each choice. `Find.anywhere` offers a conclusion in each place. `AreaMap.ending` stops all finds after one of the given facts.

`AreaMap.hint?` from `Gamelib.Space.AreaMap.Hint` gives the next useful step. `hint_sound` proves that the step is open now, that its fact is new and that the goal stays in reach. `none` can also mean that no step passed the check, so test `AreaMap.unguided` for your map. The test covers the first open room of each position between two choices, after all free finds. `AreaMap.losing` removes facts. A hint can still tell too much, so read the hints.

`AreaMap.Vital` adds one counter for health. Damage applies before a cure, and an action that leaves no health is not possible. The damage of an action is fixed. The model does not play the fight or the trap that causes it. Each health value multiplies the number of positions. All doors between two places have the same cost.

#### Clues and scripts

The theorems of `Needed` ask for a `Monotone` rule: more things never hurt. Without it `smallest` can miss sets. `Disclosure.settles_monotone` proves the condition for clues. The number of smallest sets can double with each pair of substitutes.

`Script.plays?` lists every way and gives `none` for a loop. For a large script use `Script.tally?`, which needs no list, or `Script.randomPlays`. Word counts split at spaces, so give another weight for a language without spaces. `Script.idleChoices?` finds replies with the same later texts. It does not read the signals of effects, so a reply that only gives an item counts as idle.

#### Houses and rooms

`House` builds rooms, doors, windows and keys as things of a world, and the same data gives the `AreaMap`. So the walls and the locks agree. Run `House.issues` first. `House.differs` then compares the links with the real solids. It finds a table in a door and a door that is too low.

A room has a convex outline with upright walls and a flat floor. Join two rooms with a wide opening for another form. A step higher than `climb` leads down only. Add bridges, stairs, ladders and lifts as things of their own.

An `AreaMap` from a house knows no door that shuts for ever. Write the fact `logic` of a thing for such a door, and play it with a search.

#### Solids and the ground

`Solid.box` takes the middle and the size of a box. `Solid.slab` takes its ends along the three axes, and without heights it is a floor of one meter whose top lies at zero. Each function gives a `World.Thing` without a mass. Give it a `drive` if it moves on its own, and a `mass` if forces move it. Lengths are meters and angles are degrees. Values are floating-point numbers.

`Shape.ground` makes land from a formula with smooth cells, so use boxes and cylinders for cliffs and caves.

`ground` makes a net of places from the real solids and the real body. It shows one moment. It sees no lift and no ferry. A way in the net is up to an eighth longer than the best one, and the net can miss a gap that is narrower than a cell. There is no net around a small planet.

`Ground.contact?` lets both sides run at once by the shortest ways. Real players stop, turn and look around, so they meet later.

#### Runs through a map

`Run.best?` plays the real rules with many choices. A found run is certain, and `search.replay` plays it again. An answer without a run is no proof, because a person can try something else.

`need` takes a player or a power away and searches again. `spare` is certain. `needed` holds for the choices of the search. `unknown` means that the search stopped at its limit. `unseen` asks for a run that no one of another side notices, by the tie `notice` of the rule `senses`.

`exits` and `yields` read played runs. `posts` and `settle` play whole games, so their answers hold for the computer players of these games. `TowerMap.plans` only calculates. Play its best plans with `settle`.

Compiled code is much faster than the interpreter. Use `lake build` or `lake lean`, because `lake env lean` runs the interpreter.

#### Proofs that nobody gets past

`Obstacle.limits` reads the greatest speeds, the supports and the free cells from a world. `Obstacle.bars` searches all movements within these limits. `Envelope.survey_proved` states that `proved` covers every such movement. The answer `open_` gives a place that the limits allow. It does not mean that a player can get there.

The limits come from floating-point numbers with a margin. They follow from the laws of the world and the rule `walk`, and no theorem says that a game keeps them. Two tools cover this gap.

- `Guarded` sends the body back to its start if it breaks the limits. `Guarded.never_escapes` then states for every list of orders that the body never passes the obstacle. Build the same guard into your game to get the same guarantee there.
- `Obstacle.barred` and `Obstacle.strays` compare the limits with random runs. They are samples and no proof.

The body must be upright, have legs and consist of capsules and balls on one axis. Loose bodies, bouncy things, water, wind and planets have no limits, and the answer names them. Give the speeds of other rules, such as a dash, in `push` and `toss`. A door counts as open until you list it in `shut`.

Leave room on all sides of the `Region`, because its edge counts as a way out. The seam between two walls in one plane counts as an edge that helps a jump. Let a beam stand 20 centimeters in front of it. Small cells take much more time.

#### Camera pictures

`Viewpoint` uses meters, degrees and a picture from -1 to 1.

A subject is one point, so a wall can hide the rest of a body. `Viewpoint.warning` and `Viewpoint.swing` look only at the moments that you give. No number in this module says which turn of a camera is comfortable for a person.

### Game simulations

The [balance guide](../manual/Guide/Balance.lean) has examples. A simulated player follows simple rules, so a rate holds for these players and seeds and does not predict people.

#### Seeds, rates and records

`Lab.trial`, `Lab.sweep`, `Lab.parallel` and `Lab.tune` use at most eight workers, and `tasks` changes this number. `sweep_eq`, `parallel_eq` and `trial_wins` prove that the results are the same as with one thread. If `loss` in `Lab.tune` also plays with `trial`, the workers multiply. Then give one of both a smaller number.

All simulations of games use `Balance.Sample` for seeds, shares and means. A record of a game between two sides needs only an instance of `Lab.Match`. Then `Lab.rate`, `Lab.openers`, `Lab.bothSeats` and `Lab.Pairs` read it. A game without a winner counts one half for each side.

`Band.holds` plays in rounds and stops as soon as the answer is clear, so a check with a wide margin needs few games. It answers yes or no.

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

`Lab.outlast` gives the chance to leave later than another label. A tie counts one half, and labels that never meet also give one half, so check `Lab.unmet` first. `Lab.uneven` compares first places with a band.

`Knockout.cut` ranks lower numbers first. `cut_fair` proves that nobody leaves with a better result than a player who advances. `keep` can advance more players than planned, and `drop` can advance nobody. `counts` and `issues` assume a round without such ties. Give `cut` one row for each player and `teamCut` one score for each team. `play` ignores results of players who are out and needs `DecidableEq` for the players.

#### Contests and sports

A contest is a `Table`: rows that turn events into verdicts, rungs that turn points into games and sets, and restarts. `football`, `hoops`, `volley`, `court`, `links` and `diamond` are ready tables, and you can change each field. Check your own table with `Table.issues`. Add the rule `watch` beside `judge`, because the judge reads its events. The zones are areas or things of the world, with names such as `goal:red`.

`players` reads the table with `Aims.of`, so one computer player knows every contest. A `Coach` holds the tactics, the set plays, the senses and the errors. The errors are guesses until you compare them with records of people.

`grid`, `unanswered` and `Coach.tricks` find a tactic that beats all others. They hold for these computer players. `tries` gives the points to the last stroke before them, so an own goal counts for the defender. `reached` plays a stroke without an error.

A forecast of a ball knows fixed things, vehicles and land. It knows no people and no other balls.

`upon` runs the rules in the frame of a thing, for example on a ship. The field must be small beside a planet. The frame feels no centrifugal force.

`League` takes any function that plays a meeting, for example a run of a world. `quick` guesses a result from two strengths and knows no tactics. `pairs_fair` proves that up to ten members meet each other equally often.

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

Import the modules of `Presentation/Assembly` that you need. `Assembly.Validation` finds duplicates, cycles and broken links.

Add `Gamelib.Presentation.Assembly.Pairs` to compare the assembled slots in pairs.

Import `Gamelib.Presentation.Assembly.Slot` for `parts.readSlot parent slot`. The parent path must resolve. A missing final link returns `.ok none`. A link to a missing child returns `.error (.missingPart id)`. Lookup uses the first matching ID and slot. Check `parts.issues` separately with `Assembly.Validation` for duplicate declarations, cycles and broken links outside the selected path.

Use `Assembly.Slots` for `parts.slotIssues project requirements`. Each requirement gives a parent path, a slot and an optional value. To detect swapped assets with the same style and color, include the representation in the projected value. Require a mesh on the model and a sprite on the HUD. This check uses the declared metadata. The report preserves input order and duplicates. `firstSlotIssue?` stops at the first failure. Both operations also work on `parts.index`.

Use `LinkRule` to constrain the number of sources and targets and check every linked target. Use `Assembly.mount` to bind a path to a checked payload after validating the entire assembly. See [link checks](../manual/Guide/Assets/Inventory.lean).

- `Assembly.issues` reports the first cycle it finds. For `1 → 2 → 3 → 2`, the cycle is `[2, 3, 2]`.

#### Marker alignment

For impact timing, use `MarkerFacts.lagWithin` as a pair rule. Express both grid origins and the inclusive lag interval in the same unit. The rates can differ. `MarkerFacts.lag` returns the target time minus the source time or identifies which report has a missing, repeated or out-of-range marker. Tick zero belongs to a nonempty clip. A tick equal to the duration lies outside the clip.

Import `Gamelib.Verification.Inspection.Placement` to plan a target marker. `MarkerFacts.targetTicks` uses the source marker and the target grid and duration. It rounds the lower bound up and the upper bound down, then clips the range to the target duration. `MarkerFacts.closestTick` keeps a valid request or returns the closest valid tick. Neither function reads the target markers. Both return `.ok none` when the source is valid but no tick fits, and `.error` for a missing, repeated or out-of-range source marker.

To align a target with several sources, build one `MarkerFacts.constraintFor` per source. Use `MarkerFacts.commonTicks` for the intersection or `MarkerFacts.closestCommonTick` for the nearest tick in it. Both report the first invalid source by zero-based constraint index, even if earlier windows have no overlap. An empty list allows every tick in the target clip.

Import `Gamelib.Verification.Inspection.Conflict` for `MarkerFacts.placementConflict`. Source errors take precedence. For valid sources, `.ok none` means a tick fits. Otherwise the result identifies an empty clip, the first constraint that fails on its own, or a pair of disjoint windows. In `.pair i j`, constraint `i` is the first with the latest starting tick. Constraint `j` is the first whose window ends before that tick. Both indices start at zero.
