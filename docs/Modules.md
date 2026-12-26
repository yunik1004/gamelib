# Module guide

Find a [checked example](#choose-an-api-by-task), look up an [import](#module-index) or check [API limits by task](#api-behavior-and-limits).

- [Install or upgrade](#install-or-upgrade) · [Find a missing import](#find-a-missing-import)
- [Build the documentation](#build-the-documentation) · [Verify real bounds](#verify-real-bounds)
- [Manual chapters](#manual-chapters) · [Import changes](#other-import-changes) · [Source briefs](#source-briefs) · [Evaluation](#external-observations)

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

If you use individual imports, add the module in the last column to restore the listed dependencies. All names in this table start with `Gamelib.`.

| Existing import | Previously loaded indirectly | Add this import |
| --- | --- | --- |
| `Logic.Contract` or `Presentation.Lifecycle` | Specifications and reachable states | `Logic.Specification` |
| `Verification.Balance` or `Verification.Search` | Specifications | `Logic.Specification` |
| `Space.Navigation` | Entities, components, relations and requirements | `Core.Structure` |
| `Time.Ducking` | Fade samples and voice gain measurements | `Time.Fade.Voices` |
| `Time.Runs.Bookings` | Calendar indexes, capacity admission and ranking | `Time.Capacity.Calendar` |

For other missing names, save the following code in a temporary Lean file and run `lake env lean` with its path. For a file with simulations, use `lake lean`, which loads the compiled library. Replace the two quoted names with the fully qualified declarations you need.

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

For this example, add `import Gamelib.Simulation.Dynamics.Pipe` for `System.pipe` and `import Gamelib.Core.Probability.Rates` for `Distribution.rates`. The lookup identifies the defining module. Additional notation, instances or tactics may need their own imports. See [other import changes](#other-import-changes) and the notes under each area in the [module index](#module-index).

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

Find the question that is nearest to yours. The names are short: put `Gamelib.` before each one, and open the module for its limits. Many of these tools sample or search only a part of all games, so read what a result means before you call it a proof.

| Topic | I want to check … | Use | Module |
|---|---|---|---|
| Balance | the chance to win a fight, level or map, with the sampling error | `Lab.trial`, `Lab.sweep`, `Lab.Band.judge` | [Verification.Balance.Lab](../Gamelib/Verification/Balance/Lab.lean) |
| Balance | no character, class or weapon wins against all others | `Lab.lopsided`, `Lab.uncountered`, `Lab.outclassed` | [Verification.Balance.Audit](../Gamelib/Verification/Balance/Audit.lean) |
| Balance | a counter cycle (rock, paper, scissors) and the best mix of choices | `Lab.cycles`, `Lab.shares`, `Lab.rulers` | [Verification.Balance.Metagame](../Gamelib/Verification/Balance/Metagame.lean) |
| Balance | the records of all pairs, who starts, and both seats | `Lab.Pairs.of`, `Lab.openers`, `Lab.bothSeats` | [Verification.Balance.Match](../Gamelib/Verification/Balance/Match.lean) |
| Balance | more skill gives more wins, and how much of a result is luck | `Lab.skillShare`, `Lab.luckShare` | [Verification.Balance.Luck](../Gamelib/Verification/Balance/Luck.lean) |
| Balance | the numbers that a simulation should give, against the exact chance | `Lab.Forecast`, `Lab.Forecast.gap`, `Lab.Forecast.fits` | [Verification.Balance.Luck](../Gamelib/Verification/Balance/Luck.lean) |
| Balance | comebacks, and games that are decided too early | `Lab.early`, `Lab.comebacks` | [Verification.Balance.Luck](../Gamelib/Verification/Balance/Luck.lean) |
| Balance | an item, card, tower or perk that nobody needs, or that everybody takes | `Lab.dead`, `Lab.trap`, `Lab.dominant` | [Verification.Balance.Lab](../Gamelib/Verification/Balance/Lab.lean) |
| Balance | two items that are too strong together | `Lab.combos` | [Verification.Balance.Lab](../Gamelib/Verification/Balance/Lab.lean) |
| Balance | which number of the rules changes the win rate most, and a better value for it | `Lab.sway`, `Lab.brittle`, `Lab.tune` | [Verification.Balance.Lab](../Gamelib/Verification/Balance/Lab.lean) |
| Balance | jumps in power, and upgrades that change nothing | `Lab.leaps`, `Lab.flats` | [Verification.Balance.Audit](../Gamelib/Verification/Balance/Audit.lean) |
| Balance | the worth of each upgrade for its price | `Lab.stepWorth`, `Lab.deadEnds` | [Verification.Balance.Audit](../Gamelib/Verification/Balance/Audit.lean) |
| Balance | the best amount of something: how many copies, how long to wait, or an amount that is always right and no real choice | `Lab.Dial`, `Lab.Dial.verdict`, `Lab.Dial.shift` | [Verification.Balance.Dial](../Gamelib/Verification/Balance/Dial.lean) |
| Balance | the choices that no other choice beats on all measures | `Pareto.frontier` | [Core.Pareto](../Gamelib/Core/Pareto.lean) |
| Balance | a build order or a list of moves that wins, or a simple trick that breaks the game | `Lab.beam`, `Lab.PlanSpace.seek`, `Lab.absence` | [Verification.Balance.Plans](../Gamelib/Verification/Balance/Plans.lean) |
| Balance | the difficulty curve of a list of levels: targets, rests, new things and near losses | `Lab.offTarget`, `Lab.restless`, `Lab.crowdedDebuts`, `Lab.nearLosses` | [Verification.Balance.Levels](../Gamelib/Verification/Balance/Levels.lean) |
| Balance | how a level changes with one or two moves more or less | `Lab.winsIn`, `Lab.limitFor`, `Lab.around` | [Verification.Balance.Levels](../Gamelib/Verification/Balance/Levels.lean) |
| Balance | the length of a game or session: the typical, the shortest and the longest ones | `Lab.quantile`, `Lab.within` | [Verification.Balance.Stages](../Gamelib/Verification/Balance/Stages.lean) |
| Balance | rounds of everybody against everybody: mean places, and who wins too often | `Lab.meanPlace`, `Lab.uneven` | [Verification.Balance.Field](../Gamelib/Verification/Balance/Field.lean) |
| Balance | races with items and catch-up: the gap between the first and the last | `Racing.races`, `Racing.Heat.spread?` | [Simulation.Racing.Race](../Gamelib/Simulation/Racing/Race.lean) |
| Balance | points of a cup or party game, and whether the last round still matters | `PointMatch.play`, `PointMatch.hopeful`, `PointMatch.settled` | [Simulation.PointMatch](../Gamelib/Simulation/PointMatch.lean) |
| Balance | the best mixed strategy of a guess, such as a throw against a block | `Contest.floor?`, `Contest.ceiling?`, `Contest.learn?` | [Simulation.Showdown](../Gamelib/Simulation/Showdown.lean) |
| Balance | computer players for any game: by chance, greedy, with mistakes, with a late reaction or with a look ahead | `Lab.Game`, `Lab.Player.greedy`, `Lab.Player.slips`, `Lab.Player.reacts`, `Lab.Model.ahead` | [Verification.Balance.Players](../Gamelib/Verification/Balance/Players.lean) |
| Balance | one simple idea that beats a sensible player, such as "always attack" | `Lab.Arena.ideas`, `Lab.beaters` | [Verification.Balance.Players](../Gamelib/Verification/Balance/Players.lean) |
| Balance | skill of the player against a lead by equipment, level or luck | `Lab.Ladder`, `Lab.Ladder.split` | [Verification.Balance.Edge](../Gamelib/Verification/Balance/Edge.lean) |
| Balance | ranked play: how many matches until a rating fits the strength | `Rating.Rule.track`, `Rating.settled`, `Rating.ordered` | [Simulation.Rating](../Gamelib/Simulation/Rating.lean) |
| Balance | many games with a large table: one copy for each worker | `Lab.sweepWith` | [Verification.Balance.Sample](../Gamelib/Verification/Balance/Sample.lean) |
| Fights | frame data: startup, active, recovery, cancels and the frame of a hit | `Combat.Action`, `Combat.Action.phase`, `Combat.Action.canCancel`, `Combat.Action.connects` | [Simulation.Combat](../Gamelib/Simulation/Combat.lean) |
| Fights | an endless combo or another chain that never stops: the longest run of actions | `System.longestRun`, `System.findRunOver` | [Verification.LoopRoute](../Gamelib/Verification/LoopRoute.lean) |
| Fights | the strongest combo, or the highest value that play can reach | `System.peak`, `System.peakBy` | [Verification.Reachability.Peak](../Gamelib/Verification/Reachability/Peak.lean) |
| Fights | hit chance, critical hits, a counterattack and the chance to defeat a target in some attacks | `Chances`, `Chances.map`, `Chances.chance` | [Core.Probability.Chances](../Gamelib/Core/Probability/Chances.lean) |
| Fights | an action battle of one hero against waves of enemies on a real map | `Blockout.Brawl` | [Space.Blockout.Brawl](../Gamelib/Space/Blockout/Brawl.lean) |
| Fights | a team shooter: angles, rotations and win rates of both sides on a real map | `Blockout.Skirmish`, `Blockout.Skirmish.rate` | [Space.Blockout.Skirmish](../Gamelib/Space/Blockout/Skirmish.lean) |
| Fights | tower defense: paths, towers, waves, leaks and money | `Siege`, `Siege.run`, `Siege.rate` | [Simulation.Siege](../Gamelib/Simulation/Siege.lean) |
| Fights | which part of a path each tower covers | `Siege.Site.cover`, `Siege.Site.shares`, `Siege.Site.issues` | [Simulation.Siege.Site](../Gamelib/Simulation/Siege/Site.lean) |
| Fights | a turn-based squad battle on cells: hit chance, strike back, ready shots, waves and mission goals | `BoardBattle.Rules.play`, `BoardBattle.Rules.faults`, `BoardBattle.Hit.fellsIn` | [Simulation.BoardBattle](../Gamelib/Simulation/BoardBattle.lean) |
| Fights | the cells that an enemy can hit next turn, and starts that an enemy already sees | `BoardBattle.Site.threat`, `BoardBattle.Site.seenStarts`, `BoardBattle.Site.ambushes` | [Simulation.BoardBattle.Classes](../Gamelib/Simulation/BoardBattle/Classes.lean) |
| Fights | frame data of a fighting game: advantage after a hit or a guard, unsafe moves and what punishes them | `Bout.Rules.frames`, `Bout.Rules.advantage`, `Bout.Rules.unsafe_`, `Bout.Rules.punishers` | [Simulation.Bout.Frames](../Gamelib/Simulation/Bout/Frames.lean) |
| Fights | the strongest combo, a combo without an end and the spare ticks for each input | `Bout.Rules.strongest`, `Bout.Rules.endless`, `Bout.Rules.slack` | [Simulation.Bout.Combo](../Gamelib/Simulation/Bout/Combo.lean) |
| Fights | a guard that sees a player in a cone, with walls between them | `Sight.inCone`, `Sight.sees` | [AI.Perception](../Gamelib/AI/Perception.lean) |
| Cards and chance | card battles in a run, and endless plays in one turn | `CardFight`, `CardFight.Rules.loops` | [Simulation.CardFight](../Gamelib/Simulation/CardFight.lean) |
| Cards and chance | the odds of an opening hand, also after a mulligan | `Deck.probabilityAt`, `Deck.openingChance` | [Core.Deck](../Gamelib/Core/Deck.lean) |
| Cards and chance | loot tables and drop rates | `Distribution`, `Distribution.auditRates`, `Distribution.probability` | [Core.Distribution](../Gamelib/Core/Distribution.lean) |
| Cards and chance | pity counters and guaranteed drops after bad luck | `FirstHit.guarantee`, `FirstHit.expectedAttempts`, `FirstHit.probabilityWithin` | [Core.FirstHit](../Gamelib/Core/FirstHit.lean) |
| Cards and chance | the worst price of a drawn card, and rewards that only money reaches | `Lab.Banner.worst`, `Lab.paywalled` | [Verification.Balance.Timed](../Gamelib/Verification/Balance/Timed.lean) |
| Economy | an endless money loop: buy, craft and sell for a profit | `System.profitable`, `System.opportunity` | [Verification.Balance.Cash](../Gamelib/Verification/Balance/Cash.lean) |
| Economy | no recipe loop makes items from nothing | `Exchange.audit` | [Verification.Production](../Gamelib/Verification/Production.lean) |
| Economy | the raw materials that an order needs, and the steps to make it | `Exchange.requiredFor`, `Exchange.plan` | [Verification.Production](../Gamelib/Verification/Production.lean) |
| Economy | how many machines of each kind a factory needs: exact recipe ratios, also with loops and by-products | `RecipeBook.runs?`, `RecipeBook.machinesFor?`, `RecipeBook.perfect` | [Simulation.RecipeBook](../Gamelib/Simulation/RecipeBook.lean) |
| Economy | a system of linear equations with exact fractions | `Linear.solve`, `Linear.satisfies` | [Core.Linear](../Gamelib/Core/Linear.lean) |
| Economy | any fixed machine without a player that jams or repeats: deadlock and steady rate | `Orbit.scan`, `Orbit.firstRepeat?`, `Orbit.after` | [Verification.Orbit](../Gamelib/Verification/Orbit.lean) |
| Economy | a factory with belts, splitters and power: throughput, jams and the bottleneck | `Belts.rate?`, `Belts.stuck?`, `Belts.bottlenecks`, `Belts.halts` | [Simulation.Belts](../Gamelib/Simulation/Belts.lean) |
| Economy | growth by purchases, as in a factory or an idle game, without places, people or roads: build orders, long waits and offers that nobody buys | `Expansion.run`, `Expansion.Rule.payback`, `Expansion.State.longestWait`, `Expansion.State.never` | [Simulation.Expansion](../Gamelib/Simulation/Expansion.lean) |
| Economy | a kitchen or workshop with cooks, stations and orders: jams and the bottleneck | `Workshop.jams`, `Workshop.Engine.pinches`, `Workshop.useless` | [Simulation.Workshop.Audit](../Gamelib/Simulation/Workshop/Audit.lean) |
| Economy | a shop of permanent upgrades: items that nobody can ever buy, and long times without a purchase | `Career.Shop.stuck`, `Career.walls`, `Career.drought` | [Verification.Balance.Career](../Gamelib/Verification/Balance/Career.lean) |
| Economy | money over the rounds of a match, and the recovery after a loss | `RoundEconomy.report`, `RoundEconomy.recovery` | [Simulation.RoundEconomy](../Gamelib/Simulation/RoundEconomy.lean) |
| Economy | the value after many levels of growth (compound growth, not crops) | `Growth.value` | [Core.Growth](../Gamelib/Core/Growth.lean) |
| Economy | the days of a farm or a village life: energy, time, crops, animals and tools that pay back | `DayLife`, `DayLife.step` | [Simulation.DayLife](../Gamelib/Simulation/DayLife.lean) |
| Economy | the profit of a crop and the last day to plant it | `Grower.harvests` | [Simulation.Grower](../Gamelib/Simulation/Grower.lean) |
| Economy | the reserve that a bad season needs | `Budget.required` | [Core.Budget](../Gamelib/Core/Budget.lean) |
| Progress | a player can become stuck for ever: soft lock | `System.recovery`, `System.worstRecovery` | [Verification.Recovery](../Gamelib/Verification/Recovery.lean) |
| Progress | what a skill tree or research tree opens, and what stays closed | `Unlock.closure`, `Unlock.blocked`, `Unlock.plan?` | [Logic.Unlock](../Gamelib/Logic/Unlock.lean) |
| Progress | keys, doors and abilities of a large map: the order, and items that can be missed | `AreaMap.walkthrough`, `AreaMap.softlock`, `AreaMap.issues` | [Space.AreaMap](../Gamelib/Space/AreaMap.lean) |
| Progress | a campaign over days with stars, lives and gates | `Campaign.Road.travel`, `Campaign.quits`, `Campaign.walls` | [Verification.Balance.Campaign](../Gamelib/Verification/Balance/Campaign.lean) |
| Progress | the first session: the order of lessons and the time of each one | `DesignDoc.Flow`, `DesignDoc.guardBriefFlow` | [Tactic.Brief.Flow](../Gamelib/Tactic/Brief/Flow.lean) |
| Progress | the time limit of an event, late results and rewards (not the seasons of a year) | `Season`, `Season.settle` | [Simulation.Season](../Gamelib/Simulation/Season.lean) |
| Progress | a match-three board: goals out of reach, dead boards and cascades | `TileMatch.Engine.unreached`, `TileMatch.cascadeShare`, `TileMatch.Engine.games` | [Simulation.TileMatch](../Gamelib/Simulation/TileMatch.lean) |
| Progress | friendship, mood or reputation that rises and falls each day: days to each level | `Bond`, `Bond.run` | [Simulation.Bond](../Gamelib/Simulation/Bond.lean) |
| Progress | a squad that stays between missions: permanent loss, recruits, pay and the cost of one bad loss | `Roster.run`, `Roster.rate`, `Roster.sting` | [Verification.Balance.Roster](../Gamelib/Verification/Balance/Roster.lean) |
| Progress | offers of upgrades during one run: slots, conditions, and upgrades that no order of offers reaches | `Perk.offer`, `Perk.issues` | [Simulation.Perk](../Gamelib/Simulation/Perk.lean) |
| Story and time | timetables of villagers, suspects or guards: who is where at which hour | `CaseFile`, `CaseFile.visit?`, `CaseFile.issues`, `CaseFile.gaps` | [Simulation.CaseFile](../Gamelib/Simulation/CaseFile.lean) |
| Story and time | who saw or knows something, and which statement is false | `CaseFile.knows`, `CaseFile.exposes`, `CaseFile.statementFaults` | [Simulation.CaseFile](../Gamelib/Simulation/CaseFile.lean) |
| Story and time | appointments that must not overlap or need a free person | `Agenda.optimize`, `Agenda.timetable` | [Time.AgendaPlan](../Gamelib/Time/AgendaPlan.lean) |
| Story and time | a talk uses a fact that the player does not know yet | `Dialogue.Script.auditKnowledge`, `Dialogue.Script.conflict?` | [Verification.DialogueKnowledge](../Gamelib/Verification/DialogueKnowledge.lean) |
| Story and time | the days on which an event or shop is open | `Window.ofYmd?`, `Window.activeYmd?` | [Time.Schedule.DateWindow](../Gamelib/Time/Schedule/DateWindow.lean) |
| Story and time | something that repeats every few days or ticks | `Cycle.due`, `Cycle.count` | [Time.Schedule](../Gamelib/Time/Schedule.lean) |
| Story and time | spawn times of enemy waves | `Wave.Group`, `Wave.schedule`, `Wave.count` | [Time.Wave](../Gamelib/Time/Wave.lean) |
| Story and time | energy, lives or charges that return with time | `Recharge`, `Recharge.State.waitFor`, `Recharge.replay` | [Time.Recharge](../Gamelib/Time/Recharge.lean) |
| Story and time | lap times, target times and ghosts | `TimeTrial.run`, `TimeTrial.finish` | [Time.TimeTrial](../Gamelib/Time/TimeTrial.lean) |
| Story and time | seasons, weekdays, opening hours, weather and festivals: when something is possible, and days without a rule | `Almanac.When`, `Almanac.When.next?`, `Almanac.earliest` | [Time.Almanac](../Gamelib/Time/Almanac.lean) |
| Story and time | short lines, greetings and ranked alarms that repeat too soon or that nobody ever hears | `Chatter` | [Simulation.Chatter](../Gamelib/Simulation/Chatter.lean) |
| Maps | a map of solids in meters can be played from start to goal | `Blockout.Trail`, `Blockout.Trail.run?` | [Space.Blockout.Play](../Gamelib/Space/Blockout/Play.lean) |
| Maps | a player can never leave the map or reach a forbidden place (proof) | `Blockout.Trail.shut`, `Blockout.Trail.bars`, `Blockout.Trail.limits` | [Space.Blockout.Limits](../Gamelib/Space/Blockout/Limits.lean) |
| Maps | rooms, doors and windows in real sizes | `Plan`, `Plan.issues`, `Plan.reached` | [Space.Blockout.Plan](../Gamelib/Space/Blockout/Plan.lean) |
| Maps | a line of sight between two points of a map: cover, guards and vision | `Blockout.Scene.clear`, `Blockout.sees`, `Blockout.Guard.notices` | [Space.Blockout.Trek](../Gamelib/Space/Blockout/Trek.lean) |
| Maps | puzzles that need two players or a switch | `Blockout.Crew`, `Blockout.Crew.issues`, `Blockout.Crew.alone` | [Space.Blockout.Crew](../Gamelib/Space/Blockout/Crew.lean) |
| Maps | the cells that a unit can reach, with a price for each terrain | `LeastPath.table`, `LeastPath.cheapest` | [Core.LeastPath](../Gamelib/Core/LeastPath.lean) |
| Maps | the cheapest path if each step has another price: terrain, time or danger | `System.cheapestBy`, `System.cheapest` | [Verification.CostRoute](../Gamelib/Verification/CostRoute.lean) |
| Maps | the shortest path on rooms or cells | `Network.route`, `Network.failedEdges` | [Space.Route](../Gamelib/Space/Route.lean) |
| Maps | a hexagon board | `Hex.distance`, `Hex.neighbors` | [Space.Hex](../Gamelib/Space/Hex.lean) |
| Maps | a road or race track: a closed loop, its length, corners and width | `Road.close?`, `Road.Lane.radius?`, `Road.Lane.total` | [Space.Road](../Gamelib/Space/Road.lean) |
| Maps | lap times, and the gain of the racing line over the middle of the road | `Vehicle.lapTime`, `Road.Lane.racing` | [Simulation.Racing.Driver](../Gamelib/Simulation/Racing/Driver.lean) |
| Maps | a vehicle: time to top speed, stopping distance, drift boosts, and zigzag that is faster than the straight way | `Vehicle.timeTo`, `Vehicle.stopping`, `Vehicle.snake` | [Simulation.Racing.Vehicle](../Gamelib/Simulation/Racing/Vehicle.lean) |
| Maps | a shortcut and the way around it | `Racing.Course.detour`, `Racing.Swap` | [Simulation.Racing.Course](../Gamelib/Simulation/Racing/Course.lean) |
| Maps | the top of a jump, a low ceiling, and the speeds that land on a platform | `Motion.Jump.apex`, `Motion.Jump.clears`, `Motion.Jump.speeds?` | [Physics.Jump](../Gamelib/Physics/Jump.lean) |
| Maps | furniture, machines or buildings on a grid: overlap, free way to each piece, reach and one more layout | `Placement.Rules.faults`, `Placement.Rules.unreached`, `Placement.uncovered`, `Placement.Rules.arrange?` | [Space.Placement](../Gamelib/Space/Placement.lean) |
| Maps | random resource patches with a fair start: enough of each kind near the home | `Deposit.Land.make?`, `Deposit.Land.faults`, `Deposit.Land.failing` | [Space.Deposits](../Gamelib/Space/Deposits.lean) |
| Maps | a co-op room that really needs all players, for every way to play and not only for a search | `Blockout.Crew.bound`, `Blockout.Crew.verdict` | [Space.Blockout.Crew.Bound](../Gamelib/Space/Blockout/Crew/Bound.lean) |
| Maps | movement range on square or hex cells with terrain costs, cover, chokepoints and areas that are cut off | `Board.range`, `Board.chokepoints`, `Board.cutOff`, `Board.covered` | [Space.Board](../Gamelib/Space/Board.lean) |
| Maps | the range of a jump or a throw without wind and without bounce | `Vehicle.leap` | [Simulation.Racing.Vehicle](../Gamelib/Simulation/Racing/Vehicle.lean) |
| Maps | more people or goods than a street or a door can hold, for routes that you give | `Network.failedEdges` | [Space.Route](../Gamelib/Space/Route.lean) |
| Maps | the cells of a street or a wall that the player drags with the mouse | `Placement.trail` | [Space.Placement](../Gamelib/Space/Placement.lean) |
| Maps | cells, cover and sight for a game on a board, read from solids in meters | `Board.Layout.ground` | [Space.Board.Solids](../Gamelib/Space/Board/Solids.lean) |
| Maps | a timed way past things that repeat, such as traps or moving floors | `PhasePlan.route` | [Space.PhasePlan](../Gamelib/Space/PhasePlan.lean) |
| Camera | subjects in the picture, their size on the screen and a crossed line | `Viewpoint.faults`, `Viewpoint.fills`, `Viewpoint.jumps` | [Space.Viewpoint](../Gamelib/Space/Viewpoint.lean) |
| Camera | a camera that keeps two or more targets in the frame | `CameraRig.frame`, `CameraRig.follow` | [Space.Framing](../Gamelib/Space/Framing.lean) |
| Camera | a camera behind a runner or a vehicle: the way ahead stays visible | `Viewpoint.Chase.along`, `Viewpoint.Chase.blind`, `Viewpoint.warning` | [Space.Viewpoint](../Gamelib/Space/Viewpoint.lean) |
| Camera | camera shake that hides the player or a target | `CameraShake.firstSettingIssue?` | [Space.CameraShake](../Gamelib/Space/CameraShake.lean) |
| Camera | the size of a thing in the picture at a zoom level | `CameraRig.Shot.projectBox` | [Space.Zoom.Projection](../Gamelib/Space/Zoom/Projection.lean) |
| Controls | two actions use the same button, or an action has none | `Keymap.conflicts`, `Keymap.missing` | [Interaction.Rebinding](../Gamelib/Interaction/Rebinding.lean) |
| Controls | two actions of one moment need the same finger | `Grasp.clashes`, `Grasp.missing`, `Grasp.faults` | [Interaction.Grasp](../Gamelib/Interaction/Grasp.lean) |
| Controls | input buffer and late or early presses | `InputBuffer.select`, `InputBuffer.dispatch` | [Interaction.Buffer](../Gamelib/Interaction/Buffer.lean) |
| Controls | drag and drop of items or tiles | `DragDrop.resolve`, `DragDrop.hit` | [Interaction.DragDrop](../Gamelib/Interaction/DragDrop.lean) |
| Controls | notes of a rhythm game: fingers, timing windows and difficulty | `LaneChart.plan?`, `LaneChart.grade`, `LaneChart.Chart.rate` | [Interaction.LaneChart](../Gamelib/Interaction/LaneChart.lean) |
| Controls | a minigame in which the player keeps a moving target in a ring, such as fishing | `Tracking` | [Interaction.Tracking](../Gamelib/Interaction/Tracking.lean) |
| Controls | a press at the right moment: a swing meter, a quick-time event, a parry or a click with a normal error | `LaneChart.grade`, `LaneChart.wobble`, `LaneChart.Rig` | [Interaction.LaneChart](../Gamelib/Interaction/LaneChart.lean) |
| Controls | a guard against a press by accident, for example when a choice appears during a fight | `Timeline.debounce` | [Time.Schedule.Debounce](../Gamelib/Time/Schedule/Debounce.lean) |
| Controls | inputs with a direction path or a charge, and an input that gives a wrong move | `CommandInput.moves`, `CommandInput.mistaken` | [Interaction.CommandInput](../Gamelib/Interaction/CommandInput.lean) |
| Interface | a menu, shop or pause screen: every page opens and returns, and the number of presses | `Menu.Nav.faults`, `Menu.Nav.quickest` | [Interaction.Menu.Flow](../Gamelib/Interaction/Menu/Flow.lean) |
| Interface | text or buttons that overlap, leave the screen or are hard to read | `Menu.Screen.faults`, `Menu.Screen.hit` | [Interaction.Menu.Screen](../Gamelib/Interaction/Menu/Screen.lean) |
| Interface | a radial menu | `Menu.Ring.radius?`, `Menu.Ring.place` | [Interaction.Menu.Ring](../Gamelib/Interaction/Menu/Ring.lean) |
| Interface | the size of text or a button for the eye on a phone or TV | `Menu.Device.arcOf`, `Menu.Device.small` | [Interaction.Menu.Style](../Gamelib/Interaction/Menu/Style.lean) |
| Interface | colors that color-blind players confuse | `Menu.Vision.apart`, `Menu.Style.confused` | [Interaction.Menu.Style](../Gamelib/Interaction/Menu/Style.lean) |
| Interface | contrast of text and background | `SRGB.contrast`, `SRGB.inkContrast` | [Interaction.SRGB](../Gamelib/Interaction/SRGB.lean) |
| Interface | flashes that can cause a seizure | `Menu.Flash.report`, `Menu.Flash.Report.safe` | [Interaction.Menu.Flash](../Gamelib/Interaction/Menu/Flash.lean) |
| Interface | an exact fraction as a decimal number for a formula | `Menu.real` | [Interaction.Menu.Shape](../Gamelib/Interaction/Menu/Shape.lean) |
| Look and sound | many sounds at the same time: which sound stops and which one stays | `VoicePool.Stealing.frames`, `VoicePool.Grouped.shortfalls`, `VoicePool.Grouped.minimumFor` | [Time.VoiceStealing](../Gamelib/Time/VoiceStealing.lean) |
| Look and sound | music that becomes quiet under a voice | `Duck.attenuation`, `Duck.firstUncovered` | [Time.Ducking](../Gamelib/Time/Ducking.lean) |
| Look and sound | every event has a cue in time that can be seen and heard | `CuePlan.issues`, `CuePlan.accepts` | [Presentation.Feedback](../Gamelib/Presentation/Feedback.lean) |
| Look and sound | the time to read a caption | `Caption.readingShortfalls`, `Caption.audit` | [Presentation.Captions](../Gamelib/Presentation/Captions.lean) |
| Look and sound | places that a lamp lights and places in its shadow | `Spotlight.sample`, `Spotlight.illumination` | [Presentation.SceneLighting](../Gamelib/Presentation/SceneLighting.lean) |
| Look and sound | a noise that goes through rooms and doors | `RoomAudio.path` | [Presentation.RoomAudio](../Gamelib/Presentation/RoomAudio.lean) |
| Play and code | every state that play can reach follows a rule, or the shortest way to break it | `System.findStateIssue`, `System.findRoute` | [Verification.Reachability](../Gamelib/Verification/Reachability.lean) |
| Play and code | the behavior of an enemy, and a plan that reaches its goal | `Behavior.selector`, `Behavior.shadowed`, `System.plan` | [AI.Planning](../Gamelib/AI/Planning.lean) |
| Play and code | undo and redo | `Undo.record`, `Undo.undo?`, `Undo.redo?` | [Simulation.Undo](../Gamelib/Simulation/Undo.lean) |
| Play and code | online play with rollback after a late input | `System.predict`, `System.Prediction.correct` | [Simulation.Prediction](../Gamelib/Simulation/Prediction.lean) |
| Play and code | a saved game that loses a part of the state | `SaveCodec.findLoss`, `SaveCodec.firstLoss` | [Verification.Save](../Gamelib/Verification/Save.lean) |
| Play and code | the design brief has all topics, links and samples, and each sample can fail | `DesignDoc.guardBrief`, `DesignDoc.guardBriefMap`, `DesignDoc.guardBriefSamples` | [Tactic.Brief](../Gamelib/Tactic/Brief.lean) |
| Play and code | an order by several keys, such as the turn order or the places with ties | `preferBy` | [Logic.Ranking](../Gamelib/Logic/Ranking.lean) |

### Manual chapters

- [Modeling game systems](../manual/Guide/Modeling.lean)
- [Verification guide](../manual/Guide/Verification.lean)
- [Checking finite games](../manual/Guide/Finite.lean)
- [Planning routes and AI behavior](../manual/Guide/Planning.lean)
- [Economy and production](../manual/Guide/Economy.lean)
- [Recharge and cooldowns](../manual/Guide/Recharge.lean)
- [Show a dash recharge on the HUD](../manual/Guide/Dash.lean)
- [Platform jumps and moving surfaces](../manual/Guide/Platforming.lean)
- [Layout and scrolling](../manual/Guide/Layout.lean)
- [Input and focus](../manual/Guide/Controls.lean)
- [Dialogue, localization and captions](../manual/Guide/Text.lean)
- [Character assets and assembly](../manual/Guide/Assets.lean)
- [Audio and channel scheduling](../manual/Guide/Audio.lean)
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
| [Deck.Encoding](../Gamelib/Core/Deck/Encoding.lean) | Encode draws by card value with a hash table and prove agreement with linear search |
| [Deck.Groups](../Gamelib/Core/Deck/Groups.lean) | Exact chances for hands with several kinds of cards at once, also after a replacement of cards and more draws |
| [Deck.Index](../Gamelib/Core/Deck/Index.lean) | Draw by remaining position, search partitioned decks and retain earlier versions |
| [Deck.Mix](../Gamelib/Core/Deck/Mix.lean) | Exact chances for a hand from a deck with several kinds of cards. Find the chance to pay for a mix of needs when each card has several ends and pays only one |
| [Deck.Probability](../Gamelib/Core/Deck/Probability.lean) | Exact match counts and probabilities for uniform hands without replacement |
| [Deck.Replay](../Gamelib/Core/Deck/Replay.lean) | Replay logs with automatic indexing, report the first invalid ticket and encode sequences with duplicate cards. [Exchange cards](../manual/Guide/Finite.lean) with `Deck.redraw?`. Supply equal numbers of valid tickets for the shrinking hand and reserve. Draw replacements before returning cards. |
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
| [Foundation.Lists](../Gamelib/Core/Foundation/Lists.lean) | Duplicate removal, filtering and bounds on sums over subsets |
| [Foundation.Sum](../Gamelib/Core/Foundation/Sum.lean) | Add one value per entry in a single pass, including repeated entries |
| [Foundation.Types](../Gamelib/Core/Foundation/Types.lean) | Tagged identifiers, quantities and closed intervals. Compare both endpoints with `==` when the endpoint type has decidable equality. Use `Interval.mapEndpoints` to evaluate a function at both ends. |
| [Frontier](../Gamelib/Core/Frontier.lean) | Indexed selection of incomparable pairs with input order and tie guarantees |
| [Grouping](../Gamelib/Core/Grouping.lean) | Duplicate removal, ordered groups, conflicting values and prepared lookups |
| [Grouping.ConflictSpec](../Gamelib/Core/Grouping/ConflictSpec.lean) | Characterize the first disagreement by its consistent prefix and prove that appending rows preserves the reported pair |
| [Grouping.Conflicts](../Gamelib/Core/Grouping/Conflicts.lean) | Check consistency per key or list every pair of positions with conflicting values |
| [Grouping.Distinct](../Gamelib/Core/Grouping/Distinct.lean) | Use `nodupIndexed` for uniqueness or `firstDuplicateIndexed?` for the first repeated value and its zero-based position. Keep the [first row per key](../manual/Guide/Transitions.lean) or the first occurrence of each value. Use `takeDistinctBy key limit rows` to stop after the first `limit` distinct keys. Zero skips all rows. Use `distinctFirstBy_cons` to remove later rows with the first key. Use `eraseDups_flatMap` to skip repeated inputs before expanding and deduplicating outputs. Use `countDistinct` to count different IDs without building a list of them. Use `missingDistinct required seen` to list missing IDs once in first requirement order. Use `completedAll required seen` when the required list must contain at least one ID. Use [`completedCatalog? total required seen`](../manual/Guide/Transitions.lean) when the catalog can hide IDs. A zero total or a different distinct count gives `none`. Check catalog membership separately. Use `completionRatio? required seen` for the exact fraction of distinct required IDs found. An empty requirement list gives `none`. The module imports `Gamelib.Core.Ramp` for the fraction. |
| [Grouping.FirstConflict](../Gamelib/Core/Grouping/FirstConflict.lean) | [Find the first disagreement](../manual/Guide/Text.lean) in one pass with a hash map |
| [Grouping.Hashed](../Gamelib/Core/Grouping/Hashed.lean) | Sum amounts, count rows or count distinct values per key. Keep duplicate values in input order with `groupValuesByKey`. |
| [Grouping.Memo](../Gamelib/Core/Grouping/Memo.lean) | [Index the first row per key](../manual/Guide/Text.lean) or cache computations that agree on equal keys |
| [Grouping.Ordered](../Gamelib/Core/Grouping/Ordered.lean) | Group rows in a tree map and find the first conflicting value per input sequence |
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
| [Probability.Indexed](../Gamelib/Core/Probability/Indexed.lean) | Merge hashable outcomes in first occurrence order after one draw or each transition |
| [Probability.Rates](../Gamelib/Core/Probability/Rates.lean) | List positive outcome probabilities and check when a nonnegative score has zero mean |
| [Probability.RatesIndexed](../Gamelib/Core/Probability/RatesIndexed.lean) | Merge hashable outcomes and list exact positive probabilities in first occurrence order |
| [Quadratic](../Gamelib/Core/Quadratic.lean) | Exact minimum times on closed intervals starting at zero and first integer deadlines with a nonpositive value |
| [Radical](../Gamelib/Core/Radical.lean) | Extract rational square roots or enclose the principal real root with a requested width |
| [Ramp](../Gamelib/Core/Ramp.lean) | Check `proportion? part total` for a share of a count. Interpolate rational values and clamp tick fractions with `Ramp.fraction`. |
| [Rate](../Gamelib/Core/Rate.lean) | Apply and compose rational rates with distinct input and output units |
| [Resources](../Gamelib/Core/Resources.lean) | Resource spending, balance conservation, batch settlement, minimum reserves and distributions with integer weights |
| [Precision](../Gamelib/Core/Precision.lean) | Round tagged rational values and bound absolute error and denominator size |
| [Rounding](../Gamelib/Core/Rounding.lean) | Floor and ceiling of signed rational values and scaled counts. `Rounding.ceilDiv` gives the minimum whole count for a positive unit size. `ceilDiv?` rejects zero size. |
| [Scale](../Gamelib/Core/Scale.lean) | Rates with units, ramps, geometric growth, rounding, clamping, expected values and probabilities |
| [StableSort](../Gamelib/Core/StableSort.lean) | Prove that filtering before or after a stable sort preserves the same sequence |
| [Spawn](../Gamelib/Core/Spawn.lean) | Start a task as `Task.spawn` does, but send its error messages to the error stream of the caller. A check can then keep the messages of a bad version quiet |
| [Stock](../Gamelib/Core/Stock.lean) | Check and deduct costs by resource kind |
| [Structure](../Gamelib/Core/Structure.lean) | Composition of entities, components and relations |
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
| [TicketSource.Wide](../Gamelib/Core/TicketSource/Wide.lean) | Fixed and automatic block widths with original word counts |
| [TicketSource](../Gamelib/Core/TicketSource.lean) | Bounded rejection sampling, generator state and replay differences |
| [Tickets](../Gamelib/Core/Tickets.lean) | All three ticket modules |
| [Tickets.Count](../Gamelib/Core/Tickets/Count.lean) | Count event tickets and characterize probabilities zero and one on positive-weight rows |
| [Tickets.Rank](../Gamelib/Core/Tickets/Rank.lean) | Read zero-based tickets, find the first ticket of each row and locate ranked matches |
| [Tickets.Replay](../Gamelib/Core/Tickets/Replay.lean) | Compare two tables and find the first change or replay failure |

#### Core imports

Import `Gamelib.Core.Grouping` for all grouping operations. Modules that use these operations now import only the parts they need. For indirect imports, add `Gamelib.Core.Grouping.Distinct` for `distinctFirst` and `distinctFirstBy`, `Gamelib.Core.Grouping.Ordered` for `groupByKey` and `keyConflict?`, or `Gamelib.Core.Grouping.Memo` for `memoBy`.

Use `countDistinctWhere accept key rows` from `Gamelib.Core.Grouping.Distinct` to [count missions with a win](../manual/Guide/Transitions.lean). It visits each row once and stores only the keys of accepted rows in a hash set. A rejected row cannot erase a previous match. With lawful equality and a compatible hash, `countDistinctWhere_eq` proves agreement with `countDistinct ((rows.filter accept).map key)`.

Use `completedAllWhere required accept key rows` from the same module to [check all objectives in one run](../manual/Guide/Transitions.lean). An empty requirement list fails. Each required ID must occur in an accepted row. Extra IDs and repeats have no effect. The check builds the same index as `countDistinctWhere`. With lawful equality and a compatible hash, `completedAllWhere_eq` proves agreement with `completedAll required ((rows.filter accept).map key)`.

Import `Gamelib.Core.Grouping.Distinct` for `matchesDistinct expected actual`. Supply a nonempty list of expected IDs. Both lists must contain the same IDs once each, in any order. With lawful equality, `matchesDistinct_iff` proves this condition using a list permutation. Use a compatible hash.

Use `uniqueBest? better rows` from `Gamelib.Core.Grouping.Distinct` to [find a sole winner](../manual/Guide/Transitions.lean). Supply a strict weak order on keys. The result is the value of the single best row. An empty list or a tie for first place gives `none`. A tie at a lower rank has no effect. Use `uniqueBest?_eq_some_iff` to prove that the winning key beats every other row.

Use `agreedBest? better rows` from `Gamelib.Core.Grouping.Distinct` to [restore a checkpoint when the newest copies agree](../manual/Guide/Transitions.lean). Supply a strict weak order on keys and lawful equality on values. In one pass, it finds the common value of all rows tied for first place. An empty list or a conflict at that rank gives `none`. Use `agreedBest?_eq_some_iff` to prove this condition.

Use `valuesFor key rows` from `Gamelib.Core.Grouping.Distinct` to [list one player's entries](../manual/Guide/Transitions.lean). It returns the values of all matching rows in input order and keeps repeats. A missing key gives `[]`. The key needs a Boolean equality test. `valuesFor_eq` proves agreement with a filter and a map. Use `groupValuesByKey` for many keys over the same rows.

Use `lookupUnique? key rows` from `Gamelib.Core.Grouping.Distinct` to [load one checkpoint per profile](../manual/Guide/Transitions.lean). It returns `none` if the key is absent or occurs more than once. Identical rows count separately. Other keys can repeat. Only the key needs a Boolean equality test.

Use `lookupExclusive? key rows` from `Gamelib.Core.Grouping.Distinct` to [check a controller assignment](../manual/Guide/Transitions.lean). The key must appear once. Its value must also appear once. A missing key or a duplicate on either side gives `none`. Unrelated duplicates have no effect. Both types need Boolean equality.

Use `uniqueRowsBy key rows` from `Gamelib.Core.Grouping.Hashed` to keep rows whose key occurs once. It builds one count table and preserves input order. With lawful key equality, `uniqueRowsBy_eq_filter` proves that the result matches a filter on key counts.

Use `lookupUniqueMany? keys rows` from `Gamelib.Core.Grouping.Hashed` to [load scores in roster order](../manual/Guide/Transitions.lean). The function builds one index for a nonempty request. Repeated requests repeat the value. A missing or duplicate row for any requested key gives `none`. Empty requests give `some []`. Import `Gamelib.Core.Grouping` for `lookupUniqueMany?_eq_mapM`. With lawful key equality, the theorem proves agreement with individual lookups.

Use `sumByKey key amount rows` from `Gamelib.Core.Grouping.Hashed` to [sum damage per turn](../manual/Guide/Transitions.lean). Each row adds a natural number to its key's total. Repeated rows count each time. With lawful key equality, `sumByKey_lookup` proves agreement with a sum over matching rows. By `mem_sumByKey`, the table contains each key in the input, including keys with total zero. Read `[k]?` to distinguish `some 0` from `none`.

Use `countDistinctByKey key value rows` from `Gamelib.Core.Grouping.Hashed` to count distinct values per key. Read an absent key with `[k]?.getD 0`. With lawful equality, `countDistinctByKey_lookup` gives the size of the value set for that key. The module also imports `Std.Data.HashSet`.

Import `Gamelib.Core.Grouping.Hashed` for `countByKey key rows` and `groupValuesByKey key value rows`. The former stores counts. With lawful key equality, `countByKey_lookup` identifies the count at each key, taking zero for missing keys. The latter stores values. Pass `id` as the value function to retain whole rows. With lawful key equality, `groupValuesByKey_lookup` gives the list for one key in input order. Hash map iteration does not guarantee key order. Import `Gamelib.Core.Grouping.Ordered` directly if you previously used `groupByKey` through `Gamelib.Presentation.Captions`. Caption timing now groups rows by booking in a hash map and visits bookings in their original order.

Use `Gamelib.Core.Budget` for ordered cash flows and `Gamelib.Core.Stock` for quantities by resource kind. `Gamelib.Core.Resources` imports both and `Gamelib.Core.Distribution`. Add `Resources` if you used its other definitions through `Verification.Balance.Cash`, `Verification.Economy` or `Simulation.Exchange.Basic`. The full `Gamelib.Simulation.Exchange` import includes it.

Use `Budget.statement?` for the closing balance, total receipts and total spending. The opening balance contributes to neither total. Every positive change counts as a receipt, including a refund. Every negative change counts as spending. A negative opening or intermediate balance rejects the batch. Continue with `Budget.Statement.apply?` to keep prior totals.

Use `Gamelib.Core.Rate` for unit conversions and `Gamelib.Core.Growth` for opening schedules and geometric growth. `Gamelib.Verification.Balance.Growth` adds reward jump checks. To recover the other scale definitions previously available through that module, `Tactic.Core` or `Tactic.Verification`, add `Gamelib.Core.Scale`. The full `Gamelib.Verification.Balance` and `Gamelib.Tactic` imports include it.

Import `Gamelib.Core.Lineup` for the full draw and replay API. Use `Gamelib.Core.Lineup.Draw` for tickets alone, `Gamelib.Core.Lineup.Schedule` for keyed schedules, `Gamelib.Core.Lineup.Slot` for one slot or `Gamelib.Core.Lineup.Probability` for exact odds. The [event schedule examples](../manual/Guide/Finite.lean) use zero-based slots. The slot index can differ from the key assigned to it.

Import `Gamelib.Core.Distribution` for weighted rows, ticket draws, means and event probabilities. Compiled means and probabilities accumulate both totals in one pass and skip zero-weight rows. Use `expectationGiven?` or `probabilityGiven?` for a single conditional query. Use `given` to retain the filtered rows, including matching zero-weight rows when the total is positive. `Core.Deck`, `Core.Tickets.Count`, `Core.Probability.Expectation` and `Simulation.Policy` now depend on this module. `Core.Modifier` and `Time.BoundedRate` import `Core.Tuning`, and `Core.Slider` imports `Core.Rounding`. If you used one of those imports for rates, growth or stock operations, import `Gamelib.Core.Scale` directly.

Import `Gamelib.Verification.Model.Shortest` for path search without temporal evaluation. It imports `Model.Basic`, `Space.Network` and `Space.Route`. Add `Gamelib.Verification.Model` for the full temporal API. `Gamelib.Verification.Witness` still includes both. For trap witnesses alone, use `Gamelib.Verification.Model.Softlock`.

`Gamelib.Verification.Generation` combines the generator audit with `Gamelib.Verification.Model`, which includes `Model.playable` from `Gamelib.Verification.Model.CTL`. Import `Gamelib.Verification.Search` directly if you relied on its search functions through `Generation`. For weighted checks alone, use `Gamelib.Verification.Generation.Screen`. Import `Gamelib.Core.Probability.Conditional` for Bayes’ rule and ticket recovery.

Use `Gamelib.Core.Probability.Expectation` for `Distribution.expectation_add` and `Distribution.expectation_congr`. The latter only requires equal scores on positive-weight entries. Import `Gamelib.Core.Tickets.Count` for both orders of the complement sum, `probability_add_complement` and `probability_compl`. Importing `Gamelib.Core.Variation` still provides all four lemmas.

Use `Gamelib.Core.Probability` for the full distribution API, including `Gamelib.Core.Tickets`. Both keep the `Gamelib.Distribution` namespace. If you relied on `Gamelib.Core.Probability` for `Rate`, `Growth`, `Stock` or `Quantity`, add `Gamelib.Core.Scale`. Add `Gamelib.Core.Foundation.Checks` for `Check`. Modules that use weighted draws import the operations they need. Add `Gamelib.Core.Probability.Expectation` for `certain` and `percent` with a policy or first-hit schedule. Add `Gamelib.Core.Probability.Rates` for `rates` after an attempt replay, or `Gamelib.Core.Tickets.Replay` for `firstReplayFailure` with a ticket source.

Use `Distribution.auditRates` for exact probabilities of disjoint events that cover all outcomes. It reports the first rate outside the closed interval from zero to one. If all rates are in range, it reports a total other than one. Each row counts once, including repeated keys. Rounding can change the total.

For raw rows, `Distribution.ofEntries?` accepts exactly the tables with positive `totalWeight`. It preserves duplicates and zero-weight rows. Both functions accumulate weights without expanding the tickets. `Distribution.given` keeps the matching rows in order if their total weight is positive.

For exact probabilities on large tables, import `Gamelib.Core.Probability.RatesIndexed` and use `Distribution.ratesIndexed`. The theorem `ratesIndexed_eq` proves equality with `rates`, including the order of outcomes that first appear with zero weight.

Use `ProbabilityText.matchesRates` from `Gamelib.Presentation.ProbabilityText` to compare a proposed exact table with numeric labels. Supply disjoint events that cover all outcomes. Rows must match in length, order and key. Repeated keys keep separate rows. Use `RateLabel.exact` for fractions. For a rounded label, use `RateLabel.rounded count scale` with a positive scale. A display of 9.5% uses 95 and 1000. The lower midpoint belongs to the label. The upper midpoint belongs to the next label. A match cannot identify the actual draw table.

For display text, import `Gamelib.Presentation.ProbabilityText`. Use `ProbabilityText.labelsIndexed` for hashable IDs or `ProbabilityText.labels` when you only have decidable equality. Both return the same strings in the same order for any formatter.

Compiled `ProbabilityText.audit` starts with a list of accumulated weights. If more rows follow the ninth distinct ID, the audit passes the accumulated weights unchanged to the hash table merge. It keeps IDs with zero weight and processes only the remaining rows. If the ninth ID first appears on the last row, the merge finishes in the list. The audit reports the first incorrect row. If only labels are missing, the hash table traversal determines which missing ID it reports.

Use `ProbabilityText.auditOrdered` to report the first missing ID in label order. Both audits accept the same displays in any row order. For other keyed tables, pass the reference list and the supplied rows to `TableAudit.diagnoseOrdered`. A repeated reference ID keeps its first position and its last value. Compiled code removes matching keys as it checks supplied rows. If keys remain, it searches the reference list for the first remaining key without indexing the supplied rows again. The theorem `TableAudit.diagnoseOrdered_evidence` proves that every earlier reference ID appears in the supplied rows when the audit reports a missing key.

Import `Gamelib.Simulation.StandingIndex.Basic` for scene updates and lookups. `Gamelib.Simulation.StandingIndex.Save` adds checkpoints and replay. `Gamelib.Simulation.StandingIndex.Checked` adds hash-based history checks and diagnostics. Existing imports of `Gamelib.Simulation.StandingIndex` still provide all three modules.

Use `Standing.sharedKey?` for a relationship that both actors share. It requires a linear order on IDs. It returns the smaller ID first and returns `none` for equal IDs. Keep ordered pairs for directed relationships.

For relationship checkpoints, `Standing.Index.save` returns hash table order. Use `Standing.Index.saveSorted` with a total, transitive, antisymmetric key comparison for reproducible rows. Sorting preserves cause order. An explicitly stored starting entry remains distinct from an absent key even when both give the same reading. `saveSorted_load_perm` proves that reloading any permutation of the saved rows and sorting again gives the same result.

Compiled `Standing.Index.load?` checks rows in input order and stops on a duplicate key, an out-of-range level or a repeated cause in one history. It reuses the key table on success. Colliding hashes can slow the key check. Cause histories need only decidable equality, so checking one long history can still take quadratic time. Evaluating `decide (Standing.Index.Accepts rules rows)` directly uses the list checks.

Use `Standing.Index.loadIndexed?` when cause IDs support hashing. It checks histories of up to eight causes with the list check and longer histories with a fresh hash set per row. A cause can occur in multiple rows. The theorem `loadIndexed?_eq` proves equality with `load?` for both successful loads and rejected inputs.

Use `Standing.Index.loadChecked` for a restored index or a diagnostic with the row number and key. It requires hashable cause IDs. The first invalid row wins. Within that row the loader reports a duplicate key before an out-of-range level or a repeated cause. A level error includes the actual value and both inclusive bounds. A cause error identifies the first repeat and its position in the history. Both positions start at zero. `loadChecked_evidence` proves that all preceding rows pass validation. Detecting an omitted row still requires a trusted reference.

Use `Gamelib.Core.Probability.Indexed` for `compactIndexed` with decidable equality and hashable outcomes. It sums weights in a hash table and visits each distinct outcome in first occurrence order, even if its first row has weight zero. `compactIndexed_eq` proves equality with `compact`, including row order and the common divisor. The equality-only `compact` scans the accumulated outcomes for each row, which can take quadratic time when many outcomes differ. Hash collisions can also make `compactIndexed` slow. Compiled `Distribution.plusCost` and `FirstHit.Streak.advance` use the index when a merge has more than 64 input rows. Both construct the rows before merging them. A large table with few distinct outcomes can still favor a list scan.

`Probability.Indexed` also imports `Probability.Evolution`. Use `evolveIndexed` for many distinct hashable states. It merges rows after each transition and preserves the cycle detection in `evolve`. The two functions return identical ordered weights. `FirstHit.Rewards` imports `Probability.Indexed` for `rewardsIndexed`, `advanceRewardsIndexed` and `RewardPolicy.outcomesIndexed`. Only the inventory needs a hash function. Storing complete histories can still require exponentially many states.

To replace detailed states with a summary, use `Distribution.expectation_evolve_project` or `Distribution.probability_evolve_project`. Prove that one transition preserves the expected value of every score on the summary. Both theorems allow a weighted starting distribution. Use `expectation_evolve_project_certain` for a known start. These results preserve observations of the summary. They give no guarantee about ticket numbers or row order.

For reward histories, the [ownership example](../manual/Guide/Finite.lean) proves that recording a single flag preserves the probability of finding a sapphire. With inventory-dependent rewards, the summary must also determine the selected table, and both policies must start with the same capped miss count.

`countTickets` and `weightedSum` take the rows first, then the event or score. Both sums are zero on an empty list. For a distribution, use `matchingTickets` and `expectation`. Proofs that unfold `matchingTickets` to a list sum now also need to unfold `countTickets`. The [ticket example](../manual/Guide/Finite.lean) covers zero weights, repeated items and out-of-range tickets.

`drawFrom?` walks only as far as the requested ticket or the end of the table. `ticketsBefore` stops once the requested prefix is covered. The compiled first-hit calculations accumulate the weights of earlier misses and the total weights of later tables. `probabilityBy` stops at the requested deadline. `guarantee` stops at the first table whose positive-weight rows all give a hit.

Use `Gamelib.Core.FirstHit` for all first-hit calculations. `CompletionCost` imports `FirstHit.Budget`, `StockAttempt` imports `FirstHit.Schedule` and `Markov.Deadline` imports `FirstHit.Reach`. If you also use inventory-dependent draws, import `Gamelib.Core.FirstHit.Rewards`.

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
| [BufferTuning.Indexed](../Gamelib/Interaction/BufferTuning/Indexed.lean) | Fit capacity and cache permitted lifetimes by action |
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
| [DoubleTapTracks.Indexed](../Gamelib/Interaction/DoubleTapTracks/Indexed.lean) | Fit per-key gaps and check duplicate tracks with a hash set |
| [DoubleTapTracks.Isolation](../Gamelib/Interaction/DoubleTapTracks/Isolation.lean) | Prove that a key keeps its forecast during joint replay and that fitting all trials rules out audit discrepancies |
| [DoubleTapTracks.Replay](../Gamelib/Interaction/DoubleTapTracks/Replay.lean) | Merge key tracks, compare event order and audit each key against its forecast |
| [DoubleTapTuning](../Gamelib/Interaction/DoubleTapTuning.lean) | Fit tap groups, validate press durations and forecast gestures |
| [DoubleTapTuning.Indexed](../Gamelib/Interaction/DoubleTapTuning/Indexed.lean) | Fit pairing gaps across trials with many distinct keys |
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
| [HoldTuning.Indexed](../Gamelib/Interaction/HoldTuning/Indexed.lean) | Fit a delay or repeat period for each key and cache the results |
| [Interface](../Gamelib/Interaction/Interface.lean) | Widget visibility, parent clipping, focus, overlapping hit areas and minimum sizes |
| [Input](../Gamelib/Interaction/Input.lean) | Key changes and closed interval queries |
| [InputIndex](../Gamelib/Interaction/InputIndex.lean) | Reuse a recording for partial chart judgments, full reviews and per-key rest checks |
| [Keymap](../Gamelib/Interaction/Keymap.lean) | Rebinding, replay conversion and shortest paths to missing actions |
| [Labels](../Gamelib/Interaction/Labels.lean) | First or all localized label errors and shortest paths to ambiguous controls |
| [Layout](../Gamelib/Interaction/Layout.lean) | Safe areas, timed and moving notices, aligned frames, minimum viewport sizes and spacing for rows and columns |
| [Layout.Frame](../Gamelib/Interaction/Layout/Frame.lean) | Safe insets, aligned frames, minimum dimensions and visible widgets outside the safe area |
| [Layout.Stack](../Gamelib/Interaction/Layout/Stack.lean) | Rows and columns with fixed sizes and adjustable gaps |
| [Layout.Scan](../Gamelib/Interaction/Layout/Scan.lean) | Restrict pair checks to overlapping windows on chronological schedules and preserve diagnostic order on all inputs |
| [Layout.Search](../Gamelib/Interaction/Layout/Search.lean) | Try the first eligible placement for every booking together and backtrack if those placements collide |
| [Layout.Timed](../Gamelib/Interaction/Layout/Timed.lean) | Fixed rectangles for timed notices, shared pixels, placement and conflicts |
| [Layout.Timed.Geometry](../Gamelib/Interaction/Layout/Timed/Geometry.lean) | Check fixed frames against the safe area and locate collisions without assignment rules |
| [Layout.Timed.Validation](../Gamelib/Interaction/Layout/Timed/Validation.lean) | List safe options and diagnose proposed fixed placements without loading the solver |
| [Layout.Moving](../Gamelib/Interaction/Layout/Moving.lean) | Moving notices, unsafe intervals, collisions, path selection and conflicts |
| [Layout.Moving.Geometry](../Gamelib/Interaction/Layout/Moving/Geometry.lean) | Check moving frames against the safe area and locate collisions without assignment rules |
| [Layout.Moving.Validation](../Gamelib/Interaction/Layout/Moving/Validation.lean) | List safe options and diagnose proposed moving placements without loading the solver |
| [LaneChart](../Gamelib/Interaction/LaneChart.lean) | All modules for notes that come down in lanes |
| [LaneChart.Chart](../Gamelib/Interaction/LaneChart/Chart.lean) | Taps, flicks, holds and slides on exact beats. Find faults, compare the notes with accents and strain of the song, find pauses, check a menu loop, swap hands and make a version for one finger |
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
| [TapPlan.Held](../Gamelib/Interaction/TapPlan/Held.lean) | Hold and recovery planning, `planHeld`, `planHeldChecked`, `heldConflict?` and `greatestHold` |
| [TapPlan.Instant](../Gamelib/Interaction/TapPlan/Instant.lean) | Earliest available taps with `plan`, failing row indices and feasibility proofs |
| [TapPlan.Repair](../Gamelib/Interaction/TapPlan/Repair.lean) | [Repair tick charts](../manual/Guide/Modeling/Taps.lean) by deleting editable presses and rests at minimum cost |
| [TapPlan.Spaced](../Gamelib/Interaction/TapPlan/Spaced.lean) | Per-key tap spacing, the first blocking row with `planSpacedChecked` and the maximum feasible gap |
| [TapPlan.Spaced.Diagnosis](../Gamelib/Interaction/TapPlan/Spaced/Diagnosis.lean) | [Find conflicting taps and rests](../manual/Guide/Modeling/Taps.lean) and every single deletion that repairs a chart |
| [TapPlan.Spaced.Search](../Gamelib/Interaction/TapPlan/Spaced/Search.lean) | Search candidate ticks for out-of-order prompts on a key |
| [TapReplay](../Gamelib/Interaction/TapReplay.lean) | Replay proofs for planned taps, closed rests and press consumption |
| [TextFade](../Gamelib/Interaction/TextFade.lean) | Readable intervals, missed ticks and panel diagnostics for scheduled text |
| [TimedRun](../Gamelib/Interaction/TimedRun.lean) | Prove replay acceptance from a clock bound and chronological input |
| [Timing](../Gamelib/Interaction/Timing.lean) | Minimum hold duration, recovery and press spacing in ticks |
| [TimingAudit](../Gamelib/Interaction/TimingAudit.lean) | Per-key hold, release and press spacing checks for recordings |

#### Interaction imports

Use `Gamelib.Interaction.Heading` for the eight directions and their scores. Spatial focus and beam navigation import this module. Add `Gamelib.Interaction.Stick` for stick calibration. It still includes all heading operations.

Use `Gamelib.Interaction.Menu` for a game interface with slanted, cut or torn plates. `Interface`, `Layout` and `Focus` stay the right modules for upright widgets that handle real input. `Menu` describes pictures, pages and motion as data, and it draws nothing.

- `Screen.faults` reads only the screens that it gets. Build one for each language, width, text size and state, with the longest names. Its answers are exact for the given corners and font widths. The widths are upper bounds that you must measure. It can reject a text that lies over the seam of two pieces, because one convex piece must hold the whole text.
- `Look.clear` decides contrast from exact bounds of the luminance. An undecided case counts as a fault. The check knows the listed colors of a pattern and no painted picture.
- `Vision` uses rounded matrices for an average observer. `Screen.pull` is a rough number from size, contrast and motion. It cannot tell where a player looks.
- `Change.faults` builds each tick as a screen. Plates slide or pop up. They do not fade, turn or grow. For a flying cut, `share` moves the plate only at whole ticks.
- `Flash.general` and `Flash.red` follow WCAG 2.1, criterion 2.3.1, at sample points. They do not replace a test of the finished video. `Flash.paced_apart` proves the distance between two pictures.
- `Nav.way_back` and `Desk.same_end` hold for all states and all input times. `Nav.quickest` returns a shortest way, or `none` if it finds none within its limit of states.
- `Player.seconds` is a keystroke model of Card, Moran and Newell (1980) for a desktop keyboard. Its two numbers are assumptions for a gamepad. Measure real players.

Use `Gamelib.Interaction.LaneChart` for a music game with notes that come down in lanes. `Rhythm` checks when a key is down. `LaneChart` checks which finger plays a note, how hard a chart is and what a player scores.

- `plan?` finds a least load for the numbers in `Hands`. `plan?_least`, `plan?_none` and `stuck?_sound` hold for this model of points with a speed, a reach and a distance. They say nothing about real hands. Supply the hits in the order of time.
- `Plan.hidden` draws a finger as a straight band on parallel lanes and looks each 20 milliseconds. It knows no palm and no perspective.
- `Chart.rate` and `Scale.mislabeled` compare charts with a load model. Use `Lab.agree` to compare the order with real clear rates.
- `Chart.onAccent` and `Chart.against` read the accents and the strain that you state. They hear no music.
- `Player.perform` judges the start of each note and not the end of a held note. Its numbers are assumptions until you replace them with records.
- `Ground.mean` needs one cue for each card, and `ground` needs the length of each skill. A missing length counts without a bonus.

After importing `Rebinding` or `Chord`, add `Gamelib.Interaction.Binding` for `Binding.controller`. For scan helpers alongside `Layout.Search`, import `Gamelib.Interaction.Layout.Scan`. For panel contrast checks alongside `TextFade`, import `Gamelib.Interaction.Contrast`.

Import `Gamelib.Interaction.Focus.Priority` to override controls with `panel.preferFocusMoves plan preferred`. On each screen, supply shortcuts in priority order. For each source and key, `preferredFocusTarget` picks the first row with both widgets visible, enabled and in scope. A match changes only focus and emits no signals. If no shortcut qualifies, `preferFocusMoves_step` preserves the original outcome, including blocked moves, activation and focus restoration.

To give `high` priority over `low`, apply `low` to the base plan first, then apply `high`. By `panel.preferFocusMoves_append plan high low`, this gives the same plan in every state as supplying `fun s => high s ++ low s` in one call.

For example, if a shortcut points to a disabled button, the next shortcut for that key can win. In the original plan, a blocked first move still consumes the key. Use `addFocusMoves` to fill keys with no movement or activation binding on one screen. Use `reserveNavigation` to consume a navigation key with a self-loop wherever a live widget lacks a move, even if that key would activate the widget.

`Gamelib.Interaction.Pointer.Bindings` uses the pointer coverage definitions. Import `Gamelib.Interaction.Pointer.Sampling` for sampling or `Gamelib.Interaction.Pointer` for both.

Import `Gamelib.Interaction.SpatialFocus.Basic` for heading projections, opposite directions, center distances and `Panel.focusFrames`.
Supply a target selector to `Panel.directionalMoves` or `Panel.directionalPlan`.
For a successful move, `Panel.directionalMoves_step` gives the binding, source frame and selected destination.
The selector determines whether the destination stays in scope.

Add `Gamelib.Interaction.Focus.Navigation` to reserve direction keys.
Add `Gamelib.Interaction.Focus.Restore` to keep the position of a deleted row.
Use `Gamelib.Interaction.Focus` for all controller operations.

Import `Gamelib.Interaction.SpatialFocus.Beam` to test two rectangles with `heading.inBeam src dst`. Both need positive area. Along the heading, the destination must start at or beyond the far edge of the source. Across the heading, their projected spans must overlap by a positive length. For a move east, the widgets can share a vertical edge. A single shared corner falls outside the beam.

Use `beamGap` to compare candidates along one heading. It doubles the forward gap and clamps negative values to zero. Diagonals use sums or differences of coordinates without normalization, so a diagonal gap is in projection units. For Euclidean center distance comparisons, use `Rect.focusDistance`, which returns four times the squared distance. By `inBeam_nodup`, a sequence of valid moves along one fixed heading cannot revisit a rectangle.

Import `Gamelib.Interaction.BeamFocus` for `Panel.beamTarget`, `beamMoves` and `beamPlan`. Use the content frames of visible, enabled widgets in scope before scroll clipping. Prefer the smallest forward gap, then the nearest center. `Panel.beamTarget_first` proves that the first eligible widget in declaration order wins a tie on both values. For cone navigation, `Panel.spatialTarget_first` gives the same guarantee for equal center distances. With no candidate, focus neither wraps nor falls back to another row. The key has no movement edge and can still activate the current widget.

To compare beam moves with nearest-center or cyclic moves, import both `Gamelib.Interaction.BeamFocus` and `Gamelib.Interaction.SpatialFocus`. Give each widget a distinct ID and each direction binding a distinct key. Under these assumptions, `beamPlan_step` and `spatialPlan_step` prove that pressing a bound key at an eligible widget moves focus to the selected target when one exists. Activation is skipped, the game state stays unchanged and the move emits no signals.

`Gamelib.Interaction.Basic` exports the input, binding, feedback and timed replay APIs. Modules that use only part of this API import that part directly. For example, `Hold.Input`, `Rest` and `Prompt` no longer import `Simulation.Dynamics`. Add `Gamelib.Interaction.Input` for `KeyChange` or `during`, `Gamelib.Interaction.Controls` for `Input`, `Gamelib.Interaction.Binding` for controllers, `Gamelib.Interaction.Feedback` for `withFeedback` or `withPresentation`, and `Gamelib.Interaction.TimedRun` for `System.runFrom_timed_iff`.

Import `Gamelib.Presentation.RGB` for byte colors or `Gamelib.Interaction.Contrast.Basic` for linear-light calculations. Both work independently. `Gamelib.Interaction.SRGB` combines them with the sRGB decoder. If you used `SRGB` or `Palette` for panel checks, add `Gamelib.Interaction.Contrast`. For asset types previously available through `Contrast`, `SRGB` or `Palette`, add `Gamelib.Presentation.Representation`.

Import `Gamelib.Interaction.Interface` for panels and hit testing. It imports only `Gamelib.Interaction.Controls` and `Gamelib.Space.Rect`. Add `Gamelib.Interaction.Binding` for `Binding.controller`, `Gamelib.Interaction.Input` for timed key changes, `Gamelib.Space.Basic` for grids and zones, or `Gamelib.Presentation.Representation` for assets and colors. The `Binding` module exports `Controls`. The `Space.Basic` import includes `Space.Rect`.

Import `Gamelib.Interaction.Access` for all panel access checks. For a single screen, choose `Access.Target` to diagnose a point, `Access.Exposure` to find unobstructed frames or `Access.ActionArea` to check a handler over a rectangle. For the maximum scale of a target, import `Access.LargestExposure`. These screen checks do not import the game simulator. Use `Access.Action` to test a game step, `Access.Search` to find a failing replay and `Access.Focus` to audit keyboard navigation. `Pointer.Sampling` imports `Access.Search` and `Space.Clearance.Region`. Add `Access.Exposure` for `pointerGapTest`.

Use `Gamelib.Interaction.Pointer` for all pointer checks. For one screen, use `Gamelib.Interaction.Pointer.Outcome` for click expectations or `Gamelib.Interaction.Focus.Outcome` for key expectations. Add `Gamelib.Interaction.Pointer.Sampling` for `RegionPanel` or `pointerInputs`. `Gamelib.Interaction.PointerArea` imports the sampler. Add `Gamelib.Interaction.Pointer.Areas` for shared and reachable rectangles.

For many distinct actions or keys, use `InputBuffer.Bounds.tuneIndexed`, `Hold.tuneIndexed`, `DoubleTap.tuneIndexed` or `DoubleTap.KeyTrack.fitIndexed` from the corresponding `.Indexed` modules above. Each requires `Hashable` in addition to `DecidableEq`. Hash tables group restrictions and cache fitted values. Keys without restrictions keep their current values. The `tuneIndexed_eq` and `fitIndexed_eq` theorems preserve the selected settings and the first conflict, even with hash collisions. The original functions still work with equality alone.

For conflicting lifetime or timing constraints, see [range fitting](#range-fitting) and the [input examples](../manual/Guide/Controls.lean).

Use `Gamelib.Interaction.DoubleTap` for recognition and recording tools. Import `Gamelib.Interaction.DoubleTapTuning.Trials` to fit timing constraints without a controller. `DoubleTapTuning` includes the trials and `DoubleTap.Replay`. Compiled calls to `DoubleTap.Group.inputs`, `recording` and `forecast` process long recordings without a recursive call stack per group. The forecast preserves the order of gestures and the final clock. Recording reports the first invalid press in release order. If you used its indirect imports, add `Gamelib.Interaction.DoubleTap.Isolation` for key projections, `Gamelib.Interaction.DoubleTap.Recording` for compaction or `Gamelib.Simulation.Dynamics.Audit` for replay diagnostics.

Import `Gamelib.Interaction.Analog` to check a nonnegative reading against two thresholds. Both gate functions activate at or above `press`. For a held gate, `Analog.Gate.active` releases at or below `release`. `Analog.Gate.activeStrict` releases only below it. A strict gate with `release = 0` stays active once pressed. `Analog.system` uses `active`.

Import `Gamelib.Interaction.Hold` for all hold controls. `Analog` imports `Hold.Input`, `HoldConfirm` imports `Hold.Timing` and `HoldTuning` imports `Hold.Controller`. To feed analog changes into `Hold.system` with `System.pipe`, import `Gamelib.Interaction.Analog`, `Gamelib.Interaction.Hold.Controller` and `Gamelib.Simulation.Dynamics.Pipe`. Add `Gamelib.Interaction.Hold.Recording` for replay compaction.

Use `Hold.observed` to count hold and repeat events for one isolated press. The count includes an event due on the release tick and excludes taps. Compiled calls use `Hold.count` without allocating a list of signals. The theorem `Hold.observed_eq` relates the count to replay for any start tick and duration.

Import `Gamelib.Interaction.Layout` for all layout operations. `Interaction.Pagination` imports only `Interaction.Layout.Stack`. Add `Gamelib.Interaction.Layout.Frame` for safe margins, `Gamelib.Interaction.Layout.Timed` for fixed notices or `Gamelib.Interaction.Layout.Moving` for paths. Append `.Geometry` to either notice module for bounds and collisions, or `.Validation` for checking proposed choices without importing the solver. Both full imports still include placement and conflict search. Use `firstIssue?` for the first failure in booking order or `issues` for all failures at that stage. Both use zero-based positions. See the [layout examples](../manual/Guide/Layout.lean).

`Rhythm.Transition` and `Rhythm.Resources` include `Rhythm.Tempo`. Import `Rhythm.Cues` as well when a transition depends on a judged input.

For press scoring alone, import `Gamelib.Interaction.Prompt`. For single-key rest checks, import `Gamelib.Interaction.Rest`. The `Gamelib.Interaction.Consumption` import includes both. Use `Gamelib.Interaction.ChartIndex` to judge several charts or ticks with the same initial key state.

`Gamelib.Interaction.TapReplay` and `Gamelib.Interaction.HeldReplay` now use `TapPlan.Basic` for feasibility and trace definitions. Import `Gamelib.Interaction.TapPlan.Instant` for `plan`, `Gamelib.Interaction.TapPlan.Spaced` for `planSpaced` or `Gamelib.Interaction.TapPlan.Held` for `planHeld`. Import `Gamelib.Interaction.TapPlan` for all three. Proofs about the result of `planHeldChecked` can use `planHeldChecked_toOption` or `planHeldChecked_spec` without unfolding the prefix search.

`Gamelib.Interaction.TimingAudit` imports `Rest` and `Timing`. If you relied on its indirect imports, add `Gamelib.Interaction.Consumption` for chart judgments, `Gamelib.Interaction.TapPlan.Basic` for `HeldFits` and `heldTrace`, or `Gamelib.Interaction.TapPlan` for planning. Import `Gamelib.Interaction.Review` for `InputCue.review` and `review_passed_iff`. The `Gamelib.Interaction.HeldReplay` import also includes the review API, `reviewEnd_bounds` and proofs about planned traces. Use `Gamelib.Interaction.InputIndex` to reuse one recording across charts, timing rules and rest queries. Proofs that unfold `Press.edges` or `KeyChange.quiet` to rewrite a merge sort now need to unfold `TimeOrder.sort` as well.

### Logic modules

| Module | Features |
|---|---|
| [BandImpact](../Gamelib/Logic/BandImpact.lean) | Weight changed ranges by an input distribution and compare overall and conditional means. Recover payout totals and recipient counts from exact means and shares. |
| [Bands](../Gamelib/Logic/Bands.lean) | All range operations, setting adjustments and decision tables |
| [Bands.Basic](../Gamelib/Logic/Bands/Basic.lean) | Intersect ranges, find the closest accepted value and identify conflicting rows |
| [Bands.Coverage](../Gamelib/Logic/Bands/Coverage.lean) | Find the least natural number maximizing the count or total weight of covering ranges |
| [Bands.Diff](../Gamelib/Logic/Bands/Diff.lean) | Compare the selected outputs of two tables over all natural numbers |
| [Bands.Fitting](../Gamelib/Logic/Bands/Fitting.lean) | List legal ranges and fit independent settings using key equality |
| [Bands.Indexed](../Gamelib/Logic/Bands/Indexed.lean) | Find the first infeasible prefix, list legal ranges and cache fitted values by hashable key |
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
| `Indexed` | Find the first failing row with `Band.firstConflict?`. Use `Band.fitIndexed` to fit legal settings near a target. |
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
| [Impact](../Gamelib/Physics/Impact.lean) | Frictionless response against a translating box and separation after impact |
| [JointImpact](../Gamelib/Physics/JointImpact.lean) | Joint velocity bounds for simultaneous contacts and incompatible constraints |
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

Use `Box.sweepEntry` with the center offset at time zero and a relative velocity. The boxes must overlap for a positive interval. A touch at the final instant does not count. Use `Box.sweepClosed` to include tangency and both time limits. Use `EntryAxis.reflect` to reverse both components at a corner. Resolve an existing overlap separately.

`Gamelib.Physics.Motion` defines `Body`. Add `Gamelib.Physics.Sweep.Basic` for continuous overlap tests when using `Contact`. Both `Trajectory` and `Gamelib.Space.Traffic` include the basic sweeps. Import `Gamelib.Physics.Sweep` for frame transforms or spatial indexing.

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

- `Keyed.faults` covers every blend between the forms of one layer or deformer. It uses exact fractions of the given numbers. The checks of nested deformers, gaps, skeletons and mixes cover only the poses that you pass or that `Model.samples` draws. Add the corners of the parameters that meet, and repeat random checks with other seeds.
- `Picture.audit` reads a grid and treats a layer as solid over its whole mesh. It can miss a gap that is smaller than `Demands.step`, and it does not see transparent pixels.
- `margins` lists the paint that a layer needs under its neighbors in the given poses. Add a reserve.
- `Hang` chains move only by sideways motion and lean of their root, and they do not push back on the body.
- `Skeleton` has no path constraint, and clips hold no free deformation of a mesh. `Way.short` can still turn over if both clips move during the mix. `Motion.mixFaults` reports that as a snap.
- Limits such as the smallest share of a triangle, the latest time to rest or the delay of the lips are choices of the designer. No check judges appeal, style or expression.

#### Presentation imports

For counters, `CounterFormat.nearest?` rejects a zero unit and rounds half units up. `fmt.scientific?` returns a coefficient and exponent only when `fmt.render` would use compact notation. Use `fmt.render` to display either form.

Use `Gamelib.Presentation.Representation.Basic` for assets with your own color type. Assembly, animation feedback, selection, sequences and spatial gain use this narrower import. Add `Gamelib.Presentation.RGB` for the built-in color type. Use `Gamelib.Presentation.Representation.Color` to repair colors under several visual rules. Add `Gamelib.Presentation.Representation.ColorConflict` to diagnose impossible edits. For shared assets, import `Gamelib.Presentation.ContentRepair.Colors` directly. For structural and spatial requirements as well, import `Gamelib.Presentation.Representation`. Image and mesh inspection imports RGB directly.

Use `Gamelib.Presentation.Selection.Model` to define a catalog and filter candidates without loading assignment search. Add `Gamelib.Presentation.Selection.Basic` for selection, viable IDs and direct attachments. The full `Gamelib.Presentation.Selection` import includes the count, budget and preference modules. These modules use `Gamelib.AssetPlan`.

For nested assets, `import Gamelib.Presentation.Hierarchy.Paths` loads path operations without the catalog or assignment solver. Use `Gamelib.Presentation.Hierarchy.Bindings` to build instances from supplied bindings and read them back. Use `Gamelib.Presentation.Hierarchy.Audit` to check an existing assembly. Neither import loads assignment search. Use `Gamelib.Presentation.Hierarchy.Basic` for automatic assembly and `assembleTree_audit`. Use `Gamelib.Presentation.Hierarchy.Diagnosis.Rules` to check labels on existing parts. The repair module imports `Hierarchy.Diagnosis.Search`. If you used repair to import rule audits or comparisons indirectly, add `Gamelib.Presentation.Hierarchy.Diagnosis`. The full `Gamelib.Presentation.Hierarchy` import includes optimization, rebuilding and the complete selection API.

Import `Gamelib.Presentation.Hierarchy.Changes` for `changes`, `removals` and `retains`. Add `Gamelib.Presentation.Hierarchy.EditCost` for cost objectives. Both work without assignment search. The existing `Gamelib.Presentation.Hierarchy.Rebuild` import includes both modules. For a list of bindings and a preference predicate alone, `Gamelib.Presentation.Selection.Model` provides `AssetPlan.missed`.

Use `Gamelib.Presentation.CaptionGain.Playback` for playback and caption checks on a supplied trace. `Gamelib.Presentation.CaptionGain.Planning` adds voice count selection. The full `Gamelib.Presentation.CaptionGain` import includes `mixLimits`.

Use `Gamelib.Presentation.CaptionGain.Audit` for gain thresholds, coverage and first gaps. Both `CaptionTiming` and `CaptionSchedule.Gain` import it. `CaptionDucking` imports `Captions.Basic` for row data. If you relied on these modules to load playback minimums, mix audits or voice limits, add `Gamelib.Presentation.CaptionGain`. For voice replacement during playback, import `Gamelib.Time.VoiceStealing.Playback`.

Use `Gamelib.Presentation.CaptionSchedule.Timing` for `decide` on `Within` and `Retimed`. Add `CaptionSchedule.Audit` to find the least allowances or the first incompatible row. Neither module loads the wrapping or scheduling solver. `CaptionSchedule.Gain` now imports `Timing`. Add `CaptionSchedule.Basic` for panel content lookups or `Gamelib.Presentation.CaptionPanel` for `Fits` and `FitsAll`.

Import `Gamelib.Presentation.CaptionSchedule.Bounds` for `checkMandatory` and `checkMandatoryWhere`. A failure rules out every placement. A pass can leave conflicts between flexible rows. To decide feasibility, use `CanRetime`, `CanSynchronize` or `CanRetimeWhere` from `CaptionSchedule.Retime`. Use `CanShare` from `CaptionSchedule.Locales` when each locale can choose its own times.

Use `Gamelib.Presentation.CaptionLocale.Translation` for `Caption.translate` and `Caption.translationErrors` without playback or layout checks. Both `CaptionSync` and `CaptionLocaleRepair` import it. Add `Gamelib.Presentation.CaptionLocale` for `translate_audit_ok`. For text formatting alone, import `Gamelib.Presentation.Text`. If you relied on `Localization` for cue checks, import `Gamelib.Presentation.Feedback` directly.

Use `Gamelib.Presentation.Captions.Basic` for `Caption.slots`, `Caption.firstTimingDifference?` and reading checks. Both this module and `Gamelib.Core.TicketSource` use `Gamelib.Core.FirstDifference` to compare rows in order. With durations in hand, import `Captions.Durations` to flag whole rows or `Captions.Intervals` to measure missing and extra ticks. Neither import loads voice scheduling. Use `Captions.Playback` for `auditTrace` and `audit`. The existing `Gamelib.Presentation.Captions` import includes all four modules and `missing_playing_iff`.

`CaptionGain.Audit`, `CaptionLocale` and `CaptionRepair` now import `Captions.Playback`. If you used `timingRuns` or `timingByBooking` through them, add `Gamelib.Presentation.Captions.Intervals`. Import `Gamelib.Time.Runs.Index` directly for indexed clipping, gaps or subtraction.

For caption layout, `Gamelib.Presentation.CaptionPanel` imports `Captions.Basic`. Import `Gamelib.Presentation.CaptionLayers.Style` for uniform backgrounds, `CaptionLayers.Area` for rectangular effects or `CaptionLayers.Mask` for glyph patches. Use `CaptionLayers.Panel` for panel checks without pixel geometry. `CaptionLayers` still includes all four modules.

`CaptionAlpha` and `CaptionMotion` use `CaptionLayers.Mask`. If you used either import to access panel checks, add `Gamelib.Presentation.CaptionLayers.Panel`. Use `Gamelib.Presentation.CaptionMotion.Basic` for timestamped masks or `CaptionMotion` to build them from paths.

Import `Gamelib.Presentation.CaptionSchedule.Retime` for `retime`, `retimeTogether` or `retimeWhere`. The locale module now imports `Retime` directly. Add `Gamelib.Presentation.CaptionSchedule.Solver` for minimum-width queries such as `minimumRetimed` or `minimumWhere`. The fade and synchronization modules include this solver. Add `Gamelib.Presentation.CaptionSchedule` for the full scheduling API, including gain checks and locale tracks.

`Gamelib.Presentation.CuePool.Choice` now imports only `CueCompletion.Bounds` from the completion modules. `Gamelib.Presentation.CueConflict` imports `CueCompletion.Search`, which includes the bounds. For labeled assignments alongside `CueConflict`, add `Gamelib.Presentation.Attribution.Labeled`. Import `Gamelib.Presentation.CueCompletion.Timing` directly for latest starts or `Gamelib.Presentation.CueCompletion.Curve` for budget changes. The full `Gamelib.Presentation.CueCompletion` import includes all four modules.

Use `Gamelib.Presentation.LoopPlayback.Basic` for a single playback snapshot or `Gamelib.Presentation.LoopPlayback.History` for command replay and indexed branches. Neither imports marker queries. Use `LoopPlayback.Events` for markers on a single snapshot or `LoopPlayback.HistoryEvents` for markers across a history. The full `Gamelib.Presentation.LoopPlayback` import still covers all four.

Loop and particle playback use `Markers.Loop` for marker queries. Import `Gamelib.Presentation.Markers.Layer` for animation events or `Gamelib.Presentation.Markers.Track` for crossfades.

`ParticlePlayback` now uses `Particles.Emitter` and `Particles.Playback`. Import `Gamelib.Presentation.Particles.Schedule` for bookings or `Gamelib.Presentation.Particles.Peak` for peak demand and `firstOverload`. The full APIs remain available through `Gamelib.Presentation.Markers` and `Gamelib.Presentation.Particles`.

`Gamelib.Verification.MountWaivers` imports `Mounts.Basic`. Add `Gamelib.Verification.Mounts.Replay` for `MountPlan.findIssue` or `Gamelib.Verification.Mounts.Ledger` for inventory audits. Import `Gamelib.Verification.Mounts` to keep the full API. For `Assembly.mountedItems` alone, import `Gamelib.Presentation.Assembly.Attachments`.

`Gamelib.Verification.MountWaivers` imports `Gamelib.Presentation.ContentRepair.Waivers` for state reviews. Import `Gamelib.Presentation.ContentRepair` directly if you also use repair, conflict or alternative selection APIs. For repeated queries on the same assembly, call `Assembly.resolvedSpecs` once and pass the rows to `Assembly.rulesForAsset`. Unresolved paths have no rows. Use `Assembly.audit` to report missing paths, structural errors and unexpected children.

Use `Gamelib.Presentation.CuePool.Basic` for demand in a recorded timeline. Add `CuePool.Choice` to search offered cues, `CuePool.Sizing` to minimize capacity or `CuePool.Diagnosis` to isolate conflicting limits. `Gamelib.Presentation.CuePricing` imports `CuePool.Choice`. If you also call `minimumPool?`, import `Gamelib.Presentation.CuePool.Sizing` directly. The full `Gamelib.Presentation.CuePool` import includes all four modules and `Gamelib.Time.Capacity.Limits`.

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
| [EconomyStability](../Gamelib/Simulation/EconomyStability.lean) | Check whether simultaneous conversions and minting preserve a shared value cap for all nonnegative portfolios |
| [CurrencyNetwork](../Gamelib/Simulation/CurrencyNetwork.lean) | Certify a shared cap over any finite list of currencies with fixed conversion rates and new issues |
| [Population](../Gamelib/Simulation/Population.lean) | Round a two-strategy forecast to whole players and reuse cycles within a transition budget. This is not the population of a town |
| [StrategyConvergence](../Gamelib/Simulation/StrategyConvergence.lean) | Check convergence for all openings or stop at a limit. Report the first opening that misses the deadline |
| [MarketDynamics](../Gamelib/Simulation/MarketDynamics.lean) | Bound convergence by tolerance-specific progress, certify drift or detect an exact cycle |
| [RoundEconomy](../Gamelib/Simulation/RoundEconomy.lean) | Rewards, bonuses for lost rounds, prices and buying rules of two teams. Measure how much the first round decides and how long a team plays without the best kit |
| [Workshop.Basic](../Gamelib/Simulation/Workshop/Basic.lean) | Describe a team that works against the clock: items, steps at stations, orders with tips and a floor that changes. Find wrong data and measure how long the orders leave out a dish |
| [Workshop.Round](../Gamelib/Simulation/Workshop/Round.lean) | Play rounds with workers who hold one item, share the work, pass items on, block each other and let food burn. Get the score, the use of each worker and a list of all jobs |
| [Workshop.Limits](../Gamelib/Simulation/Workshop/Limits.lean) | Compute an upper limit for the score from hands, ways, stations and returning plates, and the shortest time for each dish |
| [Workshop.Audit](../Gamelib/Simulation/Workshop/Audit.lean) | Set and check star scores for each size of a team. Find bottlenecks, workers without a use, crowded cells, fixed roles and levels with too many new things |
| [BoardBattle](../Gamelib/Simulation/BoardBattle.lean) | Turn-based battles on cells for tactics games, strategy role-playing games and skirmish board games: hit chance and exact damage, strike back, ready shots (overwatch), groups that wake, goals, reinforcements with a warning, turn order by side or by speed (initiative), enemy intent and mission mistakes |
| [BoardBattle.Classes](../Gamelib/Simulation/BoardBattle/Classes.lean) | Squad tactics as data: classes, range, cover, flanks, ammunition, healing, a readable enemy rule, the threatened area (danger zone), weak points of a map, and captains with different plans for win rates |
| [Siege](../Gamelib/Simulation/Siege.lean) | Play a tower defense in whole numbers, one tick at a time: enemies, towers with upgrade trees and auras, waves, money, skills and leaks. Prove that pauses and double speed change nothing, and explain each coin |
| [Siege.Ways](../Gamelib/Simulation/Siege/Ways.lean) | Rules for the ways of enemies: fixed roads, walls that change the way, and enemies without a road that hunt towers |
| [Siege.Players](../Gamelib/Simulation/Siege/Players.lean) | Players of a tower defense who follow a list of orders, a sensible player, a careless player and win rates |
| [Siege.Site](../Gamelib/Simulation/Siege/Site.lean) | A tower defense map with real sizes: free ground around the places for towers, the range over the roads, walking times, the power of a stage and the health of each wave |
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
| [Dynamics.Reachability](../Gamelib/Simulation/Dynamics/Reachability.lean) | Reachable states, invariants, induction on successful runs and [replay histories](../manual/Guide/Verification.lean) |
| [Dynamics.Signals](../Gamelib/Simulation/Dynamics/Signals.lean) | Translate states, actions and event streams across systems |
| [Equilibrium](../Gamelib/Simulation/Equilibrium.lean) | Best-response vertices for finite two-player games and payoff checks at equilibrium |
| [Exchange](../Gamelib/Simulation/Exchange.lean) | Sequential exchanges, missing ingredients, minimum opening stock and participant submission checks |
| [Exchange.Basic](../Gamelib/Simulation/Exchange/Basic.lean) | Pay exchange costs, replay transactions and calculate opening stock. `openingShortfalls` lists missing units once per kind in first cost order for a fixed sequence |
| [Exchange.Batch](../Gamelib/Simulation/Exchange/Batch.lean) | Share a balance index across an ordered batch and report the first unpaid exchange |
| [Exchange.Indexed](../Gamelib/Simulation/Exchange/Indexed.lean) | Debit and credit individual rows against a hash map of stock quantities |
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
| [CardDuel.Basic](../Gamelib/Simulation/CardDuel/Basic.lean) | Describe cards, rules and the state of a duel between two players with own decks. Cards are data |
| [CardDuel.Play](../Gamelib/Simulation/CardDuel/Play.lean) | Play a duel by legal moves with attacks, waiting effects, a chain of answers and limits for each turn |
| [CardDuel.Pilot](../Gamelib/Simulation/CardDuel/Pilot.lean) | Computer players that search their turn and see no hidden card |
| [CardDuel.Field](../Gamelib/Simulation/CardDuel/Field.lean) | Compare decks and first players. Measure length, comebacks and the worth of cards. Search for decks, for wins in one turn and for a place for a new card |
| [CardDuel.Design](../Gamelib/Simulation/CardDuel/Design.lean) | Hold a whole game with its decks, starting decks, new cards and seeds in one value, so that a faulty version runs through the same checks. Compare skill with cards |
| [CardDuel.Text](../Gamelib/Simulation/CardDuel/Text.lean) | Write the text of a card from its data. Count words and lines, find equal words with different effects and count new ideas in each lesson |
| [CardDuel.Audit](../Gamelib/Simulation/CardDuel/Audit.lean) | Find broken card tables, a limit for the moves of a turn and cards that can feed each other |
| [DeckRun](../Gamelib/Simulation/DeckRun.lean) | Play a run over a branching map with card fights, rewards, shops, rests and events. Compare players with different routes and card ratings |
| [RecipeBook](../Gamelib/Simulation/RecipeBook.lean) | Recipe ratios: how many machines a production goal needs, with by-products, loops, raw demand and power. Find items without a maker or a use |
| [RangeDuel](../Gamelib/Simulation/RangeDuel.lean) | Play battles of up to three characters with hidden action cards, a distance, skills and dice. Record the exact mean of each roll next to its result |
| [Bout.Basic](../Gamelib/Simulation/Bout/Basic.lean) | Rules for a 2D fighting game, a platform fighter or a duel with one button. Two fighters on one line act at the same time with frame data, hit boxes, guards, throws, projectiles, jumps, walls, meter and knockdowns. The proofs show that both sides and both directions are alike |
| [Bout.Frames](../Gamelib/Simulation/Bout/Frames.lean) | Read frame data from the engine: advantage on hit and on guard, unsafe moves, who can punish at which distance, holes in the reach, and the payoff table of a wake up or another guess |
| [Bout.Combo](../Gamelib/Simulation/Bout/Combo.lean) | Find the strongest combo and an endless combo (infinite) of a fighting game. Check cancels, links, damage scaling, stun decay and the spare ticks for each input |
| [Bout.Pilot](../Gamelib/Simulation/Bout/Pilot.lean) | A computer player for a fighting game with reaction time, mistakes, punishes and combos. Use it with `Lab.Arena` for win rates, matchups and players with one idea |
| [Rating](../Gamelib/Simulation/Rating.lean) | Skill rating of a ladder (Elo): the change after a match, the matches that a new player needs until the rating fits, and a season with many players |
| [Racing.Vehicle](../Gamelib/Simulation/Racing/Vehicle.lean) | Move a kart, a car, a boat or a bike as a point with a direction and a speed, with grip, slides, boosts, slopes, jumps and rails. Formulas give speed, stopping way, turn and jump |
| [Racing.Driver](../Gamelib/Simulation/Racing/Driver.lean) | Find a fast line and a plan of the speed for a road. Drive it with drivers of different skill and read the times |
| [Racing.Course](../Gamelib/Simulation/Racing/Course.lean) | Build a closed course with shortcuts. Measure the price of a shortcut and compare courses |
| [Racing.Race](../Gamelib/Simulation/Racing/Race.lean) | Race many vehicles with items, traps, collisions and help at the back. Compare drivers, vehicles and rules on the same seeds |
| [Racing.Sight](../Gamelib/Simulation/Racing/Sight.lean) | Turn a course into solids. Measure the warning before each corner and search for a way out through a hole in the rail |
| [ClockDuel](../Gamelib/Simulation/ClockDuel.lean) | Play battles of two decks with levels, colors, a clock and climax cards that cancel damage. An attacker can choose half the points that no card stops. Record the exact chance of each attack next to its result |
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
| [StandingIndex.Checked](../Gamelib/Simulation/StandingIndex/Checked.lean) | Load hashable cause histories with `loadIndexed?` or report the first invalid row with `loadChecked` |
| [StockAttempt](../Gamelib/Simulation/StockAttempt.lean) | Success probabilities, minimum opening stock and grants with fixed refunds, final balances and ticket replay with outcome-specific payouts |
| [Strategy](../Gamelib/Simulation/Strategy.lean) | Nash checks, pure equilibria, interior mixtures and private observations |
| [Prediction.Snapshot](../Gamelib/Simulation/Prediction/Snapshot.lean) | Replace a lost prefix with an authoritative state and replay later provisional inputs. Earlier signals are discarded |
| [StreamRecovery](../Gamelib/Simulation/StreamRecovery.lean) | Reject future packets, retire missing serials after a timeout and filter retries after reconnect |
| [Submission](../Gamelib/Simulation/Submission.lean) | Validate simultaneous orders and collect one choice per participant in roster order |
| [TeamRoster](../Gamelib/Simulation/TeamRoster.lean) | Check a single party or exact sizes or seat limits by team. Sum scores in team order. |
| [TileMatch](../Gamelib/Simulation/TileMatch.lean) | Import `TileMatch.Basic` and `TileMatch.Play` |
| [TileMatch.Basic](../Gamelib/Simulation/TileMatch/Basic.lean) | Play boards of tiles that disappear in lines or groups while the others fall: swap, tap, draw or drop, with powers, pairs of powers, crates, clamps, layers and pieces that must reach the bottom |
| [TileMatch.Play](../Gamelib/Simulation/TileMatch/Play.lean) | Play levels with simple players. Find mistakes in a level, goals out of reach, the worth of powers and boosters, and a list of moves that wins |
| [Undo](../Gamelib/Simulation/Undo.lean) | Limit saved edits, undo and redo changes, and discard a branch after a new edit |
| [Workflow](../Gamelib/Simulation/Workflow.lean) | Route selection, retry limits, atomic batches and effects on part of the state |

#### Simulation imports

Import `Gamelib.Simulation.Undo` for a [bounded edit history](../manual/Guide/Modeling/Sessions.lean). Give `Undo.start` a limit and an initial value. The limit counts past and future snapshots together. It excludes the current value. A zero limit keeps only the current value.

Use `Undo.record` to count repeated values as edits. Use `Undo.recordIfChanged` to skip a value equal to the current one. This check needs decidable equality on the snapshot type. An equal value preserves both stacks. A recorded edit clears the redo history and drops the oldest snapshot if necessary.

`Undo.undo?` and `Undo.redo?` return `none` at their respective ends. The history stores the values you supply. It cannot reverse external effects.

Import `Gamelib.Simulation.ScoreRace` for two sides. Set a positive target and a positive margin. The default margin is one. `ScoreRace.winner` checks a score pair without checking how the score arose. Use `ScoreRace.game` to replay one point per input from zero.

Use `ScoreRace.award` to add several points in one step. Use `ScoreRace.weightedGame` to replay pairs of sides and positive amounts. The score keeps the full award even if it exceeds the target. A zero award fails. Both systems reject further scoring after a win.

Use `ScoreRace.series matchRule setRule` to count set wins. Each input lists the sides that scored in one set. Each set starts at zero. Reject an unfinished set, extra points after a set win and extra sets after a match win. A valid sequence can stop before the match ends. Check `matchRule.winner` on the final pair of set counts to see if the match has a winner.

Import `Gamelib.Simulation.TeamRoster` for `TeamRoster.partyFits minimum maximum ids`. The module imports `Gamelib.Core.Grouping.Distinct`. The check requires a positive minimum and distinct player IDs. Both limits are inclusive. With lawful equality and a compatible hash, `TeamRoster.partyFits_iff` gives the exact conditions. Use `TeamRoster.partyFits_iff_fitsWithin` to compare a party with a single team and a lower bound.

Use `TeamRoster.substitute? ids outgoing incoming` to [replace one player](../manual/Guide/Modeling/Sessions.lean) in seat order. A repeated ID in the original party, a missing outgoing ID or an incoming ID already in the party gives `none`. The incoming and outgoing IDs must differ. The game decides when to allow the change.

Use `Gamelib.Simulation.TeamRoster` for a fixed set of active players. Give `TeamRoster.fits` the expected team sizes and player IDs in any order. Teams must have distinct IDs and at least one seat each. A valid roster seats each player exactly once. Check the roster before calling `TeamRoster.totals`. The function counts every seat, including repeats.

Use `TeamRoster.fitsWithin` for teams with spare seats. Supply all team IDs, positive limits and the expected participants. Each participant uses one seat by default. Supply a positive cost per participant to count larger units. An empty team must still appear. The check accepts a full team and rejects any excess. `TeamRoster.sum_totals_of_fitsWithin` proves that grouping preserves the total score even when costs differ.

Import `Gamelib.Simulation.Submission` for `collectRoundWithin`. Supply one tick function on choices and a maximum span. The check accepts the endpoint. It rejects a missing, extra, duplicate or stale submission. Use one clock for all players. It does not estimate network delay.

Use `Gamelib.Simulation.ReadyCheck` when the last accepted vote wins. For delayed votes, import `Gamelib.Simulation.ReadyCheck.Sequenced` and supply increasing serials per player and round. A withdrawal consumes a serial. Advancing clears all votes and serials. The caller supplies the authenticated identity and decides when to open voting.

Import `Gamelib.Simulation.ReadyCheck.Delivery` to replay a batch within one round. Rejected packets leave the state unchanged. Among eligible votes from a player, the first arrival with the highest serial wins. Starting with an empty serial table, `deliver_valid` and `tracked_length` bound the number of stored serials by the roster size.

Use `Gamelib.Simulation.Clock` for `System.Clock` without a recording. Choose `Clock.countdown` to subtract elapsed ticks, `Clock.byTick` to repeat a state update or `Clock.pair` to advance two states together. Both `Recording.Basic` and `ClockCues` include these definitions.

Use `Clock.countdownWithRefills? cap initial events` for a timer with bonuses. Start with one to `cap` ticks. Supply pairs of elapsed ticks and bonus ticks. Each delay must leave at least one tick before the bonus. The timer discards any excess after each bonus. An invalid start or an expired timer gives `none`.

Import `Gamelib.Simulation.Recording.Basic` to record inputs, query states and branch. Keep the value returned by `Recording.prepare` to share a frame index across queries. Use `Reader.resume` to update the index as new inputs arrive and `Reader.forkIndexed?` to keep an index on a branch. The existing `Gamelib.Simulation.Recording` import includes these operations and the signal readers. Add `Gamelib.Simulation.ClockCues` for built-in forecasts.

`Recording.resume_history` proves that a successful batch appends every input in timestamp order, including ties. On failure, `Recording.resume_error_iff` identifies the accepted prefix and the first failing input. Subtract the starting count from the stop index to locate that input within the batch. `Recording.resume_error_input` proves this lookup succeeds.

`Gamelib.Simulation.Checked` now imports `Recording.Basic`. If you used `Checked` to import `signalsAt`, `signalReader`, `Forecast` or `sparseReader` indirectly, add `Gamelib.Simulation.Recording`.

Import `Gamelib.Simulation.AttemptMenu` for all success and resource queries. Use `AttemptMenu.Basic` for direct decisions and `AttemptMenu.Cache` for `solve` or `solveMany`. Compiled `bestStep` scans actions from left to right and replaces the current choice only for a strictly higher score. The scan uses constant stack space in the number of actions. Evaluating future draws can still recurse on the remaining attempt count. For minimum mean spending among equally successful policies, import `Gamelib.Simulation.AttemptEfficiency`. It now imports `AttemptMenu.Cache`. Add `AttemptMenu.Budget` for `minimumBudgetCached`, `AttemptMenu.Frontier` for `resourceFrontier` or `AttemptMenu.Actions` for `startWith?`.

The attempt modules use `Gamelib.Simulation.Policy.Value` for `PolicyValue`. Import `Gamelib.Simulation.Policy` directly for `Process.optimize`, `System.balances` or `difficultyViolations`.

Import `Gamelib.Simulation.Dynamics` for all system operations and the shared checks from `Core.Foundation`. Modules that run a system import the operations they use. For example, add `Gamelib.Simulation.Dynamics.Pipe` to compose analog or hold controllers, and `Gamelib.Simulation.Dynamics.Signals` to project their output. `System.inspectLast` stops at the first rejection and reads only the last accepted transition of a successful path. Empty paths return the supplied base value.

### Space modules

| Module | Features |
|---|---|
| [AreaMap](../Gamelib/Space/AreaMap.lean) | Connect rooms, courses or regions with locks, items and events. Find a complete route and moves that leave the player stuck. State a condition such as two of three clues, a conclusion without a place and the end of the game |
| [AreaMap.Crew](../Gamelib/Space/AreaMap/Crew.lean) | Connect places for several players who hold doors for each other or act together. Search all orders of moves exactly, for a solution, for fewer players and for dead ends |
| [AreaMap.Hint](../Gamelib/Space/AreaMap/Hint.lean) | Tell a stuck player the next useful step that is open now and keeps the goal in reach. Remove a clue or a key and ask what its loss does |
| [AreaMap.Roam](../Gamelib/Space/AreaMap/Roam.lean) | Decide goals and dead ends of a map with many free things, such as clues or collectibles, without a search through every order of pickups |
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
| [Blockout.Basic](../Gamelib/Space/Blockout/Basic.lean) | Build a level from solids that turn, swing, follow a path, tilt under players or roll by their weight. Add items, doors with keys, doors with plates, clouds, vines, water, breaking solids, conveyors, warps, portals, flight and animals to ride. Move a player with a real size |
| [Blockout.Brawl](../Gamelib/Space/Blockout/Brawl.lean) | Fight waves of enemies in a room with announced attacks, dashes with safe time, pits, pushes, traps and curses. Find attacks that nobody can leave and enemies without a way |
| [Blockout.Crew](../Gamelib/Space/Blockout/Crew.lean) | Let several players share one level. They stand on each other, push together, hold plates and use own powers that stop, show or hide a solid |
| [Blockout.Crew.Bound](../Gamelib/Space/Blockout/Crew/Bound.lean) | Prove on a finite map that a smaller crew never finishes. Answer impossible, possible with a play, or undecided |
| [Blockout.Crew.Compare](../Gamelib/Space/Blockout/Crew/Compare.lean) | Compare the exact map of a crew with the walks that the physics allows |
| [Blockout.Crew.Search](../Gamelib/Space/Blockout/Crew/Search.lean) | Follow a plan of walks and powers, or search all orders of walks between named places. List players and powers that the crew can spare, and states without a found way to the finish |
| [Blockout.Crew.Timing](../Gamelib/Space/Blockout/Crew/Timing.lean) | Replay a solution with all players at the same time. Measure the acts and the waits of each player, how late each walk can begin, and how far repeated runs move a heavy solid |
| [Blockout.Fight](../Gamelib/Space/Blockout/Fight.lean) | Let enemies patrol, chase around walls and fight at real distances, with combos, healing, partners and hiding places. Find how many attacks the player must dodge |
| [Blockout.Limits](../Gamelib/Space/Blockout/Limits.lean) | Compute the limits of a level. Prove that no input leads past a gap, a wall or a storm, and compare the limits with random runs |
| [Blockout.Plan](../Gamelib/Space/Blockout/Plan.lean) | Build a house from rooms and doors in meters. The same data gives walls, shut doors and the links of an area map. Add windows for sight without a way. Test with a walker which rooms are open |
| [Blockout.Play](../Gamelib/Space/Blockout/Play.lean) | Search, replay and time a run, and test checkpoints. Let many players race, survive, carry items or push a ball for a team |
| [Blockout.Rig](../Gamelib/Space/Blockout/Rig.lean) | Join free solids with balls, hinges, slides, ropes and pulleys. Move a soft body that grips with two hands of limited strength |
| [Blockout.Rig.Act](../Gamelib/Space/Blockout/Rig/Act.lean) | Write the planned way as acts of the body and the hands. Replay it, and count how often clumsy players succeed |
| [Blockout.Rig.Explore](../Gamelib/Space/Blockout/Rig/Explore.lean) | Search for other ways, with one hand or without a pull. Test each place of a shaft for a way out, and find out whether a thing can leave its zone |
| [Blockout.Rig.Power](../Gamelib/Space/Blockout/Rig/Power.lean) | Measure the highest ledge, the widest gap and the heaviest thing to push, lift or tip |
| [Blockout.Rumble](../Gamelib/Space/Blockout/Rumble.lean) | Let everybody fight everybody, or teams, on moving solids. Hit, knock out, grab, carry and throw bodies with mass. Use weapons, storms, wind and items |
| [Blockout.Rumble.Contest](../Gamelib/Space/Blockout/Rumble/Contest.lean) | Play matches of several brawls with random arenas and starts. Players can look for the leader |
| [Blockout.Rumble.Review](../Gamelib/Space/Blockout/Rumble/Review.lean) | Read places, waits, chains of knockouts, ways to leave and the worth of weapons. Find rounds without an end before the first run |
| [Blockout.Scout](../Gamelib/Space/Blockout/Scout.lean) | Walk through the rooms of a plan: walk times, views from room to room, and things that a player cannot see or sees too small |
| [Blockout.Shape](../Gamelib/Space/Blockout/Shape.lean) | Boxes, cylinders, capsules, balls and curved ground at any angle |
| [Blockout.Skirmish](../Gamelib/Space/Blockout/Skirmish.lean) | Compare the arrival times of two teams, find their first contact and play rounds with guns, smokes and a charge. Search for places of the defenders that hold against all listed plans |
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
| [ShakeTransition](../Gamelib/Space/ShakeTransition.lean) | Panel overlaps, subject windows and map coverage during camera moves with shake |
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
| [Rotation](../Gamelib/Space/Rotation.lean) | Rational quaternion rotations, composition, inversion and sign-aligned interpolation |
| [UnitDirection](../Gamelib/Space/UnitDirection.lean) | Rotate directions and compare signed cosines without rounding square roots |
| [Route](../Gamelib/Space/Route.lean) | Find a shortest route, locate the first blocked move and check shared capacity on directed edges |
| [ScreenBox](../Gamelib/Space/ScreenBox.lean) | Unrounded screen edges and positive-area overlap in rational pixels |
| [Space3](../Gamelib/Space/Space3.lean) | 3D boxes, intersections, contact, penetration and attachment points. Use `Vec3.distanceSq_eq_zero_iff` to test whether two positions coincide. |
| [Traffic](../Gamelib/Space/Traffic.lean) | Linear obstacle motion, collision times and shortest safe routes, as for a road that the player crosses. This is not road traffic with a load |
| [Transitions](../Gamelib/Space/Transitions.lean) | First-match replay, available actions, state and device restrictions, duplicate keys and self-loops |
| [Transitions.Priority](../Gamelib/Space/Transitions/Priority.lean) | Merge preferred and fallback transitions by source and action |
| [Zoom](../Gamelib/Space/Zoom.lean) | Rational scales, HUD clearance and minimum camera movement across zoom changes |
| [Zoom.Projection](../Gamelib/Space/Zoom/Projection.lean) | Project world points and rectangles and validate a fixed shot at a rational zoom |

#### Maps with real sizes

See the [map guide](../manual/Guide/Maps.lean) for an example of each module.

`Plan` builds rooms in the form of boxes on the axes of the world. Rooms that share a wall touch without an overlap. Run `Plan.issues` first. It lists overlaps and doors that do not lie in the shared wall of exactly two rooms. It also lists two doors that share a part of one wall, because the shut one would block the open one. `Plan.links` gives links in both directions, or in one direction if the door has `into`. `Plan.solids` takes the facts that the player holds and shuts all other doors. A door with `into` stays open in these solids. `Plan.reached` walks through the house in steps of one meter, so make a door about two meters wide. Compare its result with the links.

`AreaMap` facts are permanent. Use `without` for a door that a fact closes. Two doors with the same ends act as alternatives. If the second one adds other facts, a route names it with `Act.via` and its number in `doors`. Add a case for `via` where your code matches on `Act`. These types have new cases too: `Flow.Issue`, `Flow.Clash`, `Brief.Doubt`, `Brief.Pulse` and `Plan.Issue`. `walkthrough` counts moves and pickups. Its `unreachable` result covers sequences of every length, and `cutoff` means that the limit was too small. `softlock` gives `trapped` with the moves that lead to the trap. Counted resources and timers are outside this model.

`walkthrough` and `softlock` visit each set of facts. Each more free thing doubles their time: 13 things in one room need seconds, and 30 make a billion positions, which is more than a computer can hold. For a map with a way back through each door use `AreaMap.reaches?` and `AreaMap.alwaysReaches?` from `Gamelib.Space.AreaMap.Roam`. They take a `Goal` of facts and places and need milliseconds for 30 things. `none` means that they give no answer: a door shuts or leads one way (see `roams`), or the goal asks for a place or a free fact although a final fact ends the game (see `Goal.clear`). `reaches_agrees` and `alwaysReaches_agrees` prove that they never disagree with the full search. They give no route. The time still grows with each real choice, that is a fact that forbids another one.

`Find.needsOf 2 clues` asks for two of the clues, and `Find.lacksOf` asks that facts are missing. Each gives a list of finds, one for each choice. `Find.anywhere` offers a conclusion in each place. `AreaMap.ending` stops all finds after one of the given facts.

`AreaMap.hint?` from `Gamelib.Space.AreaMap.Hint` gives the next useful step. `hint_sound` proves that the step is open now, that its fact is new and that the goal stays in reach. `none` can also mean that no step passed the check, so test `AreaMap.unguided` for your map. The test covers the first open room of each position between two choices, after all free finds. `AreaMap.losing` removes facts. A hint can still tell too much, so read the hints.

`CaseFile` compares claims with a timetable. `contradicts` covers one person in two places and ways that take too long. The time of a way from `Plan.paces` can be 1.42 times the real one, so do not build a contradiction on one minute. `knows` asks whether the speaker could see, hear or learn a claim. It does not ask how a person who tells it knew it. `onlookers` finds people who could watch the deed. `holds_agree` proves that two true claims never contradict each other, and `chance_of_present` proves that true evidence never frees a person who had the time.

The theorems of `Needed` ask for a `Monotone` rule: more things never hurt. Without it `smallest` can miss sets. `Disclosure.settles_monotone` proves the condition for clues. The number of smallest sets can double with each pair of substitutes.

`Script.plays?` lists every way and gives `none` for a loop. For a large script use `Script.tally?`, which needs no list, or `Script.randomPlays`. Word counts split at spaces, so give another weight for a language without spaces. `Script.idleChoices?` finds replies with the same later texts. It does not read the signals of effects, so a reply that only gives an item counts as idle.

`Blockout.clueFaults` and `Stage.faults?` test lines of view and sizes. They say nothing about light, contrast or attention. A place on foot comes from a grid of one meter.

`Plan.solidsWith` cuts windows into the walls. Check them with `Plan.badWindows`. A window makes no link. Its opening must be lower than a standing player. The walker of `nav` does not crawl.

`AreaMap.Vital` adds one counter for health. Damage applies before a cure, and an action that leaves no health is not possible. The damage of an action is fixed. The model does not play the fight or the trap that causes it. Each health value multiplies the number of positions. All doors between two places have the same cost.

`Blockout` uses meters, seconds, kilograms and degrees in floating-point numbers. A solid with `Drive.spin`, `Drive.swing` or `Drive.path` follows its movement and nothing stops it. A solid with `Drive.hinge` or `Drive.free` reacts to contacts, friction and players. Two boxes touch with their faces and edges. Other free solids touch with a row of balls. A box touches a cylinder or land with its corners, with points on its edges and with points of the cylinder or the peaks of the land. A solid with its own movement cannot press a body or a player into a still one. The moving solid then passes through them and does not push them until it has left them. It gives a player no more speed than its own, unless it has `launch`. Walls that hold a player who falls are no ground, so the player cannot climb between them by jumps. A free body returns to its start after each period. The player is an upright capsule. Two balls test its contacts, or three if it is tall. A fast player and a fast free solid move in several parts in one step, so they do not fall through a thin floor. A fast thin solid takes the bodies and players on its way along. `World.pushes` keeps the impulses of the last step, so a stack at rest needs little time. Compiled code is much faster than the interpreter. Use `lake build` or `lake lean`, because `lake env lean` runs the interpreter.

Set `hurts` for spikes and enemies. With `launch` the top of the solid is safe, and a stomp throws the player straight up. In the air, speed above `Runner.speed` fades. A stomp removes the enemy for the rest of the run. Set `gone` for a floor that disappears and `wait` for a device that starts later. For a side-view course, set `Hunt.angles` to 0 and 180 degrees.

`Trail.run?` keeps only some runs, so `stuck` does not prove that a level is impossible, and a result is not the fastest run. `Trail.confirms` replays a result with the same physics. The bots of `Trail.race` look ahead but do not foresee other players. Compare the places in `falls`, `hits` and `places` before you compare times. `Trail.play` runs a race, a survival round or a team round. A grab slows two players for half a second. In a team round it takes the item. Rigid bodies in an engine can take other paths after a contact. The tests compare rolling, jumps and turns with their formulas.

A player jumps up through a solid with `Kind.cloud` and stands on it. Only its top holds the player, and other bodies fall through it. In a zone of `pools` and on a `Kind.vine` the jump input lifts the player at `Runner.fly`. Without this input the player sinks slowly. Water has no breath limit and no current. All searches of movement are samples of runs. `Trail.bars` and `AreaMap.softlock` are different. `Trail.bars` covers all inputs, and `AreaMap.softlock` covers every order of moves between places.

An item, a stomp or a breaking solid removes the solid for the rest of the run and for all players. `Solid.needs` lists the solids that must disappear before a door does. A solid whose `gone` time has passed counts too. For `Trail.takes` such an item is lost and not taken. The same applies to an item that disappears with its own needs. `Trail.takes` lists items that a run must take. Put a mark at each of them. A mark ignores the height of the player. Set `Trail.high` if the player must come down to it, for example to a portal in the floor. In a race, an item that one player takes counts for all players, and nobody finishes before. A bot leaves its lane for an item near the mark. A player carries a free solid with `toss` while the input has `hold`. A carried solid touches nothing until the throw, and only one player can hold it. Set `Hunt.carry` to search for runs with throws. A bot with `throws` throws the solid at an enemy or a solid that breaks within nine meters. Bots fly if a flight brings them nearer to the next mark. A bot with `keeper` guards its goal. In tests it halved the goals of one attacker, but a second bot that ran to the ball stopped more. `rise` and `calm` make the floor rise like slime. Armor absorbs a touch of a solid with `hurts` and does not protect against a fast solid. `nav`, `sees` and `overlaps` ignore items, warps and portals. `Blockout.without` gives the level behind an open door.

`Solid.portal` places an opening that leads to another one. A player or a free solid whose center enters from the front leaves the other opening at once. The speed keeps its size and turns with the openings, so a deep fall becomes a long flight. A warp in contrast stops the player. The player stays upright and leaves from the middle of the opening. Set `Runner.drag` to a small number for such a level. Its default is `airAccel`, which soon removes the extra speed in the air. Keep the place in front of an exit free, because the engine does not test it. `Trail.bars` answers `unbounded` for a level with a portal, because a player who falls again and again gets any speed. It gives the same answer if `drag` or `airAccel` is zero. To prove that a room needs its portals, ask about the level without them.

A solid with `pressed` is away while each solid named there carries a player or a free solid. `needs` in contrast opens a door for the rest of the run. The door does not shut on a player or a free solid in the doorway. `nav` and `Trail.bars` treat it like other doors that can open.

A player can touch one free solid at two or three heights in the same step. Each of these contacts now pushes the solid, so it gains the momentum that the player loses. Earlier versions kept only the last push. Check levels with a heavy crate again, also for one player, because a crate that stood still can move now.

A steady push moves a free solid if `mass*accel` of the player times the grip of the player's ground is more than `0.6*grip*gravity` times the weight in kilograms. This `grip` belongs to the still ground below the solid, and the own grip of the solid does not count there. With the default runner of 60 kilograms, `accel` 50, gravity 18 and grip 1 on flat ground, the limit is 278 kilograms. In runs of three seconds from a stand, one player moved a crate of 264 kilograms by about two meters and a crate of 300 kilograms by less than a millimeter. Crates of 0.95 times the limit moved more than two meters in four seconds for one, two and three players in a row, and crates of 1.25 times the limit less than 0.3 meters. Repeated runs also move a crate above the limit. One player moved a crate of 450 kilograms by five meters in less than two minutes. `Stage.creep` tries steady pushes and runs in several rhythms and gives the greatest way. Use it for each solid whose weight must need more players. A belt under the crate that runs back slowly is a brake. A small result is no proof, because the test uses only its list of rhythms.

`Trek` adds stamina, water and wind to `Blockout`. The player climbs every steep surface unless its solid is in `smooth`. `Trek.search` follows your marks, so add a mark for each detour and each place to rest. Set `glider := false` for a player who has not found the glider yet. Set a small `near` if the player must stand on a mark. A result of `stuck` shows the best try and is not a proof. Compare it with the climb time and the stamina, or prove the height with `Trek.sealed`. A climb gives no upward speed, so a player who lets go again and again does not save stamina. `Shape.ground` makes land from a formula with smooth cells, so use boxes and cylinders for cliffs and caves. `Trek.seen` tests guards that keep to their path. Set `Guard.facing` for a guard with one stop. `sees` looks at the ground eight times in each cell, so it can miss a peak that is narrower. Use `Trek.clash` for enemies that react.

`Envelope.survey` searches all movements within limits: the greatest speed, the upward speed at each place and the gravity. `Envelope.survey_proved` states that `proved` covers every such movement. A start without support gives `unsupported`, because no movement begins there. The answer `found` gives a cell that the limits allow. It does not mean that a player can get there.

`Trail.bars` computes these limits from the solids and gives `proved`, `open_`, `unbounded` or `cutoff`. The answer `unbounded` names the reason, such as a solid with a size of zero, a number that is not finite or a speed that passes too many cells in one tick. The limits come from floating-point numbers at sample points with a margin, so they can be wrong. `Guarded.run` makes this harmless: it compares each tick of the engine with the limits and sends a player who breaks them back to the start. `Guarded.never_escapes` then states for every list of inputs that the player never stands in the finish. It holds for every physics and every rounding. Build the same guard into your game to get the same guarantee there. Without the guard, the proof covers only runs that keep the limits. `Trail.barred` therefore also plays 100 random runs and the best try of a search. It fails if the guard acts, so in these runs the game with the guard and the game without it are the same. The proof covers hits, warps, animals and solids that turn or tilt. A hit adds upward speed once, and gravity counts less until the next support. This covers every later hit, because a player is safe for `Runner.down` seconds. Solids that move, break or open are places to jump from and never walls. Use `Trail.shut` to keep a door closed. Items that give flight are `unbounded`. So are solids with weight, because a player can push them to any speed and to any place. Set `Solid.cap` and `Solid.pen` to give such a solid a greatest speed and an area that it cannot leave. Then the proof covers it. `cap` also gives a seesaw smaller limits. Solids that players carry with `toss` need neither. A solid with `toss` never blocks a player. The limits are two or three meters wider than a jump, so an obstacle near the limit stays `open_`. Make the obstacle larger or the cells smaller. Small cells take much more time. A movement that leaves the `Region` counts as a success, so include the land around the start. Increase `drop` if players fall far onto an edge.

`Trek.sealed` proves that nobody gets over a smooth wall on open land. A wall that can open is not sealed. Use `Trek.shut` to ask about the time before it opens. `Ascent.below_ceiling` covers every order of climbs, jumps, falls and winds. `Trek.ascent` computes its numbers from the highest solid, the stamina and the winds. `Trek.obeys` compares them with random acts. The check of the ground below the wall uses points around it. `Trek.steep?` proves that nobody without a glider gets onto a solid. It follows every chain of flights to the solids and the ground around it. The longest flight, the greatest climb and the highest place in this area give the limit. The target of a warp counts as such a place. It answers `none` for a level with a glider or with solids that move, launch or tilt.

`Trek.clash` gives each fighter a basic attack, skills with pauses and weak points for elements. An enemy runs straight to a player whom it sees. Behind a wall it takes the shortest way over the ground. `nav` finds this ground from the still solids, one meter apart, so it misses gaps that are narrow or lie between two points. Enemies ignore moving platforms and know the place of the player until they give up. Enemies give up after `lose` seconds or at `leash` meters. Fighters do not block each other. A script of `Stance.follow` does not react to an attack. `combo` and `heal` belong to each fighter, a skill ends the row of `combo`, and `allies` attack the nearest enemy. Partners do not help each other in other ways. Walls stop attacks of both sides. `Reaction` changes the damage of one element after another. `stops` freezes the target for some seconds. A fighter with `shot` sends missiles that stop at walls. `drop` gives them gravity and `lead` aims ahead of a moving target. Use `Stance.visit` for scenes in rooms: the player walks to each place and waits. `hides` lists places where nobody finds a player who entered unseen. `dodgeNeeded` compares fights by difficulty and does not predict how real players do.

`Belts.rate?`, `Belts.stuck?` and `Belts.round?` are exact for one layout and one start, because the line repeats itself. `none` means that the search ended before. `Belts.bottlenecks` compares the rates with one kind of machine at twice the speed, so two kinds that hold the line back together give an empty list. A part that is no obstacle for a belt in the real game needs its own `Belts.Part`.

`Expansion` plays rules and no people. A tick does the income, then the work and then the purchases. If a rule wants an offer that it cannot pay, it saves and buys nothing else, unless `Rule.first` has another wish. Do not call `Expansion.run` directly in `Lab.sweep` or as the loss of `PlanSpace.climb` with a rule that you write there. The interpreter then builds the game again on each call. Write a definition that plays one whole game, and pass it.

`Placement.Rules.arrange?`, `Belts.wire?`, `Belts.design?` and `Deposit.Land.make?` return only answers without a fault. Their `none` proves nothing, because each search has a limit. `Placement.route?` finds a shortest way within its limit and crosses nothing. Use `Network.unreachable` to prove that no way exists.

`Orbit.scan` stores each state and tells why a game stops. `Orbit.firstRepeat?` stores two states and gives only a repeat. Use it for large states.

`Skirmish.play` compares plans and maps. It is not a model of skilled players. Everybody looks in all directions, shoots at the nearest visible enemy and follows a fixed list of stops. `scatter` moves each stop at random, so that a rate does not depend on one meter. There is no recoil, no grenade damage and no sound. All soldiers use the walking speed of the level. The map holds only places that the first attacker can reach by steps of one meter, so ladders, jumps and moving solids do not count. `Skirmish.posts` is a random search. Its answer is a good defense and not the best one. If it fails, the map can still be fair. `Skirmish.contact?` tests each second place, so the real contact can be a little earlier. `RoundEconomy` gives all players of a team the same money. It has no gifts and no reward for a plant or a kill.

`Nav.links` gives the steps from a place of `nav`. A thin wall or a high edge between two known places now stops a step. `Nav.field`, `Nav.next` and the enemies of `Trek.clash` follow these links. Earlier versions let them pass a thin wall if both sides had another connection.

Import `Gamelib.Simulation.BoardBattle.Classes` for squad tactics with the usual rules, and only `Gamelib.Simulation.BoardBattle` if the attack, the turn order and the skills are your own. `Rules.obey?` refuses each order against the rules, and `refused` counts refused orders. The first side has the number zero, and `Task.judge` reads the goals from its side. A computer player sees the whole battle. `Rules.dangers` holds each cell on which an enemy hits the unit next turn, unless another unit of its side falls first. It can hold a few more cells, because enemies can block each other. The captains look at one unit at a time, and a captain with several plans tries each plan for one round with other dice. `Site.game` and `Site.model` give the mission to the players of `Gamelib.Verification.Balance.Players`: one step is one round, and the move is the captain who leads it. A better player can win more often.

`Board.range` gives one shortest way. `Range.exact` tests an answer, and `exact_real` and `exact_least` prove what a pass means. `Board.line` treats both ends alike, and a line through a corner takes one of the two cells. `Layout.ground` looks at the middle of each cell only, so a thin wall between two middles blocks sight but not a step. Give each parallel task its own `Site.copy`, as `Site.games` does.

Import `Gamelib.Simulation.Siege.Site` for a tower defense. Enemies, towers, skills, waves and maps are data, so `Lab.Knob` can change them. `Siege.Rules` holds the parts that need a function: the way of an enemy, the damage that passes, how two slows join and which enemy a tower takes. `lanes`, `Maze.rules` and `hunt` give rules for fixed roads, for walls and for enemies without a road. An order that closes the last way is refused. `run_append` and `run_frames` prove that the number of ticks in a picture does not matter if the player gives the same commands in the same ticks. `account` proves that prices, sales and rewards explain the gold. `pace_pos` proves that no slow stops an enemy. Damage arrives in the tick of the shot, enemies do not push each other, and no unit of the player walks. A way in a maze has steps to four neighbors only.

`learner` and `careless` are rules and not records of people. Give `play` enough ticks: a game that has not ended counts as no win. Slow towers can make games very long, and a small limit then hides a plan that wins.

`Road` measures along the middle line on the ground. Lines and arcs use exact formulas, `time` and `crossings` use steps. `nearest` can jump between two parts of a road at a loop or a bridge. Give it the last distance as `hint`. `rounded` makes a corner tighter if its neighbor is too near, so read `radius?`. `closing` closes a round course with two straight pieces, or tells which turn, height or length is missing. There is no transition curve between a line and an arc.

Import `Gamelib.Simulation.Workshop.Audit` and `Gamelib.Space.Blockout.Workplace` for a team that works against the clock, for example in a kitchen. `Workplace.fit` reads the ways and the stations from the solids. Call `Workplace.issues` and `Workshop.issues` first. `Workshop.engine` prepares fast tables. Call it once for each workshop. The floor has cells of one meter, counted from the first start. Put the sides of counters halfway between two cells. The level is read every half second, so faster changes can get lost.

`Engine.rounds` plays a team that follows simple rules. Its score is a lower limit for the best team, and it does not predict real players. The workers see the whole floor, never talk and plan only for open orders and for the number of further orders in `ahead`. A stronger rule can change which design looks better, so compare more than one `Crew`. `Engine.bound` is an upper limit for all plans of the model. `most_sound` proves only the last step: no numbers of dishes within the limits are worth more. No theorem shows that each limit is right, so also check that simulated rounds stay below it. The bound can be several times higher than the best known score. `Engine.bestSplit` tests all fixed splits for a few rounds and the best ones again. It can take minutes for three workers. `fitStars` sets stars after the result, so mark them as `.fitted` and check them with other seeds and `starMisses`. Use `MapTopic.workshops` with `guardBriefMap`.

`Viewpoint` uses meters, degrees and a picture from -1 to 1. `Viewpoint.place?` gives the same place as `RenderLens.project?` with exact fractions, if you set the angle with `Viewpoint.lensAngle`. Compute the solids once with `Blockout.Scene.blocks` and test many lines of sight with `Blockout.Scene.clear`, `Viewpoint.sees` or `Viewpoint.faults`. A subject is one point, so a wall can hide the rest of a body. `Viewpoint.warning` and `Viewpoint.swing` look only at the moments that you give. No number in this module says which turn of a camera is comfortable for a person.

`Blockout.Crew` moves two to four players in one `World`. A fall of one player ends the run. A crouch, a carried player and a rope do not exist. The players are upright capsules with a flat head. A head holds a friend only while its owner stands, so nobody jumps from a friend in the air. A push does not move a player into a wall or faster than the own run. `Crew.pushLimit` gives the weight that some players can push over flat still ground. Keep a margin of a quarter. A power answers within `reach` of the nearest solid, also through a wall.

`Crew.Stage.explore` moves one player or one group at a time from place to place. It gives an `Atlas` of the found states. The search uses a finite set of inputs, so an empty `wins`, `spare` or `unused` says that the search finds no way. It does not prove that no way exists. Run `Quest.issues` first. Two places that overlap can hide a walk. Look at `short`, which counts walks that a limit stopped. Add places for each idea of a player, because the search never stops at a place without a name. Each time in `Quest.waits` multiplies the work for a power that stops a moving solid.

`Atlas.dead` lists the states from which the search finds no way to the finish. For an exact answer, write an `AreaMap.Crew` and run `softlock`. `walkthrough_unreachable` proves that the answer `unreachable` covers every order of moves on the map. The map can still differ from the level, so run `Stage.compare`. It lists found walks that the map does not allow. For one player who is alone, `Crew.alone` gives a `Trail` for `Trail.bars`, which covers all inputs. For several players use `Crew.bound`.

`Crew.bound` builds a finite map that allows each move of the engine and often more. It searches the whole map. `impossible` means that the map has no way to the finish, and `bound_impossible` proves this statement about the map. The step from the engine to the map uses floating-point lengths with margins and is not a Lean proof. Random plays in `GamelibTest.BlockoutCrewBound` compare both. `open_` means only that the map has a way. The bound covers plays in which nobody is hit. It does not cover a heavy solid that players move a little with many runs, so use `Stage.creep` for that. It also does not cover errors of the contacts, for example a way through a wall. It gives `unknown` for turned solids, solids that carry players, portals, water, launches and maps above the limits. Move a level away from the limits if the answer is `open_` and you expect `impossible`: the bound for one jump lies up to 1.6 meters above the longest gap and up to 0.4 meters above the highest ledge that test players reached.

`Crew.verdict` asks the bound first and then the search. `possible` holds a play that the engine confirms. `undecided` means that the bound allows a way and the search finds none. Treat it as an open question. A common cause is a player in a doorway: a door with plates stays open while somebody stands in it, so the players can pass one after the other.

A power without `walks` acts only while its owner stands still on the ground. If the owner uses it in a run, the owner stops first.

`Stage.tighten` lets the players of a found solution act at the same time. The result is a replay and not the fastest run. `Stage.slack` delays one player while the others do not wait. Real players look at each other, so they have more time. `Stage.windows` counts the moments at which a power can start.

Import `Gamelib.Space.Blockout.Rig` for a soft body with two hands and for joints between free solids. The body is a torso, a foot and two hands. Its arms are muscles with a limited force, so a body that is heavier than the force of one arm needs both hands to pull itself up. Elbows, knees and a body that goes limp are not simulated, and an outside force keeps the torso upright. `Joint` gives balls, hinges, slides, ropes and pulleys. `Rig.issues` reports each feature of a solid that this module does not support, such as items, solids that hurt, portals and pools of water.

`Rig.step` has its own solver. `Blockout.step` moves one capsule and solves contacts only. `Rig.step` solves contacts, joints, muscles and grips together in `parts` short steps for each tick. The two solvers give different answers for the same level, so do not use the limits of `Blockout.Limits` for this body. No limit is proved for it. `Rig.drift` measures the error of the joints and `Rig.energy` the energy. Check both when a joint carries much more than its own mass.

`Rig.play` runs a list of `Act` and `Rig.replay` repeats its input. `Rig.tally` counts how many runs with the faults of `Clumsy` succeed. `Rig.way?` searches for a way with one hand or without a pull. An empty answer means only that the search found nothing. Rare tricks need many seeds: in one room only one of 80 searches found the way. Run the same search in a room that has a way, count how many seeds find it and state this rate.

Prefer the systematic checks where they fit. `Rig.leak` moves a thing over a grid as if a hand could carry it anywhere, with all doors open. The answer `closed` means that the thing cannot leave its zones, apart from rounding errors and solids that the solver presses into a wall. `Rig.traps` drops the body at each place of a zone where it fits and searches for a way out of each. `Survey.lost` looks only at the places of one random search, so it can miss a loss. A game engine has other physics. Measure the body there again, and test the feel with people.

Import `Gamelib.Space.Blockout.Brawl` for action rooms with one hero. `Trek.clash` gives each attack a reach. `Brawl` also gives it an area and a place, so a step or a dash can leave it. Call `brawl.ground` once and give the result to `Brawl.issues` and to each `Brawl.fight`. The ground holds the floor around the start and the enemies of this room. Compute it again if one of them moves to another island. The ground has cells of one meter and ignores heights. Make passages and pits at least two meters wide. A narrower pit counts as floor, and nobody jumps. `Strike.slack` compares the warning with the way out on foot over free floor. It does not look at walls, at other enemies or at a dash. The hero of the simulation follows simple rules: it goes to the nearest enemy, strikes and leaves the attacks that it sees. It does not plan, hide or lead enemies into traps. Use the results to compare rooms and versions. They do not predict real players. The start of a fight can decide its result, so repeat each check with starts one meter away.

Import `Gamelib.Space.Blockout.Rumble.Contest` for brawls of many players. `Rumble` moves the bodies with the physics of `Blockout.stepPlayer`, so ice, belts, vanishing floors, swinging decks and solids with `hurts` act on them. `Brawl` has a flat ground and one hero. A push has the speed `push/mass`. `Blow.shoves` estimates the way of a pushed body, and in the tests a body goes 55 to 90 percent of it. A fighter sleeps after its `wits` are gone. `Sleep` makes each further sleep longer up to `most` and protects the fighter after it wakes up. A fighter can lift a body up to its `strength` in kilograms. The bodies are upright and have no limbs. Nobody holds a ledge or climbs back. Blows pass thin walls, a held body ignores ceilings, and the storm does not count while somebody is held. `Exit.beaten` names the last opponent who touched the fighter within `credit` seconds. `Exit.danger` and `Exit.slip` name the other falls.

`Rumble.issues` reports `endless` if no storm closes to zero, no floor disappears and no liquid rises. This is a check of the data. A wind or a train can end a round too, so play a round of peaceful fighters to confirm the result. `Rumble.play` starts each seed with its own dice, so the number of tasks does not change a result. The computer players go to the nearest opponent and throw at the nearest edge. They know no routes and do not dodge, bluff or make pacts. Use the rates to compare versions. They do not predict real players, and they do not show whether a wobbly body is fun. Repeat each check with other seeds, starts one meter away and half of the `tick`.

`Lab.outlast` gives the chance to leave later than another label. A tie counts one half, and labels that never meet also give one half, so check `Lab.unmet` first. `Lab.uneven` compares first places with a band. `PointMatch.settled_sound` proves that nobody reaches a player who is `settled`. `PointMatch.hopeless_sound` proves that a player who is not `hopeful` cannot win alone. `countback` breaks equal totals by the last round, then by the round before it.

`Knockout.cut` ranks lower numbers first. `cut_fair` proves that nobody leaves with a better result than a player who advances. `keep` can advance more players than planned, and `drop` can advance nobody. `counts` and `issues` assume a round without such ties. Give `cut` one row for each player and `teamCut` one score for each team. `play` ignores results of players who are out and needs `DecidableEq` for the players.

`guardBriefMap` checks that each topic has a row, a sample and a link to the required type. A link counts if the declaration has one of these types or gives a value with one of them. It also counts if a field holds such a value, up to three levels deep, as in a list of records with a map each. A library function does not count. The check cannot tell whether the sample tests the topic. Use `MapTopic.blockout`, `MapTopic.rooms`, `MapTopic.expedition`, `MapTopic.arenas`, `MapTopic.scene`, `MapTopic.ragdoll`, `MapTopic.chambers`, `MapTopic.rivalry`, `MapTopic.deckRun`, `MapTopic.delve`, `MapTopic.brawlParty` or `MapTopic.workshops`, or supply your own list. Use `MapTopic.together` for a level that players solve together, and add `MapTopic.powers` if their powers differ. Add `MapTopic.direction` to each list. `PuppetTopic.portrait` and `PuppetTopic.figure` from `Brief.Puppets` serve for flat figures. Add `PuppetTopic.fighter` if the figure hits others. `InterfaceTopic.menus` from `Brief.Interfaces` serves for game interfaces. Add `InterfaceTopic.battle` for commands in a fight and `InterfaceTopic.talk` for text boxes. `RacingTopic.circuits` from `Brief.Racing` serves for racing games. Add `RacingTopic.karts` for slides and items, and `RacingTopic.cup`, `RacingTopic.splitScreen` or `RacingTopic.online` if the game has them. `DuelTopic.cards` from `Brief.Duels` serves for card duels. Add `DuelTopic.answers` if a player can answer in the turn of the other one.

`Flow` holds the expected order of play. `Flow.issues` compares the beats with the limits `quiet`, `push` and `rise`. Seconds and strain are estimates of the designer until a person plays. `Flow.clashes` compares them with a simulation. It needs a different name for each beat and one measure for each beat. It reports a time that nobody can reach, a time above `slack` times the usual time and a time below half of it. It also reports a beat that no weak computer player finishes and an easy beat with more trouble than a hard one. `Trail.measure` uses patient bots. Set its `time` above twice the seconds of the beat. Otherwise it stops too early to find a slow beat, and `clashes` reports `cut`. A `Bot` with `patient` waits at an edge for a ferry and avoids falls that it foresees. After a dead end it returns to the last mark. Do not put a mark on a solid that moves, because a player can return there and find nothing below. Computer players do not read, explore or learn, so this check finds contradictions and confirms nothing. The check finds a missing reward and cannot tell whether a reward is good. `guardBriefFlow` stops a brief whose aim does not list these problems as gaps. In `guardBriefAims`, a sample without a basis and a review without a play entry keep their row unconfirmed.

#### Space imports

Use `Gamelib.Space.Passage.Basic` to replay a supplied route. `Gamelib.Space.Passage.Dash` imports it for movement and clearance. Import `Gamelib.Space.Passage` for route search and the reachability definitions previously available through `Dash`.

Use `FloorPlan.dashHeading` for eight directions. North decreases y. A diagonal step moves one cell on each axis. Set `allowCornerCut` to false to require both side positions to fit. An invalid start gives `none`.

Use `Rows.clear?` with a bottom-left origin. It rejects zero dimensions, repeated positions and cells outside the board. It returns the original row numbers in ascending order. Surviving cells keep their input order.

Import `Gamelib.Space.Transitions.Priority` for `Transitions.prioritize preferred fallback`. Keep the first preferred row per source and action, then append all fallback rows for the remaining pairs. Both groups retain declaration order, including duplicates in the remaining fallback rows. A deterministic fallback guarantees a deterministic result. The compiled scan uses a reverse accumulator. Comparing distinct preferred pairs still takes quadratic time. With hashable sources and actions, use `Transitions.prioritizeIndexed` to look up each pair in a set. `Transitions.prioritizeIndexed_eq` proves equality of the ordered lists, including repeated fallback rows.

For hashable widget IDs and keys, `Panel.preferFocusMovesIndexed` indexes the live IDs and preferred bindings each time it computes a screen’s moves. The resulting plan is equal to `Panel.preferFocusMoves`. Looking up an individual move still scans the resulting table.

Use `Panel.replayFocus game plan start keys` from `Gamelib.Interaction.Focus.Replay` to process a recording from a game state and focused widget. It stops at the first rejection. `FocusFailure.index` starts at zero and `before` contains the state, focus and ordered signals after all accepted keys. An empty recording succeeds with no signals, even at an unavailable widget. To validate the panel and starting widget, build a controller first. For a valid controller, `replayFocus_controller` proves agreement with its replay after discarding the error details.

To resume from a successful prefix, pass the prefix length, resulting state and focus pair, reversed signals and remaining keys to `Panel.replayFocusFrom`. The theorem `Panel.replayFocus_append` preserves the absolute error index and the signal order across that boundary.

`Panel.replayFocusIndexed` in `Gamelib.Interaction.Focus.Indexed` builds one index per uninterrupted sequence of movement keys and reuses it for the next activation. After any successful activation it discards that index. It needs hashable widget IDs and keys, with no equality requirement on game states.

For keys interleaved with clicks, import `Gamelib.Interaction.Focus.MixedReplay`. `Panel.replayMixed` and `Panel.replayMixedIndexed` stop at the first failure and return its zero-based position, the rejected input, the preceding state and signals, and a `MixedIssue`. A click can restore focus even when the starting widget is unavailable. The indexed replay discards cached bindings after a successful click or key activation. It performs a fresh hit test on each click. `Panel.replayMixed_keys` relates key-only recordings to `replayFocus`, including failures.

For recordings that arrive in chunks, bind `cursor := panel.beginMixed game plan start` and use `cursor.feed inputs`. On success pass the returned cursor to the next chunk. It retains the key index across chunk boundaries and shares earlier signals. Read `position` and `current` without traversing the signal history. Call `finish` to return the state, focus and signals in order. The cursor captures its game, panel and plan, so start a new recording if any of them change.

Use `cursor.feedUntil inputs` when you need to correct a rejected event. On failure it returns the cursor immediately before that event and its diagnostic. Feed the replacement followed by the remaining events to that cursor. The failure index counts inputs since the beginning of the recording. Subtract the original chunk cursor’s position to locate the rejected event in the chunk. `Panel.MixedCursor.feedUntil_retry` proves agreement with replaying the accepted prefix and replacement. `Panel.MixedCursor.feed_flatten` covers any number of chunks, including empty ones.

For one event, `Panel.mixedStepChecked` in `Gamelib.Interaction.Focus.Mixed` preserves keyboard errors under `.key`. Clicks check for a front widget, enablement, scope, a binding, acceptance by the game and a live restore target, in that order. A disabled front widget blocks widgets behind it. The `.lostFocus` error identifies both the clicked widget and the intended target.

For repeated queries on one state, import `Gamelib.Interaction.Focus.Indexed` and bind `screen := panel.prepareFocus game plan state`. Each `screen.step id key` or `screen.keyOutcome id key` starts from that state. For a custom input loop, `screen.advance id key` returns the change and an optional index on success. Use the retained index after movement. If the index is absent, prepare a new one from the resulting state before the next key. The index stores live IDs and the first move per source and key. A blocked first move still consumes the key. Activation checks restored focus against the resulting state’s scope. `screen.keyOutcomeBy observe id key` passes a successful action and its change to the observer.

By `Transitions.prioritize_append high low fallback`, merging `high ++ low` over `fallback` gives the same rows in the same order as `prioritize high (prioritize low fallback)`.

With `Transitions.restrictTo`, if the first matching row points outside the live set, you lose all rows for that source and action. For focus shortcuts, `Panel.preferFocusMoves` filters preferred rows by both endpoints before choosing the first match.

For a trigger with linearly changing signed distance, use `Gamelib.Space.Crossing.Basic`. Orient the distance so it increases during forward travel. `Crossing.reach` counts arrival at zero and `Crossing.exceed` counts departure from zero. Both ignore stationary and backward steps. Split curved or reversing motion into linear segments. For finite gates, import `Gamelib.Space.Crossing.Gate`. `mode.sweepGates` checks a moving point against each directed segment. Travel from right to left relative to the segment counts, and the intersection may lie at either endpoint. Zero-length gates never fire.

Import `Gamelib.Space.Crossing` for `mode.sweep triggers cutoff`. The result uses exact fractions of the step. Earlier times come first. Smaller priority numbers win ties, then input order breaks any remaining ties. A cutoff excludes simultaneous and later events. Use `none` to keep all hits, including arrivals at fraction one.

Import `Gamelib.Space.Crossing.Leg` for `mode.sweepLeg a b gates`. Supply two `Crossing.Sample` positions with increasing rational times. You get absolute crossing times in `(a.atTime, b.atTime]` for `reach` and `[a.atTime, b.atTime)` for `exceed`. If the mover waits on a gate before continuing forward, use `reach` for the arrival time or `exceed` for the departure time.

Import `Gamelib.Space.Crossing.Path` for `mode.sweepPath start rest gates cutoff`. Include a sample whenever the mover turns, changes speed, stops or starts again. Between samples, the mover travels in a straight line at constant velocity. Use an absolute cutoff to keep hits strictly before that time. Repeated or decreasing sample times give `none`, even past the cutoff. A valid path with no hits gives `some []`.

To split a path, start the second part at the last sample of the first and keep the same mode, gates and cutoff. By `sweepPath_append`, you can concatenate the two hit lists in order to recover the full result. If either part fails, the full path fails.

`Gamelib.Space.ShakeTransition` imports shake offsets and visibility. Add `Gamelib.Space.CameraShake` for player settings and fixed-shot audits. `Gamelib.Space.ShakeReview` still includes both.

Import `Gamelib.Space.Interpolation` for all four interpolation modules and zoom selection. The compiled `checkTransition` stops at the first obstruction after checking both endpoints. Use `Shot.obstructions` for the full list.

Import `Gamelib.Space.CameraShake.Offsets` for shake schedules without camera geometry. `mix` sums both coordinates in one pass. For one displacement, `Gamelib.Space.CameraShake.Visibility` provides `isClear` and `issues`. Use `Gamelib.Space.CameraShake.Audit` to find the first failing tick in a fixed shot. Use `Gamelib.Space.CameraShake.Settings` to apply a player's settings to a schedule. The full `Gamelib.Space.CameraShake` import includes both.

For a fixed shot, `CameraShake.firstIssue?` follows the supplied plan. Pass `withSettings plan initial changes` to check one sequence of toggles. Use `CameraShake.firstSettingIssue?` for the earliest tick at which some sequence could hide a subject. If the unshaken view fails, disabling shake at tick zero exposes the problem immediately. Otherwise the enabled plan determines the result. By `firstSettingIssue_none_iff`, `none` guarantees visibility at every tick under either initial setting and every finite sequence of immediate toggles.

Import `Gamelib.Space.CameraRoute.Check` to check a supplied path without loading route search. Pass the initial and final shots, then the list of arrivals. An empty path succeeds only if the two shots coincide and the view is valid. `Gamelib.Space.CameraRoute` also includes route search.

Use `Gamelib.Space.ShakeReview.Basic` to check a moving camera with shake on and off. Import `Gamelib.Space.ShakeReview.Settings` for `CameraShake.checkAllSettings` and `review_withSettings`. The checker tests the move with shake off and on. By `checkAllSettings_iff`, those checks pass exactly when every finite schedule of immediate toggles passes, including a toggle at the last tick. The shake clock keeps running while disabled. The full `Gamelib.Space.ShakeReview` import also includes route search and fixed-shot audits. `CameraShake.checkMove_iff` relates the Boolean result to `SafeMove`. The check stops at the first failure. The full `review` shares indexed displacements across panel and edge reports. Both checks include the offset at the final tick, even if it differs from the last interior hold.

For code that relied on indirect imports, add the following modules as needed.

| Previous import under `Gamelib.Space` | API | Add |
|---|---|---|
| `CameraShake` | `Shot.transition`, `Shot.obstructions`, `checkTransition` | `Gamelib.Space.Interpolation.Camera` |
| `CameraRoute`, `CameraShake` | `Tween.overlapAt`, `Tween.phase`, `Tween.stamp` | `Gamelib.Space.Interpolation.Timed` |
| `CameraRoute`, `CameraShake`, `ShakeTransition`, `ShakeReview` | `Tween.collisionTime?`, `Tween.firstCollision?`, `Tween.collisions` | `Gamelib.Space.Interpolation.Collisions` |
| `CameraShake`, `ShakeTransition`, `Interpolation.Camera` | `autoZoom`, `trackZoom` | `Gamelib.Space.Zoom` |

`Gamelib.Space.Navigation` re-exports `Space.Network`. Compiled `perceive` checks each signal by directed distance and keeps the best reachable candidate. `perceive_eq_bestBy?` relates the result to the single-pass ranking in `Logic.Ranking`. For hashable nodes, `perceiveIndexed` shares one `distanceIndexed` search among all signals at an origin and applies each signal’s radius separately. It stores one distance result per distinct origin, including failed searches. See the [guard and sentry examples](../manual/Guide/Planning.lean) for tie handling.

`Gamelib.Interaction.Focus` and `Gamelib.Presentation.Lifecycle` import `Gamelib.Space.Transitions` for table lookups. Use `Gamelib.Space.Transitions` for `follow` and `actionsAt` without graph search. Add `Gamelib.Space.Navigation` for `Transitions.network`, path search, stimuli or gates.

Use `Gamelib.Space.Clearance` for all rectangle searches. `Space.Passage` and `Tactic.Space` import `Clearance.Free`. `DragArea` and `CaptionLayers.Area` import `Clearance.Region`. If you relied on indirect imports, add `Gamelib.Space.Basic` for grids and zones or `Gamelib.Space.Clearance.Region` for sample grids after importing `Interaction.Access`.

### Tactic modules

Import one or more groups to choose the rules available to `simp only [game_simps]`. For example, `Gamelib.Tactic.Logic` suffices for a proof about composed specifications. Import `Gamelib.Tactic` for the full set.

`Gamelib.Tactic` and `Gamelib.Verification.Cover` now use `Gamelib.Physics.Frame` for coordinate transforms. If you relied on either import for collision tests or spatial indexing, import `Gamelib.Physics.Sweep` directly. It includes the frame API.

| Module | Features |
|---|---|
| [Tactic](../Gamelib/Tactic.lean) | All simplification groups, rule checks and design dependency tracing |
| [Attr](../Gamelib/Tactic/Attr.lean) | Register the empty `game_simps` set |
| [Core](../Gamelib/Tactic/Core.lean) | Inventory limits, validation, rate composition and budget solvency |
| [Brief](../Gamelib/Tactic/Brief.lean) | Match source keys to Lean declarations. Keep manual checks, alternatives and conflicts visible |
| [Brief.Probe](../Gamelib/Tactic/Brief/Probe.lean) | Change the design in many small ways and reject samples that pass every time |
| [Brief.Trace](../Gamelib/Tactic/Brief/Trace.lean) | Track the brief definition, linked local names and their dependencies |
| [Brief.Aims](../Gamelib/Tactic/Brief/Aims.lean) | State what each row is for, give a basis for each limit and record play tests. Keep AI opinions apart from other evidence. Reject a brief that hides an unconfirmed row |
| [Brief.CardBattles](../Gamelib/Tactic/Brief/CardBattles.lean) | Topics for the brief of a card battle with dice and a distance, or with damage that a climax card cancels |
| [Brief.Duels](../Gamelib/Tactic/Brief/Duels.lean) | Topics for the brief of a card duel with decks that players build |
| [Brief.Fighters](../Gamelib/Tactic/Brief/Fighters.lean) | Topics for the brief of a fighting game, with lists for guards, input commands and a ladder over a network |
| [Brief.Factories](../Gamelib/Tactic/Brief/Factories.lean) | Topics for the brief of a factory game, an idle game or another game of growth, with power and with random maps |
| [Brief.Flow](../Gamelib/Tactic/Brief/Flow.lean) | Write the beats of play as data. Find skills without a lesson, sudden strain, long stretches without a reward or a rest, and missing story or art |
| [Brief.Interfaces](../Gamelib/Tactic/Brief/Interfaces.lean) | Topics for the brief of a game interface with a style of its own |
| [Brief.Maps](../Gamelib/Tactic/Brief/Maps.lean) | Require map topics in a brief. Reject a brief that links no solids, links or travel rules |
| [Brief.Mysteries](../Gamelib/Tactic/Brief/Mysteries.lean) | Topics for the brief of a detective story, a story with branches or a visual novel |
| [Brief.Puppets](../Gamelib/Tactic/Brief/Puppets.lean) | Topics for the brief of a portrait with parameters or of a figure with bones |
| [Brief.Puzzles](../Gamelib/Tactic/Brief/Puzzles.lean) | Topics for the brief of a puzzle game with levels, lives and coins |
| [Brief.Racing](../Gamelib/Tactic/Brief/Racing.lean) | Topics for the brief of a racing game, with lists for karts, cups, split screens and races over a network |
| [Brief.Rhythm](../Gamelib/Tactic/Brief/Rhythm.lean) | Topics for the brief of a music game with lanes, cards and shows with others |
| [Brief.Sieges](../Gamelib/Tactic/Brief/Sieges.lean) | Topics for the brief of a tower defense, with walls and with a campaign |
| [Brief.Tactics](../Gamelib/Tactic/Brief/Tactics.lean) | Topics for the brief of a turn-based tactics game, with a roster that stays |
| [Brief.Village](../Gamelib/Tactic/Brief/Village.lean) | Topics for the brief of a farm game or a village life game: days, people, a collection, a home and fishing |
| [Brief.Measure](../Gamelib/Tactic/Brief/Measure.lean) | Measure the time and the falls of a beat with a search and with computer players |
| [Capture](../Gamelib/Tactic/Capture.lean) | Capture elaborated declarations in selected namespaces, with the bodies of `partial` definitions and `implemented_by` targets. It does not see code behind `extern` or `csimp`. `DesignTrace` still imports this module. |
| [DesignTrace](../Gamelib/Tactic/DesignTrace.lean) | Capture dependencies, track rules with shared samples and find declarations by signature |
| [Logic](../Gamelib/Tactic/Logic.lean) | Graph acceptance, design requirements and rulebook audits |
| [Presentation](../Gamelib/Tactic/Presentation.lean) | Template edits, cue plan issues and assembly mounts |
| [RuleSuite](../Gamelib/Tactic/RuleSuite.lean) | Use `game_verify` for proofs and `guardCases` to report a failing case and rule during elaboration |
| [Simulation](../Gamelib/Tactic/Simulation.lean) | Session reconnection and equilibrium conditions |
| [Space](../Gamelib/Tactic/Space.lean) | Coordinate round trips and rectangle placement |
| [Time](../Gamelib/Tactic/Time.lean) | Clock resumption and capacity overloads |
| [Verification](../Gamelib/Tactic/Verification.lean) | Model checking, fairness, balance, invariant laws and covers |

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
| [Routing.Indexed](../Gamelib/Time/Routing/Indexed.lean) | Check channel consistency by hashable key or collect a report that agrees with the direct audit |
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
| [Schedule.DateWindow](../Gamelib/Time/Schedule/DateWindow.lean) | [Check a reward period](../manual/Guide/Planning.lean) with `Window.ofYmd?` and `Window.activeYmd?`. Use YYYYMMDD dates and minutes 0 through 1439 in UTC or one fixed offset. Include the start and exclude the stop. Invalid inputs and equal or reversed bounds give `none`. A valid time outside the period gives `some false`. |
| [Schedule.Streak](../Gamelib/Time/Schedule/Streak.lean) | Find the first tick when consecutive successes meet a time limit. A failure breaks the run. |
| [Schedule.Booking](../Gamelib/Time/Schedule/Booking.lean) | Assign windows to owners, collect active tasks and check conflicts |
| [Schedule.Debounce](../Gamelib/Time/Schedule/Debounce.lean) | Sort triggers by tick and keep a cooldown per key |
| [Schedule.Debounce.Bounded](../Gamelib/Time/Schedule/Debounce/Bounded.lean) | Vary the cooldown per batch and keep enough history for the maximum gap |
| [Schedule.Debounce.Indexed](../Gamelib/Time/Schedule/Debounce/Indexed.lean) | Track the same cooldowns with a hash table |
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
| [Spacetime.Delivery](../Gamelib/Time/Spacetime/Delivery.lean) | Event windows and queue delivery through an inclusive tick |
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
| [VoiceStealing.Group](../Gamelib/Time/VoiceStealing/Group.lean) | Admit one voice under shared and per-group limits while protecting incumbents |
| [VoiceStealing.Grouped](../Gamelib/Time/VoiceStealing/Grouped.lean) | Schedule a bus with group limits, check snapshots and measure uninterrupted playback |
| [VoiceStealing.GroupedLimits](../Gamelib/Time/VoiceStealing/GroupedLimits.lean) | Size a shared bus while keeping group limits and replacement scores fixed |
| [VoiceStealing.Playback](../Gamelib/Time/VoiceStealing/Playback.lean) | Sequential arrivals, protected voices, oldest-first replacement, durations and shortfalls |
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

Import `Gamelib.Time.TickGrid.Basic` for a single timestamp. Set `origin` to the absolute time of tick zero and `rate` to a positive number of ticks per time unit. Use `grid.timeAt n` to recover the time of tick `n`. You get `none` from `grid.tick? t` if `t` precedes the origin or falls between ticks.

Import `Gamelib.Time.TickGrid` for a timeline. Use `grid.ticks? events` to preserve input order and duplicates, even if timestamps decrease. One invalid timestamp rejects the list. To pass a frame to `State.advance`, use `grid.frame? stop events` for the duration and offsets. Supply an absolute stop time on a tick, even for an empty frame. Events must follow nondecreasing time order from the origin through the stop time. Ties and both endpoints count, including in a zero-duration frame.

Import `Gamelib.Time.TickGrid.Rate` to choose a clock for a finite recording. Use `TickGrid.minimumRate? origin timestamps` for the least positive integer rate or `TickGrid.fit?` for the grid at that rate. Include the absolute stop time if you plan to call `frame?`. Neither function sorts the input. Duplicates and order leave the rate unchanged. An empty list gives rate 1. Any time before the origin gives `none`.

Compute the rate from the reduced denominators of the offsets `t - origin`. Their least common multiple can be large, especially for coprime denominators. By `minimumRate?_dvd_iff`, a positive integer rate represents all the timestamps exactly if and only if the minimum divides it. A rational rate can be smaller. For an offset of 2/3, the least integer rate is 3, while a rate of 3/2 puts the event at tick 1.

Use `TickGrid.minimumRateWithin? origin timestamps limit` to cap the rate. You get the same result as filtering `minimumRate?` to keep rates at or below `limit`. The scan stops as soon as the running least common multiple exceeds the limit.

Use `Gamelib.Time.TimeTrial.Step` to pass offsets from the beginning of a frame to `State.advance`. Offsets can range from zero through the active duration and must never decrease. Invalid offsets reject the frame even after the final mark. `State.sweep` converts exact fractions to offsets with the supplied clock. `sweep_isSome` guarantees success for a nondecreasing clock on the unit interval whose endpoint fits the duration. A collision cutoff removes marks without shortening the clock. Supply the active duration separately.

Use `Gamelib.Time.Schedule` for the full scheduling API, including `prioritize`, `Timeline.debounce` and `continuousHold`. Modules that work with windows, cycles, loops or bookings now import those definitions separately. If you relied on an indirect import, add the relevant `Schedule` module listed above. Use `Gamelib.Time.Spacetime.Basic` for `Timed` and `Timeline`.

Use `Timeline.debounce` for keys with decidable equality. `Timeline.debounceIndexed` also requires a hash function and stores one timestamp per key. Both sort by tick, preserve input order on ties and measure the gap from the last accepted event for that key. A zero gap keeps all events. `Timeline.debounce_eq_self_iff` characterizes inputs that already satisfy both ordering and spacing.

Start a live stream with an empty `Timeline.Debouncer`. Pass each chronological batch to `push` and keep the returned state. A backward timestamp rejects the batch, even when the previous input was suppressed. A new batch can start at the preceding batch's last tick. With the same key function and gap, `push_append` proves that splitting a batch preserves the output and final state. The lower-level `Timeline.debounceFrom` processes input order without checking timestamps.

For a variable cooldown, call `Timeline.Debouncer.Bounded.start` with the largest gap the game will request. The limit counts ticks. Many keys may share one tick. Each successful `push` applies the current gap to the last accepted tick per key, then drops a timestamp when its age reaches the limit. A gap above the limit returns `.overLimit` before checking timestamps, even for an empty batch. A timestamp regression returns `.backward`. Retry either failure from the previous state. `Bounded.push_matches` proves that successful batches within the limit match a stream that keeps every key, including after a gap increase.

Use `state.prune gap` between batches to rebuild the table with active cooldowns. A key expires when its last accepted tick plus the gap reaches the last input tick or falls before it. `lastAccepted?` returns `none` for a discarded key. `push_prune` proves that the next batch produces the same output with an equal or shorter gap. Keep the original state if a future gap might be longer.

`pushBatches` scans and rebuilds the table after every batch, even an empty one. An empty list of batches skips cleanup. With a fixed gap, `pushBatches_resume` proves that the emitted events and any subsequent batch agree with a single pass. Use `push` and prune less frequently if most keys stay active.

`Gamelib.Time.Schedule.Quota` checks complete windows against a closed interval of allowed counts. `violations` advances one observation at a time. `blocks` advances by the window width. Both return zero-based starts in increasing order. Use `Quota.violation_iff` and `Quota.block_iff` to prove membership for each stride. Compiled calls maintain a rolling count and evaluate the predicate at most twice per observation. The Lean definitions still specify the result by counting each slice.

Use `Gamelib.Time.Order.Index` for repeated queries on records with a natural-number tick. Build `TimeOrder.prepare tick records` once. The field `(idx.lookup t).latest?` gives the last record through `t`. Its `remaining` list excludes every record at `t`. Use `idx.fromTick t` to include them or `idx.range start stop` to exclude records at or after `stop`. Equal and reversed bounds return an empty list.

Use `idx.atTick t` for every record at exactly `t` in input order. The theorem `TimeOrder.prepare_range_append` proves that splitting a range at a tick puts all ties in the second batch. When reading forward, use `cur.advance tick through` with the same timestamp function you passed to `TimeOrder.prepare`. From a lookup at `a`, advancing to `b ≥ a` returns the records in `(a,b]` and a cursor equal to the lookup at `b`. For settings, call `cur.advance through` on a `Timed.Cursor`. Use a fresh lookup to rewind either cursor.

To play records from the beginning, import `Gamelib.Time.Order.Delivery` and call `TimeOrder.Cursor.start tick records`. For settings, import `Gamelib.Time.Settings.Cursor` and call `Timed.Cursor.start initial changes`. Both sort the input once and leave all records pending, including ties at tick zero. Neither builds a search index. If you already have a `TimeOrder.Index`, use `idx.start` to share its sorted list. A lookup at zero applies all tick-zero records.

Use `Cursor.advance_append` in either namespace to combine consecutive batches. Advancing through `a`, then through `b`, gives the same records and final cursor as advancing once through `max a b`. When `b ≤ a`, `Cursor.advance_idle` proves that the second batch is empty and the cursor stays in place. The indexed modules still expose the cursor APIs and provide `start_advance` for agreement with a fresh lookup.

For an existing chronological queue, import `Gamelib.Time.Order.Delivery`. The function `TimeOrder.drain tick xs through` stops at the first future record. It leaves any later entries behind that record in the queue, even if their timestamps are earlier. Use `TimeOrder.check` to check order or `TimeOrder.sort` to sort first.

`Gamelib.Time.Settings.Index` and `Gamelib.Time.Capacity.AuditIndex` share this index. If you relied on the latter to import `Timed.prepare` or `Timed.valueAt`, add `Gamelib.Time.Settings.Index`. The same applies to the full `Gamelib.Time.Capacity` import.

Use `Gamelib.Time.Capacity.AuditIndex` for repeated checks on the same bookings. Bind `let reader := Capacity.auditIndex owner bookings` once. Call `reader.lookup tick`, `reader.firstFailure? ok`, `reader.firstFailureAfter? ok cut` or `reader.firstFailureDuring? ok window`. The full `Gamelib.Time.Capacity` import also exposes this API. A change to the owner or bookings requires a new index. A change to the predicate or time interval does not.

Import `Gamelib.Time.Capacity.Audit` for `Capacity.firstFailureAfter? owner bookings ok cut` or `Capacity.firstFailureDuring? owner bookings ok window`. Both return absolute ticks and check the active tasks at the start, including tasks that began earlier. The window excludes its stop. An empty task list can fail, even after the final booking expires.

`Gamelib.Time.Capacity.Peak.Score` includes both queries. Its `firstFailure?` agrees with `firstFailureAfter?` at cut zero. Compiled code checks the starting tick before building an index. If that tick passes, it collects distinct boundaries inside the remaining interval. It builds an index only when candidates remain. Boundaries follow booking order. Once a check fails at tick `t`, the scan skips checks at or after `t` and still examines earlier candidates.

Import `Gamelib.Time.FirstAt` for `Capacity.FirstAt` alone. The original `Gamelib.Time.RateTarget.Basic` import still includes it. Given a proof `h : Capacity.FirstAt P result`, use `h.by_deadline n` to include tick `n` or `h.before n` to exclude it. Both checks start at zero. The predicate determines whether ticks are absolute or elapsed. Use `h.merge other` to prove that `Option.merge min` selects the first tick at which either predicate holds.

`Capacity.firstFailure_first`, `CameraShake.firstIssue_first` and `CameraShake.firstExcess_first` use absolute ticks. For a preparation report, map `Failure.tick` over the result. The proofs `Resources.firstFailure_first` and `Resources.firstOverload_first` cover all allowed preparation durations when the longest preparation finishes by the cut.

`Gamelib.Time.Schedule` provides `Capacity.activeAt` and `activeAt_sublist`. The query keeps duplicates in booking order. A booking includes its start tick and excludes its stop tick. `Gamelib.Time.TimedModifier.Basic` now imports `Schedule`. If you relied on the calendar index through this module or its admission helpers, add `Gamelib.Time.Capacity.Calendar`.

Use `Gamelib.Time.TimedModifier.Value` for a single tick. Use `Gamelib.Time.TimedModifier.Stats` for totals, uptime and first violations. Import `Stats` directly if you previously used those operations through `Gamelib.Time.BoundedRate`. The full `Gamelib.Time.TimedModifier` import includes both modules.

Use `Gamelib.Time.RateTarget.Basic` for `Capacity.delay?` at a fixed rate. Use `Gamelib.Time.BoundedRate.Basic` for a level with upper and lower limits. Both return elapsed ticks for threshold queries. A result of `some 0` means the starting value qualifies. A result of `none` rules out every finite delay.

`Gamelib.Simulation.ClockCues` now imports `BoundedRate.Basic`. If you used it to bring in scheduled rates, import `Gamelib.Time.BoundedRate` for `Level.evolve` and `TimedEffect.balance`, `Gamelib.Time.RateTarget` for `Capacity.firstTotal?` or `Gamelib.Time.TimedModifier.Stats` for `TimedEffect.timeTo?`.

Use `Gamelib.Time.SnapshotLog.Basic` to store states, look up a tick or fork a history. Add `Gamelib.Time.SnapshotLog.Index` for repeated seeks. The original `Gamelib.Time.SnapshotLog` import includes both modules and interval events.

`Gamelib.Simulation.Recording.Basic` and `Gamelib.Simulation.Checked` now import only the indexed history and basic timeline operations from this group. If you relied on their transitive imports, import `Gamelib.Time.SnapshotLog` for interval events or `Gamelib.Time.Spacetime.Order` for ordering proofs. `Gamelib.Simulation.Recording` still includes both.

Use `Gamelib.Time.CycleIndices` for a single cycle. `Gamelib.Presentation.Markers` and `Gamelib.Time.Transition.Cycles` use it for event indices. Import `Gamelib.Time.Tracks` for shared track timing and cadence constraints. It includes `CycleIndices`.

`Cycle.indexAt?` requires an exact event tick. `Cycle.currentIndex?` returns the zero-based period from one event tick up to the next, excluding the next tick. Both return `none` before the first event. Pass the last paid index to `Cycle.claimIndex?`, or `none` for a new account. Only a later period can pay again. Skipped periods give no extra rewards. Save the new index only if delivery succeeds. The caller supplies the clock and stores the result.

Use `Cycle.unpaidCount size paid t` when missed installments remain due. Supply the plan size and the number of consecutive payments delivered from the start. The count includes payments due at tick `t` and stops at the plan size. Add only successful deliveries to `paid`. A clock rollback cannot repeat a payment. This count cannot represent gaps in the payment history.

Import `Gamelib.Time.Transition.Timing` to check a fixed plan with `decide` on `ValidPlan` or `Buffered`. Add `Gamelib.Time.Preparation.Demand` for `Fits`. Use `Gamelib.Time.Preparation` for the full set of preparation queries.

`Gamelib.Interaction.Rhythm.Resources` imports the planning, demand and minimum capacity modules. Add `Gamelib.Time.Preparation.Peak` for `peakReport` or `Gamelib.Time.Preparation.Audit` for `firstFailure?` and `firstOverload?`. Both the rhythm and preparation modules now get `sharedPeak_le_iff` from `Gamelib.Time.Capacity.Peak.Score`. Import `Gamelib.Time.Capacity.Limits` directly for `sharedOverloadWindows` or `peak_le_iff`.

Use `Gamelib.Time.Transition` for all scene changes. `Gamelib.Verification.Residency.Transitions` imports `Transition.Basic` for conflict checks. Use `Residency.Memory` for shared memory or `Residency.Loading` for acquisition costs. The full `Gamelib.Verification.Residency` import still includes `Gamelib.Time.Capacity.Limits`. `Interaction.Rhythm.Transition` imports `Transition.Plan` for beat alignment. Add `Gamelib.Time.Transition.Delay` for `tolerate` or `Gamelib.Time.Transition.Budget` for rolling load limits. Add the budget module when combining load limits with `Gamelib.Time.Preparation` or `Gamelib.Interaction.Rhythm.Resources`. Both `LoadBudget.earliestTransition?` and the original `LoadBudget.earliestTransition` return `none` when no cut fits the inclusive range.

Use `Gamelib.Time.Settings.Basic` for a single read or `Gamelib.Time.Settings.Index` for repeated seeks. Use `Settings.Sampling` for a batch of reads or to combine and compare tracks. Use `Settings.Compact` to drop redundant writes. The existing `Settings.Replay` import provides both. Pixel paths and caption motion now import only `Settings.Sampling`. Import `Settings.Compact` directly if you used `Timed.compact` through either module. Use `Settings.Windows` for interval checks and `Settings.Bookings` to filter sustained tasks. The full `Gamelib.Time.Settings` import includes all setting operations.

Use `Booking.selectBy` for one plan. To filter several plans against the same history, call `Timed.prepare` once and pass each predicate and booking list to `index.selectBy`. The compiled scan accumulates fragments across bookings and reverses the result once. It preserves input order, duplicate bookings and every distinct interior cut, even when the setting value stays the same. At a tied tick the last assignment wins.

`Timed.firstFailure?` takes the minimum of all reported ticks. With a proof that each hit belongs to its own half-open window, `Timed.firstFailureWithin?` stops at the first hit after preparing the index and partition. `Window.partition_ordered` rules out an earlier hit in any later piece. The two searches agree by `Timed.firstFailureWithin?_eq`.

`Threshold.find?_le` bounds any reported input by the search limit. `GainMix.firstAbove_active` places a reported tick inside the query. These bounds hold without the monotonicity and concavity hypotheses needed to prove that a search finds the first crossing.

Use `Gamelib.Time.Runs.Merge` to merge coverage or find onset ticks. Use `Runs.Duration` to measure coverage and `Runs.Sampling` to classify windows. For a review window `w`, use `Runs.Intersection` for `w.clipRuns xs`, `Runs.Gaps` for `w.gaps xs` or `Runs.Difference` for `w.subtractRuns xs ys`. The last operation keeps ticks covered by `xs` alone and excludes the stop of `w`. The existing `Gamelib.Time.Runs.Basic` import includes all six modules. Both `Partition` and `Runs.Merge` use `TimeOrder.sort` to skip sorting when cuts or window starts already occur in chronological order.

For repeated coverage queries, import `Gamelib.Time.Runs.Seek` and build `Window.prepareRuns xs` once. Add `Gamelib.Time.Runs.Index` for clipping, gaps and subtraction. Use `idx.runAt? t` to find the merged run active at a tick, `idx.overlapping w` for whole runs or `idx.clipRuns w` to trim the result to the review window. The index also supports `coveredUntil`, `gaps` and `subtractRuns`. Import `Runs.Basic` for list operations alone.

Import `Gamelib.Time.Runs.Enclosure` when a single input must contain the whole query. Build `Window.prepareEnclosures xs` once and call `idx.lookup? w`. Adjacent inputs stay separate. The captions module imports both `Runs.Enclosure` and `Runs.Index` for repeated playback records with the same booking index.

Import `Runs.Bookings` for keyed bookings or `Runs.Onsets` for rolling onset limits. Both now import `Runs.Merge`. Settings, live mixing, captions, capacity reports and light layers also import only the run operations they use. If you relied on an indirect import, add the module that defines the operation. For example, add `Gamelib.Time.Runs.Duration` to call `Window.totalTicks` on a caption report. The full `Gamelib.Time.Runs` import includes all of these modules.

Import `Gamelib.Time.LoadIndex.Basic` to start from an empty index or `Gamelib.Time.LoadIndex.Bookings` to add weighted bookings. `Gamelib.Presentation.ParticleBudget` imports `Gamelib.Time.LoadIndex.Peak`. Add `Gamelib.Time.LoadIndex` for the comparisons between indexed and calendar excess queries.

`Gamelib.Time.Capacity.Limits` no longer imports `Gamelib.Time.Capacity.Peak.Score`. Import the latter directly for `sharedPeak_le_iff` or custom scores.

Use `Gamelib.Time.Capacity` for all capacity checks or `Gamelib.Time.Capacity.Peak` for all peak queries. `Capacity.Runs` now includes `Capacity.Overload` and `Capacity.Peak.Window`. Add `Gamelib.Time.Capacity.Peak.Basic` for whole-schedule peaks, `Gamelib.Time.Capacity.Peak.After` for a cut or `Gamelib.Time.Capacity.Peak.Score` for custom scores. `peakPoint`, `peakPointDuring`, `peakPointAfter` and `peakPointBy` return the earliest tick and its value together. Import `Gamelib.Time.Capacity.Excess` for the earliest strict excess. It is also available through `Gamelib.Time.LoadIndex`. For signed rate totals, import `Gamelib.Time.Capacity.Integral`. The [audio examples](../manual/Guide/Audio.lean) compare window queries with and without a fixed index horizon.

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
| [Balance.Edge](../Gamelib/Verification/Balance/Edge.lean) | Results of players with different cards, weapons or levels, cases in which a weaker player passes a better one, and the shares of skill and equipment |
| [Balance.Field](../Gamelib/Verification/Balance/Field.lean) | Compare characters, starts and items in rounds of everybody against everybody by their places |
| [Balance.Growth](../Gamelib/Verification/Balance/Growth.lean) | First step of a list of rewards at which the reward falls, or rises above a limit |
| [Balance.Roster](../Gamelib/Verification/Balance/Roster.lean) | A campaign with a squad, a crew or a team that stays: permanent loss (permadeath), recruits, growth, rest, pay and upgrades. Measure what a bad loss costs. Prove that no coin and no person gets lost in the books |
| [Balance.Lab](../Gamelib/Verification/Balance/Lab.lean) | Play a game with repeatable seeds. Compare win rates with a target, find useless choices, offers without worth, strong combinations and sensitive parameters, search for better values and compare versions |
| [Balance.Levels](../Gamelib/Verification/Balance/Levels.lean) | Review a list of levels: new things, threats before their answer, win rates against targets, missing rests, skill, luck, near losses and every limit of moves from one set of games |
| [Balance.Luck](../Gamelib/Verification/Balance/Luck.lean) | Turn the rate of one game into the rate of a series, split it into luck and skill, find early decisions and comebacks, and compare a simulation with exact chances (`Lab.Forecast`) |
| [Balance.Metagame](../Gamelib/Verification/Balance/Metagame.lean) | Find cycles, shares of an equilibrium and choices that rule a field from a table of win rates |
| [Balance.Sample](../Gamelib/Verification/Balance/Sample.lean) | Play many seeds in parallel, mix a list by chance and count shares, means and win rates with draws |
| [Balance.Match](../Gamelib/Verification/Balance/Match.lean) | Compare the records of games between two sides: rate, first player, both seats of a pair and tables of all pairs |
| [Balance.Players](../Gamelib/Verification/Balance/Players.lean) | Computer players (bots, AI opponents, pilots) for any game in steps or ticks: by chance, greedy, one simple idea, look ahead with samples, choice of a plan, mistakes, unsteady aim and reaction delay. Hidden information through a view, two sides at the same time, games for one player, win rates, tables, stopped games, and the simple strategies that beat a sensible player. For exact answers in small games, use the solvers for finite games |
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
| [Flow](../Gamelib/Verification/Flow.lean) | First-match replay, reachable states, duplicate actions and undeclared states. An empty stranded list proves that accepted traces can reach a goal |
| [FlowRepair](../Gamelib/Verification/FlowRepair.lean) | Least-cost additional transitions that preserve accepted traces and restore a route to a goal from every reachable state |
| [FlowRepair.Indexed](../Gamelib/Verification/FlowRepair/Indexed.lean) | Identify states with no affordable escape even under optimistic assumptions, then search for a minimum-cost repair |
| [FlowRoute](../Gamelib/Verification/FlowRoute.lean) | Shortest destination and trap traces, button availability via `Gamelib.Verification.Observation` and minimal button changes across reachable screens |
| [FlowRoute.Audit](../Gamelib/Verification/FlowRoute/Audit.lean) | Index transition audits, find shortest inputs into traps and report reachable states after entry |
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
| [Ledger.Indexed](../Gamelib/Verification/Ledger/Indexed.lean) | Count inventory items in a hash map. Report the first missing kind and amount or compare a full exchange log with the list check |
| [Ledger.Inventory](../Gamelib/Verification/Ledger/Inventory.lean) | Compare stock before and after ordered exchanges and identify the first unpaid exchange or mismatched count |
| [LinearTime](../Gamelib/Verification/LinearTime.lean) | LTL counterexamples over finite models with optional fairness assumptions |
| [LoopRoute](../Gamelib/Verification/LoopRoute.lean) | Endless combos, endless turns and other chains without an end: find a loop that can repeat, the longest run of steps, or prove a limit. Check recorded runs |
| [LoopRoute.Basic](../Gamelib/Verification/LoopRoute/Basic.lean) | [Check a recorded loop or run](../manual/Guide/Planning.lean) and prove that a loop yields runs of any exact length |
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

#### Verification imports

`Gamelib.Verification.DialogueText` now imports `Gamelib.Core.Grouping.FirstConflict` for label comparisons. If you used `keyConflict?` or `groupByKey` through that import, add `Gamelib.Core.Grouping.Ordered`. The label check returns the same pair of replies.

Use `Gamelib.Verification.Search.Trace` for bounded counterexamples and replay proofs. `game.frontier choices n` lists accepted histories of exactly `n` inputs in choice order. Repeated choices can produce duplicate traces. Compiled code shares prefixes during expansion and stops when a layer is empty. If the system accepts every input, the result still contains `choices.length ^ n` traces.

`System.findTraceResult` retains the first successful evaluation with its trace. `findTraceResult_eq` proves that it chooses the same trace as a counterexample search for an evaluation that succeeds. The full `Gamelib.Verification.Search` import adds contract monitoring and shortest breach search.

`Gamelib.Verification.Economy` uses `Balance.Cash` for profitable cycles. `Gamelib.Tactic.Verification` uses `Balance.Growth` for reward limits. Import `Gamelib.Verification.Balance` to get both, strategy dominance and the full search API. Import `Gamelib.Verification.Balance.Lab` separately for simulations. For standard collection helpers beyond lookup and updates, import the relevant `Std.Data.HashMap` or `Std.Data.HashSet` module directly.

`Balance.Lab` plays the function that you supply, so its answers are only as good as your rules and your plans for the player. `Band.judge` answers `unsure` if the runs do not separate the rate from an end of the target. The other answers can still be wrong for a small share of samples. `tune_le` proves that a search never returns a larger loss than its start. The search can stop at a poor design, and it fits the seeds of the loss. Test its result with other seeds through the `first` argument of `trial`. `stress` tries each knob at both ends, then all low ends and all high ends. It does not try other mixtures. `mistimed` measures only the moments that you list. `shared` answers `[]` for no set, so check the number of sets too. `misplaced` tests one small step of one knob at a time. The default limits of `Health` and `combos` are starting points, not laws. Set your own. `Knob.fit` tries the value of the design first. `Health.check` reports a snowball only if the stock grows. `mutate` always changes a knob that can change, so older seeds of `tune` give other results.

`moved` lists results that changed, results that disappeared and new results without a mark. `trap` finds a choice that is worse than chance in a single situation, which `dead` misses. `agree` and `drift` compare a prediction with records of real players. In [the comparison with eight real fights](../GamelibTest/Balance/OpeningFights.lean) a player with a plan put 24 of 28 pairs of fights into the right order. The exact values were off by 1.7 points of health on average. A player who chose by chance lost more than twice as much health as real players. Trust the order more than the values, and do not take a random player for a new player.

`Balance.Timed` works with exact numbers. `Visitor.need?_least` proves that one minute less does not suffice, and `Banner.worst_sure` proves that the worst price always gives the card. The income of a visitor is a statement, so measure or simulate it.

`Balance.Edge` compares the players and the kits that you list. `Ladder.overtakes_nil` proves that without an entry no listed kit moves a player up by more than the given number of places. `Ladder.split` depends on the listed players: a wider range of players gives skill a larger share. Check `Ladder.worth` too, because kits without any effect pass `overtakes`.

`Balance.Dial` judges the amounts that you list and nothing between them. Use the same seeds for all amounts with `Dial.paired`, and use other seeds for each dial of `Dial.mix`. `Dial.apart` takes amounts that share no runs. `verdict_inside` and `shift_moves` prove what the measured means say. They do not prove the true means, because noise can still give a false answer. Before you trust a check, measure its true value once with many more runs. If it lies less than three standard deviations from the limit, change the design or play more games. `exact_decides` proves that exact results never give `unsure`. A best amount for a computer player with fixed rules can differ from the best one for a person.

`Climb.span` and `Climb.often` bound the rooms on every route of one map, and `Climb.span_bounds` proves it. They do not play the rooms. `Climb.choices` does not count a fork into equal rooms. `Climb.Spec.draw` keeps the rules `fixed`, `after` and `apart`, except that a fixed floor, the base room and the top room can repeat. Put all other wishes into `drawWith`, and check how many drawn maps pass.

`CardFight` knows the effects in `Effect` and the marks in `Aura`. Another effect needs a new constructor. The draw pile has no order, and a played card is in the discard pile before its draw. The computer player searches one turn at a time and does not know the next cards. Its `worth` is a guess, so tune `price` for your game first. A weak computer player makes good cards look bad. A fight without a winner ends after `turns`, and `DeckRun` counts it as `stalled` and as a loss. `DeckRun` joins one act with fixed kinds of rooms. It has no potions, no upgrade in a shop and no change of the route during a floor. A relic can appear only once.

`TurnPlay.most_sound` holds for the model of energy and cards in the hand. `Card.turnPlay` reads the energy and the draws of a card and of relics with `every`. It does not see a card that another card adds during the fight. `TurnPlay.bound?` searches small weights only, so `none` does not prove a loop. `TurnPlay.loops` lists suspects. Play a deck with these cards to confirm a turn without an end.

`Pool`, `Deck.Mix` and `Deck.Reveal` give exact numbers for a known pool, deck or pile. A player in a battle knows less. `Deck.Mix.ready` holds for a hand from the full deck, so cards that stay in the hand change the chance later. `Reveal.through` holds if the attack does not empty the deck. `Reveal.hit` also covers a new deck during the attack. `Reveal.Race` sends all cards of the hand to the used cards at once and uses a fixed list of attacks, so it compares rules and does not predict the length of a battle. Its table grows quickly. Keep it to about eight turns with a deck of fifty cards.

`Showdown.solve` proves limits for each state that you list and gives equal limits if the small search of `Contest.equilibria` finds a solution. A state that is not in the list counts by its score. Enter every reachable state, or the limits belong to another game. The two sides choose at the same time and no side can hide a card from an earlier round.

`Vehicle` is a point with a direction and a speed. It has no wheels and no suspension, and it never spins by bad driving. `Vehicle.step` moves on a `Road.Lane`, and `Vehicle.cruise` moves on an open plane. A smaller `World.tick` gives nearly the same result for speed, turns and jumps. A driver with slides makes choices at the ticks, so a round can change by some tenths of a second. Test a claim with the tick of the game. `Vehicle.snake` measures one driver who slides from side to side on a straight. Test many beats, because one beat proves nothing.

`Road.Lane.racing` finds the fastest line among a few lanes at each node. It ignores gas, brakes and slides, so it is not the best possible line. `Racing.race` repeats exactly on one machine. `exp`, `sin`, `cos` and `atan` can differ in the last digits between two systems, so two machines can get two results. Do not use the model as proof of an equal simulation over a network. The drivers use items by simple rules. A person can find a use that they do not know. After a fall, `World.over` decides whether the crane puts the vehicle behind the gap. Without it, a weak driver can fall again and again. Look at `Heat.complete` before you read places.

`Course.escape` gives a search with a round body. A search without a result is no proof that nobody leaves the course. Show that the search finds a hole that you make on purpose.

`Bout.Rules.step` plays one tick of a fighting game. All lengths are whole numbers in your unit. Each move has one blow and hits once, each fighter has at most one projectile, and there are no platforms above the ground. `step_swap` and `step_mirror` prove that no side and no direction has an advantage. The frame data of `Bout.Rules.frame` belongs to one scene, so ask for each distance that matters. An empty `punish` list also comes from a move that does not touch: read `touch` first. `Bout.Rules.best?` and `Bout.Rules.endless` search only the links that you list. Add links with a later `wait` or a walk if a combo needs them. If a combo search reaches its depth, the answer is `cutoff` or `none` and no result.

`Bout.Pilot` guards moves that it can see and punishes a rival who cannot act. All other choices come from your weights in `mix`. Compare it with players who know only one idea, because a pilot that loses to one of them makes each win rate meaningless.

`CommandInput.found_iff` proves that the recognizer misses no input. The first command of the table wins, so put long commands first and check the table with `CommandInput.mistaken`. `Rating.elo` uses floating-point numbers and rounds to thousandths. A model player has a fixed strength, so the results say nothing about a player who learns.

`RangeDuel` and `ClockDuel` play fixed rules with the effects in `Effect` and `Act`. Another effect needs a new constructor. The computer players see only `view`, and `view_hidden` proves that hidden cards do not change it. They follow simple rules, so a rate holds for these players and does not predict real players. `Forecast.fits` compares results with the exact chances that belong to them. It needs independent battles: give each pair of teams or decks its own seeds. It accepts a small fault if there are few battles, so also show that it finds a planted fault. In `Course`, a tie is no lead.

In `ClockDuel`, `Rules.steady` gives each attack two versions: all points, which a climax card can stop, or half the points for sure. Then many climax cards bring attackers to the steady attack, so more of them protect less. The trigger `drag` lets a climax card weaken an attack of its own player. Without such rules, more climax cards were always better in our example. `Side.dealt` counts the open cards since the last new deck, and `Odds.seen` uses only this public number.

`Lab.trial`, `Lab.sweep`, `Lab.parallel` and `Lab.tune` use at most eight workers, and `tasks` changes this number. `sweep_eq`, `parallel_eq` and `trial_wins` prove that the results are the same as with one thread. If `loss` in `Lab.tune` also plays with `trial`, the workers multiply. Then give one of both a smaller number.

All simulations of games use `Balance.Sample` for seeds, shares and means. A record of a game between two sides needs only an instance of `Lab.Match`. Then `Lab.rate`, `Lab.openers`, `Lab.bothSeats` and `Lab.Pairs` read it. A game without a winner counts one half for each side. Without a game, `Lab.rate` is one half, but `Lab.share`, `Lab.mean`, `Trial.rate` and `Skirmish.rate` are zero. So an empty list can look like a fair game. Use `Pairs.thin` or `Band.judgeWins` to find it. `Band.judge` knows only wins and losses. If you give it the number of wins and the number of all games, each draw counts as a loss. `Pairs.of` gives each pair its own seeds. If one player of a pair changes and the seeds stay the same, the comparison is more exact, but two such rates are not independent.

`CardDuel` plays two families of rules. Without `chain`, effects resolve at once in the order in which they wait. With `chain`, the other player can answer an arrival, an attack or an effect, and the last answer resolves first. The effects, moments and costs in `CardDuel.Basic` are the whole vocabulary, and another one needs a new constructor. A player cannot answer an own event. A card has one text for its play. The rules pay a cost with the card of the lowest `worth`, so set this number for cards that a player wants to keep. `legal_pass` proves that a duel without a result always has a legal move. An effect without an end stops after 300 steps, and the duel is marked `endless`.

The computer players of `CardDuel.Pilot` see no hidden card, but they follow simple rules. Their win rates compare versions of a design. They do not predict a field of real players. `improve` and `slotIn` search near the list that you give them and miss small gains. Real players find decks that these searches do not. `knockouts` keeps a limited number of plans, so an empty answer does not prove that no such hand exists. `drawnWorth` needs no extra duels, but cards of long duels appear more often. Confirm a surprise with `cardWorth`. Before you trust an empty answer, give the same check a faulty version of your cards. Write the check as a function of a `CardDuel.Design`, change the design with `Design.change`, and use `Design.again` for other seeds. Then count on how many seed sets the check finds the fault. `Design.skilled` and `Design.ladders` compare careful players who have starting decks with careless players who have full decks. A careless player is a player with random moves, and a real beginner makes other mistakes. `Design.gains` tries each card of the pool once with `refit` before `improve` changes cards by chance. `Design.dials` plays one deck with several amounts, such as a number of answers. `Design.dialBeside` and `Design.dialField` take the results of the unchanged decks from the table `duels`, so the table serves many checks. `Design.gainOf` does the same for a changed list. `Style.save` keeps an answer for a greater danger.

`TurnFlow.most_sound` proves its limit for each order of the given flows. `CardDuel.Rules.turnLimit?` translates cards into such flows. No theorem says that the engine keeps these flows, so compare the limit with simulated turns too. The answer `none` does not prove a loop. `Rules.loops` names suspects, and a duel with these cards confirms them. `Lab.shares` returns one equilibrium. If several decks are about equal, small changes of the rates change the shares a lot.

`Balance.Audit` compares the numbers that you give it. `deadEnds` lists an upgrade if another one is never worse and sometimes better. `dead` asks for a loss in every case, so one case without a difference silences it. It has no built-in limits, because a good limit depends on the game. `Taste.check` needs picks of real players. Picks of simulated players only repeat your own rule. `pace` compares times in one unit. Hours of play and days give different answers for a player with little time. `Use.sink` includes all money that the game takes, also for looks. `luck` shows the distance between unlucky and lucky players that a win rate hides.

`spikes` ignores stages with few arrivals. Check `rarely` too. `idle` and `staples` compare the plans that you list, so a card without a plan looks useless.

`Lab.sweep` runs many seeds in parallel tasks. The interpreter can evaluate a large value again in each task. Give such a value to a function as an argument and call `sweep` inside that function. If all tasks read one large table often, use `Lab.sweepWith` from `Gamelib.Verification.Balance.Sample` and give each task its own copy.

Import `Gamelib.Verification.Balance.Roster` if people stay between missions. `Roster.run` calls your function for each mission with the team, the levels of the upgrades and dice. If the money does not cover the pay, the player pays what is there and nobody leaves. `Roster.rob` takes the best members away before one mission, and `sting` compares the finished campaigns.

Import `Gamelib.Verification.Balance.Career` for growth between runs. `Career.play` calls your function for each run and then buys permanent upgrades. Your function receives the owned levels and all earlier results, so a player can learn and the difficulty can rise. `play_account` proves that no coin gets lost. `Shop.stuck` finds items that no player can ever buy. `walls` lists stretches without progress. `walls_nil` proves that an empty answer means progress after each stretch below the goal. This holds for the means that you supply, so use many careers. One shop holds one currency.

Import `Gamelib.Verification.Balance.Levels` and `Gamelib.Verification.Balance.Campaign` for a game with levels in an order. `debuts` and `unanswered` read lists of names, so they work for enemies, tiles or tools. `offTarget` needs won and played games. A level with too few games is `unsure` and appears in the list. `rateIn` gives the rate for any limit from one set of games. This is right only if the player does not look at the limit. `Campaign.Road.travels` calls your function for each try. `travel_fair` proves that no coin gets lost. A cost above the coins counts as `unpaid`, which shows a mistake in your function. The habits and the chance to stop are guesses until you measure real players.

Import `Gamelib.Verification.Balance.Plans` for searches. `beam_sound` proves that a found list of moves reaches the goal. `PlanSpace.seek` changes, exchanges, inserts and removes entries, and `seek_le` proves that the result is not worse than the start. Give `enough := some 0` to stop at the first plan with a loss of zero. An empty answer of a search proves nothing. Use `absence` with a faulty version of the design to measure the power of the search.

Import `Gamelib.Simulation.TileMatch` for a puzzle of falling tiles. `Rules` sets the control, the matches, the powers and their pairs. A `Level` sets the board, the blockers, the goals and the limit of moves. Call `Engine.faults` first. `fall_keeps` proves that a fall neither loses nor doubles a tile. `play?_calm` proves that no match is left if the cascade came to its end. `play?_ends` proves that each cascade ends if no new tiles come. With new tiles nothing proves it, so read `calm`. `shuffle?` answers `none` if it finds no order, and this does not prove that none exists. `Engine.acts` lists all legal swaps, taps and drops, but only some of the lines that a player can draw. The module does not play hexagons, gravity that turns, tiles that move during a long drag, matching squares of two by two, blockers that grow, or tiles with a countdown. The computer players see one step or a few acts. Compare their rates with real players.

Import `Gamelib.Simulation.Perk` for the upgrades of one run. `Perk.offer_open` proves that an offer holds only upgrades that the player can take. `Perk.issues` searches for an order that leads to each upgrade. `issues_nil` proves that each order works. The search is limited, so an `unreachable` upgrade is a warning and no proof. Slots and prerequisites count, and the chances of the offers do not. A `Perk` cannot be sold or replaced.

`Gamelib.Verification.LinearTime` now uses `Model.Shortest` for paths. Add `Gamelib.Verification.Model.CTL` for `Model.holds` and `Model.satisfying`, or `Gamelib.Verification.Witness` for avoidance witnesses.

`Gamelib.Verification.Stream` imports `Gamelib.Verification.Model.Lasso` for infinite runs. Add `Gamelib.Verification.Model` for the full finite-model API, including CTL and system certificates.

Use `Gamelib.Verification.Migration.Basic` to check a state with `diagnose` or prove that a compatible update supports a translated continuation. `Gamelib.Verification.Save.Migration` imports this smaller module. Add `Gamelib.Verification.Migration` for `findFailure` or `compatible_of_unreachable`. The full `Gamelib.Verification.Save` import still includes the search.

`Gamelib.Verification.Save.Repair` imports `Gamelib.Verification.Observation.Diagnosis` for single-trace comparisons. Add `Gamelib.Verification.Observation.Difference` to restore the previous imports, including `findDifference`, `RouteResult`, `Check` and `Std.HashMap`. The full `Gamelib.Verification.Save` import includes both.

Use `Save.Storage` to model one save slot. Use `SaveSlot.checkWrite` with a loader and a predicate on the outcome and both reads. Each outcome starts from the same slot. Supply the outcome of each write. A `.sessionOnly` write takes precedence over the durable record until a restart or a `.persisted` write. A `.failed` write leaves both records intact. For any finite write history, `read_restart_writes` gives the last durable value or the initial durable record if no write persisted. The model performs no storage I/O.

Use `slot.readOwned? owner` when each record stores its owner first. A record of another owner gives `none`, as does an empty slot. A temporary record of another owner hides the durable record. Use `slot.restart.readOwned? owner` to read only durable data.

Use `SaveSlot.consume` for a single-use suspend record. It returns the visible record and a new empty slot. Continue with the returned slot. Both the temporary and durable copies are absent, even after a restart. This operation models a successful removal and does not delete files.

Use `target.importIfEmpty? source convert outcome` to protect an occupied slot. The converter reads the visible record. Use `source.restart` for durable data only. An occupied target, missing source or rejected conversion returns `none`. A failed write returns `some` of the unchanged target.

Use `Save.Slots` for multiple locations. Each lookup after `slots.writes history` scans the batch once and applies only writes for that key. Restart clears every temporary copy.

Use `slots.latest? keys timestamp` for a Continue command. Supply keys in tie order and use one time unit for all records. The first visible record with the greatest timestamp wins. A temporary copy hides the durable record even when the copy is older. An empty list or a list of empty slots gives `none`. This check does not decode or validate records.

Use `slots.latestValid? keys valid timestamp` to skip saves that fail your test. For example, reject a room that the current map no longer contains. The same tie rule applies. If no visible record passes, the result is `none`. A rejected temporary copy still hides the durable copy. Use `SaveSlot.recover` to try both copies in one slot.

For long streams of individual writes and reads, start with `slots.index` before the first write. Repeated calls to `SaveSlots.write` can exhaust the stack on a later lookup. The index keeps the original slots for untouched keys and one override per successfully written key. Restart visits the overrides and hides temporary data in the original slots. Use `toSlots` to pass a snapshot to existing checks.

For a plain codec, `codec.readChecked` returns the decoded state or the unreadable record. Use `Save.Recovery` to validate a slot with a function such as `codec.readEnvelope version digest`. A fallback returns the session error and the durable state. Rejection reports an error for each present record. Recovery leaves both records intact, so `slot.read` still selects a corrupt session copy until restart or replacement.

Given stored data, use `Save.Conversion` for `migration.checkedConvert source target data`. It reports the first failure in this order. The source decoder must read the record and the loader must accept the state. The progress check must pass, and the target decoder must recover the migrated state exactly. Use `checkedWrite` if you already have the decoded state. The older `convertSave` stops after encoding and can return a record the new decoder rejects.

Given the original state, use `Save.Upgrade` for `migration.checkpointIssue? source target state`. It checks the old format first, so a lost item in the old save cannot pass unnoticed. `resume_checked` requires a reachable checkpoint and compatible game rules in addition to a clean report. It covers every continuation accepted from that checkpoint and preserves translated signal order.

Use `Save.Batch` for an existing list of records. `checkedBatch` returns all outputs in order or the first failing zero-based index and its reason. `conversionIssues` returns every failure, including duplicates. Neither operation checks whether gameplay can produce those records.

Use `Save.UpgradeSearch` for reachable checkpoints. `findCheckpointIssue` takes a fixed input list and `findCheckpointIssueBy` takes a menu for each state. The depth limit counts actions from the original starting state. The search visits states with saving disabled but tests the upgrade only where saving is allowed. A cutoff leaves deeper states unchecked. To prove a guarantee for every reachable checkpoint from an unreachable result, show that the menus include all enabled inputs.

Use `Save.Chain` for two successive updates. `convertSave_chain` only requires the intermediate format to restore the states the first update loads from the given record. `resume_converted_chain` also requires compatible updates, aligned initial states at the first transition and successful round trips at each relevant save point.

Import `Gamelib.Verification.Save.Restore` to test which state changes a game permits on load. `codec.checkRestore check state` supplies the original state first and the decoded state second. Return `none` from `check` to accept the pair. `SaveCodec.checkExact` requires equal states. Other checks can ignore a timestamp or require a rebuilt icon to match the equipped item. `codec.Restores game canSave check` quantifies over reachable states where the game allows saving.

Use `Save.Envelope` for stored records with a version, payload and checksum. `codec.readEnvelope version digest record` reports the first failure in that order, checking the payload checksum before decoding. `codec.enveloped version digest` turns this reader into a codec whose decoder returns `none` on any failure. A matching checksum can miss edits when the supplied digest maps different payloads to the same value.

Use `Save.Checkpoints` to test each permitted save point in a recording. `firstRestoreIssue?` reports an initial failure separately and counts input positions from zero. The check continues from the original state. Use `Save.Commands` to continue from the restored state with `withReload` instead. Its `withReload_invariant` theorem covers accepted commands, including any number of successful reloads. `Save.Reload` still imports `Save.Commands` and provides `firstLoss`, which counts commands from one.

Import `Gamelib.Verification.InputParity.Basic` to compare a key and a click at one position. The full `Gamelib.Verification.InputParity` adds mixed replay, search and exposed pixel checks. It now imports the two outcome modules directly. If you relied on its previous imports, add `Gamelib.Interaction.Pointer.Click` for click mismatch searches or `Gamelib.Verification.Activation` for keyboard searches and action logs.

`Verification.Activation` imports `Verification.Focus.Basic` for movement. Use `Gamelib.Verification.Focus.Audit` for the full list of stranded widgets or `Gamelib.Verification.Focus.Trap` to reproduce one trap. Add `Gamelib.Verification.Focus` for `focusPaths` or `findFocusReturnIssue`. Use `Gamelib.Verification.Modal` for these queries and dialog nesting. Add `Gamelib.Interaction.Focus.Mixed` for click replay alongside dialog checks. `Verification.InputParity` includes the mixed controller.

`Gamelib.AI.Routine` imports `Gamelib.Verification.Orbit.Basic` for state queries. Add `Gamelib.Verification.Orbit.Totals` for cumulative changes. The reserve and shortage modules each import the totals module. Import `Gamelib.Verification.Orbit` for all four modules and the proof that both funding decisions agree.

Use `Gamelib.Simulation.Exchange.Basic` for inventory transactions and `Gamelib.Simulation.Submission` for simultaneous orders. `Gamelib.Simulation.Exchange` imports both and adds `Gamelib.Simulation.Exchange.Batch` for indexed settlement. `Session` imports only `Submission`. The bag, stock attempt, ledger inventory and production modules use `Exchange.Basic`.

After a successful `Exchange.transfer`, `Exchange.transfer_total` proves that the sum of both endpoint counts stays constant. For a transfer to the same owner, each sum counts that owner twice. Use `Exchange.transfer_other` to check an owner and item pair that differs from both endpoints.

Use `Exchange.transferVia sender recipient stops item quantity` for a shipment through intermediate owners. An empty list gives one direct transfer. Repeated owners stay in the list. Each stop forwards the full amount. Under these conditions, `Exchange.run_transferVia` proves that the final balance and funding requirement match a direct transfer.

`Exchange.canPay costs stock` tests the combined debit for each kind before crediting outputs. It requires only decidable equality. With n rows and d distinct cost kinds, the check takes at most O(n × d) equality tests. The compiled `Exchange.amount` sums matching entries without constructing intermediate lists.

Use `Exchange.runChecked stock steps` for the first unpaid index or the final stock. The compiled checker, `affordablePrefix` and `FirstHit.replayStock` keep one balance per changed resource and look up untouched resources in the opening stock. They move each updated balance to the front of the list. Searches can take time proportional to the number of distinct resources. `Exchange.run` stores earlier exchanges and folds over them when a resource is queried. This avoids computing balances for unused outputs. Repeated charges for the same resource can take quadratic time with `run`. `runChecked_eq` relates both results to `affordablePrefix`.

Use `Gamelib.Simulation.Exchange.Indexed` for `settleIndexed` with hashable keys. To retain the updated balances between calls, start with an empty `Exchange.Balances` map and call `settleInto`. Pass the same opening stock to every call and to `readStock`. A missing key falls back to the opening stock. A shortfall returns `none` without exposing partially paid balances.

`Gamelib.Simulation.Exchange.Batch` adds `runIndexed`. It performs one lookup and at most one insertion per row, using one map across the batch. Hash collisions can increase the cost of each operation. `runIndexed_eq` proves that the result agrees with `runChecked`, including the zero-based failure index.

Import `Gamelib.Verification.AttemptPatch.Search` for ticket logs and policy comparisons without a seeded generator. `followTickets` reads tickets in chronological order and stops at the first invalid ticket or extra draw after a stop. `followTickets_snoc` describes the result of appending one ticket. `AttemptPatch.Replay` adds the seeded compatibility proofs. The original `Gamelib.Verification.AttemptPatch` import includes both modules.

Use `Exchange.firstMissingItem? required available` from `Gamelib.Verification.Ledger.Indexed` for unit lists. The check counts every copy before it selects the first kind in requirement order with a deficit. It returns the kind and the full missing quantity. Extra items are allowed. An empty requirement list passes. Use `Exchange.canPay` for explicit costs and a stock function.

Import `Gamelib.Verification.Ledger.Inventory` for `Exchange.discrepancy?` or `Gamelib.Verification.Ledger.Indexed` for both checks. The full `Gamelib.Verification.Ledger` import adds replay audits. For many distinct item kinds, `Exchange.discrepancyIndexed?` and `Ledger.auditIndexed` use hash maps to avoid repeated list counts. The list check can finish sooner when the first item differs or most items share a key. To reuse counts across queries, bind `let counts := Exchange.inventoryCounts items` and read each quantity with `Exchange.readStock (fun _ => 0) counts kind`.

`MountPlan.attachmentAuditIndexed`, `ownerAuditIndexed` and `placementAuditIndexed` keep the same arguments and error order as their list counterparts. All three require hashable item keys. Owner and placement audits also hash owner IDs. The placement audit uses the `Hashable (MountPath I K)` instance from `Assembly.Basic`, which requires hashable owner IDs and slot keys. Remove any redundant local derivation when upgrading. Each indexed audit has an `_eq` theorem for reusing replay and balance proofs.

Use `Gamelib.Verification.Production` for all crafting checks. `RecipeCost` imports `Production.Planning`. Add `Production.Audit` for inventory bounds and growth cycles. Crafting plans use `Reachability.Result`. If you also call the general route search, import `Gamelib.Verification.Reachability.Search` directly.

`Gamelib.Verification.Tradeoffs` imports only `CostRoute.Replay` from the cost modules. Import `Gamelib.Verification.CostRoute.Search` for `cheapest` and `cheapestBy`, or `Gamelib.Verification.CostRoute` for searches with a second resource limit.

Import `Gamelib.Verification.LoopRoute` for all loop and run checks. For a recorded path, `LoopRoute.Basic` only imports `Simulation.Dynamics.Basic`. Use `LoopRoute.Search` for `findLoop`, `LoopRoute.Limit` for `findRunOver` or `LoopRoute.Longest` for `longestRun`. The last uses state discovery without the shortest-route checker.

Import `Gamelib.Verification.Reachability` for all route queries and `Gamelib.Verification.Branch` for all transition queries. If you relied on indirect imports, add the module that defines the query. Import `Gamelib.Verification.Reachability.Search` explicitly for `findRoute` and `findRouteBy`. The route dependency of `AI.Planning`, `AI.Routine`, `Physics.Sweep` and `Verification.Response` is now `Reachability.Explore`. `Verification.CostRoute` and `Verification.Branch.Measurement` use `Reachability.Path`. `Reachability.Peak` and `Verification.StateSet` use `Reachability.Explore` and `Reachability.Exclusion`.

Add `Gamelib.Verification.Reachability.Peak` for `System.peak`. The keymap module imports `Branch.Transition` and the checkpoint verifier imports `Branch.Issues`. Add `Gamelib.Verification.Branch.Decision` to check decision rows.

For screens with many buttons, import `Gamelib.Verification.Observation.Availability` and call `System.diagnoseAvailabilityByIndexed buttons candidates states limit` on the system. Both states and actions must support hashing. The search prepares each listed menu on first use and still checks unlisted screens. For a cached menu with at most four entries across both lists before deduplication, it scans the displayed buttons directly. Larger menus use a hash set for membership. Both paths try displayed buttons first and keep the first occurrence of each input. The cache lasts for one search. `diagnoseAvailabilityByIndexed_eq` proves that any state list preserves the entire report. The same candidate coverage condition applies when interpreting the result as a guarantee about unrestricted play.

Use `Gamelib.Verification.Observation` for all recording and input checks. For one trace, `Observation.Recording` and `Observation.Attempts` depend only on `Gamelib.Simulation.Dynamics.Basic`. Use `Gamelib.Verification.Observation.Reports` for `InputReport.map` and `Gamelib.Verification.Observation.Coverage` for availability proofs. Use `Gamelib.Verification.Observation.Availability` to check displayed buttons and additional inputs together. Search, ledger, cue and replay audits import the input checks they use. Add `Observation.Reconstruction` to recover inputs from a recording or `Observation.Difference` to compare two games. See the [reward button example](../manual/Guide/Verification.lean).

Use `Gamelib.Verification.Recovery` for all recovery checks. `DialogueEndings` imports `Recovery.Analysis`. Add `Gamelib.Verification.Recovery.Worst` for the longest minimum return or `Gamelib.Verification.Recovery.Budget` to check a specific budget. The [planning examples](../manual/Guide/Planning.lean) distinguish an unreachable trigger from a trigger that already satisfies the goal.

For assignment problems, `import Gamelib.Verification.Assignment` still exposes the complete API. To load a smaller set, use a submodule such as `Gamelib.Verification.Assignment.Path`. The submodules use the `Gamelib.Assignment` namespace.

Use `Gamelib.Verification.Assignment.Optimization.Costs` to inspect a selection without loading a solver. Import `Gamelib.Verification.Assignment.Optimization.Minimum` for `minimizeWithin` or `minimizeWith` alongside residency or shared resource checks. These modules import just the cost definitions. Add `Gamelib.Verification.Assignment.Optimization.Alternatives` for `optimalSupport` and `classifyMinimumBy`. The parent `Gamelib.Verification.Assignment.Optimization` includes every optimization module.

Use `Gamelib.Verification.Cover.Basic` to check a proposed layout without importing search or geometry. `Gamelib.Tactic.Verification` now imports `Cover.Basic` and `Cover.Search`. Add `Gamelib.Verification.Cover.Placements` for rotations or `Gamelib.Verification.Cover.Conflict` for conflict isolation. `Gamelib.Verification.Cover` still includes both.

Modules that isolate failing requests, such as `Gamelib.Verification.Cover`, import `Gamelib.Verification.Assignment.Isolation`. Add `Gamelib.Verification.Assignment.Basic` for `solve` or `Gamelib.Verification.Assignment.Constraints` for `solveAt`.

## API behavior and limits

| Task | Limits and checks |
|---|---|
| Update a dependency | [Import changes](#other-import-changes) · [Units and identifiers](#units-and-identifiers) · [Rounding and motion](#rounding-and-motion) |
| Handle input | [Time and space boundaries](#time-space-and-input) · [Clocks and sessions](#clocks-and-sessions) · [Pointer and keyboard checks](#pointer-and-keyboard-checks) |
| Check a design | [Source briefs](#source-briefs) · [Revisions and dependencies](#revisions-and-dependencies) · [External observations](#external-observations) |
| Verify a game | [Input rejection](#search-and-transitions) · [Search results](#search-results) · [Assignments](#assignments-and-repairs) · [Replay](#replay-diagnostics) |
| Check routes | [Paths and distances](#paths-and-distances) · [Traps and repairs](#transition-tables-and-traps) · [Button changes](#button-changes) |
| Plan resources | [Payments and inventory](#economy-and-timing) · [Probability and deadlines](#probability-and-deadlines) · [Bookings](#bookings-and-routing) · [Capacity](#timestamps-and-capacity) |
| Plan feedback | [Cue timing](#feedback-and-presentation) · [Animation](#animation-and-playback) · [Audio channels](#voice-scheduling) · [Voice limits](#voice-limits-and-repairs) · [Spatial audio](#spatial-audio) |
| Inspect assets | [File metadata](#asset-checks) · [Evidence](#measurement-evidence) · [Assembly](#assembly-and-slots) · [Contact](#contact-and-sliding) · [Markers](#marker-alignment) |

### Other import changes

If a declaration disappears after an update, add the import in the second column. Prefix both paths with `Gamelib.`
The full `import Gamelib` still includes these modules.

| Current import | Add for the indicated API |
|---|---|
| `Interaction.Input` | `Interaction.Controls` |
| `Space.PixelSlide` | `Space.Basic` |
| `Time.TimedModifier.Limits` | `Time.TimedModifier.Compilation` |
| `Verification.Assignment.Path` | `Verification.Assignment.Basic` |
| `Verification.Rig` | `Verification.Inspection` |
| `Core.ModifierFrontier` | `Core.Modifier` for modifier tuning |
| `Logic.BandImpact` | `Core.Tickets.Count` for ticket counts and `Core.Variation` for variation bounds |
| `Time.Playback`, `Time.Settings.Bookings`, `Time.Preparation.Bookings` | `Time.Capacity.Calendar` for calendar admission |
| `Time.WeightedAdmission` | `Time.Admission.Map` for `Window.select_map`. `Time.Admission` still includes selection and mapping |
| `Verification.CueWindow.Timing`, `Verification.ReplayAudit.Stops` | `Verification.ReplayAudit.Basic` for `ReplayAudit.findIssue` |
| `Verification.Save.Repair` | `Verification.Save.Reload` for reload checks |
| `Verification.DialogueKnowledge` | `Core.Memo` for cached functions |
| `Verification.FlowRoute.Search` | `Simulation.Dynamics.Reachability` for reachable states |
| `Simulation.Knockout`, `Verification.Cover.Placements` | `Core.Foundation.Types` for keys, quantities and intervals |
| `Presentation.ContentRepair.Conflicts`, `Verification.Disclosure.Observations`, `Verification.Observation.Availability`, `Verification.Ledger.Inventory` | `Core.Foundation.Lists` for list lemmas |
| `Verification.Activation.Path` | `Core.Foundation.Checks` for requirements and checks |

Import `Gamelib.Core.Foundation` for all shared declarations. For a smaller import, choose a module below.
Both `Time.Spacetime` and `Verification.Search` expose intervals and checks.

| Import | Declarations |
|---|---|
| `Gamelib.Core.Foundation.Types` | `Key`, `Quantity`, `Interval` |
| `Gamelib.Core.Foundation.Checks` | `Property`, `Requirement`, `Check` |
| `Gamelib.Core.Foundation.Lists` | List lemmas |

`Gamelib.Physics.UnitDynamics` now imports `Gamelib.Physics.TensorDynamics`. `Gamelib.Tactic.RuleSuite` imports `Gamelib.Tactic.DesignTrace` for incremental checks.

`Gamelib.Time.TrackPeak.Copies`, `Mix` and `Phases` use `Gamelib.Time.Pulse.Basic`. When importing these modules individually, add `Gamelib.Time.Pulse.Search` for `firstCommon` or `nextOverlap`, or `Gamelib.Time.Pulse` for all window operations. `TrackPeak.Overlap` includes `Pulse.Overlap` and needs a separate `Pulse.Search` import for common ticks. The full `Gamelib.Time.TrackPeak` import retains both.

For a single recording, use `Gamelib.Verification.Cues.Recording`. The full `Gamelib.Verification.Cues` import adds replay search. For infinite goal avoidance, use `Gamelib.Verification.Witness.Search`. Import `Gamelib.Verification.Witness` to include softlock detection and input reconstruction.

Import `Gamelib.Interaction.FocusScroll` explicitly for `diagnose`, `findIssue` and `findIssueReport`. The narrower `Gamelib.Interaction.ScrollMotion` now imports only `FocusScroll.Basic` for layout. The report includes the final state and the reason a shortest route fails. Its route projection agrees with `findIssue`.

`Gamelib.Space.Region` defines `Camera` and `Layout` alongside `Region` and `Transform`. Both `Space.Basic` and `Presentation.Representation` expose these types. If you used `Space.Basic` for assets, visuals, colors, audio or animation, import `Gamelib.Presentation.Representation` directly. `Verification.Inspection` imports `Space.Rect` for image bounds. Add `Gamelib.Space.Basic` for grids and zones.

Import `Gamelib.Time.Spacetime` for the full timeline API and coordinate transforms. `Time.Schedule` imports `Time.Spacetime.Basic` for timed events. If you used an indirect import, add `Gamelib.Time.Spacetime.Order` for sorting proofs, `Gamelib.Time.Spacetime.Delivery` for queues or `Gamelib.Space.Region` for transforms. `Physics.Drag` and `Space.Space3` no longer import timeline definitions.

Import `Gamelib.Logic.Bands` for all range operations. If you used indirect imports through tuning, cadence, framing, rewards, cue pricing or band impact, import the range module you use directly. For example, `Time.Cadence` imports `Bands.Basic`. Add `Gamelib.Logic.Bands.Table` for `Band.partitioned` or `Gamelib.Logic.Bands.Diff` for `Band.diff`.

Import `Gamelib.Verification.Repair` for all preference solvers. Repair, routing, attribution, remapping and residency no longer import the full `Gamelib.Verification.Assignment` module. Import the assignment modules you use directly. For example, add `Gamelib.Verification.Assignment.Limits` for `Assignment.diagnoseLimits` alongside residency checks.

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

`OrbitContact.clearThrough` treats negative times as an empty prefix and clamps times above one to the end of the frame. `FluidGrid.valid` and `FluidVolume.valid` now reject malformed source grids and invalid dye. Volume projection bounds the sum of squared open-face speeds. The integer correction can damp circulation.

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

Import `Gamelib.Time.Schedule.Window` for both tick conventions. This module now imports `Gamelib.Core.Foundation.Types`. Convert a closed `Interval Nat` with `Interval.toWindow`. The stop tick is one past the last included tick. Use `Window.toInterval` for the reverse conversion. Both conversions preserve membership and each round trip returns the original value. Use `Window.ofBounds?` to validate a start tick and an exclusive stop tick. It returns `none` for equal or reversed bounds.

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

Use `Panel.diagnoseMixedMismatch` with `Panel.pointerInputs` or `RegionPanel.pointerInputs` to search all viewport clicks and the listed keys. The setup can alternate devices. The destination checks use only the specified key and click pairs. See the [mixed dialog example](../manual/Guide/Controls.lean).

Use `Panel.firstHitIssue` with `System.findStateIssue` to check every exposed pixel of the focused widget. Supply a hit cover for the destination controls and another for setup. A required key with no exposed click produces `.noHit`. An exposed but unbound pixel produces `.mismatch`. See the [button edge example](../manual/Guide/Controls.lean).

For other state diagnostics, combine `PanelInput.choices` with `System.findStateIssue`. Apply `Panel.HitCover.mixed` to obtain a `System.InputCover` for the mixed controller. Its `replay` theorem preserves length, rejection, final state and signals. Its `findStateIssue_sound` theorem extends shortest routes and exclusion bounds to the covered inputs. A `Panel.PointerCover` alone need only preserve action bindings. Mixed replay also depends on which widget receives the click.

Use `Panel.diagnoseKeyMismatchBy` to compare a controller activation with the expected game response. The callback receives the action and the change for that press. Include the action to catch swapped bindings and the ordered signal list to catch missing or reordered cues. The search depth counts setup keys. See the [sound preview example](../manual/Guide/Controls.lean).

Use `Panel.diagnoseClickMismatch` for expectations at specific pointer coordinates. It compares widget IDs and actions even when they produce identical game changes. A pointer cover extends the shortest setup guarantee to all viewport coordinates for the chosen controls. Destination checks cover only the listed inputs. See the [chest example](../manual/Guide/Controls.lean).

- `Panel.prepareExposures state` returns `none` for an invalid panel. On a valid panel, reuse the index for several sizes in the same state. `idx.exposed size` and `idx.largestExposed base` keep a row for every focus candidate, including `none` for failures. `idx.pointerGaps size` rejects zero dimensions. Use `Access.LargestExposure` for the maximum-scale query.
- `Panel.prepareExposure state id` returns a size query exactly when the panel is valid and the ID appears in the focus order. A covered target still has a query, but every size fails. Rebuild it after changing the panel, state or target. `Panel.largestExposed state id base` reuses the visible blockers across scales. It returns the same rectangle as `exposed` at the winning size. A missing target, invalid panel, zero dimension or no fit at the base size yields `none`.
- `Rect.largestSpace blockers base` returns the largest positive integer scale and a rectangle at that scale. Zero base dimensions and failure to fit one copy give `none`. Ties follow `findSpace` order. For `largestPatchWith`, supply a finder that succeeds exactly when the given size fits the same pixel test. The theorem `largestPatchWith_spec` requires this guarantee at every size.

#### Bookings and routing

`Booking.Segment.compile` validates segments in order and reports the first late start. A segment with no bookings still advances the start time and segment index. The compiled traversal keeps one pending placement per nonempty segment until validation finishes.

`Booking.Compatible` lives in `Gamelib.Time.Schedule.Booking`. The existing playback import still exposes it. Import `Gamelib.Time.Routing.Audit` for direct checks or `Gamelib.Time.Routing.Indexed` for hashable keys. Neither import loads assignment search. Import `Gamelib.Time.Routing` for all routing operations.

`Gamelib.Time.Routing.Minimum` imports `Routing.Search.Basic` for ordinary and stable channel assignments. Add `Gamelib.Time.Routing.Search` for fixed pins, supported alternatives or preference costs. `Booking.channelChoices` keeps the first occurrence of each eligible channel. `Booking.coexistStable` requires one channel per key and rejects overlapping uses of the same channel.

`Booking.channelOptionsWith allowed items fixed i` and `Booking.stableOptions allowed key items fixed i` return `none` for a missing booking. At an existing booking they return `some []` if no assignment honors all pins, including when a pin refers to a missing booking. With no pins, `channelOptionsWith` agrees with `channelOptions`.

### Search and transitions

Use `System.recordOnce K seen` from `Gamelib.Simulation.StepCheck` to [record a reward once](../manual/Guide/Modeling/Rules.lean). The initial list defaults to empty. Each accepted input adds a key at the front and emits no signals. A repeat rejects the input. With lawful equality, `System.endpoint_recordOnce_iff` gives the exact result for a sequence from any saved list. The saved list can contain duplicates.

Use `System.ofPartial initial update` for an update of type `S → A → Option S`. The adapter emits no signals. Its endpoint equals the result of `List.foldlM`. Use `System.rejectsAt inputs index` to require a specific rejection. All inputs before the zero-based index must succeed. The check ignores later inputs. It returns false for a missing input. Use `rejectsAtFrom` for a saved state or `rejectsLast` for the final input from the initial state. An empty path fails all three checks.

Use `System.checkSteps` with a list of source keys, inputs and expected observations. A row with `none` requires rejection. The next row starts from the same state. The first mismatch includes the zero-based index and actual response. An empty table returns the starting state. Use `System.checkStepsFrom` to test several branches from one saved state. Each branch starts at index zero. Import `Gamelib.Tactic.RuleSuite` for `System.guardSteps`. This command rejects empty tables.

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

#### Source briefs

Pass an independent, ordered list of source keys to `DesignDoc.guardBrief`.
Each nonblank key needs one row with a title, at least one declaration and at least one finding.
Give each sample a distinct label within its row.
The command checks declaration names and Boolean samples. A reviewer must check the source intent.

| Task | API | Limit |
|---|---|---|
| List rows without executable samples | `Brief.unsampled` | A sample can still omit cases. |
| Check a design against a topic list | `Brief.auditTopics` | Assign one or more topics per row. An empty key list identifies a missing topic. Each report keeps rows without samples and outstanding findings in brief order. |
| Require topic coverage | `guardBriefTopics` | Supply a nonempty checklist and assignments in brief order. Each topic needs a row. Each row needs a sample. Use `guardBrief` to check sample results and links. It lists the failed samples of all rows in one error. |
| List failed samples, manual checks, alternatives and conflicts | `Brief.outstanding` | Results follow source order. Set `requireSamplesOnly` on the guard to reject all these entries. |
| Export rows | `Lean.toJson` | The output includes declaration names and results. It excludes test code. |
| Check revisions | `guardBriefRevision` | Save `rows.map Brief.baseline` after review. Keep the same ordered keys and titles. Preserve all sample labels. |
| Add rows to a brief | `guardBriefExtension` | Supply a nonempty baseline and the full new key list. Keep old keys in relative order with their titles and sample labels. |
| Correct a sample label | `guardBriefCorrections` | Give the row key, old label, new label and reason. Each change replaces one label in the same row. Other saved labels must stay. The check cannot verify the reason or compare expressions. |
| Reject samples that test nothing | `guardBriefSamples` | Write the samples in the named brief. Name definitions with test settings in `tools`. For a sample that needs a special change, give the statement about a broken version in `broken`, with `Brief.fails` for each entry, or a reason in `fixed`. The check reads one file. It reports a sample as not decided if the sample also reads a recursive definition or a part that it cannot rebuild. Use each label once. It tries a limited number of changes. A change makes a number larger or zero, removes a list entry, turns a truth value around, or repeats a text or a constant such as `Color.red`. A sample that fails once can still be weak. If a changed list is too short for a read such as `a[i]!`, the check keeps the message quiet. A sample that fails only in this way is not decided. The check waits `patience` seconds, or three times the time of the unchanged sample if that is longer. It counts time on a processor, so a busy computer does not change the result. It stops when the changes need more than `room` gigabytes on Linux, or when eight changes still run. Then it reports the sample as not decided, never as empty. A sample that takes longer than `loud` seconds appears on the error stream at once. |
| State aims and record play tests | `guardBriefAims` | Supply one `Brief.Aim` per row. Each sample needs a limit with a `Brief.Basis`, and each review needs a play entry. List the unconfirmed rows in `admitted`. The check rejects a list that hides a row or keeps a confirmed one, and it rejects a failed play test. It cannot read an aim or judge a reason. |
| List what is not confirmed | `Brief.unconfirmed` | Each row gives its assumed, advised and fitted limits. It also gives missing or outdated play tests and known gaps. |
| Separate the kinds of evidence | `Brief.standing` | Each row lists linked theorems, passed samples, play tests, AI opinions, outdated opinions and items without support. An AI opinion never removes an item from the last list. |
| Make old play tests outdated | `Brief.version` | Pass all values that a play test depends on. A changed value gives a new version. The version uses the printed form, so a value that prints the same does not count as a change. |
| Find uncited sections | `Brief.auditCitations` | Supply source IDs and one list of references per row in brief order. The result lists uncited IDs in source order. |
| Separate statements from assumptions | `Brief.auditNotes` | Give each source an ID and a nonblank location. Supply one list of notes per brief row in order. The result lists unused IDs. |
| Find rows with conflicts | `Brief.conflictKeys` | After `Brief.auditNotes`, list each row with a conflict finding or an undecided dispute once in brief order. Different issues can share a row. A decision closes only the associated dispute. |
| Require a citation for each source | `guardBriefNotes` | Run after `guardBrief`. Report the first note error or all unused IDs in catalog order. Note indices start at zero. |
| Find rows that cite only selected sources | `Brief.rowsCitingOnly` | After `Brief.auditNotes`, pass a predicate on the source ID and locator. The filter returns each row key in input order if at least one report exists and all reports match. Other notes do not affect the result. It does not check the claims. |
| Find citations to specific sections | `Brief.rowsByLocation` | After `Brief.auditNotes`, pass the notes and a list of source ID and locator pairs. Each pair keeps its position and lists matching rows in brief order. Repeated statements in one row count once per pair. An empty list marks an uncited location. |
| Find rows that cite several sections together | `Brief.rowsByReportGroup` | After `Brief.auditNotes`, map each source and locator to an optional key. Each nonempty group needs all its keys in the same row. Empty groups match no rows. Results keep group order, repeated groups and row order. A repeated key needs one report. |
| Check required citations by row | `Brief.missingReports` | After `Brief.auditNotes`, pass the notes and a list of row, source and locator triples. Missing reports keep request order and repeats. One matching report covers repeated requests. The check ignores changes to statement text. |
| Find extra citations | `Brief.unexpectedReports` | After `Brief.auditNotes`, supply one source ID and the allowed pairs of row key and locator. Results keep note order and repeats. The check ignores other sources and statement text. |
| Require related citations | `Brief.missingRelatedReports` | After `Brief.auditNotes`, pass pairs of locations. For each pair, every row that cites the first location must also cite the second. Missing reports follow pair order and then row order. Repeated pairs repeat the result. Check uncited first locations separately with `Brief.rowsByLocation`. |
| Require both citations | `Brief.missingCitationPairs` | After `Brief.auditNotes`, pass pairs of locations. Expect `(none, pair)` when the first location has no citation. Expect `(some key, pair)` for each row that cites the first location and omits the second. Results keep pair order, repeats and row order. The check ignores statement text. |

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
| `Brief.snapshotOf` | Quoted definition name with explicit type `List (Brief K)` and no type alias | Lean reads the rows and links from the same definition. |
| `Brief.snapshot` | Separate rows and name, with `Lean.ToExpr K` | Lean checks the exact key type. Another definition with that type can pass. |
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

Use `decide` on `Assignment.Picks` for one choice per row or `Assignment.Valid` for pairwise compatibility as well. Both require decidable equality on choices. Import `Gamelib.Verification.Matching.Basic` to check a fixed list of owners. Add `Matching.Solve` for count bounds, `Matching.Pairs` for pair constraints or `Matching.Minimum` for costs. The full `Gamelib.Verification.Matching` import includes all three. `Verification.Cover.Overload` now imports only the count solver.

Use `Matching.accepts` to check a proposed assignment. It counts owners once and checks each bin against its bounds. Both `Matching.shortage` and `Matching.overload` reject repeated or out-of-range bin indices.

Use `Matching.checkResult` to verify a supplied `MatchResult` without running the solver. Any acceptable assignment can pass. If a choice names a missing bin, only `.invalidInput` passes. The checker always rejects `.invalidCertificate`. A checked shortage or overload rules out every assignment by `Matching.checkResult_impossible`.

Use `Matching.solve` for shortage and overload certificates. The solver fills lower bounds in bin order, taking the first unassigned eligible item in input order. It then assigns remaining items in input order, taking the first eligible bin with room in each item’s choice list. In either phase, it searches for exchanges when no direct choice remains. An exchange can change an earlier assignment.

Use `Matching.solveCounts?` from `Gamelib.Verification.Matching.Pairs` when you need only the owners. It returns `none` for invalid indices or infeasible counts. If the solver cannot certify its answer, the function searches the remaining possibilities exhaustively. `solveCounts_eq` proves that the result, including owner order, equals `solvePairs` with every pair allowed.

#### Replay diagnostics

After a reconnect, call `System.Prediction.reconcile` with the trusted server cursor. Supply one action per serial from the confirmed boundary to the cursor, excluding the cursor. Include the game’s idle action for a timeout. If the batch invalidates a later prediction, the call reports the rejected tick. It returns no partial update. On success, deliver only the returned signals.

Use `Gamelib.Simulation.StateAudit` to check the starting state and each accepted input. `game.firstStateIssue? check actions` distinguishes a failed initial check, a rejected input and an invalid resulting state. Action indices start at zero. A result of `none` means every prefix of this action list reaches a state that passes the check.

Import `Gamelib.Verification.ReplayAudit` for all replay checks. Cue and ledger modules import `ReplayAudit.Basic`. Mount checks import `ReplayAudit.Timeline`. Add `ReplayAudit.Stops` to search by stop type or `ReplayAudit.Changes` to track warning counts.

For two snapshots, import `Gamelib.Verification.ReplayAudit.Delta`. Pass the key, earlier list and later list to `IssueDelta.betweenBy` or `indexedBy` for both additions and removals. Use `addedBy` or `indexedAddedBy` for additions alone. Each call cancels the earliest matching occurrences and returns original records in input order. Only the indexed versions require hashable keys.

#### Paths and distances

`Gamelib.Space.Network` defines `PathTo` and `PathTo.stays`. Both are available through `Gamelib.Verification.Progress`.
Import `Gamelib.Space.Navigation` directly for `perceive`, `Memory` and `Gate`.

If the network is closed over a finite list that includes the start, use its length as the search limit.
Then `Network.mem_unreachable` identifies all unreachable targets.
For first-match tables, `Transitions.stranded_eq_nil_iff` relates the audit to reachability.
The audit reports no stranded states exactly when every reachable state has a path to a goal.
See the [cave example](../manual/Guide/Planning.lean).

- `Network.distance` includes paths whose length equals the limit. Use `Network.distance_eq_some_iff` to obtain a `Network.Walk` of the returned length and a lower bound on every walk to the same destination. `Network.Walk.pathTo` forgets the length. By `Network.distance_eq_none_iff`, a result of `none` rules out exactly the walks within the limit. These results require no finite list of nodes.
- Import `Gamelib.Space.Route` to get the actual steps. `Network.route` accepts a goal predicate and an inclusive edge limit. It breaks ties by neighbor order and omits the start. The search scans each neighbor list in turn and stores a path only when it first discovers a node. Use `Network.follow` to replay the result. For one destination, `Network.route_length_eq_distance` relates the step count to `Network.distance`, including failure. `Model.shortest` uses the same search after checking the model and start.
- Use `Network.returnRoute? start limit` for a shortest nonempty route back to the start. A self-loop takes one step. A zero limit always fails. The returned steps include the final visit to the start.
- Import `Gamelib.Space.Network.Cost` to track a changing load or terrain cost. Call `Network.foldRoute? start steps initial step`. Omit the start from the steps. Each valid edge calls `step state from to` in traversal order. The network stays fixed. A missing edge returns `none`. An empty route returns the start and initial state. Use `Network.foldRoute?_fst` to recover the result of `Network.follow`. Use `Network.foldRoute?_append` to split a route and resume with its endpoint and state.
- To compare proposed routes in the same module, supply a fixed natural number cost for each directed edge. `Network.routeCost?` counts repeated crossings and returns `none` at a missing edge. `Network.cheapestRoute?` checks only the supplied routes. It skips blocked routes and routes that end outside the target set. The first minimum wins. An empty route costs zero and ends at the start.
- Use `Network.failedEdges` from `Gamelib.Space.Route` for a fixed list of routes in one period. It requires hashable node IDs. Count repeated visits separately. Each directed edge appears once in the result if it is missing or its load exceeds capacity. A missing edge fails even at zero load. The result follows first traversal order. Use `Network.edgeLoad` to inspect an edge.
- To check a saved route against a changed map, call `Network.followChecked`. A `Network.BlockedEdge` records the first missing edge and its zero-based index. `Network.followChecked_error_iff` shows that the preceding moves reach its source. Keep those moves and use `Network.follow_replace` to check a detour from that source. The guarantee applies to a single map. If earlier doors have also closed, start from the current room and check only the remaining moves.
- For multiple destinations, `Network.unreachable` runs one breadth-first search and returns the destinations it missed in input order, including duplicates. For hashable nodes, `Network.distanceIndexed` and `Network.unreachableIndexed` use hash sets. The theorems `distanceIndexed_eq` and `unreachableIndexed_eq` prove that both searches agree with their list versions.

#### Transition tables and traps

- `Transitions.auditNodes` lists states from the start, goals, edge endpoints and declarations in first occurrence order. `closed_auditNodes` proves that every effective move stays in this list. For other networks, `Network.cannotReach` searches only through listed nodes and keeps duplicate results. If every outgoing edge stays in the list, `mem_cannotReach` rules out all finite paths to a goal.
- `Transitions.network` includes every declared edge. If several rows match the same state and action, `Transitions.step` executes the first. Use `Transitions.effective` to follow the first matching row for each action. The theorem `mem_effective` connects each edge to a successful `step`. In `Transitions.audit`, undeclared nodes still participate in the search. A stranded node must be reachable from the start and have no path to any goal.

- Import `Gamelib.Verification.FlowRoute.Indexed` to reuse `edges.index` across queries. The index needs hashable states and actions. Building it scans the table, so a single lookup on a small table can cost less with `edges.step`. Rebuild after editing the table. The index preserves the first binding, action order and exact route result. Use `Transitions.index_system` to transfer proofs about the original system.
- For large tables with hashable states and inputs, import `Gamelib.Verification.FlowRoute.Audit` and use `Transitions.auditIndexed`. It searches forward from the start and backward from all goals. `auditIndexed_eq` proves equality with `audit`, including list order. For small tables, building the index can take longer than scanning the rows.

- Use `Transitions.findStrandedIndexed` for the shortest input sequence into a trap. `diagnoseStrandedIndexed` also reports the endpoint and reuses the same index to list every state reachable from it. The input limit applies only to entry. A cutoff means no trace within the limit reached a trap. An unreachable result rules out every entry trace. `reachableStatesIndexed` lists the starting state first, then reachable states in order of first mention in the table.

Import `Gamelib.Verification.FlowRepair.Indexed` for `Transitions.repairEscapesIndexed?`.
The search checks the unchanged table first. It skips proposals over budget or with an existing binding.
The remaining proposals can still yield exponentially many subsequences.
`repairEscapesIndexed_eq` proves agreement with `repairEscapes?`, including ties.
On small tables the original search can cost less.

`blockedEscapes` combines all individually affordable proposals for unbound inputs.
It lists originally reachable states that still cannot reach any goal.
One such state rules out a repair. An empty list leaves two risks.
A route can exceed the combined budget or require conflicting choices.

#### Button changes

- Import `Gamelib.Verification.FlowRoute` for button checks. `Transitions.diagnoseAvailabilityIndexed` counts the final attempted input toward the limit. It caches menus on demand for the start and table destinations. For short menus the cache can cost more than scanning buttons directly. `buttonChangesIndexed` checks every reachable screen, including screens behind missing buttons. For repeated queries on one table, reuse `edges.index` with `Index.buttonChangesAt`.
- Import `Gamelib.Verification.FlowRoute.Buttons` to apply saved or hand-written edits without importing route search. `Gamelib.Verification.FlowRoute` still exposes these declarations under `Gamelib.Transitions`.
- Bind `let layout := Transitions.prepareButtonChanges buttons changes` once, then call `layout.lookup` for each screen. The first edit wins. Every occurrence of a disabled action disappears. Other buttons retain their order and duplicates, and newly enabled actions come last. Applying a complete report to the original layout clears all reachable mismatches by `apply_buttonChangesIndexed`.
- To reuse a saved report, convert it once with `Transitions.repeatableButtonChanges`. Applying the converted report twice gives the same lists as applying it once. On the original layout, the first application matches the generated report exactly. For hand-written edits, `ButtonChanges.repeatable` moves already enabled actions to the end and preserves duplicates in the requested list.
- For a sequence of edits, use `Transitions.prepareButtonBatches buttons batches`. Each batch uses its first edit per screen. Later batches see the earlier results. The layout stores the final lists for edited screens and reads other screens from `buttons`. This avoids nesting a lookup function for each batch. The theorem `prepareButtonBatches_eq` gives the same result as `batches.foldl Transitions.applyButtonChanges buttons`.

### Economy and timing

`Almanac` counts days from zero, and `yearDays` and `dates` count from zero too. `When.next?` covers all later days and not only one year. `earliest` ignores amounts, prices and energy, so a real player is later. `depth` limits the length of a recipe chain, and a chain that is too long gives `none`. The weather of a day does not depend on the day before.

`DayLife` pays energy and minutes for each step and refuses a step that does not fit. A day ends if the player has no step, after 200 steps or at `dusk`. A walk costs time and no energy. `Bond` limits start again on fixed days, so a gift on the last day of a week and one on the first day of the next week both count. The results of the computer players hold for their rules and seeds only. Repeat a close comparison on new seeds before you trust it.

Use `Budget.cover` to pay from several funds. Put the funds in debit order. Each row has its own balance and limit. Use `Budget.cover_length` to check a debit index against the list of funds. Repeated keys represent separate balances. Check the shortfall before you commit a payment that requires full coverage.

- Pass signed changes to `Budget.required` in settlement order. The opening balance and every intermediate balance must stay nonnegative. The model assumes no overdraft, interest or storage cap. The compiled scan tracks the largest deficit so far. Use `Budget.required_append` to combine reserves and `Budget.closing_append` to chain final balances. Both are available from `Gamelib.Core.Resources` along with `Budget.solvent_append`.

Import `Gamelib.Simulation.StackBag.Batch` for `bag.applyPickups items offers` or `bag.applyPickupsIndexed items offers`. The first offer checks the opening bag and drops rows with zero remaining units. Each later offer uses the preceding inventory. An empty batch returns the original rows and no reports, even for an invalid bag. The indexed version updates only the offered kind’s balance and stack contribution between offers. It packs all accepted additions together at the end.

`StackBag.occupancy` rounds stacks up separately for each kind before summing the slots. The compiled sum uses a left fold. Ordinary packing scans the inventory for each distinct kind.

Import `Gamelib.Simulation.StackBag.Pickup` for `roomForIndexed`, `pickupIndexed` and `applyPickupIndexed`. The last function checks the opening bag and packs the updated rows, even when the accepted count is zero.

For hashable kinds, `StackBag.packIndexed`, `occupancyIndexed` and `settleIndexed` build a balance map and keep first-occurrence order separately. A zero row reserves the position of a kind that later gains units. Settlement debits all costs before crediting outputs and checks capacity last. The indexed functions return the same ordered rows and the same first fault as their list counterparts. Each scan performs a bounded number of hash operations per row. Hash collisions can increase lookup time.

For repeated quantity queries, bind `balances := Exchange.indexAmounts items` once. Read a kind with `Exchange.readStock (fun _ => 0) balances kind`. The theorem `Exchange.readStock_indexAmounts` identifies this stock with `Exchange.amount items`.

#### Probability and deadlines

Import `Gamelib.Core.Threshold` for all searches. Modules that use a single search import its submodule. If you relied on an indirect import, add the submodule listed above. For an upward-closed test, `Threshold.leastFrom test lo hi` requires a passing upper bound and no hits below the lower bound. `Threshold.probeUpper test cap` tries zero and powers of two below the cap. It returns the cap if every probe fails, even when the cap fails too.

`FirstHit.draw` stops at the first hit or exhaustion.
`Gamelib.Core.FirstHit` imports `Gamelib.Core.Threshold.Basic` for minimum draw counts.
Use `FirstHit.Streak` to reset a schedule after each reward and force a hit after the last allowed miss.
See the [repeated reward example](../manual/Guide/Finite.lean).

- `FirstHit.Streak.rewards` records every draw, including misses.
- `Guaranteed.check` validates the weighted table after the miss limit.
  The [inventory example](../manual/Guide/Finite.lean) distinguishes a guaranteed reward class from a specific item.
- `FirstHit.Streak` imports `Probability.Indexed` to merge counters.
  It uses `FirstHit.Reach` and `FirstHit.Schedule` for the first-reward probability.
  See `FirstHit.Comparison` for expected step comparisons.

`FirstHit.runUntil` retains elapsed steps and the state at first success or timeout.
It checks step zero through the deadline, inclusive.
`FirstHit.minimumDeadline` finds the earliest step through a supplied cap that meets a probability threshold.

Compiled `FirstHit.reached` and `FirstHit.minimumDeadline` merge completed runs into one outcome.
The deadline search reuses the remaining states at each step.
Lean checks both implementations against the definitions based on `runUntil`.
Import `Gamelib.Verification.Markov.Deadline` for `Chain.within_eq_reached` to relate the two deadline calculations.

For a goal that can disappear, use `FirstHit.reached_project` to compare a full state with a summary. Both states must identify success. Their transitions need to agree on the summary only before success. See the [first key example](../manual/Guide/Finite.lean). Compiled `expectedSteps` and `minimumDeadline` stop scanning when the ordered distribution of pending states and success weight repeats. A constant visit rate alone cannot rule out a later success.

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
- `Gamelib.Time.TimedModifier.Admission` provides `admit` and `compile`. `clipAt?` cuts one booking at a replacement tick. `TimedModifier.Audit` adds `audit` and `decisionsFrom`. The latter processes an indexed list in the supplied order from an existing plan. `TimedModifier.Counts` adds proofs about limits. For large inputs, import `Gamelib.Time.TimedModifier.Sweep` to enable the compiler rewrites for `compile` and `audit`. The existing `Gamelib.Time.TimedModifier.Compilation` import includes all four modules.
- `Gamelib.Time.TimedModifier.Stats` now imports `Gamelib.Core.Modifier.Basic`. Import `Gamelib.Core.Modifier.Choices` for choices or `Gamelib.Core.Modifier.Policy` for budget rules. Use `Modifier.Endpoints` for attainable extremes under a policy and `Modifier.Tuning` to check them against a tuning row. The full `Gamelib.Core.Modifier` import still includes these operations. `TimedEffect.firstRangeFailure?` checks inclusive base and output ranges over the full schedule.
- `proportion? part total` returns the exact share as a rational number. It returns `none` if the total is zero or the part exceeds the total.
- `Ramp.fraction duration elapsed` clamps progress at one for positive durations. At duration zero it returns zero, so `Assembly.slideFraction` keeps the starting pose. `Fade.progress` returns one for an instant fade. `HoldConfirm.progress_pending` uses the positive delay of the captured widget.
- `Gamelib.Time.Clock` imports `Gamelib.Core.Ramp`. Import `Gamelib.Core.Growth` for growth schedules or `Gamelib.Core.Rate` for rates. For voice queries alongside animation, loop mixing, light layers or text fades, import `Gamelib.Time.Fade.Voices` directly. The full `Gamelib.Time.Fade` import includes all fade modules.
- Start `Retry.next` at attempt one. A failure below the limit repeats the stage. Success or exhaustion advances to the next stage at attempt one, or returns `none` at the end.
- `Quota.violations` reports zero-based starts of overlapping blocks of a fixed number of observations. Use `Quota.blocks` for disjoint blocks starting at index zero. A short trace has no complete block. Use `Quota.sumViolations` or `Quota.sumBlocks` when a frame can contain several events. Supply a natural weight per observation. The allowed interval includes both endpoints. A zero weight still uses one position. `Timeline.debounce` sorts by time and keeps the first event per key. The next event qualifies at the exact cooldown boundary. Suppressed events leave the boundary unchanged.

### Feedback and presentation

`Gamelib.Presentation.Feedback` includes text, animation, audio loop and cue checks.
If you relied on indirect imports through `Animation`, `Template`, `Lifecycle`, cue analysis, verification or tactics, add this import.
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

`Gamelib.Presentation.Lifecycle` imports `Gamelib.Presentation.Feedback.CatalogIndex` for the asset index. Add `Gamelib.Presentation.CueIndex` for indexed recording checks. Use `Presentation.prepare` once per design to share it across transitions. The direct checks still work without an order on asset IDs.

`Localization.issues` reports each repeated locale and key after its first occurrence. It lists duplicate locales before duplicate keys and preserves declaration order within each group. Compiled code collects duplicates with a tail-recursive scan.

#### Attribution

Use `Gamelib.Presentation.Attribution.Eligibility` to check one labeled cue with `decide` on `Admissible` or inspect `causeChoices` for a missing ID. Import `Attribution.Evidence` for `Explains` or `Attribution.Linked` for `ExplainsWith`. Both check a supplied assignment in recording order. Import `Attribution.Search` to find assignments and `Attribution.Completion` to fill IDs shared by every assignment. `Attribution.Basic` still includes all these operations.

`Attribution.Adjustment` now imports `Attribution.Linked`. Add `Attribution.Labeled` for `synchronize` or `Attribution.Search` for `explainWith?`. If you used `fillCauses` through `Adjustment`, `Slack`, `Diagnosis` or `Cost`, import `Attribution.Completion` directly. `Attribution.Labeled` uses `Matching.Pairs`. Add `Gamelib.Verification.Matching.Minimum` for `minimizePairsWith`.

#### Voice scheduling

Use `Gamelib.Time.Fade.Samples` for per-voice samples from an existing trace. Import `Gamelib.Time.GainMix.Playback` for indexed totals. Compiled `GainMix.total` and `PlaybackIndex.totalGain` accumulate exact rational gains in one pass over the durations or snapshot without building a list of samples. `LiveMix` and `MixBalance` now use `Gamelib.Time.GainMix.Peak` for duration calculations. If you relied on either for voice scheduling or volume sliders, import `Gamelib.Time.GainMix` directly.

Import `Gamelib.Time.Voices` for priority scheduling, playback, validation and capacity inference. Use `Gamelib.Time.VoiceStealing.Playback` for sequential admission without capacity searches. The full `Gamelib.Time.VoiceStealing` import adds `Stealing.minimumFor` and `Stealing.leastForDurations`. Use `Gamelib.Time.Voices.Allocation` to choose between the two policies, `Gamelib.Time.Voices.Inference` to infer capacity from a recording or `Gamelib.Time.VoiceLimits` to simulate a range of pool sizes.

Import `Gamelib.Time.Voices.Admission` for the shared scheduler behind `Stealing.frames` and `Grouped.frames`. Existing `Stealing` behavior stays the same. At each start tick, expire old voices first, then process arrivals in booking order. A later arrival at the same tick can displace an earlier one before it plays. For a custom rule, return the surviving voices and at most one loss per arrival.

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

Import `Gamelib.Time.VoiceStealing.Group` for `Grouped.admit`. Assign each task to one group on the bus. If the incoming group is full, choose a replacement only within that group. Otherwise use the shared pool, which can replace a voice from any group when full. A score of `none` protects a voice. Replace the voice with the lowest eligible score, breaking ties by oldest arrival. If no candidate can yield, reject the request. A group limit can cause a loss while the bus still has room.

Import `Gamelib.Time.VoiceStealing.Grouped` to run this policy on one bus. `frames_valid` and `snapshot_valid` guarantee both limits at recorded starts and at any tick. Use `Grouped.durations` for uninterrupted playback in booking order. A voice lost on arrival gets zero ticks. Interrupted voices never resume.

Import `Gamelib.Time.VoiceStealing.GroupedLimits` to vary the shared capacity with `policy.withCapacity k`. A larger pool can keep a protected voice that blocks a later request in its group. A duration check can therefore pass at one capacity and fail at the next. Use `Grouped.leastForDurations` for a custom check or `Grouped.minimumFor` for per-voice minimums. A result of `none` means no shared capacity works under the current group limits and scores.

Use `Grouped.frameLimits` to inspect survivors and loss order at each start tick. Two policies can give every voice the same duration but lose voices in a different order. For checks on durations in booking order, use `Grouped.limits`. If you need only the smallest passing size, `leastForDurations` stops at the first success. By `leastForDurations_eq_minimum`, it gives the same answer as `Limits.minimum` on the full duration table.

Both tables cover capacities from zero through peak demand. The `atPeak` field stores the simulated peak verdict. Group limits can still cause failure there. By `frames_stable`, all larger capacities produce the same playback and losses. Use `Limits.safeFrom` for the first size from which all larger pools also pass, and `Limits.shared` to require one size across several scenes.

#### Voice limits and repairs

For previously computed results, `Gamelib.Time.Voices.CapacityMatch` combines recorded constraints and `Gamelib.Time.VoiceLimits.Basic` also checks a table of passing sizes. Neither imports the voice scheduler. The full `Voices.Inference` and `VoiceLimits` imports still expose their original declarations.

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

Use `Audio.spatial` to scale clip gain by distance. `DistanceGain` interpolates in squared distance between two radii. `SpatialAudio.peak` returns the peak multiplier and a time that attains it for a linear joint slide. The [tram example](../manual/Guide/Audio.lean) applies the multiplier to the clip before mixing.

`Gamelib.Presentation.SpatialAudio.Window` imports `Gamelib.Time.Schedule.Window` for `SpatialAudio.gainWindow`. The result uses playback ticks with an exclusive stop. Compare the distance multiplier against a level before applying clip gain. Use strict comparison at zero to exclude silence. See the [tram cue example](../manual/Guide/Audio.lean).

`Gamelib.Space.Rigid` imports `Gamelib.Core.LinearLimit` for `Box3.clipSegment`. `SpatialAudio.through` multiplies distance gain by the transmission of each world-space box that intersects the direct path. A single touching point counts. Repeated entries stack. See the [door example](../manual/Guide/Audio.lean).

`SpatialAudio.stereo` splits the attenuated multiplier along the listener’s local X axis. Positive offsets pan right. The channels sum to the mono multiplier. Set `StereoPan.width` to the lateral distance at which a single channel receives the full signal. See the [listener rotation example](../manual/Guide/Audio.lean).

`Gamelib.Presentation.SpatialAudio` uses `Gamelib.Core.Threshold.Basic` for `SoundTravel.delay`. Supply distance per tick and a nonnegative offset from the listening point to each ear. `SpatialAudio.arrivals` returns absolute ticks for the direct path with both poses fixed at emission, independently of attenuation. See the [chime example](../manual/Guide/Audio.lean).

`Gamelib.Space.Rigid` and `Gamelib.Presentation.SpatialAudio` import `Gamelib.Core.Quadratic` for closest points and wave arrival times. `SoundTravel.movingDelay` returns an elapsed tick and a rational time in range. `SpatialAudio.movingArrivals` takes a world-space listener velocity and returns absolute ticks for each ear through an inclusive elapsed deadline. See the [moving listener example](../manual/Guide/Audio.lean).

`GainMix.firstExcessWithValue` and `Duck.firstExcessWithValue` return the first tick strictly above the limit and the exact value there. Equality passes. The original `firstExcess` functions return just the tick.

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

If you used indirect imports through `Lifecycle`, `Placement.Paths`, `Selection.Basic`, `Verification.Rig` or `Assembly.Audit`, import the module that defines each additional operation. `Lifecycle` uses `Assembly.Basic`. Placement, selection and rig checks use `Assembly.Validation`. Mount rules use `Assembly.AuditPlan`. Add `Assembly.Attachments` for `attachmentPaths` and `attachmentPathsFor` or `Assembly.Paths` for `checkOpacity`.

Code can need an explicit assembly import if it relied on indirect imports. This applies to selection, placement, revisions, lifecycle, merge, content repair, rig checks, mount verification and tactics. For example, add `Gamelib.Presentation.Assembly.Pairs` beside `Gamelib.Presentation.Selection.Basic` to compare the assembled slots.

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
