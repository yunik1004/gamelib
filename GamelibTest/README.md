# gamelib regression tests

Run `lake test` from the repository root. Use `lake build GamelibTest.Navigation` to run the navigation suite alone. The project treats Lean warnings as errors. Lake reuses unchanged builds.

The [test target](../lakefile.toml) includes Lean files in subdirectories. Each test file is self-contained. When adding a test, list it under an area it imports directly. Use [Integration](#integration-tests) for tests that import `Gamelib`. Check the index with `(cd manual && lake test)`. Name the behavior in one to three short sentences. Leave the exact case counts in the test file.

To check one file, run `lake lean GamelibTest/Navigation.lean`. This command loads the compiled library. `lake env lean` interprets the library and takes about ten times as long for a file with simulations.

To measure strategy search and team observation costs, run `lake env lean --run GamelibTest/StrategyBenchmark.lean`.
Use the same machine and toolchain for each comparison. The tests check the results without a time limit.

## Test index

[AI](#ai-tests) · [Core](#core-tests) · [Integration](#integration-tests) · [Interaction](#interaction-tests) · [Logic](#logic-tests) · [Physics](#physics-tests) · [Presentation](#presentation-tests) · [Simulation](#simulation-tests) · [Space](#space-tests) · [Tactic](#tactic-tests) · [Time](#time-tests) · [Verification](#verification-tests)

See [axiom checks](#axiom-checks), [logic coverage](#logic-coverage) and [navigation coverage](#navigation-coverage) for details.

### AI tests

| Test module | Coverage |
|---|---|
| [Belief](Belief.lean) | Compare list and index operations with repeated worlds and hash collisions. Check plans against rival replies |
| [TradeCoalition](TradeCoalition.lean) | Choose escorts from partial reports. Check route fees and the first deficit across repeated trading cycles |
| [TeamLearning](TeamLearning.lean) | Repeated and contradictory sensor readings, impossible observations, legal joint actions, ties, zero-weight states and 100,000 reward observations |
| [Flock](Flock.lean) | Simultaneous movement, neighbor radius, speed caps, signed rounding, separation, alignment and one-way visibility |
| [Perception](Perception.lean) | Cone and range boundaries, invalid directions and angle limits, blocked endpoints and shared sightings |
| [Planning](Planning.lean) | Behavior priority, rejected route claims, route certificates and peak values. Compare all graphs with three states and lists with 100,000 repeated children |
| [Routine](Routine.lean) | AI memory, preemption, terminal resets, external actions, rejected ticks and reactive behavior equivalence. Replay 100,000 ticks and check final memory |

### Core tests

| Test module | Coverage |
|---|---|
| [BlendBound](BlendBound.lean) | Areas and lengths over a square of two parameters. Find a collapse in the middle of good corners and leave a touching case undecided |
| [RuleBoundaries](RuleBoundaries.lean) | Apply probability, scheduling and prediction results to empty, tied and overloaded inputs |
| [Funding](Funding.lean) | Check debit order, caps, balances and shortfalls for up to 100,000 funds |
| [Precision](Precision.lean) | Half-step ties, unit preservation, denominator limits and rounding error bounds |
| [CheckTable](CheckTable.lean) | All 512 failure patterns on a three-by-three table, duplicate rows and labels, and a late failure after 100,000 rows |
| [Charge](Charge.lean) | Fixed fees, block boundaries and 2,000 comparisons with per-unit tier prices |
| [Compensation](Compensation.lean) | Compare 16 payment pairs across 1,872 cases. Check recipient counts, leftover budgets, repeated groups, zero counts and budgets up to 10^80 |
| [CompletionCost](CompletionCost.lean) | Two independent rewards, thresholds, empty stages, free attempts and resets. Include 100,000 stages |
| [ConditionalModifier](ConditionalModifier.lean) | Conditional bonuses, unreachable targets, before and after checks, 625 comparisons with exhaustive budgeted paths and a 500-stage capped stat |
| [BeforeCutoff](BeforeCutoff.lean) | Compare all 5,461 traces of up to six frames with the first matching positions. Check each split and a prefix of 100,000 idle frames |
| [Core](Core.lean) | Lists: permutations, distinct items, first positions, removal by index and searches over sorted and unsorted candidates. Numbers: rate composition, rounding, fractional sums, ramps, growth and Pareto ties. Records: streaks, runs, windows, budgets, reserves, caches and hash collisions. Compare each operation with a direct scan and include lists of up to 100,000 entries |
| [Depot](Depot.lean) | Moves to the same place, too many items, unknown places and items, new books for old items |
| [Deck](Deck.lean) | Empty hands, overdraws, duplicate cards, 255 decks checked by positional masks and a 50-card hand from 100 cards |
| [DeckEncoding](DeckEncoding.lean) | Compare 8,001 Boolean deck and request pairs, force hash collisions and request 100,000 cards in reverse order |
| [DeckGroups](DeckGroups.lean) | Compare exact chances of hands with several kinds of cards with a direct count, also after a replacement |
| [DeckRedraw](DeckRedraw.lean) | Exchange cards between two piles. Check ticket order, invalid positions and unequal counts |
| [DeckIndex](DeckIndex.lean) | Check every removal order through eight cards against list slicing, including out-of-range tickets and reuse of an earlier deck |
| [DeckMix](DeckMix.lean) | Compare hands of a grouped deck with all 56 hands one by one, cards with two ends, hands that are too large and the binomial total |
| [DeckReplay](DeckReplay.lean) | Compare 19,530 logs with direct removal and 8,001 deck and request pairs with card counts. Replay 100,000 front draws and 100,000 back draws, encode the front draws and check errors after switching to indexed replay |
| [Reveal](Reveal.lean) | Compare chances to cancel with all 120 orders of a small deck. Check new decks, penalties, empty piles, levels and exact races |
| [Distribution](Distribution.lean) | Direct and conditional means and probabilities on 1,023 positive tables, all-zero and empty rows, 100,000-row sums and ticket boundaries at 10^80. Check exact rate totals and the first invalid rate. Check raw table validation and conditional selection with 100,000 zero-weight rows |
| [Chances](Chances.lean) | Compare a merged chain with ticket weights, 60 steps with at most four rows, rows without weight and the number of each step |
| [Pool](Pool.lean) | Compare two dice against two dice with all 1,296 rolls. Check no dice, impossible totals, a die that never succeeds and a die without a face |
| [FirstConflict](FirstConflict.lean) | Compare ordered and hash searches with a scan of each prefix, with colliding keys. Prove that appended rows preserve the first conflict |
| [FirstDifference](FirstDifference.lean) | Compare 3,969 pairs of Boolean lists with a scan by index. Test different record types, unequal lengths and repeated keys |
| [IndexedSearch](IndexedSearch.lean) | Check nonzero initial indices, skipped rows and the first successful result. Compare `indicesWhere` with direct indexing on all 2,047 Boolean lists of length zero through ten. Cover repeated values, all matches, no matches and empty input. Check indexed results against 2,047 lists at a nonzero starting position and a 100,000-row skipped prefix |
| [FirstHit](FirstHit.lean) | Check first-hit probabilities, exhaustion and thresholds against 625 schedules. Compare budgets across 1,875 priced schedules and reset counters across 252 scenarios. Include 100,000 misses and a guaranteed hit |
| [FirstHitReach](FirstHitReach.lean) | Compare stopping time, state and visit probability with full paths in 640 cases and 4,480 deadline searches. Check a key spent after pickup, cycles through 10^30 steps and a delayed win after a flat visit rate |
| [FirstHitRewards](FirstHitRewards.lean) | Compare fixed and inventory-dependent drops with all ticket sequences in 162 and 144 cases. Check guarantees, carry limits, 8,192 ordered histories and ownership after 1,000 draws |
| [FloorSum](FloorSum.lean) | Compare 20,736 inputs with explicit sums, including zero denominators. Check closed forms for sequences with at least 10^50 terms and consecutive Fibonacci inputs. Compare 28,224 modular progressions with direct enumeration and reject a zero modulus |
| [Frontier](Frontier.lean) | Two-cost selection, last occurrence on ties, large integers, signed fractions, 6,561 comparisons per cost type and 8,192 incomparable choices |
| [GroupingCompletion](GroupingCompletion.lean) | Check seat limits with repeated IDs and colliding hashes. Count distinct IDs and check required IDs after filtering 100,000 rows. Compare 256 filtered coverage checks with bit masks under hash collisions. Check missing IDs in first requirement order, exact fractions and strict and inclusive thresholds. Test extra events and an empty objective list. Compare 1,536 catalog checks with bit masks under hash collisions. Compare sole winners and agreement at the best rank with two reference scans over 9,331 inputs. Test conflicting copies and a later result that breaks a tie |
| [GroupingHashed](GroupingHashed.lean) | Check projected values, entire rows, duplicates, empty input, zero totals and missing keys. Compare values and sums for 4,096 rows across 64 keys with the same hash. Sum 100,000 rows by parity |
| [GroupingReady](GroupingReady.lean) | Check duplicate values, no ready rows and a match after 99,999 skips. Compare 256 eligibility masks with ten limits each |
| [LookupUnique](LookupUnique.lean) | Check missing and repeated keys. List all values for a key in row order. For exclusive assignments, reject shared values and allow unrelated duplicates |
| [LookupUniqueMany](LookupUniqueMany.lean) | Compare ordered requests with repeated scans on 13,640 inputs. Check unique rows on 341 tables. Test hash collisions, function values and tables with at least 100,000 rows |
| [LinearLimit](LinearLimit.lean) | Empty inputs, zero and negative coefficients, single-point solutions and incompatible bounds |
| [Lineup](Lineup.lean) | Recover all 1,944 schedules with and without week keys. Reject missing, extra, repeated or reordered keys. Count each card in each slot. Compare exact slot odds with ticket enumeration for 64 predicates in both group orders. Compare joint and conditional probabilities with enumeration for 576 combinations of predicates and slots. Check direct slot lookup against replay, including invalid tickets and empty trailing groups. Recover ticket zero across 2,048 groups and query a slot across 10,000 groups |
| [LeastPath](LeastPath.lean) | Compare the cheapest way with all ways on 1,296 lists. Check empty lists, dead ends and the first blocked entry |
| [Linear](Linear.lean) | Pivoting, multiple right-hand sides, malformed matrices and singular systems |
| [Minimum](Minimum.lean) | Empty lists, ties without item equality and distinct scores with equal priority in a preorder |
| [Memo](Memo.lean) | Prepared and unlisted inputs, repeated keys, empty tables and cached missing values without a hash function. Check result positions and out-of-range indices in batches |
| [Modifier](Modifier.lean) | Modifier order, signed rounding, caps, invalid tables, gated bonuses and final conditions. Compare tuning with all choices |
| [ModifierFrontier](ModifierFrontier.lean) | Multi-stat choices, tied and dominated outcomes, three criteria, exact spending, 1,792 exhaustive comparisons, 4,096 incomparable pairs and a 500-stage budget |
| [Needed](Needed.lean) | Keys and clues, vital and spare things, a goal without needs and a rule without the condition. Compare with all sublists for 300 random rules |
| [NatRange](NatRange.lean) | Check both directions on 256 eight-value masks and early hits over 10^40 candidates. Compare `minCost?` with stable sorting for 16,383 combinations of cost vectors and starts. Cover empty ranges, missing costs, ties, early zeros over 10^80 candidates and a full scan of 100,000 costs |
| [Orbit](Orbit.lean) | Stops, cycle boundaries, cached queries, cumulative totals, reserves and shortages for all partial functions on four states. Each failure identifies its graph, start, limit and check |
| [Slider](Slider.lean) | Zero steps, negative origins, missing positions, a trillion steps, menus and saved values in both tie directions. Check unique, ambiguous and unreachable migrations |
| [Spawn](Spawn.lean) | The error messages of one task and of a sweep reach the stream of the caller, and the values stay the same. A copy in new memory equals its original. A sweep stops if its caller needs no answer |
| [Decimal](Decimal.lean) | The fast conversion of a decimal number gives the same bits as the usual one, also at its limits |
| [Variation](Variation.lean) | All events for pairs of tables with three outcomes, reordered rows, split weights and follow-up draws. Include a tight bound for appended tickets |
| [Words](Words.lean) | All lists of a length and up to a length, an empty alphabet and repeated entries. Turn a check of all short inputs into a proof |
| [Quadratic](Quadratic.lean) | 875 minimum and deadline searches against quarter-tick scans, linear and constant cases, tangency and endpoint ties |
| [Radical](Radical.lean) | Exact fractions, negative inputs, zero precision and 2,880 root enclosures |
| [Ramp](Ramp.lean) | Check exact proportions, large counts, empty totals, excess counts, strict and inclusive thresholds, and both endpoints. Check that tick fractions still clamp |
| [Probability](Probability.lean) | Compare 216 dependent draws with exact ordered weights. Check 100,000 branches and 100,000 outputs from one branch. Cover signed sums, zero weights, independent draws, variance and conditional scores. Compare 1,512 ordered results with direct iteration. Check 3,510 runs against modular arithmetic, plus fixed points and ordered cycles through 10^30 ticks. Compare key counts projected to ownership flags from a weighted start over 12 horizons |
| [ProbabilityIndexed](ProbabilityIndexed.lean) | Compare compaction and exact rates with colliding hashes. Reject zero tables and check the order of 100,000 keys. Compare repeated transitions with a cycle |
| [SublistCost](SublistCost.lean) | Compare both searches with exact selection for all small tables, prices and budgets. Check ties, free entries, required entries, budget failures and 100,000 candidates |
| [ThresholdPrefix](ThresholdPrefix.lean) | Compare binary search with the first over-budget prefix on 8,384 unit-cost lists and budgets. Check zero costs, exact spending and the remaining balance |
| [TicketSourceWide](TicketSourceWide.lean) | Blocks of several words, mixed widths, rejection, sources with one value and saved traces. Compare resumed draws with fresh runs |
| [TicketSource](TicketSource.lean) | Word counts for source and ticket ranges, bounded searches, limits per draw and replay differences. Check long runs of rejections |
| [Tickets](Tickets.lean) | Empty and zero-weight rows, complementary counts, ticket lookup, ranks and event probabilities. Compare replays with weights up to 10^80 |

### Integration tests

| Test module | Coverage |
|---|---|
| [Axioms](Axioms.lean) | Check transitive axiom dependencies of all declarations in modules loaded through `import Gamelib`, including private helpers. An `unsafe` helper may use a cast of the core library, because no proof can use such a helper |
| [QuestionTable](QuestionTable.lean) | Each name in the tables of design questions in the module guide exists in the module of its row. No question occurs twice |
| [Composition](Composition.lean) | Route ranking, frame anchors, payment, timing, contact and assignment limits |
| [Progress](Progress.lean) | Progress ranks, missing states and allocation constraints |

### Interaction tests

| Test module | Coverage |
|---|---|
| [AccessibleSession](AccessibleSession.lean) | Switch input devices, resize a shop and check contrast, focus order, hit bounds and purchase state |
| [InteractionBoundaries](InteractionBoundaries.lean) | Check overlapping bookings, reversed taps, clock rollback, rotation bounds and caption timing |
| [Access](Access.lean) | Focus repairs under device and budget limits, reserved keys, focus reports and shortest trap recordings. Pointer replays with overlapping widgets, disabled controls and rejected actions |
| [Analog](Analog.lean) | Release thresholds, sample timestamps, axis and radial calibration, margins, ties, switches and repeat timing. Check release order, duplicate keys, cancellation and double taps |
| [Buffer](Buffer.lean) | Window bounds, action deadlines, overflow, cancellation, duplicate requests and late timestamps. Compare tuning ranges with snapshots and replay. Check indexed fitting on 100,000 actions and conflicts between capacity and lifetime |
| [Chord](Chord.lean) | Fresh presses, held modifiers, binding locks, weighted preferences and all 1,024 pairs of two-key rules against every held-key set |
| [Consumption](Consumption.lean) | Audio loss, equal timestamps, key repeats, early and late presses, held keys, single use and partial rests. Include a chart with 4,096 prompts |
| [ControlMode](ControlMode.lean) | Hold and toggle input, repeated samples, cancellation and release before reactivation |
| [CommandInput](CommandInput.lean) | Motion and charge inputs at their limits, breaks of a charge, the order of a table, a walk before a command, the slowest pace and strokes of a wand |
| [ScreenFlow](ScreenFlow.lean) | Check gesture timing, route priority and layout errors. Switch devices across three screens on one clock |
| [SharedInk](SharedInk.lean) | Invalid ranges, exact thresholds and 1,575 comparisons against a discrete ink palette |
| [Contrast](Contrast.lean) | Shared assets with different inherited opacities and a state-dependent HUD failure |
| [ContrastBasic](ContrastBasic.lean) | Contrast thresholds, opacity choices, 2,916 opaque and 2,500 translucent grid cases and fade boundaries |
| [SRGB](SRGB.lean) | 750 exact background transitions, 750 translucent sRGB checks, precision fallback at 12 bisections and strict uncertainty margins |
| [SRGBChannel](SRGBChannel.lean) | All 256 channel codes at ten precisions, including repeated requests and both sides of the six and 24 bisection boundaries |
| [DoubleTap](DoubleTap.lean) | Single and double taps, pending deadlines, overlapping keys, holds and cancellation. Compare compaction, projections, forecasts and timing fits with replay. Check the first conflict among 20,000 keys |
| [DoubleTapTracks](DoubleTapTracks.lean) | Overlapping keys, tied deadlines, missing and extra signals and the order of errors. Compare recordings with two keys in both orders. Check indexed fitting on 20,000 tracks |
| [EditPreview](EditPreview.lean) | Preview expiry, cancellation, failed saves, retries, 3,630 timing cases and 150 queued replies across dialog IDs |
| [Exposure](Exposure.lean) | Target widths beside overlays, gaps, prepared lookups and maximum scales. Compare layouts with single lookups and include a viewport of width 10^36 |
| [EditSession](EditSession.lean) | Cross-tab editing, validation, discard prompts, retries, stale acknowledgements and the first rejected event at every split of 4,096 four-event logs |
| [Focus](Focus.lean) | Transition priority, duplicate self-loops, reserved keys, filter changes and required keys. Check nested dialogs, restored focus, blocked moves and lost focus |
| [FocusPriority](FocusPriority.lean) | Check the first rejection after 100,000 moves across 10,000 widgets, silent binding changes, ordered signals and all five step errors. Check repeated focus queries, activation and lost focus on a prepared screen. Compare indexed plans under hash collisions in 1,024 cases and check 100,000 widgets. Check 6,000 distinct shortcuts with a late duplicate. Compare 20,480 shortcut and fallback lookups with direct scans. Compare complete row order for nested and merged shortcuts in 4,608 cases covering every split of all 128 subsets of seven rows across eight screens. Check fallback duplicates, blocked moves and activation |
| [FocusScroll](FocusScroll.lean) | Focus restoration behind a footer, missing targets, companion overflow, initial failures, restricted keys and depth cutoffs. Check report states, reasons, cutoff and exhaustion |
| [HeldReplay](HeldReplay.lean) | Held replay on charts with two keys: release and press at one tick, overlapping holds, late releases and unused presses |
| [Hold](Hold.lean) | Tap and hold boundaries, simultaneous keys, duplicate edges, cancellation, late updates and saved clocks. Compare projections, deadlines and batched input with replay. Fit 100,000 keys and check conflicts |
| [LoopScene](LoopScene.lean) | Cuts, crossfades, double interruptions, selective pause and shared loops. Compare cursors, voice markers, history and indexed ranges with direct sampling. Check invalid clips, duplicate keys, shutdown and rejected inputs |
| [HoldConfirm](HoldConfirm.lean) | Frame timestamps, focus loss, simultaneous controls, disappearing buttons, stale frames and rejected confirmations. Compare the indicator with tick scans. Check stop order and handoffs across three channels |
| [InputPolicy](InputPolicy.lean) | Shortest blocked recordings, online responses and forcing inputs over 729 policies, 2,916 controller synthesis cases, repeated presses and cumulative budgets |
| [Interaction](Interaction.lean) | Presentation controls on mixed traces, event order, rejected toggles, time boundaries, overlapping widgets, clipping, disabled controls and missing hints |
| [Keymap](Keymap.lean) | 10,000-step replay migration and shortest lost actions across 81 games and 16 layouts |
| [Labels](Labels.lean) | Rendering failures, hidden controls, collision order on 3,125 inputs, 20,000 distinct labels and the first collision among 100,000 identical labels |
| [LaneChart.Chart](LaneChart/Chart.lean) | Kinds of notes, slides with a turn, each issue of the data, accents, density, pauses, issues of a menu loop, swapped hands and one finger |
| [LaneChart.Hands](LaneChart/Hands.lean) | Compare finger plans with all assignments on 4,096 charts. Check reach, speed, repeats, flicks and crossed hands at their limits, notes under a hand, patterns and levels |
| [LaneChart.Show](LaneChart/Show.lean) | Windows at both ends, calibration, touches between two notes, skills at their ends, all teams and orders, spread and tiredness of simulated players and players who leave |
| [Layout](Layout.lean) | Stacks, notices that stand side by side, backtracking, first unsafe ticks and the first shared pixel. Compare timed and moving placements with pixel checks and the generic solver. Check insets, alignment, minimum sizes and safe margins |
| [LayoutGeometry](LayoutGeometry.lean) | Check edge contact, adjacent windows and unlisted frames without the assignment checker |
| [LayoutValidation](LayoutValidation.lean) | Preserve duplicate choices and distinguish unlisted slots from unsafe ones without the solver |
| [LightLayer](LightLayer.lean) | Layer order, occlusion, interrupted gaps and a fade of a trillion ticks. Compare brightness and contrast with tick samples |
| [Pagination](Pagination.lean) | Page boundaries, wraparound, short final pages, duplicate rows, 6,000 comparisons with direct stack placement and 5,832 ID lookups against page scans |
| [Palette](Palette.lean) | Sum 100,000 prices and charge changed roles across 6,000 entries. Shared roles, self-comparisons, missing choices, unresolved colors and 1,728 themes with per-color prices, weighted repairs, edit counts and conflict diagnoses checked by enumeration. Compare budget decisions against both text choices for 256 grays, two precisions and three budgets. Check first and indexed verdicts with repeated pairs, invalid thresholds and uncertainty resolved at higher precision. Check changing palettes, initial problems, restricted controls, tied routes and cutoff |
| [DragRoute](DragRoute.lean) | Moving slots, a blocked return gesture, conditional requirements, restricted choices, cutoffs, initial failures and controller replay |
| [DragArea](DragArea.lean) | Compare pixel and region searches with direct drag replay in 216 small layouts and size combinations. Check zero dimensions, overlays, a coordinate-dependent drop zone and a two-trillion-pixel viewport width |
| [DragDrop](DragDrop.lean) | Competing pointers, cancellation, signed preview offsets, disabled overlays, source changes, rejected drops and ordered replay |
| [Probe](Probe.lean) | Empty lists, repeated and conflicting expectations, report field order and function inputs |
| [PointerAim](PointerAim.lean) | Widget and action identity, diagonal misses, viewport edges and nine radii on 324 layouts |
| [Pointer](Pointer.lean) | Targets, hit areas, gaps and button sizes against full pixel scans, also with changing overlays. Check shortest setup clicks, missing bindings, restricted controls, unreachable screens and very large viewports |
| [Rebinding](Rebinding.lean) | Conflicts, locks and minimum changes on 1,728 slot combinations, plus 6,912 restricted key sets |
| [Remap](Remap.lean) | Context changes, unmapped inputs, replay extension, 4,096 transition and eligibility combinations and a 10,000-step translation |
| [Rhythm](Rhythm.lean) | Input prompts and scene cuts on the same clock through the complete import |
| [Rhythm.Calibration](Rhythm/Calibration.lean) | Signed input offsets, negative results, empty input, clipping, conflicting pairs, a single valid setting and 100,000 samples |
| [Rhythm.Cues](Rhythm/Cues.lean) | Mixed charts, invalid rows, simultaneous errors and press boundaries across tempo changes. Check waits, fractional BPM, signed origins, beat grids, scene preparation and minimum waits |
| [Rhythm.Playability](Rhythm/Playability.lean) | Tempo changes, simultaneous presses, rest conflicts, recovery boundaries and conflicts of three rows. Compare weighted repairs with all deletions |
| [Rhythm.Resources](Rhythm/Resources.lean) | 840 plans, 120 minimum waits, 168 minimum budgets and 24 frontiers checked against 1,176 wait and capacity pairs |
| [Responsive](Responsive.lean) | Inclusive breakpoints, first-match priority, insets, nonzero origins, failed placement and instant, interrupted and completed transitions |
| [Scroll](Scroll.lean) | Focus scrolling, retained pixels, hits under overlays, duplicate IDs and translated clicks. Compare with all legal offsets |
| [ScrollClear](ScrollClear.lean) | Fixed overlays across screen edges, companion frames, large offsets and 11,025 comparisons with exhaustive two-axis searches |
| [ScrollMotion](ScrollMotion.lean) | Bounded scroll motion, clamped starts, zero speed and 5,760 comparisons with tick-by-tick reachability |
| [ScrollReplay](ScrollReplay.lean) | Interrupted scrolls, rejected keys, deadline recovery, shortest misses and 3,125 comparisons with prefix replays. Nonmonotone scroll deadlines, incompatible recordings, quadrillion-pixel trips, repeated interruptions, resizing, fixed overlays and 13,320 comparisons with exhaustive speed searches |
| [SpacedChecked](SpacedChecked.lean) | Compare taps and first blocking rows with a linear prefix search for 625 four-row charts at three gap settings. Check that each reported conflict fails, deleting any one of its rows resolves that conflict and the full-chart repair list matches all individual deletions |
| [SpatialFocus](SpatialFocus.lean) | Directions, masked layouts, cyclic moves, half-pixel distances, reversed ties, modal scope, disabled buttons and return paths. Prove that an empty scope blocks every selector in the sample panel |
| [BeamFocus](BeamFocus.lean) | Compare eligibility and edge gaps with direct corner projections in 16,200 cases across eight headings. Reverse tied widgets after candidates with larger gaps or longer distances. Check scope, hidden and disabled widgets, activation without a target and focus restoration |
| [TapPlan](TapPlan.lean) | Rest boundaries, overlapping prompts, reversed chains, holds, recovery and blocked ticks. Compare plans with all tap choices and with replay |
| [TapRepair](TapRepair.lean) | Independent same-key conflicts, locked rows, inclusive budgets, free edits, tie order and a rest that blocks release but permits an instantaneous tap |
| [TapReplay](TapReplay.lean) | Replay of simultaneous and out-of-order taps, original press IDs, rest endpoints, early cutoff and initially held keys |
| [TextFade](TextFade.lean) | Scheduled text, 784 comparisons with tick sampling, overlapping ramps, a trillion-tick endpoint and per-widget failures |
| [TimingAudit](TimingAudit.lean) | Recording diagnostics, repeated state reports, missing releases, rest queries and chart judgments. Compare recordings with direct audits under two rule sets |
| [Grasp](Grasp.lean) | Two actions of one moment with the same finger or the same button, missing keys and repeated actions |
| [Tracking](Tracking.lean) | A radio dial with weak and strong hands, the fastest win, a ring of the whole line and of one point, the time limit and the ends of the line |
| [MenuFlow](MenuFlow.lean) | Cursors, remembered rows, grids, ways back, losses by habit, shortest ways, changed buttons, lost and kept presses, late answers and stacked sounds |
| [MenuMotion](MenuMotion.lean) | Interrupted slides, staggered plates, a cut that is too narrow, hidden news, lost contrast in motion, and general and red flashes |
| [MenuScreen](MenuScreen.lean) | Repeated tokens, color vision, visual angle, Japanese line breaks, spilled, cut, covered and tangled texts, and selections by color alone |
| [MenuShape](MenuShape.lean) | Slanted borders, empty corners, exact turns, the distance to a slanted edge, torn plates and gaps between boxes that overlap |
| [MenuRing](MenuRing.lean) | A ring in the open, in a corner, beside a plate, with a free middle and without any place |
| [BodyPlay](BodyPlay.lean) | Bodies of several sizes, reach, strikes, throws, holds and ducks in a headset, delays, tired arms, walls, charts that a body cannot play, and an estimate of discomfort |

### Logic tests

| Test module | Coverage |
|---|---|
| [BandImpact](BandImpact.lean) | Compare 512 table and population combinations against direct lookups. Check signed means, conditional losses, zero-weight groups, repeated levels, missing rules, zero payouts and compensation with two fallback values. Compare payouts and recipient counts at ten loss limits per combination. Check the affected share of 100,000 equally weighted inputs |
| [Contracts](Contracts.lean) | Retries, repeated costs, participant order, simultaneous inputs at and beyond the time limit, batch failures and the first contract violation |
| [DesignDoc](DesignDoc.lean) | Coverage by evidence type, failed sample positions and candidate repairs that satisfy two checks |
| [RankingTies](RankingTies.lean) | Check cyclic results, duplicate rows, stable ties and secondary scores |
| [CheckRevision](CheckRevision.lean) | Compare acceptance at the limit, on repeated inputs and over a complete Boolean domain |
| [RuleSuite](RuleSuite.lean) | Cross-system checks, named failures, acceptable repairs, report coverage and 100,000 passing cases |
| [Leaderboard](Leaderboard.lean) | Tied cutoffs, missing players, natural tick counts, equal fractions and 20,000 scores for 10,000 players. Compare minima and maxima for 6,561 submission logs in forward and reverse order. Check indexed views, pages and neighboring rows in 23,328 cases and look up all 10,000 players. Compare 65,610 batch updates with full rebuilds and the rows and counts in 36,450 rank intervals on updated boards with direct filtering |
| [Logic](Logic.lean) | Decision priority, agreement across possible inputs, first conflicts and gaps, valid specifications, stable ties, threshold tables and range fitting. See [logic coverage](#logic-coverage) |
| [RankRewards](RankRewards.lean) | Ties, skipped ranks, duplicate bonuses, updated scores and empty boards. Compare counts across 61,236 band and board pairs and check two resource budgets against the grants. Compare 5,832 personal lookups with filtered grants and retry a season claim after spending coins. Sum 100,000 bonuses for three tied players |
| [Readings](Readings.lean) | Compare two and three candidate rules. Check agreement, the first separating input, decisive inputs, contradictory observations and empty lists. Test all 216 triples of caps on eight inputs and a first difference at input 100,000 |
| [Relations](Relations.lean) | Link counts, checked mounts, shared parts, slot restrictions, visual rules and ordered comparisons across paths |
| [Search](Search.lean) | Replays, state-dependent coverage, missing choices, distance bounds, alternative routes, blocked prerequisites and ordered plans. Check completeness on all graphs with three vertices. Check summaries, chunk boundaries and 200,000 ordered events |
| [Unlock](Unlock.lean) | Build a chain of stages from an ordered list. Check a generated plan and alternatives. Reject early steps, repeated grants and changes to authorized prerequisites. Check the first failing index and the order of missing facts. Reject unknown rule indices without hiding earlier failures. Check all four grant states, repeated grants, upgrades and restrictions |

### Physics tests

| Test module | Coverage |
|---|---|
| [BodyConstraints](BodyConstraints.lean) | Clamped poses, mid-swing contacts missed at both endpoints, pair order and broken links |
| [BodyDynamics](BodyDynamics.lean) | Off-center impulses and pin projections across three bodies |
| [UnitDynamics](UnitDynamics.lean) | Body round trips, off-center impulses, elapsed force, locked bodies, clock offsets, off-grid frames and fade endpoints |
| [TensorDynamics](TensorDynamics.lean) | Check inertia, constraints and impulses. Compare translation and rotation errors across long sequences |
| [Shuttle](Shuttle.lean) | Delayed release, pause, rewind, equal timestamps and reversals across multiple legs |
| [BallisticLanding](BallisticLanding.lean) | Irrational crossing order, closed time endpoints, edge touches, ties and relative velocity |
| [OrbitContact](OrbitContact.lean) | Initial contact, missed orbits, irrational tangency and bracket widths |
| [RotationSearch](RotationSearch.lean) | Check contact witnesses and sample separation on a 7 × 7 grid, then check an unresolved non-dyadic contact |
| [Contact](Contact.lean) | Box separation, translating capsules, grazing contact and fixed and automatic damping orders, including zero exposure, negative velocity and tight tolerances |
| [ContactTime](ContactTime.lean) | Initial overlap, tangency, missed deadlines and a window around √2 |
| [Flight](Flight.lean) | Wall and ceiling sweeps, simultaneous obstacles and exact touchdown boundaries |
| [Frame](Frame.lean) | Quarter turns with a translated origin, inverse coordinates and round trips between frames |
| [Friction](Friction.lean) | Friction against moving belts, resting walls, tied contacts and resumed motion |
| [Impact](Impact.lean) | Rebound, sliding, moving walls, corner impacts and initial penetration |
| [JointImpact](JointImpact.lean) | Simultaneous floor and wall contacts, squeeze conflicts and order independence. Compare tiled floors with one wide floor |
| [Jump](Jump.lean) | Jump apex ties, ceiling contact, descending platform crossings and signed landing speeds |
| [Landing](Landing.lean) | Midair steering, end-of-tick and interpolated contacts, simultaneous landings. Steer through 100,000 ticks |
| [Motion](Motion.lean) | Collision area, waypoints and direction at rest |
| [MovingPlatform](MovingPlatform.lean) | Rising lifts, repeated crossings, platform-relative motion and obstructions |
| [PID](PID.lean) | Check the first sample, target changes, fractional steps, invalid durations, command limits and integral growth after clipping |
| [Ride](Ride.lean) | Fractional boarding, carriage through reversals and walking off either edge |
| [RideCollision](RideCollision.lean) | Ceiling and wall clearance between boarding and the platform edge |
| [Sweep](Sweep.lean) | Check entry axes, initial overlap and reflection. Compare indexed queries with a full scan. Include tangency and simultaneous contacts between moving parts |
| [TickMotion](TickMotion.lean) | Repeated reflections, moving corridors, response budgets and resumption |
| [Trajectory](Trajectory.lean) | Moving boxes, reversals, relative speeds and moving gates at touchdown |
| [Airframe](Airframe.lean) | Four aircraft against the formulas for stall, turns, climb, glide and fuel, a spin, needles with errors, help for the pilot and whole flights |
| [Chassis](Chassis.lean) | A car against the formulas for braking, corners, top speed and load, tires with heat, wear and water, one blow for each contact, and short races |

### Presentation tests

| Test module | Coverage |
|---|---|
| [CombatLoadout](CombatLoadout.lean) | Buffer a weapon attack and match model, contact, stun, immunity, sound and effects |
| [BendBounds](BendBounds.lean) | World-space bends, exact roots, invalid precision and coordinate bounds at 40 precisions |
| [CuePlayback](CuePlayback.lean) | Original cue indices, lost voices, early replacement, missing frames and inconsistent voice counts |
| [MotionChain](MotionChain.lean) | Forward motion, candidate order, swing limits, negative tolerance, empty search and root displacement |
| [FreeIK](FreeIK.lean) | Reachable targets, inner and outer limits, degenerate links, irrational turns and a 100,000-link chain |
| [GuidedIK](GuidedIK.lean) | Five links, two irrational joints, inconsistent pins and degenerate poles |
| [ChainIK](ChainIK.lean) | Three-link targets and fractional pose refinement |
| [BlendMachine](BlendMachine.lean) | Check transition order, missing bones and anchor jumps during a fade |
| [MountSlot](MountSlot.lean) | Check absent slots, broken parent paths, dangling children, duplicate entries, cycles and prepared lookup |
| [ParticleInteraction](ParticleInteraction.lean) | Contact endpoints, simultaneous obstacles, reflection and sliding on a face, expiration, impact effects, direct force comparisons and attraction across 100,000 particles |
| [RGB](RGB.lean) | All 256 linear gray levels, channel weights and invalid decoder outputs in each channel. Check 1,080 swatch choices against stable sorting, including ties and inclusive distance limits |
| [Animation](Animation.lean) | Invalid keys, indexed sampling, stacked playback, interpolation, masks, loop boundaries, cuts and fades. Compare angle pairs across several turns |
| [AnimationChecks](AnimationChecks.lean) | Compare pulse counts on 1,555 timelines and clip validation on 37,320 inputs. Check both scans on 100,000 frames |
| [CaptionAlpha](CaptionAlpha.lean) | All 256 byte values, 4,096 two-row masks, a 20,000-patch row, transparent and malformed inputs, offsets and contrast boundaries |
| [CaptionComparison](CaptionComparison.lean) | Check missing, moved and reassigned rows, duplicate timing entries and ordered diagnostics. Prove that successful translation preserves all per-booking intervals |
| [CaptionDucking](CaptionDucking.lean) | Interrupted and rejected triggers, release at the cap, wrong booking indices and a trillion-tick gap search. Compare 2,592 combinations with direct sampling |
| [CaptionDurationIndex](CaptionDurationIndex.lean) | Compare enclosure searches with 384 direct checks. Test adjacent voices, tied stops, duplicate diagnostics, zero durations, margins and 10,000 playback records sharing a booking |
| [CaptionFade](CaptionFade.lean) | Reading time during fades, line demand, shared schedules for languages and minimum widths. Compare endpoint rules and ramp budgets with tick samples |
| [CaptionGain](CaptionGain.lean) | Recorded playback at zero, one and two channels, gain thresholds, interrupted speech, 2,160 timing comparisons and 1,120 joint playback and caption searches. Compare 1,120 volume, threshold, fade and policy combinations with tick-by-tick output. Check muted, interrupted and rejected voices. Compare 1,728 capacity and caption decisions with output scans under both admission policies |
| [CaptionIntervals](CaptionIntervals.lean) | Check booking order, repeated windows, content changes, early playback stops, zero durations and merged intervals with the interval module alone |
| [CaptionLayers](CaptionLayers.lean) | Rectangles, glyph masks, patches and fades against pixel scans and direct blending. Check contrast, interrupted reading, width and linger limits and a very large area |
| [CaptionLocaleRepair](CaptionLocaleRepair.lean) | Missing, blank and unbound translations, repeated keys, invalid base rows and empty bundles. Compare repairs with and without a cache |
| [CaptionLocale](CaptionLocale.lean) | Errors for repeated rows and locales, missing messages, unbound slots, font metrics and shared panel width. Compare cached tracks with direct translation. Check translated fades at adjusted times |
| [CaptionMotion](CaptionMotion.lean) | Drawing order of three layers, independent paths, same-tick swaps, tied and invalid frames and fades across updates. Compare schedules with direct samples |
| [CaptionPanel](CaptionPanel.lean) | Count 200,000 lines from 100,000 active captions. Content changes at half-open boundaries, repeated short rows, exact reading times, illegal line breaks, simultaneous captions and 250 panel width comparisons |
| [CaptionRepair](CaptionRepair.lean) | Voice interruption, whole bundles, invalid rows, linger, prices, budgets, panels and an overlap of one tick |
| [Captions](Captions.lean) | Missing bookings, repeated indices, early and lingering rows, rejected requests and repeated clips. Compare scenes, intervals and coverage with playback |
| [CaptionTrace](CaptionTrace.lean) | Prove equal caption tracks for matching allocations. Compare generated windows with 288 tick scans across three allocations, four rise lengths, four fall lengths and six thresholds. Check interruptions, rejected voices, missing ticks and margins |
| [CaptionTiming](CaptionTiming.lean) | Edited tracks, failure reasons, allowances, reading deficits, panel collisions and overlapping windows across locales. Compare windows, minimum widths and custom rules with exhaustive placement |
| [ColorConflict](ColorConflict.lean) | Irreducible RGB conflicts and single deletions against exhaustive search on 6,561 rule lists |
| [ColorIssues](ColorIssues.lean) | Check indexed visual mismatches, empty palettes, nearest-color ties, conflicting repairs and 729 RGB transitions |
| [ColorRepair](ColorRepair.lean) | 33,465 comparisons with independent color selection, ties, conflicting palettes and unchanged asset fields |
| [MountChain](MountChain.lean) | Root and intermediate mismatches, wrong weapon with a matching gem, broken links and a 100,001-link indexed path |
| [Score](Score.lean) | Music as text: pitches in several keys, uneven bars, range, foreign tones, rough chords, the seam of a loop and texts that do not read |
| [RoomAudio](RoomAudio.lean) | Empty paths, per-leg losses, silence, approach and recession, and speed limits |
| [EchoSearch](EchoSearch.lean) | One and two reflections, arrival ties, finite patch bounds, zero gain and blocked paths |
| [SceneLighting](SceneLighting.lean) | Spotlight edges, wall occlusion, combined illumination, lens projection, blur and exposure |
| [Staging](Staging.lean) | Speakers behind a wall or the camera, small heads, a cut over the line between two people and a person who walks into the picture |
| [AssetMetadata](AssetMetadata.lean) | Check PNG chunk order, checksums and truncated files. Check speaker masks and compare PCM levels for 8, 16, 24 and 32 bits |
| [FluidVolume](FluidVolume.lean) | Chambers, energy bounds, invalid source dye, projection limits, zero divergence, dye conservation and step limits |
| [FluidGrid](FluidGrid.lean) | Pressure projection, periodic transport, viscosity, dye totals and excessive time steps |
| [Smoke](Smoke.lean) | Link order, self-links, 10,000 transfers, wind response and wall collisions |
| [Selection](Selection.lean) | Check catalog feasibility, directed relations, conflicts, viable IDs, least-cost choices and mounted paths across 512 eligibility masks. Check forced counts across 64 slots, 2,048 searches and audits, 64 count conflicts and 729 minimum-penalty cases. Compare 64 request sets in both orders, 640 price changes and 8,192 weighted repairs. Check early termination across 40 slots |
| [SelectionBudgets](SelectionBudgets.lean) | Check budget pruning, 320 conflicts and 729 repairs with linear and nonlinear costs. Compare slot, shared and per-unit costs and tie breaking in 2,048 cases. Check simultaneous limits, unique optima, repeated keys and missing slots |
| [SelectionModel](SelectionModel.lean) | Eligible and empty candidate lists, plus a pair rejected only by the reverse relation |
| [SharedColors](SharedColors.lean) | Two shared lights, 2,401 palette combinations, nine assignments per case, structural errors and unchanged assets |
| [ContentRepair](ContentRepair.lean) | Alternative coverage, feasible repairs, active and stale exceptions, blocked reviews and conflict sizes. Check shared payloads, replaced mounts, duplicate rules, incompatible rules and invalid paths |
| [CueCauses](CueCauses.lean) | Checks both proposed assignments against explicit timing and ID conditions for 576 output pairs and 441 cases with signed offsets. Covers unclosed windows, wrong indices, missing outputs, 343 triples, 64 label combinations and 125 conflict cases. Compares both checks on 3,888 fully labeled cases. Includes dense assignments with 24 and 64 rules. Sum timing adjustments and prices for 100,000 offsets. Minimum changes across 324 budgets and a trillion-tick offset, endpoint changes for 81 repeated-output recordings and both price objectives across 240 cases |
| [CueIndex](CueIndex.lean) | Same-tick duplicates, 486 comparisons in each recording mode and original positions across 20,000 occurrence IDs. Prepared plans cover duplicate bindings, 54 additional comparisons per mode and 20,000 distinct assets |
| [CueAlignment](CueAlignment.lean) | Check per-trigger lag limits, invalid and repeated offsets, shared cues, missing responses and unfinished recordings. Compare counts with reports for 1,296 four-offset lists. Count 10¹⁵ violations across 100,000 events and 100,000 repeated offsets |
| [CueFirstOffset](CueFirstOffset.lean) | Compare the first failure with the head of the complete report and check large recordings |
| [CueOffsetSlack](CueOffsetSlack.lean) | Compare minimum slack with 540 linear searches. Check invalid indices, unfinished recordings, absent responses and signed trillion-tick bounds |
| [CueLag](CueLag.lean) | Compare the two-pass check with pair enumeration on 20,480 inputs. Check 200,000 synchronized cues and one extra late cue |
| [CueLagReport](CueLagReport.lean) | Compare reports with index enumeration on 781 recordings. Cover duplicate and out-of-order events, inclusive bounds and self-pairs. Compare 4,096 indexed cases with brute force and check all 64 pairs when a rule matches itself. Check 100,000 cues with zero, two or 50,000 violations among 2,500,000,000 pairs. Count 1,875,000,000 interleaved violations and 10 billion violations when both rules accept every event |
| [CueTiming](CueTiming.lean) | Check early and late offsets, inclusive endpoints, a zero-width delay, unrelated cues and duplicate responses in an unsorted trace |
| [CuePlan](CuePlan.lean) | Simultaneous triggers, signed offsets, timing groups, excluded rules and overlapping windows. Compare least changes and costs with all offsets under several price rules. Check endpoint limits, late duplicates, forbidden cues and invalid bindings |
| [Feedback](Feedback.lean) | Asset channels, clip and loop boundaries, text limits, cue conflicts, rolling quotas and cooldowns |
| [CueCompletion](CueCompletion.lean) | Compare feasibility, latest start and shortest additions with recordings. Check budgets, disjoint requirements of 10^50 outputs, conflicts of three triggers, a delayed prohibition and invalid catalogs |
| [CuePool](CuePool.lean) | Compare labeled feasibility and shortest choices across 384 combinations of candidate lists, voice limits and fixed cues with direct per-tick counts. Check weighted costs, multiple pools, repeated clips, zero duration, adjacent starts, long playback and lists of 4,096 prohibited, redundant or insufficient offers. Check conflicts and overload witnesses across 512 combinations of three pool limits. Compare minimum capacity and increases with all subsets in 256 cases, including ties, and test fixed demand, competing pools and costs of 10^40. Check all minimal upgrade pairs and shortest schedules against subset enumeration in 256 cases |
| [CuePricing](CuePricing.lean) | Compare cost and length against all subsets across 512 combinations of offers, fixed cues, hard limits and tariffs. Check free tiers, repeated charges, block ties and prices of 10^40. Compare 2,048 indexed budget queries with generated ranges and subset enumeration, including price ties, empty choices and fixed demand. Compare playback across two block tariffs |
| [CueConflict](CueConflict.lean) | Check 864 plan and recording combinations, rule indices, witness counts, unrelated outputs, duplicate rules, missed windows, invalid variants and forbidden cues |
| [HierarchyBindings](HierarchyBindings.lean) | Binding order, reused sources, missing parents, duplicate paths, permitted child slots, lookup equivalence and repeated batch requests |
| [HierarchyAudit](HierarchyAudit.lean) | Reordered parts, changed and unknown sources, ineligible choices, duplicate paths, missing instances and issue order across both pair directions |
| [Hierarchy](Hierarchy.lean) | Check nested instances, changed links and source assets, 128 subsets, depth 32 and 100 weighted rebuilds. Check repeated source IDs and per-instance details. Compare early and final results in 1,896 cases. Check 48 options, three-way conflicts and ties. Compare 672 nested selections and rebuilds and 512 replacements or removals |
| [HierarchyRules](HierarchyRules.lean) | Check invalid layouts, repeated failed labels and minimum explanations. Verify that explanation and enforcement both return an empty selection with 100,000 irrelevant labels. Compare 512 rule additions and 256 diagnoses. Compare 1,024 previews and 2,048 rule pairs. Check counts across 32 slots and a difference confined to one layout. Check 32 label sets in both orders, 729 repairs and 972 rebuilds |
| [HierarchyChanges](HierarchyChanges.lean) | Repeated requests, unresolved sources, changed content and intent, omission order and missed bindings |
| [HierarchyEditCost](HierarchyEditCost.lean) | Prepared change and edit costs, missing paths, changed payloads, shared layouts, removal fees and fallback scoring. Reconcile the three rebuild operations with direct scores for a moved part and reject a repeated layout path |
| [HierarchyPaths](HierarchyPaths.lean) | Missing roots and parents, repeated and reversed paths, optional branches, a long chain and independent paths under a slot limit |
| [Skinning](Skinning.lean) | Bind-pose identity, repeated bones, invalid weights and differences in shaders, textures, parameters and tint |
| [SlotBatch](SlotBatch.lean) | Compare 10,000 four-request batches with direct lookups. Check repeated IDs, missing assets, ambiguous rows, unsupported channels and 50,000 bindings in reverse catalog order. Compare full reports and first errors on the same 10,000 batches. Cover 100,000 consecutive errors and a late failure |
| [SlotExpectations](SlotExpectations.lean) | Check swapped model and HUD roles, projected values, requirement order, repeated mismatches, a 10,000-link path and the first failure after 100,000 passes. Prove the replay condition for all prefixes |
| [TimerCue](TimerCue.lean) | Compare 960 schedules with tick scans and 1,280 queue splits with the index of the first future event. Cover skipped thresholds, duplicates, starting during a pause, zero duration and a trillion-tick timestamp |
| [Timer](Timer.lean) | Time boundaries, long sessions, fractional units, overlapping pauses and a trillion-tick pause. Compare the count and next change against a direct scan in 2,880 cases |
| [Counter](Counter.lean) | Grouping, scientific carry, custom markers, zero precision and a 501-digit balance. Check zero units and 16,384 half-up rounding cases. Compare 8,000 displays with integer rounding and recover the exact detail values |
| [LiveTimer](LiveTimer.lean) | Compare incremental playback and restoration against 3,840 schedules across all eight-tick pause masks. Check duplicate cues, zero duration and a trillion-tick pause |
| [ProbabilityText](ProbabilityText.lean) | Exact and rounded labels, midpoints, invalid totals, grouped outcomes and custom formats. Compare label audits with event queries. Check the first missing label and the first wrong row |
| [Localization](Localization.lean) | Measure 100,000 text slots and check 100,000 translation keys with late duplicates. Translation coverage on 81 tables, reordered slots, empty samples, substitution and display limits |
| [Markers](Markers.lean) | Marker validation, simultaneous cues, loops, crossfades, speed changes and marker order across pauses. Compare events and counts with playback at each tick, also across 10^50 repeats |
| [MarkerSeek](MarkerSeek.lean) | 9,629 event lookups and 38,516 slices against tick samples, cuts, duplicate markers, 100,000 declarations and a seek across 10^40 loops |
| [Merge](Merge.lean) | All small merges of visual and audio fields, custom resolvers, mount slots, concurrent additions and deletions against edits. Check order, conflicts, cycles, dangling links and failed requirements |
| [Particles](Particles.lean) | Sum demand across 100,000 emitters. Compare births, batches, live counts, peak demand and first excess against explicit expirations in 2,160 cases. Cover overlapping sources, repeated IDs, exact limits and gaps of 10^30 ticks. Check delayed, repeated cues against explicit births for 340 cut and sample pairs. Compare two successive cuts with the earlier cutoff in 5,780 cases |
| [ParticleBudget](ParticleBudget.lean) | Compare allocations with all legal bursts. Check required streams, minimum counts, repeated IDs, free particles, overload after a burst and the first impossible tick |
| [ParticlePlayback](ParticlePlayback.lean) | Compare samples and marker counts with replay. Check delayed bursts, zero costs, simultaneous expirations and very long streams |
| [ParticleBounds](ParticleBounds.lean) | Compare single and repeating emitter bounds against 27,600 samples across 1,200 combinations of lifetime, duration, rate, phase and repetition period |
| [ParticleMotion](ParticleMotion.lean) | Fractional motion, birth order, lifetime boundaries, stopped emitters and clamped appearance |
| [ParticlePeak](ParticlePeak.lean) | Compare peak loads and witness ticks with replay in 270 scenes. Check 288 windows against replay, including earliest ties, earlier births and first excesses at 11 budget limits per window. Cover sparse periods, dense streams, increasing loads and query spans of 10^50 ticks |
| [ParticleReport](ParticleReport.lean) | Sum 100,000 contributions to one overload. Check strict limits, duplicate cues, repeated IDs, zero-cost emitters, window edges and 10^50 simultaneous copies. Compare 160 cutoff and budget pairs, 1,920 windowed overload queries and 7,728 synchronized copy decisions with explicit replay. Check a window that starts at the cutoff after 10^50 ticks. Check 29,160 independent launch samples and 16 peak alignments. Compare 3,025 launch and observation window pairs with explicit replay and 336 first overload reports with independent launch pairs. Check 1,944 contribution lists against isolated emitter replays |
| [Placement](Placement.lean) | Slides, sockets, joints and pivots after pose changes. Compare first contact, closest approach and sampled intervals with positions at all ticks. Check tangency, missing joints, invalid assemblies and the order of errors |
| [PoseBlend](PoseBlend.lean) | Bone masks, 30,000-level left and right blends, rotation, pole direction and unreachable targets, exact radical joints and squared-length error limits |
| [Presentation](Presentation.lean) | Check asset variants, tied cue times, negative durations and a sequence of 200,001 frames |
| [PresentationEdits](PresentationEdits.lean) | Check prepared edits, copies along a single path, ID collisions, shared assets, replacement batches and undo. Compare content and structure before and after replay. Check stale patches, relinking and row order |
| [PresentationPaths](PresentationPaths.lean) | Check mount walks, shared descendants, opacity and indexed paths. Compare graph diagnostics in 4,096 cases and traverse a 10,000-edge chain with and without a closing cycle. Check variant matching, preference costs, quota failures and groups defined relative to another asset |
| [PuppetActing](PuppetActing.lean) | Two parts that write one parameter, lost speech, values past the range, blinks, closed lips, late lips and gaze |
| [PuppetModel](PuppetModel.lean) | Missing corner forms, blends that collapse between good forms, nested deformers, unused parameters and layers without a parent |
| [PuppetMoves](PuppetMoves.lean) | Reach of two bones, late copies, joint weights, sliding feet, mixes the long way round, lost and double events, hanging bones and hit boxes |
| [PuppetPicture](PuppetPicture.lean) | Turned and stretched triangles, gaps, clipping, drawing order, paint margins and budgets |
| [RemoteView](RemoteView.lean) | Late results, closed panels and a personal rank without top rows. Combine panel state, cache, reply, worker status, ticket and key |
| [SpatialAudio](SpatialAudio.lean) | Arrivals, moving sources, silent paths and distances of 10^50 units. Check panning, stereo sums, barriers, reflections and feedback. Compare gain windows and peaks with direct samples. Reject missing joints, invalid radii and invalid gains |
| [SpellEffect](SpellEffect.lean) | Distances to turned strips and fans, hidden and false areas, late and early warnings, silent hits, long remains, faint colors, opposite hues, louder plain attacks and warnings under other effects. Check invalid input and turned casts |
| [Surface](Surface.lean) | Missing and duplicate textures, encoding, UV channels, sampling modes, parameter types and value bounds |
| [Tracks](Tracks.lean) | Check demand for 100,000 active tracks and a one-shot event. Track transitions and weighted peaks on 31,104 five-command cases |
| [Wrapping](Wrapping.lean) | All 32,768 line acceptance patterns on five tokens, 6,144 width comparisons and shared box limits |

### Simulation tests

| Test module | Coverage |
|---|---|
| [NetworkTrade](NetworkTrade.lean) | Use historical prices, reject stale duplicates, recover from packet loss and issue confirmed receipts |
| [CheckedReplay](CheckedReplay.lean) | Entry costs, retries, guard priority, same-tick purchases, forks, rewind errors and balances across 100 schedules. Strict replay covers same-tick recovery, delayed retries and a refusal after 50,001 accepted inputs. Ordered repairs check final balances and 108 edits against full replay |
| [CurrencyNetwork](CurrencyNetwork.lean) | Three-currency loop, negative rates and issues, cap boundaries, both extreme portfolios of two currencies and a bound for all round counts |
| [Population](Population.lean) | Count validation, one-step rounding, cutoff, fixed points and cycle lookups beyond 10^30 rounds |
| [StrategyBenchmark](StrategyBenchmark.lean) | Compare list and indexed world sets. Limit the number of starting allocations |
| [StrategyConvergence](StrategyConvergence.lean) | Compare limited and exhaustive search. Check the first failure, zero limits and large rosters |
| [MarketDynamics](MarketDynamics.lean) | Nonlinear damping without a uniform contraction factor, cycles, steady states and drift |
| [RoundEconomy](RoundEconomy.lean) | Prices, kept kits, the ladder of lost rounds, saved money, change of sides, draws and wrong rules |
| [RoundTable](RoundTable.lean) | Repeated keys, empty tables and lookups outside the roster |
| [ScoreRace](ScoreRace.lean) | Check targets, margins, extended play and awards across the target. Reject zero awards, incomplete sets, points after a set win and sets after a match win |
| [MarketConvergence](MarketConvergence.lean) | Signed price response, contraction limits and error bounds |
| [StrategyPopulation](StrategyPopulation.lean) | Repeated strategies, invalid totals, cumulative rounding, 10^30-round forecasts and allocation of 3 × 10^50 players |
| [SimulationClock](SimulationClock.lean) | Zero delay, expiry, pause and split delays on paired clocks. Countdown refills include invalid starts, bonuses at expiry, cap overflow, 50,000 steps and 5,120 comparisons with a per-tick reference |
| [ClockCues](ClockCues.lean) | Expiry, recharge and input at one tick, forecasts across indexed updates, duplicate warnings, fractional rates and unreachable limits. Compare rate switches and pauses with reads at each tick |
| [RecordingBasic](RecordingBasic.lean) | Prepared seeks, batches, duplicate signals, forks at one tick, branch updates, branch isolation, failure positions and rewind priority |
| [Recording](Recording.lean) | Actions and signals at one tick, branches, failure positions, recharge schedules and sparse queries. Include a trillion-tick seek, a long idle interval and 300,000 signals |
| [AttemptCache](AttemptCache.lean) | Compare cache counts and decisions against independent successor enumeration for 1,296 ordered request pairs. Check 672 subsets of prepared keys across overlapping branches and 3,000 rows sharing two successors. Compare 408 custom lookups with repeated successors and off-menu queries |
| [AttemptMenu](AttemptMenu.lean) | Check 20,000 paid or free draws on prepared and unprepared paths, including branches that rejoin a prepared chain. Verify direct fallback for a custom rule at 10^30 attempts. Compare 777 one-step choices and check ties, stopping and a late affordable choice among 100,000 actions. Compare direct and cached policies across 81 menus. Check cost ties, opening actions, repeated queries, 4,355 cap and threshold pairs, resource frontiers across 512 subsets and exact spending over 256 draws |
| [AttemptReplay](AttemptReplay.lean) | Compare seeded policy runs with exact probabilities and resumed runs with fresh ones. Check changing table widths, source failures, free draws, stop reasons and 100,000 draws |
| [AttemptPlan](AttemptPlan.lean) | Policies with balances, limits and thresholds, falling success rates, state-dependent costs, free retries and stop reasons. Compare them with ticket replays |
| [Bulletin](Bulletin.lean) | Hidden appointments, stale values, rejected inputs, lost warning cycles and silent steps. Checks event order, view reconstruction and missing or extra batches across 19,683 two-step runs |
| [Checkpoint](Checkpoint.lean) | Gate replacement, early and repeated retries, spent lives, elapsed time, saved starts and search bounds. Find the shortest trace with a wrong position or a refunded cost |
| [Claims](Claims.lean) | Locked, blocked and duplicate claims, retained eligibility and 3,125 five-action inventory traces. Check 4,004 bundle and capacity pairs for rollback, signal order and repeat claims |
| [ExchangeIndexed](ExchangeIndexed.lean) | Compare 96 exchanges and 6,144 three-step runs with colliding hashes. Check cached zeros, repeated rows, 30,000 distinct kinds, batch boundaries and 100,000 repeated transactions. Two owners trade with each side as the first one |
| [Equilibrium](Equilibrium.lean) | Unequal supports, three-way cycles and 4,096 binary-payoff games |
| [Expansion](Expansion.lean) | An idle bakery with rising prices, a farm with seasons and a barn, limits of the shop and technologies that lock each other |
| [RecipeBook](RecipeBook.lean) | An oil works with two outputs, a mill with a loop and a kitchen. Reject goals that need a recipe to run backward |
| [Belts](Belts.lean) | A plate works on a grid with full belts, too little power and a deadlock, belts by search, a shut splitter, a crossing and a mail room without a grid |
| [Knockout](Knockout.lean) | Ties at the last place, empty fields and rounds without a cut. Check team cuts. Compare all 340 lists of one to four results with a count of better results |
| [LagCompensation](LagCompensation.lean) | Historical hits and current misses, stale commands, sequence gaps, expired and future ticks, missing snapshots and rejected actions |
| [Matchmaking](Matchmaking.lean) | Symmetric eligibility, rating and latency boundaries, waiting-time caps, self-matches and queue-order ties |
| [Bout](Bout.lean) | A platform fighter, a duel with one button, the same computer player in three games, and guards, throws, trades, projectiles, walls, the edge of the ground, frame data, punishers and combos at their limits |
| [Rating](Rating.lean) | Expected wins, draws, equal sums, the time until a rating fits for three rules and seed sets, and the order after a season |
| [MetaDynamics](MetaDynamics.lean) | Adoption probabilities, tied scores, changes in expected payoff and patch order |
| [Milestone](Milestone.lean) | First rewards, saved keys, re-entry, simultaneous changes, rejection and original events across 3,125 five-action traces |
| [MilestoneTally](MilestoneTally.lean) | Missing results, repeated keys, ineligible trials, impossible counts and 1,458 comparisons with enumerated outcomes |
| [Minimax](Minimax.lean) | All 81 two-by-two payoff tables over {-1,0,1}, random counterattacks, discount-dependent choices, missing targets and first-action ties across 10,000 turns |
| [Outbox](Outbox.lean) | Duplicate active and waiting jobs, operation keys, timeouts, late replies, rejected submissions and same-key retries against a receipt book. Compare dispatches, pending jobs, worker status and the next ticket with a separate worker model across 262,144 six-action traces. Drain 100,000 queued jobs with duplicate submissions and stale completions. Compare batch insertion with 21,844 sequential runs and their dispatch logs and check hash collisions and a batch of 200,000 jobs |
| [PointMatch](PointMatch.lean) | A last round with a factor, a lead equal to the points that are left, equal totals, a goal and players without a chance |
| [Siege](Siege.lean) | Ticks of a leak and a kill, money, refused orders, early calls, chains, slows, targets, skills and auras. Play fixed ways, walls that change the way and enemies without a road. A first wave that waits for the first tower. Compare pauses and double speed |
| [BoardBattle](BoardBattle.lean) | A hex skirmish with turn order by speed, sure hits, a push and a prince who must live. Refused orders, ready shots, groups that wake and stop a walk, blocked arrivals, each goal, undo, shown enemy answers, mission mistakes, battles with exchanged sides and random players whose orders are all allowed |
| [SiegeSite](SiegeSite.lean) | Places too near to a road, to another place or to the border, the range over a road, the power of a stage and the topic list |
| [PartyBattle](PartyBattle.lean) | Nine rule sets for battles from a menu: creature duels with a bench, effects of creature games (skills of a sleeper, relay, copy, seal, repeat, theft), a party with mana and rows, sides with shared icons, knock-downs with a joint strike, a timeline, a gauge with saved points, trainers with exact fractions and a last resort, and pairs of units with traits, things, forms, a lure, a rope and a chosen replacement. Each state and moment, views without hidden facts, saved battles, refused orders, content mistakes and four players compared. The order of a team changes no rate, and a player who takes the first of equal orders fails this test. Journeys with several tries |
| [PartyBattleCatalog](PartyBattleCatalog.lean) | The kinds of skills, traits and things of large games with battles from a menu: mirrors, wounds, units that only blows hurt, exact thirds, a thing that saves its owner once, skills for the first turn after an arrival, layers on the ground, blows that come later, gifts to the next unit, changes of all stages, of elements and of traits, lost and found things, dances and echoes, traits that change the own skills, copy or silence the trait of an enemy, or cost more uses. Each kind has a case that works and one that does not. Random battles stay in their bounds |
| [Condition](Condition.lean) | Stacks up to a limit, pulses that keep their rhythm when a condition comes again, givers, percents, cures and ends. A duel with turns uses them without an engine. In a battle, the report names the giver of a poison that kills |
| [Projectile](Projectile.lean) | Shots without an engine: passes, chains, walls, blasts, homing shots, blades and conditions; a crowd that spreads out; a duel of two ships that uses only shared parts |
| [Momentum](Momentum.lean) | Friction, bounces, throws and rolls to a place, bodies that brake, crashes by mass, and fast bodies that do not pass through each other; bumper carts for two in a ring, without an engine |
| [Turns](Turns.lean) | Steps, seats, clocks and tables with seats that are out; a trading game for three seats with worker places, a kiln and a falling price, without an engine |
| [Supply](Supply.lean) | Bills, purses, recipes at each limit, jobs and lines of work; a harbor that feeds its people and builds three boats, without an engine |
| [Horde](Horde.lean) | Shots, statuses, walls, powers, lives, phases, pickups, schedules, goals, upgrades, gear, sight and each mistake in the data at its limit; ways around walls in pockets, a maze and layouts by chance; ways through patterns compared with the engine; five games with quite different rules and three skills |
| [Warfront](Warfront.lean) | Ticks of strikes, winds and shots, armor, splashes, shields, aims, moods, powers, taunts, calls, orders, ways around rocks, lanes, pushes, teams, fog, commands, studies and fields with real sizes. Equal armies end equal, three kinds form a circle, and broken rules give each mistake |
| [WarfrontGames](WarfrontGames.lean) | Four games on one core: workers with studies and fog and two sides that build at one place, a shop with a shared stock, lanes with a hand of cards, and waves with heroes. Refused acts, ends, mistakes in the data, players of different skill and a game of four sides |
| [Pitch](Pitch.lean) | Seven sports in one engine: a ball kicked into a goal with offside, cards and penalties, a ball thrown into a hoop with an attack clock and changes, six players at a net with sets and blocks, a duel with rackets and games, carts in a walled arena with powers and hard hits, a disc that nobody may carry, and skaters with bodies and illegal hits. A failing input for each mistake in the data, faults of a trial, motion at walls, posts and the net, offside, clocks, cards, a shootout, a home crowd, views, the push of two bodies by weight, blocks at their limits, matches from ratings only with a fit to full matches, and a league with transfers |
| [Colony](Colony.lean) | Five management games in one engine: a camp in the cold, a town with households, a park with guests, a village with porters and a sealed station. Single rules for construction, limits, loans, flows, groups, events, seasons and illness, a failing input for each check, and a shortage that feeds itself |
| [Masquerade](Masquerade.lean) | Six games with secret roles in one engine: nights, missions, a crew in rooms, an elected pair, one night with exchanged cards and a bluffing duel. Order, blocks, protection, each tie rule, cooldowns and piles. A choice that does not change with a hidden card. Exchanged cards stay in the game. A wolf that mixes its targets. A failing input for each check |
| [Perk](Perk.lean) | Weighted picks, offers without a taken slot, tiers and orders of prerequisites. Reject upgrades whose needs share a slot or wait for each other |
| [Policy](Policy.lean) | Horizon and discount changes, missing targets, difficulty bands and 10,000 settlements with two cash flows each |
| [Reaction](Reaction.lean) | Cascades, write conflicts, rollback, repeated completion and event limits |
| [ReceiptBook](ReceiptBook.lean) | Rejection and retry, changed scores, player-scoped keys, all six batch cuts in 7,776 request logs and 20,000 requests across 1,000 keys. Check both serial orders for 47,952 batch pairs, including preexisting receipts, repeated imports and multiple conflicts |
| [Season](Season.lean) | Equal receipt times, retries, invalid finishes, zero grace, late arrivals and tied prizes. Compare 13,122 log, grace and time combinations with a tick-by-tick scan. Check the ledger clock, results, receipts and settlement after every input across 6,561 four-entry streams |
| [ReadyCheck](ReadyCheck.lean) | Check repeated votes, identity, stale rounds, withdrawals and availability at the start of a rematch |
| [ReadySequenced](ReadySequenced.lean) | Compare 54,241 delivery histories with the first highest valid serial per sender. Check the serial table after 100,000 changes from one player |
| [Initiative](Initiative.lean) | Check committed actions, cancellation, equal speeds and terminal states |
| [Session](Session.lean) | 5,184 packet pairs, rejection diagnostics, checkpoint recovery and divergent histories |
| [TeamRoster](TeamRoster.lean) | Check 112 party cases and a party of 100,000 players. Check seat order after a substitution and reject missing or repeated players. Check exact sizes, player IDs, signed scores, weighted slots and empty reserves. Compare 64 seat assignments and 1,225 weighted cases with independent rules |
| [TileMatch](TileMatch.lean) | Compare 80 random boards with a second version that moves one tile at a time. Balance the prisms of 30 games: each one that appears fires once or is left. Check powers, pairs, blockers, drop pieces, all four controls, broken levels, dead boards and endless cascades |
| [Undo](Undo.lean) | Check empty histories, zero capacity, eviction and branching. Count or skip repeated values. Compare 31,104 five-command traces with a chronological list and a cursor |
| [SlotBag](SlotBag.lean) | Quick slot restrictions, rejected replays, repeated IDs and all candidate outcomes for 462 edits |
| [CardFight](CardFight.lean) | Damage, block, marks, relics, piles and enemies at their limits, plays that are not possible, the search of a turn, endless turns, broken tables and a random player who loses no card |
| [CaseFile](CaseFile.lean) | Exact walk times, gaps, faults of true, false and mistaken statements, contradictions, wrong and refused pairs, alibis at the last minute and witnesses |
| [Bond](Bond.lean) | Trust of a harbor town with bribes: limits at the edge of a week, fading, both ends, kept levels, refused deeds and habits without progress. A plant that dries out |
| [Chatter](Chatter.lean) | Calls of guards by alarm level under three rules: repeats, moments without a line, lines for a level that does not exist and random choice |
| [DayLife](DayLife.lean) | Crops and a goat at season edges, missed care, a student with classes, a job and rent, every reason of a refused step, things that take days, helpers for a part of a group and shared room |
| [CardDuel](CardDuel.lean) | Cards by name, attacks, waiting effects, chains of answers, targets that have gone, costs, limits for each turn, empty decks, hidden cards, whole duels without a lost card and duels with exchanged sides |
| [CardDuelForms](CardDuelForms.lean) | Duels with units that defend or lie face down, places and arrows, five kinds of recipes, lasting effects, cards that listen, scales, marks, bans, borrowed units and answers of both players. Each rule has a case that it allows and one that it refuses. Random play loses no card |
| [CardDuelPhases](CardDuelPhases.lean) | Duels with the parts of a turn and of a fight, the order of abilities that start together, lost moments, a second choice for an attack, known places in a deck, changes for a time, abilities that wait, and choices of the other player. Each rule has a case that it allows and one that it refuses. Random play loses no card |
| [CardDuelCatalog](CardDuelCatalog.lean) | The kinds of card texts of large card games: cards that save others, answers to what a text does, named cards, bans, promises, secret looks, numbers from a target, pairs of targets, changed cards, columns, costs and conditions. Each kind has a case that works and one that does not. 500 duels by chance lose no card |
| [CardDuelSecrets](CardDuelSecrets.lean) | Card texts of duels with mana and without a chain: secrets, a card that keeps its player alive, changed costs, texts that work two times, damage that falls apart by chance, decks without equal cards and texts that repeat. Each kind has a case that works and one that does not. 200 duels by chance end within their bounds |
| [CardDuelWounds](CardDuelWounds.lean) | Card texts of duels in which units keep their wounds: lost health, healing, armor, neighbors, silence, given abilities, units that lurk, swapped numbers, copies and attacks on a player. Each kind has a case that works and one that does not. 200 duels by chance end within their bounds |
| [CardDuelCustoms](CardDuelCustoms.lean) | Steps, conditions, costs, numbers and lasting changes of damage that a design writes itself, marks of a player, a new unit that takes a spell or an attack, units at which nobody aims and units that keep one health. Each kind has a case that works and one that does not. 200 duels by chance end within their bounds |
| [CardDuelMoves](CardDuelMoves.lean) | Cards that hear a new pose, a card put face down, a return from the table and a move to another place. Bans that a design writes itself, its own events from effects, fights and costs, and conditions on the cards below a unit. Each kind has a case that works and one that does not. 200 duels by chance end within their bounds |
| [CardDuelRites](CardDuelRites.lean) | Costs that count a fact, a second summon of a unit on the field, effects and arrivals that nothing cancels, arrivals without an answer, conditions that hold twice, units that stay with their player or in their place, units that pay no cost and a rule of the design for the parts of a recipe. Each kind has a case that works and one that does not. 200 duels by chance end within their bounds |
| [CardDuelWards](CardDuelWards.lean) | Limits that depend on a cause: units that some fights or effects cannot destroy, units that do not feel one kind of card, a play at once, answers from the hand, damage for both players, a card that waits for the vault, fewer places, cards that cannot lie face down, recipes with different parts, answers to an effect that cancels, an effect with a new text and another card in place of the draw. Each kind has a case that works and one that does not. 200 duels by chance end within their bounds |
| [CardDuelStaples](CardDuelStaples.lean) | More kinds of card texts: texts with a choice, targets by chance, discoveries, costs with a free number, steps of the other player, bans on what a text does, limits for a fact, a trap that holds a unit, spells and traps that lie on the table until the chain ends, weapons and copies. Two tables have a chain and the third one has mana. Each kind has a case that works and one that does not. 400 duels by chance end within their bounds |
| [CardDuelRanks](CardDuelRanks.lean) | Duels with mana of several colors from cards on the table, attacks of several units, blocks, first strikes, wounds that heal and answers in a fight. Each rule has a case that it allows and one that it refuses. 60 duels by chance lose no card |
| [CardDuelFront](CardDuelFront.lean) | Duels with one unit in front: colors below units, strikes, growth, retreat, weak points, ails, coins, prizes and the first units. Each rule has a case that it allows and one that it refuses. 60 duels by chance lose no card. A computer player beats moves by chance |
| [CardDuelLeaders](CardDuelLeaders.lean) | Duels with points for one growth of a unit, leaders that start on the table, cards that count down and a costly ability that chooses late. Each rule has a case that it allows and one that it refuses. 60 duels by chance end within their bounds |
| [CardDuelKeywords](CardDuelKeywords.lean) | The usual kinds of card texts in duels with blocks and in duels with a front unit: units that damage each other, more cards that give mana, weapons that stay, texts from the grave, an attack that ends, cards that move below units, growth over a missing card, prizes by a text, coins until one fails, and cheaper strikes and retreats. Each kind has a case that works and one that does not. 60 duels by chance lose no card |
| [CardDuelTable](CardDuelTable.lean) | Duels of three to six players and of teams: whom a player faces, answers in the order of turns, one attack on two opponents, effects against each opponent, changes that last one turn of the table, stolen units, players who leave, one life and common turns for a team, one grid for four players, a limit for the moves of a turn, computer players that decide the same whatever the hidden cards are, and win rates of decks and seats. 104 duels by chance lose no card of a player who stays |
| [CardDuelAsks](CardDuelAsks.lean) | Questions about one duel against its report, goals that a fair game holds and a strong card misses, and stored duels that fail after another deck or a changed answer |
| [CardDuelSeries](CardDuelSeries.lean) | Matches of several duels: the end of a match, who begins, changes from a side deck, broken kits, the worth of a plan and the search for one |
| [CardDuelField](CardDuelField.lean) | Win rates, the order of a deck list with a player who takes the first card, one duel of a long trial, facts about one duel, the worth of cards, searches that must find a strong card on ten of ten seed sets, a whole game as one value, its review with good and faulty versions, wins in one turn, texts, broken tables and turns without an end |
| [DeckRun](DeckRun.lean) | Offers, shops, events, rewards and routes. Check too little gold, a last card that stays, deadly events, dead ends, fights without an end and broken tables. The worth of an improvement and of healing |
| [RangeDuel](RangeDuel.lean) | Moves at both ends of the distance, skills during a change of characters, cards with two ends, blocked skills, broken tables, hidden cards and rolls against exact means. Find a loaded die and a wrong hand size |
| [Racing](Racing.lean) | Four vehicles against formulas and smaller steps, slides that pay on a straight, jumps at their limit, racing lines, drivers, faulty shortcuts, repeated races, items, boxes, pads, traps and contacts at the start line, forks for fast vehicles and an open rail |
| [ClockDuel](ClockDuel.lean) | Cancels, levels, new decks, penalties, broken decks, blocked cards, hidden cards, steady attacks, open cards, attacks against exact chances and battles with exchanged sides |
| [Showdown](Showdown.lean) | A mixed solution, limits of learned mixes, bids over two rounds, empty choices, states without a choice and games with exchanged seats |
| [Combat](Combat.lean) | Compare 9,330 attacks against a direct scan and 13,995 cancellation requests against hit prefixes, including ties and repeated targets |
| [CombatFeedback](CombatFeedback.lean) | Reject mismatched slots and check HUD snapshots, stable cue order, delayed audio and 40,000 contacts. Shift simultaneous activations and distinguish their causes |
| [CombatSequence](CombatSequence.lean) | Check shared HUD updates across 125 ordered triples, tied hits, cancellations and 20,000 simultaneous attacks |
| [PredictionBuffer](PredictionBuffer.lean) | Retry after rejection and restore pending inputs to a prediction or journal. Verify signal order after 100,000 extensions at a very large tick |
| [PredictionConfirm](PredictionConfirm.lean) | Boundary pairs for accepted logs, duplicate acknowledgements, a correction before an extension and 100,000 predicted ticks |
| [PredictionExtend](PredictionExtend.lean) | Compare extensions with replay. Check absolute rejection ticks, chained appends, a long prefix and silent alternatives after a burst of signals |
| [PredictionJournal](PredictionJournal.lean) | Check edits, failed extensions and repeated boundaries. Export 100,000 individually confirmed ticks and verify all 200,000 signals in order |
| [PredictionLive](PredictionLive.lean) | Compare full and compact forecasts. Confirm 100,000 ticks one by one and in one batch. Reject edits before and after the window |
| [PredictionRecovery](PredictionRecovery.lean) | Recover lost inputs. Reject stale batches and invalid predictions. Check the signals after a retry |
| [Prediction](Prediction.lean) | Compare corrected state and signals with full replay across all five prefix lengths of four-tick traces and check rejected inputs. Compare all 324 ordered edit pairs per accepted split with a fresh simulation. Apply 100,000 edits in reverse tick order. Check empty, successful and rejected runs at an initial tick above 2^70, including a rejection on the 100,000th input |
| [SlotCraft](SlotCraft.lean) | Reject 6,001 items competing for 6,000 single-item slots. Repacking, backtracking, 32 kinds competing for 31 slots, shared limits, empty bags and large counts. Exhaustive checks cover 35,721 three-slot cases, 900 previews with slot restrictions and 3,125 ingredient shortfall cases |
| [StackBag](StackBag.lean) | Indexed packing and settlement with collisions, zero rows, 100,000 kinds and a late shortfall. Per-kind rounding across 4,096 item kinds, slot allocation across 5,120 bags, repeated costs, excluded items, overfull bags and a trillion-unit stack calculation |
| [StackPickup](StackPickup.lean) | Compare two batch implementations against independent slot allocation in 5,184 cases. Check 100,000 sequential offers and indexed pickups on 100,000 repeated and distinct rows. Reports and packed inventories for 23,520 offers against an independent allocation check, partial stacks, excluded kinds and invalid inventories |
| [Standing](Standing.lean) | Directed relationships, shared histories in both actor orders, equal IDs, independent axes and one report per changed key |
| [StandingIndex](StandingIndex.lean) | Three loaders and their first errors on saves with colliding keys. Check causes per row, sorted rows, starting entries, silent changes, every save point and 20,000 scenes |
| [StepCheck](StepCheck.lean) | Check partial updates, saved branches, invalid prefixes, missing inputs, repeated keys and the first mismatch after a rejection. Check one-time rewards against an initial list and a restored list |
| [StateAudit](StateAudit.lean) | Compare with prefix replay for 6,825 path and limit combinations. Check initial failure, rejection, a reset after failure and failure on input 100,000 |
| [StockAttempt](StockAttempt.lean) | Costs in two resources, refunds, payouts, shortfalls, merged paths and minimum grants. Compare ticket pairs and replay errors. Include 100,000 paid draws and sparse payout tables |
| [Strategy](Strategy.lean) | Pure and mixed equilibria, payoff gaps and observation-dependent choices |
| [PredictionSnapshot](PredictionSnapshot.lean) | Dropped prefixes, stale snapshots, jumps beyond the forecast and rejected suffixes |
| [StreamRecovery](StreamRecovery.lean) | Gap timers, expiry, late retries, stale and future packets, missing snapshots and pending order after reconnect |
| [Workflow](Workflow.lean) | Local state writes, signal translation, a setter that breaks the overwrite law, failed guards and 100,000 effects before a guard |
| [Workshop](Workshop.lean) | Exact times of one dish, orders that expire, burned food, washing, belts, passing over a shelf, falls, wrong data, the upper limit against played rounds, stars, bottlenecks, fixed roles and queues behind an idle partner |
| [BlockWorld](BlockWorld.lean) | Small worlds of blocks: land from a seed, light, falling blocks, fluids, tools, creatures, a computer player, and books that find a lost good. Each check has a case that must fail |
| [Contraption](Contraption.lean) | Machines from parts against known results: a fall, a rolling wheel, a beam, a chain, a rocket, a spring, an orbit, and the laws of momentum and energy |
| [Dominion](Dominion.lean) | Steps, watched cells, supply, fights, towns, treaties, vassals, successions, the fog and the data checks of a strategy game |
| [OnlineWorld](OnlineWorld.lean) | An order book, single ticks of a battle, group battles with known winners, the audits, a world with a few players, the question about a missing role, and dues on bids |

### Space tests

| Test module | Coverage |
|---|---|
| [AreaMap](AreaMap.lean) | Locked, one-way and closing doors, repeated pickups, facts from other maps and declaration mistakes. Compare the trap check with a separate search on all 512 graphs of three rooms. Two of three clues, conclusions in each room and the end of the game |
| [AreaMapRoam](AreaMapRoam.lean) | Thirty free things, a clue that disappears, one-way doors, final facts and goals without an answer. Compare the fast search with the full search on 1,500 random maps |
| [AreaMapHint](AreaMapHint.lean) | Hints with keys, a clue that disappears, reached and lost goals and one-way doors. Follow the hints to the goal on 600 random maps |
| [AreaMapVital](AreaMapVital.lean) | Deadly damage, cures at the maximum and traps from lost health. Compare the results without damage with the plain map on 256 declarations |
| [AreaMapCrew](AreaMapCrew.lean) | Doors that a friend holds open, moves together, players who never move, one-way pits, equal players and mistakes in a map. Prove that one player never gets through |
| [Cells](Cells.lean) | Rocks that close cells, clear lines, lengths of ways, a field without a way, a walker that steps on no rock, and a crowd with firm bodies and bodies that pass. On fields by chance, the fast ways, lines and pushes equal simple versions of the same rules |
| [FlatGround](FlatGround.lean) | Edges, walls and corners: room for a body, lines of sight, steps along a wall, and ways through a gap that is wide or too narrow |
| [Sectors](Sectors.lean) | Openings of 32 and 31 units, steps of 24 and 25, falls, lifts, windows, slanted and shared edges, things near walls, views over a fence and under a lintel, noise through doors and the length of a way |
| [SectorsFight](SectorsFight.lean) | Rooms, bodies, views, noise and ways of the prepared level against known cases. Fights with equal seeds, players of different skill, keys, an exit behind an enemy, items, armor, blasts and a floor that hurts. Barrels as targets, raised and born enemies, return of the dead, rays, saved moments, solid bodies and places near an edge. Several heroes: shared keys, items that stay or return, new lives, shots of friends, frags, own blasts, far starts and the same fight as with one hero. Effects that add, end and pass layers, shields that come back, magazines at their limits, powers with uses and moments, low walls, enemies in cover and quiet guns. The moment for a dash or a cure, blows at the eyes and turns between two heroes |
| [SectorsTeams](SectorsTeams.lean) | Teams in the same engine: shots through friends, damage by distance, hits at the head and from behind, kick, healing, zones, a cart, flags, a ring, help on the floor, calls, charges, hidden heroes, built things and the bag. Each mistake that `Game.issues` finds, whole matches, and views and ways on a large level against the full search |
| [SectorsDecks](SectorsDecks.lean) | Decks and panels in a level: what a body, an eye and a shot meet under, on and over them, ways up over ledges and gaps, and their mistakes |
| [SectorsAir](SectorsAir.lean) | Jumps, double jumps, falls, a jetpack, pushes, shots and grenades with a height, items and zones on upper floors, the way up over crates, and the mistakes in such rules |
| [SectorsTravel](SectorsTravel.lean) | A wagon that friends drive around a wall, the seat at its gun, its damage and its end, the plane and the parachutes, and a team with a plan against one without |
| [SectorsWays](SectorsWays.lean) | Water that slows, hides and catches a hero, currents that carry swimmers and boats, crates that heroes build to get up, screens that give cover, ladders, cables in one or two directions, boats, a gun on a wagon, traps, returns in waves, and a team that waits for friends, goes around and passes by far rivals. Each part against the same match without it, and its mistakes |
| [Tiles](Tiles.lean) | Gates, ledges, ice, belts, links, ways back, sight lines, persons in motion and boulders in small rooms with known answers |
| [Blockout](Blockout.lean) | Distances, angles, jumps, slopes, ice, belts, turning bars, seesaws and crates. Stack boxes, slide them over tiles and drop them on thin sheets and walls. Close walls on crates, lift bodies with fast thin sheets and rest boxes on peaks of land. Drop 80 random pairs of bodies and check the floor and the energy. Check items, keys, armor, breaking solids, warps, shells, flight, animals and invalid levels. Compare rolling with its formula |
| [BlockoutLimits](BlockoutLimits.lean) | Gaps and walls that nobody passes, and the same places with a ferry, a spring, an enemy or an open door. Check regions that are too small, a faster player, hits, warps and walls on open land. Reject sizes, speeds and regions that would make the search endless. Prove that a cliff is closed on foot and that a ledge opens it. Random runs beside springs and moving belts stay within the limits, and a spring above the ground does not speed a player up without end |
| [BlockoutBrawl](BlockoutBrawl.lean) | Edges of each area, pits, narrow gaps, pushes, dashes, waves, traps, curses and phases. Reject enemies without a floor or a way, sudden attacks and starts beside an enemy |
| [Road](Road.lean) | Places on lines and arcs, bank and slope, a closed course with a bridge, reasons why a course does not close, a search for a way out through the rails, the nearest point with a hint, stretches inside a circle against many samples, rounded corners, travel time, solids and faults |
| [Viewpoint](Viewpoint.lean) | Places and sizes in a picture against formulas and the exact lens. Walls, cuts over the line between two speakers, a camera that follows a turn, and the warning before a hidden point |
| [BlockoutCrew](BlockoutCrew.lean) | Heads as steps, a low roof, common pushes below and above the limit, repeated runs against a crate, jumps from a friend in the air, pushes against a wall, powers with reach and memory, a power in a jump, a solid that does not come back into a player, a stopped press above a player, searches with one player less, dead ends, slack and gaps between a map and its level |
| [BlockoutCrewBound](BlockoutCrewBound.lean) | Ledges, gaps, doors, crates, presses and powers on both sides of the bound, the three answers of a verdict and levels without an answer. Compare the bound with random plays and with the search in random rooms, count the runs with stacks, pushed crates and held doors, find the mistake in weaker bounds, and run scripted long jumps and common pushes at the limits |
| [BlockoutPassages](BlockoutPassages.lean) | Jumps through a cloud and a block, a rising cloud, swimming, vines, a search in water and a player without a glider |
| [BlockoutPlan](BlockoutPlan.lean) | One-way and closing doors, overlaps, doors outside a shared wall and wrong targets. Compare the walls with the links by a walk through the house. Windows for sight, and seven faulty windows |
| [BlockoutScout](BlockoutScout.lean) | Walk times around a corner, views with open and shut doors, a window, and things that are too small, covered or out of reach |
| [BlockoutPortals](BlockoutPortals.lean) | Walk, fall and drop a crate through portals in walls, floors and ceilings. Compare the speed with the height of the fall. Open doors with a player or a crate on a plate, and leave a player in the doorway. Check the drag in the air, invalid targets and the answers of the limits |
| [BlockoutPush](BlockoutPush.lean) | Momentum of a player and a crate in one step with contacts at two and three heights, and steady pushes below and above the weight limit for other masses, speeds and grounds |
| [BlockoutRig](BlockoutRig.lean) | Rest, a stack, a fast fall, energy and drift of each joint, stops, friction and a chain with a heavy end. Hang by one and two hands, slip, climb, push, lift, tip and jump up to a limit and past it. Check moving solids, plates, pens, repeated searches, a shaft that holds the body, a ball in a cage with holes and doors, a lost stone and wrong input |
| [BlockoutRounds](BlockoutRounds.lean) | Late starts, vanishing floors, solids that come back after a fall, survival, grabs, team items, ball rounds and hiding places. Compare two arrivals in one step with different speeds and both player numbers. Count the winners of exact ties over 200 seeds, and the wins, pushes, grabs and goals of equal bots. Check chases, windups, dodges, skills, elements, healing, partners and missiles |
| [BlockoutRumble](BlockoutRumble.lean) | Pushes against the estimate, equal and missing daze, sleep, shields, lifts, throws and escapes. Check trains, vanishing floors, storms, wind by mass, weapons, items, teams, a pilot who hides, another order of the places, repeated seeds and problems before a round |
| [BlockoutSkirmish](BlockoutSkirmish.lean) | Thin walls between places, diagonal ways, guns, a charge with its fuse, the alarm for the nearest site, smokes, first contacts, repeated seeds, the search for places and wrong rounds |
| [BlockoutTrek](BlockoutTrek.lean) | Curved ground, holes, climbs until the stamina ends, climbs with pauses, glides, wind, hard landings, swims, journeys, sightlines and guards |
| [BlockoutWorkplace](BlockoutWorkplace.lean) | Reach of a counter, high steps, a counter that moves or pushes a worker, a plank that falls away, a raft, two separate decks and stations without a solid |
| [CameraRepair](CameraRepair.lean) | Minimum hidden panel count and camera travel across 2,304 cases, repeated panels, a clear view with 4,000 panels and large maps |
| [CameraPath](CameraPath.lean) | Check authored camera paths, empty paths, destination mismatches, panel obstructions, inclusive motion limits and a failure after 20,000 valid legs |
| [Space.Hex](Space/Hex.lean) | Check neighbor order, open-grid distances and paths that avoid blocked tiles |
| [Space.RectMapPoint](Space/RectMapPoint.lean) | Map pixels between offset rectangles. Check boundaries, empty targets and changes in resolution |
| [Space.NetworkCost](Space/NetworkCost.lean) | Compare 400 routes with changing loads and 1,600 candidate pairs with fixed costs. Check route splits, blocked moves, wrong endpoints, zero costs, empty routes, stable ties and 50,000-edge routes |
| [Itinerary](Itinerary.lean) | 10,000 successive branches, empty alternatives, wrong joins and missing edges |
| [CameraRoute](CameraRoute.lean) | Camera detours, invalid endpoints, pan and zoom limits, depth cutoffs and zoom grids. Compare shortest paths for all HUD masks on a small screen. Check priority with repeated levels |
| [CameraShake](CameraShake.lean) | Inclusive deadlines, a base obstruction hidden by the opening shake and a failure after `10^12` ticks. Compare 30 HUD placements at fractional zoom against tick enumeration and all eight three-tick setting patterns |
| [CameraShakeOffsets](CameraShakeOffsets.lean) | Inclusive and exclusive time bounds at the first radius excess. Fixed HUD, disabled shake, 120 radius checks, cancellation at expiry, signed sums and a schedule with 100,000 zero holds and 100,000 positive holds |
| [CameraShakeVisibility](CameraShakeVisibility.lean) | Edge contact, fractional coverage, multiple targets and 81 comparisons of the Boolean check with the full report |
| [Crossing](Crossing.lean) | Check 490 splits and 4,096 triggers per mode against time and priority bins. Cover reverse travel, ties, duplicates and strict cutoffs |
| [CrossingGate](CrossingGate.lean) | Check finite gate endpoints, lane misses, reverse crossings and degenerate segments against a parametric intersection calculation |
| [CrossingPath](CrossingPath.lean) | Check 84 combinations of split point, mode and cutoff on one path. Cover waiting on a gate, a detour, invalid times past the cutoff and 10,000 round trips. Check two laps with simultaneous gate and finish events and reject a crossing between ticks |
| [ShakeTransition](ShakeTransition.lean) | Overlaps inside one tick, pan, zoom, cancellation, reversed cuts and changes at the last tick. Compare panels and edges with direct projection |
| [ShakeReview](ShakeReview.lean) | Obstructions unique to either setting, endpoint-only failures, live setting changes, pan and zoom limits and 30 comparisons with separate checks. Compare `checkAllSettings` with all eight toggle patterns in 24 cases. Compare `checkMove` with `review` on 150 schedules and check a move with 5,000 holds |
| [Clearance](Clearance.lean) | Sample grids, first failing pixels, clipped boundaries, empty views and blocker scales. Compare point and region searches with all origins. Include dimensions of 10^40 |
| [Climb](Climb.lean) | Broken maps, bounds against the list of all routes, forks into equal rooms and 60 maps from rules |
| [Envelope](Envelope.lean) | Gaps and walls near the limit of a jump, a start without support, a small search limit, missing gravity, hits in the air and extra distance after a landing. Apply the theorems to all movements |
| [Framing](Framing.lean) | Camera anchors, map edges, screen windows, projection and conflicting subjects. Compare placements with every legal origin and all HUD masks |
| [PlacementGrid](PlacementGrid.lean) | Pipes with ports that must join and a bedroom with a rug, blocked beds, cover, a room that is too small and ways around a wall |
| [Deposits](Deposits.lean) | A desert with wells for 200 seeds, a start in the corner, finds that are too close, outside or empty and a map without room |
| [PixelPath](PixelPath.lean) | Synchronized object paths, 729 three-key routes with parameterized coordinates, invalid time pairs, single keys, reversals, holds and trillion-tick legs |
| [PixelSlide](PixelSlide.lean) | 1,536 paths against per-tick sampling, simultaneous axis changes, stationary endpoints and extreme durations and distances |
| [Interpolation](Interpolation.lean) | Half-open segment boundaries, duplicate bookings and reports with zero, one or 10,000 collisions |
| [InterpolationCamera](InterpolationCamera.lean) | HUD crossings, zoom changes and 363 comparisons of the transition check with endpoint checks and the full report |
| [InterpolationGeometry](InterpolationGeometry.lean) | Edge contact, empty frames, brief overlaps and 5,103 interior samples compared with integer rectangles |
| [InterpolationTimed](InterpolationTimed.lean) | Separate clocks, adjacent windows, large timestamps and 20,625 samples compared with integer rectangles |
| [Dash](Dash.lean) | Last legal placement against 30,720 unit-step simulations, blocked starts, map edges and large distances |
| [DashHeading](DashHeading.lean) | Eight directions, corner rules, shifted bounds, footprint size and blocked starts |
| [Passage](Passage.lean) | Doorway clearance, long moves and four footprints across 512 wall layouts |
| [PhasePlan](PhasePlan.lean) | Door timing, pressure plates and all 512 three-turn layouts of a three-cell corridor |
| [Rotation](Rotation.lean) | Quaternion keys, half turns, composition order and 396 interpolation cases on four vectors |
| [Rows](Rows.lean) | Clear several rows together. Check bounds and repeated positions |
| [UnitDirection](UnitDirection.lean) | Signed irrational cosines, zero vectors, rotation and 2,205 threshold comparisons |
| [Space](Space.lean) | Rectangle pairs against shared pixels, touching edges, grid spacing, boxes, coincident points, zero radius and attachment points |
| [Traffic](Traffic.lean) | Mid-turn crossings, safe detours and 6,561 pairs of linear translations |
| [Zoom](Zoom.lean) | Fractional camera origins, occlusion inside a pixel, scale ties and empty choices. Compare tracking and movement limits with exhaustive search |
| [Defaults](Defaults.lean) | Read actions, rectangles, windows and other records from a list with `[i]!` |
| [Board](Board.lean) | Movement range around a wall and through a swamp, the way back, a one-way tunnel, a changed answer that the certificate rejects, lines, flanks, a hex board, threatened cells, chokepoints and a board from solids |
| [Continent](Continent.lean) | A small island with land, travel, gear, places and quests, the audits, sight, loading and travellers |

### Tactic tests

| Test module | Coverage |
|---|---|
| [BriefAims](BriefAims.lean) | List samples without a basis and reviews without a play entry as unconfirmed. Check assumed and fitted limits, outdated and failed play tests, gaps and rows that a brief hides. Keep AI opinions apart from proofs, samples and play tests. Short labels, and several checks that report together |
| [BriefFlow](BriefFlow.lean) | Skills without a lesson or a test, limits of strain, reward and rest, missing story and art, incomplete beats and hidden gaps. Compare times and strain with measures at the limits |
| [BriefHooks](BriefHooks.lean) | Reasons to go on playing without a sample, a play test or a known name, and repeated ones. The last peak of a flow must be the highest one |
| [BriefWhole](BriefWhole.lean) | Questions without an answer, keys without a rule, fields that nobody meets, numbers without a unit and library rules without a word. Compare the values that a draft shows for a failed sample |
| [BriefTables](BriefTables.lean) | A flow in turns against two games, a beat that no game reaches and the limits of a table |
| [BriefMaps](BriefMaps.lean) | Reject a brief without a map, a missing row, a topic without a sample, an unknown topic and an empty list. Count a failed sample. Accept a list of records with a map in a field, and reject a map four levels deep |
| [BriefMeasure](BriefMeasure.lean) | Parts of a course, a run that all players finish, a gap that nobody crosses and a measure without computer players. Compare patient bots with others at a ferry and at a dead end |
| [PuppetTopics](PuppetTopics.lean) | Different titles in each topic list for flat figures, and a missing link to the figure |
| [RhythmTopics](RhythmTopics.lean) | Different titles in the topic lists for a music game, and a missing link to the chart |
| [PuzzleTopics](PuzzleTopics.lean) | Different titles in the topic lists for a puzzle game, and a missing link to the rules |
| [Checked](Checked.lean) | Invalid declarations, content generation and combined core and spatial simplification rules |
| [Specification](Specification.lean) | Logic simplification rules, composed requirements, empty history samples and coverage proofs |
| [Tactic](Tactic.lean) | Registration of all 31 `game_simps` rules under the full import and a proof that validated footprints share no cells |
| [BriefProbe](BriefProbe.lean) | Samples that read nothing, compare a number with itself or test only their own settings. Check lists, truth values, broken versions and changes without an answer in time or with too much memory. Two actions with the same finger, labels that nobody reads, and quiet reads outside of a changed list. Another definition in the place of one, and two actions with a copied key. A `broken` list of 36 entries, and slow and endless changes while eight other threads work |
| [BriefTrace](BriefTrace.lean) | Detect a changed limit when the label and sample outcome stay the same. Check key types, named roots, local links, scope and budget. Check rows with only selected sources, mixed reports and no reports. Check shared citations, separate rows, skipped reports and empty groups. Match exact source locations across rows and repeated requests. Detect missing and extra citations by row, source and location. Check optional and required pairs, repeated requests, missing first locations and missing companion citations. Count conflict rows once across notes and findings. Check citation errors, unused IDs, row order, blank notes, open questions and disputes within and across sources |
| [Brief](Brief.lean) | Source order, blank or duplicate keys, missing links, failed samples and manual review. Check changed titles, inserted rows and lost or reordered baseline keys. Accept explicit label changes and reject repeated ones |
| [DesignTrace](DesignTrace.lean) | Check constructor positions, duplicate source keys after attaching evidence, repeated roots, scope and budget errors, JSON round trips and indirect dependencies |
| [VerifyRules](VerifyRules.lean) | Check stock limits, failed rules, empty samples and expected rejections. Reject mismatched declaration names and review domains |

### Time tests

| Test module | Coverage |
|---|---|
| [PulseDuration](PulseDuration.lean) | Check elapsed activity across periods, before the first event and when windows overlap |
| [TimeBurst](TimeBurst.lean) | Compare the first qualifying tick with a direct scan in 57,330 cases. Check simultaneous events, the exclusive time limit, zero inputs and logs of 100,000 or more events |
| [TimeStreak](TimeStreak.lean) | Check consecutive successes, interruptions, equal timestamps, zero limits and the time boundary |
| [TimeDistinctBurst](TimeDistinctBurst.lean) | Compare distinct labels with a direct scan in 31,100 fixed-duration and 7,540 variable-duration cases. Compare 37,700 continuous holds with a direct scan. Check adjacent intervals for one label, replacements, nested intervals, gaps, simultaneous events, zero limits and four logs of 100,000 events |
| [Admission](Admission.lean) | Fixed slot limits, finish ties, duplicate requests, repeated selection, index removal, 6,480 exhaustive comparisons and 10,000 staggered windows. Check 100,000 simultaneous requests at zero, exact and excess capacity and with one slot missing. Cover equal and alternating durations, 100,000 nested or overlapping requests, exact slot reuse and 72 comparisons at capacities 32, 33 and 48 |
| [Agenda](Agenda.lean) | Shared appointments, fixed history, directed travel, duplicate IDs and 2,430 comparisons with the nearest legal start |
| [Almanac](Almanac.lean) | A night market with two seasons: season edges, empty calendars, weather without weight, hidden rules, days without a rule, uneven hours, exact chances of streaks, recipes, missed things and a collection with rests |
| [AgendaPlan](AgendaPlan.lean) | Required visits, frozen history, cancellation prices, conflict isolation 100 interleaved bookings and both optimizers against 4,096 enumerated timetables |
| [Allocation](Allocation.lean) | Optimal selections, lower budgets and exact ties across 9,072 exhaustive comparisons |
| [BoundedRateBasic](BoundedRateBasic.lean) | Fractional rates, clipping, initial matches, unreachable thresholds and inclusive deadlines |
| [BoundedRate](BoundedRate.lean) | Recovery, depletion, equal limits, 5,103 interval totals and 5,832 first crossings against per-tick clipping |
| [CadenceTrace](CadenceTrace.lean) | Test adjacent time gaps, both limits and invalid input order |
| [Cadence](Cadence.lean) | Check pulse waits and indices through 10^30. Check claims before and at a reset, repeated claims, clock rollback and skipped periods. Compare 1,680 capped payment queries with a list of due installments. Compare 2,401 track plans, 3,456 playback windows, 1,568 channel allocations and 980 schedules with a shared period |
| [CadenceMix](CadenceMix.lean) | Compare 2,304 schedules with different periods and 384 partial overlaps. Include silent keys, 5,000 keys, 50,000 tracks and 300 billion repeats |
| [CadencePulse](CadencePulse.lean) | Check 4,096 intersections, 50,001 cycles and 50,000 windows. Compare 6,480 active or restart queries, 24,500 deadlines and 12,250 next overlaps |
| [Debounce](Debounce.lean) | Compare 78,432 cases against an independent tick scan. Check hash collisions and 150,000 triggers across 50,000 keys |
| [DebounceBounded](DebounceBounded.lean) | Compare 111,150 variable-gap histories against an unpruned stream. Check exact expiry, error precedence, zero retention and retry after rejection |
| [DebouncePrune](DebouncePrune.lean) | Compare 37,324 histories with and without cleanup. Check expiry at the last input tick, a longer gap after deletion and 100,000 distinct keys |
| [DebounceStream](DebounceStream.lean) | Check 6,220 batches and 29,860 splits, including equal ticks and late events after suppressed triggers |
| [FirstAt](FirstAt.lean) | Earlier matches in either order, ties, absent matches and inclusive versus exclusive bounds |
| [CapacityAuditIndex](CapacityAuditIndex.lean) | Reverse seeks, empty schedules, duplicate tasks, owner isolation, 224 cut comparisons and 3,136 windows against tick enumeration |
| [CapacityAudit](CapacityAudit.lean) | Unsorted bookings, duplicates, owner isolation, idle ticks, expiry and 420 window checks against tick enumeration |
| [Capacity](Capacity.lean) | Peaks at a handoff, window endpoints, repeated bookings, owner isolation, overload runs, load profiles and weighted admission. Compare calendars with half-open windows. Include 100,000 bookings |
| [Channels](Channels.lean) | Minimum channel counts, duplicate bookings, dense overlaps and channel reuse |
| [TimeDateWindow](TimeDateWindow.lean) | Check Gregorian start and stop minutes, invalid dates and empty periods |
| [WindowBefore](WindowBefore.lean) | Compare strict event order with enumeration for 1,296 window pairs. Include ties, adjacent windows and ticks at 2^100 |
| [DayGate](DayGate.lean) | Separate and numeric dates, leap days, midnight, minute limits, signed UTC offsets and year boundaries. Check invalid and skipped dates, clock rollback, duplicate visits and invalid saves |
| [Clocks](Clocks.lean) | Selective pause, loop wraparound, resume, fade samples and marker windows. Compare pause schedules and indexed queries |
| [Ducking](Ducking.lean) | Ducking after voice stealing, fixed attacks, overlapping ramps and release boundaries. Compare least and greatest attenuation with tick scans. Check negative caps, nonpositive thresholds and caption coverage |
| [Fade](Fade.lean) | Matched crossfades, interruption, adjacent windows, zero duration and minimum voice counts. Compare ramps and thresholds with tick samples |
| [GainMix](GainMix.lean) | Interior peaks, silent windows and a trillion-tick fade. Compare the earliest maximum and its value against direct playback snapshots in 2,048 cases across both voice policies. Compare indexed gain with duration totals at all eight ticks per case. Compare the first excess and maximum volume multiplier with per-tick limits in 2,688 cases, including silent intervals and negative budgets. Check 2,048 slider cases by enumerating all settings, plus a trillion-step slider and a peak that moves when music is reduced. Compare feasible ranges and failure witnesses against playback snapshots in 2,048 cases across all subsets of three required sounds. Compare crossing ticks and exact gain with a scan. Apply `total_trace` with classical voice equality. Check exact gain for 100,000 simultaneous voices and silence at the stop tick |
| [LiveMix](LiveMix.lean) | Muted fades, duration limits on empty and interrupted clips, changing limits and earliest tied peaks. Compare peaks and run lengths with all ticks |
| [LoadIndex](LoadIndex.lean) | Peaks, earliest peak ticks, loads and first overloads against tick scans across three versions. Compare full, clipped and rebuilt indices. Check empty horizons and very late reservations |
| [MixBalance](MixBalance.lean) | Gain ratios, missing slider values, interrupted dialogue, duplicate voices and a trillion-tick fade. Compare first deficits and multipliers with all ticks |
| [Playback](Playback.lean) | Chronological playback, adjacent clips and exhaustive subsets on 1,296 schedules |
| [Quota](Quota.lean) | Compare both window strides against direct counting in 20,447 cases and against independent weighted sums in 58,604 cases. Check 100,000 observations with a width of 50,000 |
| [RateTargetBasic](RateTargetBasic.lean) | Rounded delays, nonpositive rates and the deadline equivalence at a fixed rate |
| [RateTarget](RateTarget.lean) | Cumulative targets, a drop after the first crossing, signed rates, fractional thresholds, long waits and 8,748 comparisons with tick sums |
| [Recharge](Recharge.lean) | Duration, demand, first rejections, period limits, costs and capacity. Compare each mode with reference timers and traces of 100,000 requests |
| [Residency](Residency.lean) | Shared memory, reloads, releases, rolling budgets and earliest peaks. Compare assignments, scene splits, budgets and weighted choices with exhaustive scans. Remove each reported conflict item |
| [Routing](Routing.lean) | Route and audit 50,000 adjacent bookings. Compare plans and conflicts with the generic solver in 768 cases. Check 12,288 pin combinations and 12,288 weighted requests. Compare 20,736 stable plans, 4,096 fixed-slot diagnoses and 8,192 repairs. Audit assignment length, eligibility, overlap and movement in 24,576 cases |
| [RoutingPool](RoutingPool.lean) | Check 7,168 shared pools and 4,399 numbered assignments. Compare shortages, earliest peaks and minimum slot counts with uncapped searches and direct occupancy counts |
| [RoutingAudit](RoutingAudit.lean) | Reject an ineligible assignment in a 100,000-row proposal. Check asymmetric compatibility, touching endpoints and early rejection of 50,000 overlapping bookings without importing search or UI layout |
| [RoutingIndexed](RoutingIndexed.lean) | Compare the moves in 7,168 reports with a scan of all pairs under forced hash collisions. Check 50,000 entries with distinct keys, a constant channel, one final change or alternating channels |
| [RunComparison](RunComparison.lean) | Compare merged coverage and first differences against tick enumeration for 14,641 schedule pairs. Check handoffs, an exclusive stop, a distant change and 100,000 matching runs before a difference |
| [RunDifference](RunDifference.lean) | Check clipping and subtraction on 14,641 pairs against intersection and tick enumeration. Test touching endpoints, reversed operands, empty inputs and a gap ending at tick 10^40 |
| [RunIndex](RunIndex.lean) | Compare point and interval queries on 64 schedules and 24,576 indexed subtractions against list operations. Check exclusive stops, merged handoffs and 2,000 seeks in 100,000 runs |
| [RunScans](RunScans.lean) | Check gaps and intersections on unordered, overlapping and empty inputs. Compare every output interval for 100,000 alternating pairs |
| [Runs](Runs.lean) | Active items, gaps, longest runs, interruptions and earliest starts with overlapping, adjacent and sparse windows. Compare timelines, durations and intersections with single ticks. Include 100,000 windows |
| [SegmentAt](SegmentAt.lean) | Compare 1,365 schedules with per-tick expansion. Check repeated names, zero durations, ticks at 10^50 and 100,000 segments |
| [Segments](Segments.lean) | Boundary tables, playback through scene transitions, invalid start indices, local windows, offsets and exit rules. Include 100,000 segments with a late failure |
| [Settings](Settings.lean) | Cursor advances, latest assignments, resets, muted slider changes, ties, sparse changes and owner-specific selection. Compare compaction, first differences and clipped intervals with replay at each tick. Include 100,000 writes |
| [SettingSamples](SettingSamples.lean) | Repeated and reversed queries, simultaneous writes at zero and later ticks, and 100,000 ticks of sampling, comparison and combination |
| [SettingsBookings](SettingsBookings.lean) | Reuse one setting index, preserve duplicate bookings and check all fragments of a long hold. Prove that two filtered batches agree with one combined plan |
| [SettingsCursor](SettingsCursor.lean) | Initial values, tick-zero ties, empty queues, 50,000 repeated or earlier requests and 100,000 writes in consecutive batches without a search index |
| [SettingsWindows](SettingsWindows.lean) | Compare both failure searches with tick enumeration on 2,401 two-write alarm histories. Check repeated values, simultaneous writes, clipped spans and out-of-window reports. Scan 100,000 writes for 50,000 separate runs, a missing alarm and a minimum at the last part |
| [SnapshotLog](SnapshotLog.lean) | Exclusive endpoints, batch updates, indexed forks before the first timestamp, same-tick replacement, nested branches, rewinds and 208 cut and query pairs |
| [SnapshotLogBasic](SnapshotLogBasic.lean) | Empty batches, rejected rewinds, same-tick updates, inclusive cuts and restoration from newest-first entries |
| [TickGrid](TickGrid.lean) | Check exact conversion of 100,000 events, ties, descending times and invalid frame endpoints. Compare minimum rates against a search over rates 1 through 12 for 1,029 inputs and test limits 0 through 13 on each. Check limits below, at and above the shared audio and video rate of 240,000 ticks per second |
| [TimedModifierValue](TimedModifierValue.lean) | Clipped bookings, duplicates, reversed endpoint order, singleton ranges and both window boundaries |
| [TimedModifier](TimedModifier.lean) | Failure deadlines, expiry, replacement, independent limits, slot reuse, uptime and rate totals. Compare source lookups, first rejections, peaks and stack limits with replay. Include 5,000 staggered effects |
| [TimeOrderIndex](TimeOrderIndex.lean) | Empty schedules, ties, initial advances and 10,000 seeks through 100,000 records. Compare cursors on all small schedules |
| [Wave](Wave.lean) | Check simultaneous groups, empty groups and an event at index 10^20 |
| [TimeTrial](TimeTrial.lean) | Compare elapsed and final totals across 100,000 splits. Missed gates, repeated checkpoints, ties, independent lap and total records, earliest finishes and all nine resume points in 6,561 eight-crossing logs |
| [TimeTrialStep](TimeTrialStep.lean) | Check exact finish fractions, 22 frame splits, tied crossings across laps, empty frames, invalid offsets and clock freezing at the finish |
| [TrackPeakPhases](TrackPeakPhases.lean) | Shared timing conversion, duplicate keys, bus selection, silent tracks and threshold shortcuts with 2,000,000,016 starts per common period |
| [Transition](Transition.lean) | Exclusive overload stops, coincident events, reversed bounds, first failed cuts, delay tolerance and longest passing windows across every eight-tick pattern. Beat alignment against 256 cycle pairs over seven search ranges and 4,032 preparation plans against exhaustive enumeration. Minimum waits and five waiting limits across 1,024 variable-duration cases. Storage and waiting constraints in 4,096 exhaustive comparisons. Shared memory across three phases against direct simulation in 3,840 cases and minimum budgets in 768 cases. Fixed plans at timing and memory limits. Earliest overloads and peak ticks against direct simulation across allowed durations. Custom key rules, idle ticks, ties and duplicate keys |
| [TrialClock](TrialClock.lean) | Overlapping pauses, rewinds, resumed runs, a trillion-tick pause and tick counting across 16,384 logs and pause schedules. Check restoration at 2,304 save points, 9,216 single-field edits and changed splits with an unchanged total |
| [UnitClock](UnitClock.lean) | Tagged video and audio positions, fractional offsets, off-grid cues and distance from elapsed frames |
| [UnitPlayback](UnitPlayback.lean) | Equal timestamps, reverse order, first off-grid index, fractional positions, rejected unit mixups, playback endpoints and matching displacements across clocks |
| [VoiceConflict](VoiceConflict.lean) | Compare feasibility, prefix conflicts, single deletions and minimum revisions with direct search. Compare repairs that keep required limits with all candidates. Check failures at the last of many scenes |
| [VoiceLimits](VoiceLimits.lean) | Compare shared limits, first passing size and safe sizes with direct scans across 3,844 pairs of checks. Test 510 duration predicates through peak demand and beyond |
| [VoicePlan](VoicePlan.lean) | Score 100,000 simultaneous missed bookings and check late rejection after 100,000 silent scenarios. Priority selection across scenes, impossible minimums, zero frequency and 400 combinations of requirements and frequencies in both scene orders |
| [VoiceValidation](VoiceValidation.lean) | Check accounting and the first policy mismatch against occurrence counts for 4,096 frame pairs. Cover missing, extra and reordered ticks, repeated clips, edited tasks and windows, expiration and rejected voices |
| [VoiceCapacity](VoiceCapacity.lean) | Compare intersections and minimum passing sizes with enumeration across 110,592 triples and verdict tables. Cover errors, conflicting scene IDs, ties, empty inputs and bounds of 10^80 |
| [VoiceInference](VoiceInference.lean) | Compare inferred capacity sets with 73,728 direct checks across 4,096 recordings, three policies and six capacities. Cover empty buses, total rejection, protected voices and impossible recordings |
| [GroupedLimits](GroupedLimits.lean) | Compare duration checks and capacity searches with playback snapshots at six sizes across 5,832 cases. Check impossible minimums and a schedule that passes with one slot and fails with two. Compare complete traces at seven sizes under two scoring rules, including equal durations with different loss orders |
| [GroupedVoices](GroupedVoices.lean) | Compare survivors and loss order against a stable score sort in 9,216 cases with four simultaneous starts. Check protected voices, zero limits, group losses with room on the bus, expiration and playback durations |
| [VoiceStealing](VoiceStealing.lean) | Protected dialogue, expiration, no resumption and an empty bus. Compare survivors and loss order with stable sorting in 1,458 simultaneous arrival and capacity cases. Compare durations with six playback snapshots across 2,916 schedules and limits. Compare minimum capacity with direct playback checks for 5,832 schedules and requirement sets. Check impossible minimums, intentional cuts, lingering rows and same-tick replacements. Prove the first missing caption tick and full coverage after correction on a six-booking trace. Check the explicit argument order of `durations_full` |
| [Voices](Voices.lean) | Reordered recordings, priority mismatches, prepared requests, repeated clips, first loss and peak demand. Compare weighted priority and minimum playback with each tick. Compare voices by task, index and slot |
| [WeightedAdmission](WeightedAdmission.lean) | Weighted channel pools, signed scores, duplicate windows and adjacent bursts. Compare scores with all selections, one channel and unit scores |
| [WindowPeak](WindowPeak.lean) | Compare peak and excess ticks with a direct scan for all 1,024 ten-bit patterns. Check a single tick, an empty update, a tied incumbent and a ramp up to an exclusive stop of 10^50 |

### Verification tests

| Test module | Coverage |
|---|---|
| [BalanceEdge](BalanceEdge.lean) | Players and kits with overtakes of one and two places, ties, results of zero, and the shares of skill, kit and both |
| [BalanceField](BalanceField.lean) | Pairs, ties, labels that never meet, shared first places and shares with too few rounds |
| [BalanceLab](BalanceLab.lean) | Independent dice for neighboring seeds, targets with too few runs, useless choices, offers without worth, good sets, levers, a search, money trouble, saved results and parallel seeds. Compare each number of workers with one thread |
| [BalanceLuck](BalanceLuck.lean) | Series against exact fractions, ties in a course, draws, empty lists, and a fair and a faulty coin on 20 seed sets each |
| [Campaign](Campaign.lean) | Lives that run out, stars and gates, costs above the coins, players who stop, walls and recorded games |
| [Roster](Roster.lean) | A rowing club with tired rowers, prices, a stolen crew, too little money, the last allowed loss and the books of money and people |
| [Career](Career.lean) | Prices, needs in a circle, saved coins, runs without a purchase, careers of different lengths and stretches without progress |
| [BalanceAudit](BalanceAudit.lean) | Matchups at the limits, builds with few games, slow growth that adds up, upgrades with little worth, upgrades without a use, goals that nobody reaches, luck, Gini numbers against all pairs and trade between players |
| [BalanceClaim](BalanceClaim.lean) | Claims that end early against complete runs: limits with one end and two ends, draws, blocks and workers of different numbers, matches that nobody may start, a last match that decides, points above the promised limit, and means of several samples |
| [BalanceStored](BalanceStored.lean) | Clear verdicts about shares, means and leads: lucky small samples that must fail, the share of wrong answers of a fair coin, missing games, and stored trials that a changed mark, rule or count makes old |
| [BalanceMatch](BalanceMatch.lean) | Seeds in their order, more tasks than work, own copies of the data, orders by chance, shares, draws, a count that stops early, empty lists, both seats of a pair and separate seeds for each pair of a table |
| [BalancePlayers](BalancePlayers.lean) | Ties, mistakes, weights, unsteady aim, reaction delay in both forms, both sides at once, a limit that stops games, look ahead with an exact answer and from both seats, one plan against the plan itself, a hidden order of prizes, simple ideas that do and do not win, and the same plays as `ClockDuel` |
| [BalanceChoice](BalanceChoice.lean) | A safe and a risky way with a known answer, ways that nobody takes, a pot that can be lost, close and slow defeats, endless streaks, neglected uses of one supply, false dangers and rules that touch no other rule |
| [PartyGame](PartyGame.lean) | Two games for three seats without an engine: a sealed bid in which all seats act together, and stones that the seats take in turn. Ties, limits, late players, shares of wins and the same game for two |
| [BalanceStages](BalanceStages.lean) | Shares at a limit, stages with few arrivals, empty lists and choices for one plan or for all plans |
| [BalanceMetagame](BalanceMetagame.lean) | Cycles, shares of an equilibrium with a ring and with one ruler, empty fields, and limits for turns with several resources |
| [Levels](Levels.lean) | New things and late answers, rates at the ends of a target, rests, luck of equal and clear results, and limits against single games |
| [Plans](Plans.lean) | A search with a known answer, with none and with a dead end, build orders with a length and an order, flat ground, an early stop, and searches without power |
| [BalanceTimed](BalanceTimed.lean) | Prices at the last minute, visitors without an income, rewards for money only, and exact chances around the sure draw |
| [TurnPlay](TurnPlay.lean) | Limits of a turn, cards that return themselves, pairs that feed each other and a proof for every order |
| [StorySession](StorySession.lean) | Replay quest branches with knowledge checks, restore saves and reject repeated rewards |
| [ActivationBudget](ActivationBudget.lean) | Opening failures, exact limits, missing actions and 30 comparisons with shortest distances |
| [Activation](Activation.lean) | Conditional replies, missing keys, focus restoration, shortcuts and shortest action sequences. Check swapped actions, missing and reordered cues, wrong states and unexpected focus |
| [Ambiguity](Ambiguity.lean) | Shortest ambiguous recordings under three observation formats across 625 systems |
| [AssignmentChoices](AssignmentChoices.lean) | Count and eligibility errors on items that are functions. Compare first and full collision reports for all small tables. Stop early on 100,000 repeated items |
| [AssignmentComponents](AssignmentComponents.lean) | Empty rows, interleaved groups, indirect conflicts and 1,536 comparisons with asymmetric compatibility tables |
| [AssignmentConstraints](AssignmentConstraints.lean) | Fixed assignments with missing, extra or incompatible choices, conflicts in later rows, repeated restrictions and empty rows. Prove that a filter or a discarded conflict report preserves the result of the solver |
| [AssignmentDeletion](AssignmentDeletion.lean) | Compare exact repair indices with all 16 deletion masks for 3,645 combinations of rows, locks, costs and budgets. Delete 19,999 positions in reverse order. Check duplicate and unknown indices |
| [AssignmentPrefix](AssignmentPrefix.lean) | Compare conflicts and repairs with direct budget checks on all 243 five-row lists of costs from zero to two at 11 budgets. Check zero costs, repeated rows and independent failures. Prove the repair criterion for every list of natural costs and every budget |
| [AssignmentCosts](AssignmentCosts.lean) | Compare costs and lower bounds for 100,000 rows, count penalties and flexible limits. Inclusive count and budget boundaries, free violations, positive penalties and count bounds that allow incompatible rules |
| [AttemptPatch](AttemptPatch.lean) | Compare the shortest change depth and exact exposure with all tickets. Compare seeded replays with resumed ones. Check altered saves, zero-weight branches and a bad first or last ticket among 100,000 |
| [AttemptPatchSearch](AttemptPatchSearch.lean) | Check stopped and invalid logs, the first changed offer and exact exposure. Prove one more ticket cannot repair an invalid prefix. Check early stops and exposure of 4/9 with a draw limit of 10^20 |
| [CountAudit](CountAudit.lean) | Compare count audits, compatibility and representatives with all choices for small relations. Check pruning, empty rows, duplicate candidates, contradictory quotas and count profiles on 60 rows |
| [Balance](Balance.lean) | First successful trace and result, ties between setups, liquidity across 100,002 settlements, dominance and growth |
| [BalanceDial](BalanceDial.lean) | A best amount at an end, inside the range, at both ends and nowhere, with exact and noisy results. Measure false answers without a real best amount and find a real one on 20 of 20 seed sets |
| [Branch](Branch.lean) | Decision priority, multiple blockers, shortest triggers and peak scores. Compare paths with replay and all small graphs |
| [BudgetIndex](BudgetIndex.lean) | Input priority, stable ties, empty lists, large budgets, 26,244 comparisons with linear selection and 8,192 indexed choices |
| [CostRoute](CostRoute.lean) | Weighted routes, price certificates, zero-cost cycles, deadlines and cutoffs. Compare least costs and route frontiers with fixed and state-dependent choices. Check missing rows, invalid certificates and stale queue entries |
| [Cover](Cover.lean) | Row order, zero dimensions, grid bounds, rotated pieces, duplicate cells, illegal placements and incomplete boards. Compare 648 proposed layouts with cell counts. Check saved free cells in a different order and reject duplicate entries. Compare packing and required-cell conflicts with direct enumeration in 32,768 cases and revalidate each returned layout. Place 30 items. Reject 31 items sharing 30 reachable cells on a 31-cell board. Check shared coverage of required cells, a shortage hidden by two extra cells, a piece spanning two regions and combined demand from overlapping domino regions. Isolate competing copies and crossing strips. Exclude invalid footprints from candidate cells. Distinguish incompatible occupancy requirements from failures with every cell optional |
| [Cues](Cues.lean) | Trigger IDs across chunks, overlapping windows, repeated sounds, signal mismatches, clock rollback, shortest missing responses and 50,000 diagnostics |
| [CueWindow](CueWindow.lean) | First failures, closing rules, paused inputs, input budgets, time ties, pause caps and repeatable stalls. Compare single-pass timing with full and split reports. Check late, duplicate and expired IDs and closed traces |
| [Outcome](Outcome.lean) | Distinguish search limits, failures and exclusions for routes, traps, repairs, saves and strategy allocations |
| [DesignDiff](DesignDiff.lean) | Duplicate and missing keys, reordering, blank or changed revisions, units, reviews without a version and ordered input changes. Include a long chain and 50,000 dependents |
| [DialogueKnowledge](DialogueKnowledge.lean) | Unknown facts, cutoff, a 10,000-step path through rejoining branches and duplicate keys in menus with over 10,000 distinct alternatives. The good and the bad branch of a contextual script, and why a constant memory misses the fault |
| [DialogueStory](DialogueStory.lean) | All ways through a small script, limits, loops, blocked menus, 2^100 ways without a list, idle choices, and random plays against the exact chance |
| [Dialogue](Dialogue.lean) | State-dependent endings, conditional dialogue, repeated visits, hidden replies, rollback and missing menu inputs |
| [DialogueEndings](DialogueEndings.lean) | Ending reachability, optional cycles, 4,096 single-ending graphs and 256 graphs with two endings. Check complete and incomplete lists, duplicate IDs, state-dependent endings, invalid examples, missing actions and depth limits |
| [DialogueReward](DialogueReward.lean) | Opening and step diagnostics, rejected inputs, capped counts, missing and repeated grants, rollback and menu errors. Compare shortest fault depths across branching scripts |
| [DialogueText](DialogueText.lean) | Hidden labels, locale priority, conflicting reply pairs, missing translations, substituted variables and display limits on revisits |
| [Disclosure](Disclosure.lean) | Early cues, remembered disclosures, skipped and repeated checkpoints, empty inputs and 4,096 binary policy and output combinations. Check distinct secrets and compare 2,560 clue thresholds with direct prefix scans. Check temporary probability spikes and 160 posterior distributions and single-event queries against ticket counts. Compare grouped and individual route checks for 768 clue and limit combinations |
| [Economy](Economy.lean) | Receipts, spending, settlement order, exact reserves, unlock fees and maximum balances. Compare cash audits with two states and include a statement of 100,001 entries |
| [Evaluation](Evaluation.lean) | Design ratings, hidden answers, task identity, invisible fields and report JSON |
| [VerificationBoundaries](VerificationBoundaries.lean) | Check range intersections, finite searches, relocation diagnostics and replay limits |
| [EvaluationBrief](EvaluationBrief.lean) | Stable keys, local checks, music direction, repeated reviews and questions about weak limits with decoys, and stored or outdated opinions |
| [EvaluationJson](EvaluationJson.lean) | Request and response schemas, decoding and invalid fields |
| [EvaluationPolicy](EvaluationPolicy.lean) | Quorums, abstentions, conflicts, duplicate votes, indexed results and agreement counts |
| [Generation](Generation.lean) | Softlocks, duplicate rows and messages, zero weights, reused screens and 765 comparisons with explicit ticket pairs. Screen 100,000 zero-weight rows and audit repeated positive rows |
| [InputParity](InputParity.lean) | Compare pointer and key inputs for the same action. Check errors, focus recovery, modal exclusions, intercepted clicks, wrong widgets, misses and invalid focus. Compare mixed searches with every pixel and first diagnostics with full scans |
| [Inquiry](Inquiry.lean) | Adaptive follow-ups, repeated and unavailable questions, missing branches, shared secrets and multiway replies. Check first failures, duplicate replies and 800 traces against explicit path and spending calculations. Audit returned trees and check minimum depth and ambiguity witnesses on all 4,096 binary reply tables for three questions and four guests. Test 32 guests with indistinguishable replies or a 31-question worst case. Check lower bounds with shared secrets and free questions. Compare 512 price tables and test free clues, branch costs, exact budgets and a trillion-unit price |
| [Evidence](Evidence.lean) | Mesh and image reports across mounts, error priority and repeated messages. Compare missing, stale, duplicate and failed measurements with all short histories. Include 60,000 rows with colliding keys |
| [Inspection](Inspection.lean) | Check the 24-bit RGB histogram limit, 100,000 mesh parts, skeletons and keyframes. Accept equal timestamps at the deadline and reject a reversal at the final key. Find the nearest tick across marker types and grids. Distinguish an empty clip, one impossible lag and two disjoint ranges. Check tie order and give invalid sources priority |
| [LedgerIndexed](LedgerIndexed.lean) | Check 49 pairs of item lists, shortage priority and extra stock. Compare the inventory check with 3,136 independent calculations, force hash collisions and check 30,000 distinct keys and 50,000 repeated items |
| [Ledger](Ledger.lean) | First shortfalls, item counts, ordered grants and costs, rejected actions, transfers and self-transfers. Compare routes and signed balances. Include 100,000 exchanges |
| [Lifecycle](Lifecycle.lean) | Material paths, missing cues, command mismatches, duplicate tracks, shadowed transitions, multi-turn replay, overloads at one state and peak snapshots. Compare direct and indexed checks |
| [LinearTime](LinearTime.lean) | Check the exact budget for a 100,000-state model with implicit loops. Fairness, rank certificates, budgets, all three-state graphs and replay against CTL at every loop position |
| [LoopRecording](LoopRecording.lean) | Check empty, unlisted and rejected inputs, a valid run that ends in a different state, and a signal during setup or repetition. Prove repetition and cap violations without a state hash |
| [LoopRoute](LoopRoute.lean) | Compare recorded runs and loops with replay over all tables with two states and two inputs. Check repeatable loops, longest runs, input caps and cycles beside infinite branches |
| [Markov](Markov.lean) | Competing outcomes, capped means, zero-weight exits, deadlines, conditional times, traps and periodic chains. Compare reordered and duplicate states |
| [MarkovPower](MarkovPower.lean) | Alternation and mixing over 10^12 steps, inclusive absorption, missing cache entries and repeated queries |
| [Matching](Matching.lean) | Checks supplied assignments and capacity witnesses against 41,472 direct calculations. Checks count feasibility against enumeration and owner order against unrestricted pair search in 2,304 cases. Checks feasibility, minimum costs and tie order with and without prefix bounds in 36,864 cases. Checks assignments, shortages and overloads across 100,000 bins, repeated exchanges with duplicate choices and 50,000 items per bin |
| [Migration](Migration.lean) | Save conversion, dropped progress, event ordering, chained upgrades and 6,561 pairs of game versions |
| [Modal](Modal.lean) | Opposite keys, changed layouts, blocked moves, entry and exit routes and nesting. Find shortest overflows and loops that grow or clear the stack |
| [Menu](Menu.lean) | Compare menu audits with unrestricted replay on all 81 two-state, two-input partial systems and 16 menus each. Compare 5,184 indexed reports with four cache selections. Check duplicate handling and the first mismatch at four and five combined entries. Cover a 1,024-action menu, hash collisions, initial omissions, rejected buttons, last-step signals, cutoffs, candidate order, incomplete lists and model certificates |
| [Model](Model.lean) | CTL against forward expansion on 512 graphs, repeating traces, action subsets, rejected inputs, progress ranks and safety certificates |
| [VariantBudget](VariantBudget.lean) | Compare 1,024 pricing and budget combinations with both opening choices. Check terminal restrictions, positive and zero-cost loops, rental bounds, a trillion-unit cap and replay charges. Check binary search boundaries on all 256 eight-bit patterns |
| [VariantCost](VariantCost.lean) | Compare 1,536 transition and endpoint combinations with direct enumeration. Check initial charges, blocked choices, ties, rejected input and a 1,000-action recording |
| [VariantStrategy](VariantStrategy.lean) | Branches that require foresight, restricted catalogs and cutoffs. Compare 256 transition relations with exhaustive reply tables on a looping game |
| [VariantPlan](VariantPlan.lean) | Pairwise-compatible palettes with no common theme, explicit changes, rejected input and revisited states. Compare all 512 directed relations on three variants with exhaustive four-state sequences |
| [MountAppearance](MountAppearance.lean) | Missing attachments, first-match lookup, changing visual rules, late failures, tied shortest routes and depth cutoffs |
| [Mounts](Mounts.lean) | Compare list and indexed audits in 180 cases. Check 216 tint and slot combinations, 375 ordered requirements, a failure after 100,000 passing checks and lookup across 20,000 slots |
| [MountLedgers](MountLedgers.lean) | Compare resolved paths across 576 graphs. Check shared placements, pooled and per-owner inventories, 4,094 paths through shared parts and transfers between hands |
| [MountWaivers](MountWaivers.lean) | Shared exceptions across explicit and reachable states, summary comparisons, a blocked review, limited input coverage and shortest audit differences |
| [ButtonChanges](ButtonChanges.lean) | Retry overlapping edits with duplicate buttons. Compare five batch histories with sequential edits under hash collisions and check 1,024 lookups after 20,000 batches on three screens |
| [Navigation](Navigation.lean) | Capacity checks, shortest and return routes, blocked edges, stranded states, escape repairs and signal selection. See [navigation coverage](#navigation-coverage) |
| [Observation](Observation.lean) | Compare paths, first differences, reconstruction and alternative routes for pairs of small games. Check cutoffs, missing cues, button availability and diagnostics after acceptance or rejection |
| [Production](Production.lean) | Settlement, reserves, credits, shared tools and setup recipes. Compare recipes, grants, budgets and price tables with exact search. Include 100,000 steps |
| [Recovery](Recovery.lean) | Shortest escapes, worst returns, escape keys and traps on all small graphs with several goal sets and rules. Check conditional distances, repeated events, modal controllers and incomplete searches |
| [Relocation](Relocation.lean) | First failures in edit sequences, snapshot mismatches, joins, departures, grants and nested moves. Check missing parents, occupied slots, recursive moves and lost contents |
| [Repair](Repair.lean) | Check 100,000 forced misses and 100,000 conflicting row preferences at and just below the minimum budget. Required and weighted requests, 1,280 exhaustive comparisons at four budgets each, 512 repeated preferences against one conflicting request and 10,000 compatible preferences |
| [ReachabilityResume](ReachabilityResume.lean) | Compare split budgets with a list queue on 512 graphs, resume a 100,000-step chain and drain 100,000 pending states |
| [ReplayAudit](ReplayAudit.lean) | Diagnostics for all replay outcomes, keyed comparisons, ordered batches, duplicate matches and first stops. Find shortest changes, regressions and combined failures. Include 100,000 records with hash collisions |
| [Save](Save.lean) | Compare completion, rejection and the first failed restoration with replay of each prefix. Check single corrections, repeated reloads, delayed rewards, save conversion and state collisions. Include 100,000 commands |
| [SaveBatch](SaveBatch.lean) | Compare 2,801 batches with an indexed reference. Check 100,000 successes, a late failure and 100,000 errors |
| [SaveUpgradeSearch](SaveUpgradeSearch.lean) | Check both input menus, disabled checkpoints, depth zero, cutoff and coverage assumptions for unreachable results |
| [SaveChain](SaveChain.lean) | Compare direct and staged upgrades with faithful, partial and lossy intermediate formats. Check ordered expansion of inputs and signals across two updates |
| [SaveConversion](SaveConversion.lean) | Check all five conversion failures, legacy data, unreadable target records and function-valued states and encodings |
| [SaveRecovery](SaveRecovery.lean) | Distinguish missing records, version errors, checksum failures, invalid payloads and rollback across slots. Prove that rollback survives restart until the next durable write at that key |
| [SaveWrite](SaveWrite.lean) | Compare immediate and restarted reads for all write outcomes |
| [SaveSlots](SaveSlots.lean) | Select visible saves across ties, empty slots, failed writes and restarts. Consume a suspend record once and check both copies after restart. Skip rejected saves and check the result when all fail. Compare indexed and ordinary saves across 22,621 histories. Check colliding keys, repeated restarts and 100,000 individual writes |
| [SaveStorage](SaveStorage.lean) | Reject a record of another owner before and after a restart. Compare session reads and restarts after durable writes, temporary saves and failures. Check imports with a rejected conversion, a hidden record and an occupied target |
| [SaveUpgrade](SaveUpgrade.lean) | Locate a failed checkpoint by shortest path and replay. Compare 373,248 combinations of encoders, partial decoders, loaders and progress rules. Prove continuation replay for the example |
| [SaveCheckpoints](SaveCheckpoints.lean) | Compare checkpoint failures with prefix replay on 5,461 paths. Cover disabled saves, initial failures, rejection and the difference between probing and resuming |
| [SaveCommands](SaveCommands.lean) | Prove badge ownership after arbitrary accepted inputs and lossy reloads. Exhibit an unearned badge after a faulty restore |
| [SaveEnvelope](SaveEnvelope.lean) | Compare 7,392 combinations of format version, payload schema, room count and checksum with the expected failure order. Include a checksum collision and a payload without decidable equality |
| [SaveRestore](SaveRestore.lean) | Check unreadable data, changed progress and discarded state. Prove progress recovery for a function-valued state |
| [SaveLoss](SaveLoss.lean) | Checkpoint diagnostics against direct replay on 4,096 partial transition tables with two decoders. Empty paths, disabled saves, menu order and depth limits |
| [SelectionImplication](SelectionImplication.lean) | Compare count implications in both directions with every selection in 147,456 two-row and 409,600 three-row cases |
| [SelectionShared](SelectionShared.lean) | Check 6,561 first-minimum tables, resource bounds and forced keys across 64 rows |
| [SignalRoute](SignalRoute.lean) | Event projections, exact sequences, longest prefixes, final state failures and 1,555 input sequences through depth four |
| [SoftlockInputs](SoftlockInputs.lean) | Compare shortest trap recordings with replay for all small tables, also with a hidden input. Check duplicate choices, signal order, impossible steps and a path of 100,000 steps |
| [StateSet](StateSet.lean) | Compare reachable sets, shortest paths, completeness and distance tables for all partial tables with three states. Check failure diagnostics and a long chain |
| [TableAudit](TableAudit.lean) | Missing, extra, duplicate and changed rows, colliding keys and repeated reference IDs. Restore a table from reordered relationship saves |
| [Temporal](Temporal.lean) | Deadlines, pending responses, dead ends and optional loops |
| [TraceFrontier](TraceFrontier.lean) | Compare 30 ordered trace lists with direct replay, including repeated inputs and rejected choices. Check immediate rejection at depth 100,000 and a 100,000-step history with 200,000 signals |
| [Witness](Witness.lean) | Goal and trap distances for all 512 three-state graphs, eight goal sets and three starts. Ties, invalid witnesses and goal avoidance |
| [OrbitRepeat](OrbitRepeat.lean) | Agreement with `Orbit.scan` on 196 shapes of a tail and a ring, a limit that is too low and a game that stops |
| [BalanceStrong](BalanceStrong.lean) | Strong computer players on games with a known answer: Nim, tic-tac-toe, a throw of three seats, a bet with three cards. The ladder of effort, tuned players and the search for a weak spot |

## Axiom checks

[Axioms](Axioms.lean) checks the direct and transitive assumptions of each compiled library declaration, including private helpers. It uses the defining module to identify library code, regardless of namespace.

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Extra assumptions such as `sorryAx` and axioms from `native_decide` fail the check. Test proofs and manual examples fall outside its scope. The [optional proof project](../docs/Modules.md#verify-real-bounds) checks its own declarations against the same list.

## Logic coverage

[Logic](Logic.lean) compares two-key selection with direct lookup and stable sorting on 1,365 lists. Vote tests cover duplicate choices, ineligible votes, ties and minimum counts. Weighted votes include repeated entries, zero weights and large totals. Proofs check equal totals for tied winners and agreement with ordinary votes when each weight is one. Threshold tests cover 256 pairs of revised tables with gaps and overlaps, 1,875 lookups, repeated thresholds and an unbounded final row.

For 4,096 small tables with colliding keys, the tests check these operations.

- **Fit ranges.** Compare legal intersections, nearest values, conflicting pairs and the first infeasible prefix. Include duplicate row names.
- **Repair conflicts.** Try each single deletion. Compare the minimum number of removals with all 16 assignments. Delete the selected rows together and verify every retained restriction.
- **Fit preferences.** Compare required conflicts and optional scores with the same 16 assignments. Check the least value at each key across tied optima, reversed inputs, unit weights and zero weights. Compare prepared and direct fits.

Larger cases cover 100,000 threshold entries, a conflict on the last of 100,000 rows and a restriction that changes the available repairs on row 50,003. Other checks cover 100,000 rows for one key, 20,000 rows across 10,000 keys and a batch of 10,004 lookups with repeated and missing keys.

Weighted cases include separate output types, a required bound of `10^80`, large weights and keys with only required rows. With two conflicting keys and 100,000 optional rows, `firstConflict?` reports the key that fails first. `fitWeighted` reports the first conflicting key in input order and preserves the first row among tied bounds. One prepared table serves 10,000 single-key scenarios and one scenario covering all 10,000 keys.

## Navigation coverage

[Navigation](Navigation.lean) enumerates walks on all 512 directed graphs with three nodes, including self-loops. Walks may revisit nodes. The tests use each starting node and search limits from 0 through 3.

- **Reachability.** Compare 4,096 reverse searches, 18,432 distance queries, 6,144 lists of missed targets and 6,144 signal selections with walk enumeration. Check `progressTo` errors, unreachable and stranded states, and shortest trap traces for 4,608 graph, start and goal combinations. Expect `.unreachable` when no walk leads to a trap.
- **Routes.** Compare 6,144 nonempty return searches with an enumeration of positive-length walks. Compare 36,864 route and replay results with the walks and 61,440 replays with adjacent edge pairs. Prove shortest distances and cutoff bounds on a cyclic map. Follow a 50,000-edge corridor, reroute after a blocked edge at depth 50,000 and check which path wins across 20,000 duplicated branches.
- **Transition tables.** For 585 ordered tables, compare 8,190 replays, 14,040 route queries and 14,040 audits with and without indexes. Check reachable states, trap inputs and trap reports from both starts, 1,170 cases per query. Include duplicate states, repeated or empty goals and a start at the goal.
- **Buttons.** Compare shortest mismatches, ordered edits and layouts after one and two applications in 1,296 cases. Check first-edit priority, repeated buttons, hash collisions and unchanged unreachable screens.
- **Escape repairs.** Compare 1,500 repairs under hash collisions. Check a two-row detour, a shadowed exit, a free move that creates a trap, equal costs, empty goals and the exact budget boundary. Verify blocked-state order, four impossible 41-row proposals and 40 proposals missing the goal. Try 100,000 candidates on a recoverable table and an affordable exit after 100,000 shadowed or overpriced candidates.
- **Signals and gates.** Check zero radius, expiration, contradictory gates, hash collisions, a 100,000-way tie and 100,000 signals from one origin. Exercise indexed perception across 20,001 steps and 20,000 branches.

The path proofs cover a shadowed edge that cannot reach its destination and a route through an undeclared state. They also cover a three-state table where every accepted trace has a continuation to a goal. Replay cases include repeated rows and rejection in the middle of a trace.
