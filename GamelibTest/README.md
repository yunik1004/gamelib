# gamelib regression tests

Run `lake test` from the repository root. Use `lake build GamelibTest.Navigation` to run the navigation suite alone. The project treats Lean warnings as errors. Lake reuses unchanged builds.

The [test target](../lakefile.toml) includes Lean files in subdirectories. Each test file is self-contained. When adding a test, list it under an area it imports directly. Use [Integration](#integration-tests) for tests that import `Gamelib`. Check the index with `(cd manual && lake test)`. Name the behavior in one to three short sentences. Leave the exact case counts in the test file.

To check one file, run `lake lean GamelibTest/Navigation.lean`. This command loads the compiled library. `lake env lean` interprets the library and takes about ten times as long for a file with simulations.

To measure strategy search and team observation costs, run `lake env lean --run GamelibTest/StrategyBenchmark.lean`.
Use the same machine and toolchain for each comparison. The tests check the results without a time limit.

## Test index

[AI](#ai-tests) · [Core](#core-tests) · [Integration](#integration-tests) · [Interaction](#interaction-tests) · [Logic](#logic-tests) · [Physics](#physics-tests) · [Presentation](#presentation-tests) · [Simulation](#simulation-tests) · [Space](#space-tests) · [Tactic](#tactic-tests) · [Time](#time-tests) · [Verification](#verification-tests) · [World](#world-tests)

The world tests put rules side by side, because rules that work alone can still disturb each other. Each suite also has inputs that a rule refuses. Most cases are single runs or fixed seeds. They are no proof about all runs.

See [axiom checks](#axiom-checks), [logic coverage](#logic-coverage) and [navigation coverage](#navigation-coverage) for details.

### AI tests

| Test module | Coverage |
|---|---|
| [Belief](Belief.lean) | Compare list and index operations with repeated worlds and hash collisions. Check plans against rival replies |
| [TradeCoalition](TradeCoalition.lean) | Choose escorts from partial reports. Check route fees and the first deficit across repeated trading cycles |
| [TeamLearning](TeamLearning.lean) | Repeated and contradictory sensor readings, impossible observations, legal joint actions, ties, zero-weight states and 100,000 reward observations |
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
| [Deck](Deck.lean) | Empty hands, overdraws, duplicate cards, 255 decks checked by positional masks and a 50-card hand from 100 cards |
| [DeckEncoding](DeckEncoding.lean) | Compare 8,001 Boolean deck and request pairs, force hash collisions and request 100,000 cards in reverse order |
| [DeckGroups](DeckGroups.lean) | Compare exact chances of hands with several kinds of cards with a direct count, also after a replacement |
| [DeckRedraw](DeckRedraw.lean) | Exchange cards between two piles. Check ticket order, invalid positions and unequal counts |
| [DeckIndex](DeckIndex.lean) | Check every removal order through eight cards against list slicing, including out-of-range tickets and reuse of an earlier deck |
| [DeckReplay](DeckReplay.lean) | Compare 19,530 logs with direct removal and 8,001 deck and request pairs with card counts. Replay 100,000 front draws and 100,000 back draws, encode the front draws and check errors after switching to indexed replay |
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
| [InteractionBoundaries](InteractionBoundaries.lean) | Overlapping bookings, a proof that the chosen clicks cover a panel, and the bounds of a rotation search |
| [Access](Access.lean) | Audits of the focus in a menu, added moves, traps and the cheapest repairs, with reserved keys, blocked controls and a budget. Compare 1,024 small menus with a search through all paths |
| [CommandInput](CommandInput.lean) | Motion and charge inputs at their limits, breaks of a charge, the order of a table, a walk before a command, the slowest pace and strokes of a wand |
| [SRGB](SRGB.lean) | Contrast of two colors and of translucent ink, limits that are met exactly, uncertain verdicts at few bisections and rejected inputs |
| [SRGBChannel](SRGBChannel.lean) | All 256 channel codes at ten precisions, including repeated requests and both sides of the six and 24 bisection boundaries |
| [Focus](Focus.lean) | First match of moves, a focus that stays inside a dialog, restored and lost focus, blocked moves, rejected activations and required keys |
| [Interaction](Interaction.lean) | Overlapping, clipped, hidden and disabled widgets, small targets, gestures that a widget rejects, windows, holds and the order of events |
| [LaneChart.Chart](LaneChart/Chart.lean) | Kinds of notes, slides with a turn, each issue of the data, accents, density, pauses, issues of a menu loop, swapped hands and one finger |
| [LaneChart.Hands](LaneChart/Hands.lean) | Compare finger plans with all assignments on 4,096 charts. Check reach, speed, repeats, flicks and crossed hands at their limits, notes under a hand, patterns and levels |
| [LaneChart.Show](LaneChart/Show.lean) | Windows at both ends, calibration, touches between two notes, skills at their ends, all teams and orders, spread and tiredness of simulated players and players who leave |
| [Probe](Probe.lean) | Empty lists, repeated and conflicting expectations, report field order and function inputs |
| [Pointer](Pointer.lean) | The result of one click: miss, disabled, without a handler, rejected by the game or active, below an overlay that changes |
| [Grasp](Grasp.lean) | Two actions of one moment with the same finger or the same button, missing keys and repeated actions |
| [MenuFlow](MenuFlow.lean) | Cursors, remembered rows, grids, ways back, losses by habit, shortest ways, changed buttons, lost and kept presses, late answers and stacked sounds |
| [MenuMotion](MenuMotion.lean) | Interrupted slides, staggered plates, a cut that is too narrow, hidden news, lost contrast in motion, and general and red flashes |
| [MenuScreen](MenuScreen.lean) | Repeated tokens, color vision, visual angle, Japanese line breaks, spilled, cut, covered and tangled texts, and selections by color alone |
| [MenuShape](MenuShape.lean) | Slanted borders, empty corners, exact turns, the distance to a slanted edge, torn plates and gaps between boxes that overlap |
| [MenuRing](MenuRing.lean) | A ring in the open, in a corner, beside a plate, with a free middle and without any place |
| [BodyPlay](BodyPlay.lean) | Bodies of several sizes, reach of each hand, motion with a speed limit, ways to move and their discomfort, signs in a headset, and the discomfort of a whole session with breaks |
| [FocusReplay](FocusReplay.lean) | Replays of focus moves: repeated walks, the first key without an effect and the state before the error |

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
| [Relations](Relations.lean) | Link counts, missing and repeated parts, and wrong targets of a visual rule |
| [Search](Search.lean) | Replays, state-dependent coverage, missing choices, distance bounds, alternative routes, blocked prerequisites and ordered plans. Check completeness on all graphs with three vertices. Check summaries, chunk boundaries and 200,000 ordered events |
| [Unlock](Unlock.lean) | Build a chain of stages from an ordered list. Check a generated plan and alternatives. Reject early steps, repeated grants and changes to authorized prerequisites. Check the first failing index and the order of missing facts. Reject unknown rule indices without hiding earlier failures. Check all four grant states, repeated grants, upgrades and restrictions |

### Physics tests

| Test module | Coverage |
|---|---|
| [BodyConstraints](BodyConstraints.lean) | Clamped poses, mid-swing contacts missed at both endpoints, pair order and broken links |
| [BodyDynamics](BodyDynamics.lean) | Off-center impulses and pin projections across three bodies |
| [TensorDynamics](TensorDynamics.lean) | Check inertia, constraints and impulses. Compare translation and rotation errors across long sequences |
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

### Presentation tests

| Test module | Coverage |
|---|---|
| [MountSlot](MountSlot.lean) | Check absent slots, broken parent paths, dangling children, duplicate entries, cycles and prepared lookup |
| [RGB](RGB.lean) | All 256 linear gray levels, channel weights and invalid decoder outputs in each channel. Check 1,080 swatch choices against stable sorting, including ties and inclusive distance limits |
| [ColorIssues](ColorIssues.lean) | Check indexed visual mismatches, empty palettes, nearest-color ties, conflicting repairs and 729 RGB transitions |
| [ColorRepair](ColorRepair.lean) | 33,465 comparisons with independent color selection, ties, conflicting palettes and unchanged asset fields |
| [Score](Score.lean) | Music as text: pitches in several keys, uneven bars, range, foreign tones, rough chords, the seam of a loop and texts that do not read |
| [AssetMetadata](AssetMetadata.lean) | Check PNG chunk order, checksums and truncated files. Check speaker masks and compare PCM levels for 8, 16, 24 and 32 bits |
| [ContentRepair](ContentRepair.lean) | Rules for shared and repeated parts, missing paths, and exceptions that are active, stale or still fail after a change |
| [CuePlan](CuePlan.lean) | A recording against its rules: too few, too many, unexpected and unfinished responses, wrong channels, missing variants and windows that overlap |
| [Feedback](Feedback.lean) | Channels of a catalog, rules that exclude each other, rolling quotas and cooldowns |
| [SlotExpectations](SlotExpectations.lean) | Check swapped model and HUD roles, projected values, requirement order, repeated mismatches, a 10,000-link path and the first failure after 100,000 passes. Prove the replay condition for all prefixes |
| [Localization](Localization.lean) | Coverage of translation keys on 81 tables, 100,000 keys with late duplicates, reordered slots, empty samples and substitution |
| [PresentationPaths](PresentationPaths.lean) | Walks over mounts, shared descendants and indexed paths. Compare graph diagnostics in 4,096 cases and traverse a 10,000-edge chain with and without a closing cycle |
| [PuppetActing](PuppetActing.lean) | Two parts that write one parameter, lost speech, values past the range, blinks, closed lips, late lips and gaze |
| [PuppetModel](PuppetModel.lean) | Missing corner forms, blends that collapse between good forms, nested deformers, unused parameters and layers without a parent |
| [PuppetMoves](PuppetMoves.lean) | Reach of two bones, late copies, joint weights, sliding feet, mixes the long way round, lost and double events, hanging bones and hit boxes |
| [PuppetPicture](PuppetPicture.lean) | Turned and stretched triangles, gaps, clipping, drawing order, paint margins and budgets |
| [SpellEffect](SpellEffect.lean) | Distances to turned strips and fans, hidden and false areas, late and early warnings, silent hits, long remains, faint colors, opposite hues, louder plain attacks and warnings under other effects. Check invalid input and turned casts |
| [Wrapping](Wrapping.lean) | All 32,768 line acceptance patterns on five tokens, 6,144 width comparisons and shared box limits |

### Simulation tests

| Test module | Coverage |
|---|---|
| [NetworkTrade](NetworkTrade.lean) | Use historical prices, reject stale duplicates, recover from packet loss and issue confirmed receipts |
| [CheckedReplay](CheckedReplay.lean) | Entry costs, retries, guard priority, same-tick purchases, forks, rewind errors and balances across 100 schedules. Strict replay covers same-tick recovery, delayed retries and a refusal after 50,001 accepted inputs. Ordered repairs check final balances and 108 edits against full replay |
| [CurrencyNetwork](CurrencyNetwork.lean) | Three-currency loop, negative rates and issues, cap boundaries, both extreme portfolios of two currencies and a bound for all round counts |
| [StrategyBenchmark](StrategyBenchmark.lean) | Compare list and indexed world sets. Limit the number of starting allocations |
| [StrategyConvergence](StrategyConvergence.lean) | Compare limited and exhaustive search. Check the first failure, zero limits and large rosters |
| [MarketDynamics](MarketDynamics.lean) | Nonlinear damping without a uniform contraction factor, cycles, steady states and drift |
| [RoundTable](RoundTable.lean) | Repeated keys, empty tables and lookups outside the roster |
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
| [RecipeBook](RecipeBook.lean) | An oil works with two outputs, a mill with a loop and a kitchen. Reject goals that need a recipe to run backward |
| [Knockout](Knockout.lean) | Ties at the last place, empty fields and rounds without a cut. Check team cuts. Compare all 340 lists of one to four results with a count of better results |
| [LagCompensation](LagCompensation.lean) | Historical hits and current misses, stale commands, sequence gaps, expired and future ticks, missing snapshots and rejected actions |
| [Rating](Rating.lean) | Expected wins, draws, equal sums, the time until a rating fits for three rules and seed sets, and the order after a season |
| [MetaDynamics](MetaDynamics.lean) | Adoption probabilities, tied scores, changes in expected payoff and patch order |
| [Milestone](Milestone.lean) | First rewards, saved keys, re-entry, simultaneous changes, rejection and original events across 3,125 five-action traces |
| [MilestoneTally](MilestoneTally.lean) | Missing results, repeated keys, ineligible trials, impossible counts and 1,458 comparisons with enumerated outcomes |
| [Minimax](Minimax.lean) | All 81 two-by-two payoff tables over {-1,0,1}, random counterattacks, discount-dependent choices, missing targets and first-action ties across 10,000 turns |
| [Outbox](Outbox.lean) | Duplicate active and waiting jobs, operation keys, timeouts, late replies, rejected submissions and same-key retries against a receipt book. Compare dispatches, pending jobs, worker status and the next ticket with a separate worker model across 262,144 six-action traces. Drain 100,000 queued jobs with duplicate submissions and stale completions. Compare batch insertion with 21,844 sequential runs and their dispatch logs and check hash collisions and a batch of 200,000 jobs |
| [Perk](Perk.lean) | Weighted picks, offers without a taken slot, tiers and orders of prerequisites. Reject upgrades whose needs share a slot or wait for each other |
| [Policy](Policy.lean) | Horizon and discount changes, missing targets, difficulty bands and 10,000 settlements with two cash flows each |
| [Reaction](Reaction.lean) | Cascades, write conflicts, rollback, repeated completion and event limits |
| [ReceiptBook](ReceiptBook.lean) | Rejection and retry, changed scores, player-scoped keys, all six batch cuts in 7,776 request logs and 20,000 requests across 1,000 keys. Check both serial orders for 47,952 batch pairs, including preexisting receipts, repeated imports and multiple conflicts |
| [Season](Season.lean) | Equal receipt times, retries, invalid finishes, zero grace, late arrivals and tied prizes. Compare 13,122 log, grace and time combinations with a tick-by-tick scan. Check the ledger clock, results, receipts and settlement after every input across 6,561 four-entry streams |
| [ReadyCheck](ReadyCheck.lean) | Check repeated votes, identity, stale rounds, withdrawals and availability at the start of a rematch |
| [ReadySequenced](ReadySequenced.lean) | Compare 54,241 delivery histories with the first highest valid serial per sender. Check the serial table after 100,000 changes from one player |
| [Session](Session.lean) | 5,184 packet pairs, rejection diagnostics, checkpoint recovery and divergent histories |
| [TeamRoster](TeamRoster.lean) | Check 112 party cases and a party of 100,000 players. Check seat order after a substitution and reject missing or repeated players. Check exact sizes, player IDs, signed scores, weighted slots and empty reserves. Compare 64 seat assignments and 1,225 weighted cases with independent rules |
| [Undo](Undo.lean) | Check empty histories, zero capacity, eviction and branching. Count or skip repeated values. Compare 31,104 five-command traces with a chronological list and a cursor |
| [Showdown](Showdown.lean) | A mixed solution, limits of learned mixes, bids over two rounds, empty choices, states without a choice and games with exchanged seats |
| [PredictionBuffer](PredictionBuffer.lean) | Retry after rejection and restore pending inputs to a prediction or journal. Verify signal order after 100,000 extensions at a very large tick |
| [PredictionConfirm](PredictionConfirm.lean) | Boundary pairs for accepted logs, duplicate acknowledgements, a correction before an extension and 100,000 predicted ticks |
| [PredictionExtend](PredictionExtend.lean) | Compare extensions with replay. Check absolute rejection ticks, chained appends, a long prefix and silent alternatives after a burst of signals |
| [PredictionJournal](PredictionJournal.lean) | Check edits, failed extensions and repeated boundaries. Export 100,000 individually confirmed ticks and verify all 200,000 signals in order |
| [PredictionLive](PredictionLive.lean) | Compare full and compact forecasts. Confirm 100,000 ticks one by one and in one batch. Reject edits before and after the window |
| [PredictionRecovery](PredictionRecovery.lean) | Recover lost inputs. Reject stale batches and invalid predictions. Check the signals after a retry |
| [Prediction](Prediction.lean) | Compare corrected state and signals with full replay across all five prefix lengths of four-tick traces and check rejected inputs. Compare all 324 ordered edit pairs per accepted split with a fresh simulation. Apply 100,000 edits in reverse tick order. Check empty, successful and rejected runs at an initial tick above 2^70, including a rejection on the 100,000th input |
| [StepCheck](StepCheck.lean) | Check partial updates, saved branches, invalid prefixes, missing inputs, repeated keys and the first mismatch after a rejection. Check one-time rewards against an initial list and a restored list |
| [StateAudit](StateAudit.lean) | Compare with prefix replay for 6,825 path and limit combinations. Check initial failure, rejection, a reset after failure and failure on input 100,000 |
| [StockAttempt](StockAttempt.lean) | Costs in two resources, refunds, payouts, shortfalls, merged paths and minimum grants. Compare ticket pairs and replay errors. Include 100,000 paid draws and sparse payout tables |
| [Strategy](Strategy.lean) | Pure and mixed equilibria, payoff gaps and observation-dependent choices |
| [PredictionSnapshot](PredictionSnapshot.lean) | Dropped prefixes, stale snapshots, jumps beyond the forecast and rejected suffixes |
| [StreamRecovery](StreamRecovery.lean) | Gap timers, expiry, late retries, stale and future packets, missing snapshots and pending order after reconnect |
| [Workflow](Workflow.lean) | Local state writes, signal translation, a setter that breaks the overwrite law, failed guards and 100,000 effects before a guard |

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
| [Road](Road.lean) | Places on lines and arcs, bank and slope, a closed course with a bridge, reasons why a course does not close, a search for a way out through the rails, the nearest point with a hint, stretches inside a circle against many samples, rounded corners, travel time, solids and faults |
| [Viewpoint](Viewpoint.lean) | Places and sizes in a picture against formulas and the exact lens. Walls, cuts over the line between two speakers, a camera that follows a turn, and the warning before a hidden point |
| [CameraRepair](CameraRepair.lean) | Minimum hidden panel count and camera travel across 2,304 cases, repeated panels, a clear view with 4,000 panels and large maps |
| [CameraPath](CameraPath.lean) | Check authored camera paths, empty paths, destination mismatches, panel obstructions, inclusive motion limits and a failure after 20,000 valid legs |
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
| [UnitDirection](UnitDirection.lean) | Signed irrational cosines, zero vectors, rotation and 2,205 threshold comparisons |
| [Space](Space.lean) | Rectangle pairs against shared pixels, touching edges, grid spacing, boxes, coincident points, zero radius and attachment points |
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
| [BriefWhole](BriefWhole.lean) | Questions without an answer, keys without a rule, fields that nobody meets, numbers without a unit, rules of the library without a word, also from `World`. Compare the values that a draft shows for a failed sample |
| [BriefTables](BriefTables.lean) | A flow in turns against two games, a beat that no game reaches and the limits of a table |
| [BriefMeasure](BriefMeasure.lean) | Attempts and runs of a world become the numbers of a beat: the best, the usual, falls, players who are out, and a time that is too short |
| [Checked](Checked.lean) | Invalid declarations, content generation and combined core and spatial simplification rules |
| [Specification](Specification.lean) | Logic simplification rules, composed requirements, empty history samples and coverage proofs |
| [Tactic](Tactic.lean) | Registration of all 31 `game_simps` rules under the full import and a proof that validated footprints share no cells |
| [BriefProbe](BriefProbe.lean) | Samples that read nothing, compare a number with itself or test only their own settings. Check lists, truth values, broken versions and changes without an answer in time or with too much memory. Two actions with the same finger, labels that nobody reads, and quiet reads outside of a changed list. Another definition in the place of one, and two actions with a copied key. A `broken` list of 36 entries, and slow and endless changes while eight other threads work |
| [BriefTrace](BriefTrace.lean) | Detect a changed limit when the label and sample outcome stay the same. Check key types, named roots, local links, scope and budget. Check rows with only selected sources, mixed reports and no reports. Check shared citations, separate rows, skipped reports and empty groups. Match exact source locations across rows and repeated requests. Detect missing and extra citations by row, source and location. Check optional and required pairs, repeated requests, missing first locations and missing companion citations. Count conflict rows once across notes and findings. Check citation errors, unused IDs, row order, blank notes, open questions and disputes within and across sources |
| [Brief](Brief.lean) | Source order, blank or duplicate keys, missing links, failed samples and manual review. Check changed titles, inserted rows and lost or reordered baseline keys. Accept explicit label changes and reject repeated ones |
| [DesignTrace](DesignTrace.lean) | Check constructor positions, duplicate source keys after attaching evidence, repeated roots, scope and budget errors, JSON round trips and indirect dependencies |
| [VerifyRules](VerifyRules.lean) | Check stock limits, failed rules, empty samples and expected rejections. Reject mismatched declaration names and review domains |
| [BriefExport](BriefExport.lean) | Turn a small brief into text and split it into parts |
| [BriefTopics](BriefTopics.lean) | Which definitions count for a topic that asks for a type |
| [Reading](Reading.lean) | Questions for readers, planted versions, agreement and stored opinions. Small functions take the place of the readers |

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
| [TimeTrial](TimeTrial.lean) | Compare elapsed and final totals across 100,000 splits. Missed gates, repeated checkpoints, ties, independent lap and total records, earliest finishes and all nine resume points in 6,561 eight-crossing logs |
| [TimeTrialStep](TimeTrialStep.lean) | Check exact finish fractions, 22 frame splits, tied crossings across laps, empty frames, invalid offsets and clock freezing at the finish |
| [TrackPeakPhases](TrackPeakPhases.lean) | Shared timing conversion, duplicate keys, bus selection, silent tracks and threshold shortcuts with 2,000,000,016 starts per common period |
| [Transition](Transition.lean) | Exclusive overload stops, coincident events, reversed bounds, first failed cuts, delay tolerance and longest passing windows across every eight-tick pattern. Beat alignment against 256 cycle pairs over seven search ranges and 4,032 preparation plans against exhaustive enumeration. Minimum waits and five waiting limits across 1,024 variable-duration cases. Storage and waiting constraints in 4,096 exhaustive comparisons. Shared memory across three phases against direct simulation in 3,840 cases and minimum budgets in 768 cases. Fixed plans at timing and memory limits. Earliest overloads and peak ticks against direct simulation across allowed durations. Custom key rules, idle ticks, ties and duplicate keys |
| [UnitClock](UnitClock.lean) | Tagged video and audio positions, fractional offsets, off-grid cues and distance from elapsed frames |
| [UnitPlayback](UnitPlayback.lean) | Equal timestamps, reverse order, first off-grid index, fractional positions, rejected unit mixups and playback endpoints |
| [VoiceConflict](VoiceConflict.lean) | Compare feasibility, prefix conflicts, single deletions and minimum revisions with direct search. Compare repairs that keep required limits with all candidates. Check failures at the last of many scenes |
| [VoiceLimits](VoiceLimits.lean) | Compare shared limits, first passing size and safe sizes with direct scans across 3,844 pairs of checks. Test 510 duration predicates through peak demand and beyond |
| [VoicePlan](VoicePlan.lean) | Score 100,000 simultaneous missed bookings and check late rejection after 100,000 silent scenarios. Priority selection across scenes, impossible minimums, zero frequency and 400 combinations of requirements and frequencies in both scene orders |
| [VoiceValidation](VoiceValidation.lean) | Check accounting and the first policy mismatch against occurrence counts for 4,096 frame pairs. Cover missing, extra and reordered ticks, repeated clips, edited tasks and windows, expiration and rejected voices |
| [VoiceCapacity](VoiceCapacity.lean) | Compare intersections and minimum passing sizes with enumeration across 110,592 triples and verdict tables. Cover errors, conflicting scene IDs, ties, empty inputs and bounds of 10^80 |
| [VoiceInference](VoiceInference.lean) | Compare inferred capacity sets with 73,728 direct checks across 4,096 recordings, three policies and six capacities. Cover empty buses, total rejection, protected voices and impossible recordings |
| [GroupedLimits](GroupedLimits.lean) | Compare duration checks and capacity searches with playback snapshots at six sizes across 5,832 cases. Check impossible minimums and a schedule that passes with one slot and fails with two. Compare complete traces at seven sizes under two scoring rules, including equal durations with different loss orders |
| [GroupedVoices](GroupedVoices.lean) | Compare survivors and loss order against a stable score sort in 9,216 cases with four simultaneous starts. Check protected voices, zero limits, group losses with room on the bus, expiration and playback durations |
| [VoiceStealing](VoiceStealing.lean) | Protected dialogue, expiration, no resumption and an empty bus. Compare survivors, loss order, durations and the minimum capacity with playback snapshots. Check impossible minimums, intentional cuts, lingering rows and same-tick replacements |
| [Voices](Voices.lean) | Reordered recordings, priority mismatches, prepared requests, repeated clips, first loss and peak demand. Compare weighted priority and minimum playback with each tick. Compare voices by task, index and slot |
| [WeightedAdmission](WeightedAdmission.lean) | Weighted channel pools, signed scores, duplicate windows and adjacent bursts. Compare scores with all selections, one channel and unit scores |
| [WindowPeak](WindowPeak.lean) | Compare peak and excess ticks with a direct scan for all 1,024 ten-bit patterns. Check a single tick, an empty update, a tied incumbent and a ramp up to an exclusive stop of 10^50 |
| [InputClock](InputClock.lean) | A hold in active time. Pauses move the ring and its end together |
| [PlaybackRate](PlaybackRate.lean) | Half and faster speed, a change in the middle, repeated positions and late positions of 10^12 ticks |
| [VoiceTrace](VoiceTrace.lean) | Proofs that the frames of a voice pool and of a stealing rule have no trace issue |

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
| [BalancePlayers](BalancePlayers.lean) | Ties, mistakes, weights, unsteady aim, reaction delay, both sides at once, a limit that stops games, look ahead with an exact answer, one plan against the plan itself, a hidden order of prizes, and simple ideas that do and do not win. Compare the plays with a written-out search |
| [BalanceChoice](BalanceChoice.lean) | A safe and a risky way with a known answer, ways that nobody takes, a pot that can be lost, close and slow defeats, endless streaks, neglected uses of one supply, false dangers and rules that touch no other rule |
| [PartyGame](PartyGame.lean) | Two games for three seats without an engine: a sealed bid in which all seats act together, and stones that the seats take in turn. Ties, limits, late players, shares of wins and the same game for two |
| [BalanceStages](BalanceStages.lean) | Shares at a limit, stages with few arrivals, empty lists and choices for one plan or for all plans |
| [BalanceMetagame](BalanceMetagame.lean) | Cycles, shares of an equilibrium with a ring and with one ruler, empty fields, and limits for turns with several resources |
| [Levels](Levels.lean) | New things and late answers, rates at the ends of a target, rests, luck of equal and clear results, and limits against single games |
| [Plans](Plans.lean) | A search with a known answer, with none and with a dead end, build orders with a length and an order, flat ground, an early stop, and searches without power |
| [BalanceTimed](BalanceTimed.lean) | Prices at the last minute, visitors without an income, rewards for money only, and exact chances around the sure draw |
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
| [InputParity](InputParity.lean) | Compare pointer and key inputs for the same action. Check errors, modal dialogs, covered widgets, wrong widgets and misses, and compare the first mismatch with a full scan |
| [Inquiry](Inquiry.lean) | Adaptive follow-ups, repeated and unavailable questions, missing branches, shared secrets and multiway replies. Check first failures, duplicate replies and 800 traces against explicit path and spending calculations. Audit returned trees and check minimum depth and ambiguity witnesses on all 4,096 binary reply tables for three questions and four guests. Test 32 guests with indistinguishable replies or a 31-question worst case. Check lower bounds with shared secrets and free questions. Compare 512 price tables and test free clues, branch costs, exact budgets and a trillion-unit price |
| [Evidence](Evidence.lean) | Mesh and image reports across mounts, error priority and repeated messages. Compare missing, stale, duplicate and failed measurements with all short histories. Include 60,000 rows with colliding keys |
| [Inspection](Inspection.lean) | Check the 24-bit RGB histogram limit, 100,000 mesh parts, skeletons and keyframes. Accept equal timestamps at the deadline and reject a reversal at the final key. Find the nearest tick across marker types and grids. Distinguish an empty clip, one impossible lag and two disjoint ranges. Check tie order and give invalid sources priority |
| [LedgerIndexed](LedgerIndexed.lean) | Check 49 pairs of item lists, shortage priority and extra stock. Compare the inventory check with 3,136 independent calculations, force hash collisions and check 30,000 distinct keys and 50,000 repeated items |
| [Ledger](Ledger.lean) | First shortfalls, item counts, ordered grants and costs, rejected actions, transfers and self-transfers. Compare routes and signed balances. Include 100,000 exchanges |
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
| [VariantPlan](VariantPlan.lean) | A conflict that no pair of neighbors shows, and all 512 directed relations on three variants against all four-state sequences |
| [MountAppearance](MountAppearance.lean) | Missing attachments, first-match lookup, changing visual rules, late failures, tied shortest routes and depth cutoffs |
| [Mounts](Mounts.lean) | Compare list and indexed audits in 180 cases. Check 216 tint and slot combinations, 375 ordered requirements, a failure after 100,000 passing checks and lookup across 20,000 slots |
| [MountLedgers](MountLedgers.lean) | Compare resolved paths across 576 graphs. Check shared placements, pooled and per-owner inventories, 4,094 paths through shared parts and transfers between hands |
| [MountWaivers](MountWaivers.lean) | Shared exceptions across explicit and reachable states, summary comparisons, a blocked review, limited input coverage and shortest audit differences |
| [ButtonChanges](ButtonChanges.lean) | Retry overlapping edits with duplicate buttons. Compare five batch histories with sequential edits under hash collisions and check 1,024 lookups after 20,000 batches on three screens |
| [Navigation](Navigation.lean) | Shortest and return routes, blocked edges, stranded states, traps, escape repairs and button tables. See [navigation coverage](#navigation-coverage) |
| [Observation](Observation.lean) | Compare paths, first differences, reconstruction and alternative routes for pairs of small games. Check search limits and the signals that tell two states apart |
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
| [TableAudit](TableAudit.lean) | Missing, extra, duplicate and changed rows, colliding keys and repeated reference IDs |
| [Temporal](Temporal.lean) | Deadlines, pending responses, dead ends and optional loops |
| [TraceFrontier](TraceFrontier.lean) | Compare 30 ordered trace lists with direct replay, including repeated inputs and rejected choices. Check immediate rejection at depth 100,000 and a 100,000-step history with 200,000 signals |
| [Witness](Witness.lean) | Goal and trap distances for all 512 three-state graphs, eight goal sets and three starts. Ties, invalid witnesses and goal avoidance |
| [OrbitRepeat](OrbitRepeat.lean) | Agreement with `Orbit.scan` on 196 shapes of a tail and a ring, a limit that is too low and a game that stops |
| [BalanceStrong](BalanceStrong.lean) | Strong computer players on games with a known answer: Nim, tic-tac-toe, a throw of three seats, a bet with three cards. The ladder of effort, tuned players and the search for a weak spot |
| [AssignmentImpact](AssignmentImpact.lean) | Price of a requested assignment, requests that exclude each other, and a search that stops at the first answer with 2^38 choices left |
| [Review](Review.lean) | Check, refute, join and report findings about a small brief. The answers are written by hand |
| [StepReports](StepReports.lean) | The first problem of each step, a log that ends at a rejected input, and 50,000 steps |

### World tests

| Test module | Coverage |
|---|---|
| [World](World.lean) | The first rules beside each other: people walk, fight, steer and trade on a ship that floats, and walls, stairs and water count for all of them |
| [WorldCheck](WorldCheck.lean) | Each check of a game with a planted mistake and a case without one: ends, unused rules, choices that nobody takes, pace, reach, endless goods, and what the player gets to see and hear |
| [WorldContests](WorldContests.lean) | Flight, strokes, judges, computer players, tactics, other ground, questions of a design, seasons, and a ball game of three sides on a ship beside the first rules |
| [WorldCrew](WorldCrew.lean) | A whole game with secret roles and bodies: work in rooms, a strike in secret, a found body, a talk and a vote, on fixed seeds |
| [WorldFight](WorldFight.lean) | Each rule of a fight alone, and all of them beside the first rules on a ship, in water and with three sides. Every rule has an input at which it does nothing |
| [WorldLand](WorldLand.lean) | Ground, water, roads, regions, a walking person and a marching troop on a small island |
| [WorldMap](WorldMap.lean) | Houses from rooms and openings, the net of places on the ground, lengths, views, first contact and clues |
| [WorldMapLimits](WorldMapLimits.lean) | The proof that no input leads past a gap, a wall or a door, and its limits against runs of the real rules |
| [WorldMapReview](WorldMapReview.lean) | Exits, waits and weapons of played runs, places for defenders, and plans of towers that are calculated first and then played |
| [WorldMapRun](WorldMapRun.lean) | Runs through maps with the real rules: gaps, a ferry, a guard, two players who need each other, and a ladder |
| [WorldMatter](WorldMatter.lean) | Hands, bags, jobs, belts, wires, doors, joints, ropes, blocks, cells, fire and plants. Each rule has a case that works and an input that fails |
| [WorldOffers](WorldOffers.lean) | Ways to a goal, the worth of offers, draws with a guarantee, lines that repeat and prices over time |
| [WorldPeople](WorldPeople.lean) | Each rule about people with a case that works and one that it refuses |
| [WorldPlans](WorldPlans.lean) | Generals that plan and rulers that weigh, against the simple ones, on fixed seeds with limits of 2.5 standard errors |
| [WorldRaid](WorldRaid.lean) | A group battle from the queue to its end. A group with good habits wins most of a fixed set of seeds. A group with bad habits, without a guard or without a healer loses most of them |
| [WorldShow](WorldShow.lean) | Input, pictures, sounds, music, captions and screens that read one world, and all of them beside the first rules on a ship at sea |
| [WorldTalk](WorldTalk.lean) | Written scenes and tables with secret roles. Scripts take the place of all speakers |
| [WorldTurns](WorldTurns.lean) | Turns in all modes, cards, chains, questions, states, computer players, a run over rooms, tiles and checks of data, each with a failing input |
| [WorldVehicles](WorldVehicles.lean) | Ships, aircraft, wheels, boards, spacecraft and weather, and vehicles beside walking, water, blows, seats and trade |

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

- **Reachability.** Compare 4,096 reverse searches, 18,432 distance queries and 6,144 lists of missed targets with walk enumeration. Check `progressTo` errors, unreachable and stranded states, and shortest trap traces for 4,608 graph, start and goal combinations. Expect `.unreachable` when no walk leads to a trap.
- **Routes.** Compare 6,144 nonempty return searches with an enumeration of positive-length walks. Compare 36,864 route and replay results with the walks and 61,440 replays with adjacent edge pairs. Prove shortest distances and cutoff bounds on a cyclic map. Follow a 50,000-edge corridor, reroute after a blocked edge at depth 50,000 and check which path wins across 20,000 duplicated branches.
- **Transition tables.** For 585 ordered tables, compare 8,190 replays, 14,040 route queries and 14,040 audits with and without indexes. Check reachable states, trap inputs and trap reports from both starts, 1,170 cases per query. Include duplicate states, repeated or empty goals and a start at the goal.
- **Buttons.** Compare shortest mismatches, ordered edits and layouts after one and two applications in 1,296 cases. Check first-edit priority, repeated buttons, hash collisions and unchanged unreachable screens.
- **Escape repairs.** Compare 1,500 repairs under hash collisions. Check a two-row detour, a shadowed exit, a free move that creates a trap, equal costs, empty goals and the exact budget boundary. Verify blocked-state order, four impossible 41-row proposals and 40 proposals missing the goal. Try 100,000 candidates on a recoverable table and an affordable exit after 100,000 shadowed or overpriced candidates.

The path proofs cover a shadowed edge that cannot reach its destination and a route through an undeclared state. They also cover a three-state table where every accepted trace has a continuation to a goal. Replay cases include repeated rows and rejection in the middle of a trace.
