import VersoManual
import Gamelib

open Verso.Genre Manual InlineLean
open Gamelib

#doc (Manual) "Choose an API by task" =>
%%%
tag := "tasks"
%%%

Each row links a task to a checked example and names its main parts.
Hover over an API name to see its type and full namespace.

* {ref "tasks-world"}[Games from rules]
* {ref "tasks-briefs"}[Briefs]
* {ref "tasks-rules"}[Rules, stats and placement]
* {ref "tasks-movement"}[Movement]
* {ref "tasks-plans"}[Routes, plans and dates]
* {ref "tasks-chances"}[Chances]
* {ref "tasks-money"}[Money and balance]
* {ref "tasks-proofs"}[Proofs and recordings]
* {ref "tasks-text"}[Text, keys and focus]
* {ref "tasks-assets"}[Equipment and assets]
* {ref "tasks-sound"}[Sound]
* {ref "tasks-systems"}[Loading, saves and playing together]

# Games from rules
%%%
tag := "tasks-world"
%%%

*Build a game from rules*

:::table +header
*
  * Task
  * API
*
  * {ref "world-start"}[Put people on land]
  * {name Gamelib.World.Rules.walk}`walk`
*
  * {ref "world-ship"}[Add water and a ship]
  * {name Gamelib.World.Rules.fluid}`fluid`, {name Gamelib.World.Rules.ride}`ride`
*
  * {ref "world-fight"}[Add a fight and trade]
  * {name Gamelib.World.record}`record`, {name Gamelib.World.Rules.strikes}`strikes`, {name Gamelib.World.Rules.mortal}`mortal`
*
  * {ref "world-rule"}[Write a rule of your own]
  * {name Gamelib.World.Rule.gather_perm}`Rule.gather_perm`, {name Gamelib.World.Rule.keep}`Rule.keep`, {name Gamelib.World.Rule.each}`Rule.each`
*
  * {ref "world-play"}[Add computer players and compare them]
  * {name Gamelib.World.Check.Game}`Check.Game`
:::

*Add fights*

:::table +header
*
  * Task
  * API
*
  * {ref "fight-blows"}[Blows that follow each other]
  * {name Gamelib.World.Rules.Fight.Attack}`Attack`, {name Gamelib.World.Rules.Fight.Effect}`Effect`
*
  * {ref "fight-defense"}[Guard, parry and dodge]
  * {name Gamelib.World.Rules.Fight.guards}`guards`, {name Gamelib.World.Rules.Fight.parries}`parries`, {name Gamelib.World.Rules.Fight.dodges}`dodges`
*
  * {ref "fight-shots"}[Shots and weapons]
  * {name Gamelib.World.Rules.Fight.Shot}`Shot`, {name Gamelib.World.Rules.Fight.Weapon}`Weapon`
*
  * {ref "fight-minds"}[Computer fighters]
  * {name Gamelib.World.Rules.Fight.Pilot}`Pilot`, {name Gamelib.World.Rules.Fight.fighters}`fighters`
*
  * {ref "fight-waves"}[Waves and spoils]
  * {name Gamelib.World.Rules.Fight.waves}`waves`, {name Gamelib.World.Rules.Fight.spoils}`spoils`
*
  * {ref "fight-measure"}[Measure moves and ways out]
  * {name Gamelib.World.Rules.Fight.Bench}`Bench`, {name Gamelib.World.Rules.Fight.Trial}`Trial`
:::

*Add vehicles*

:::table +header
*
  * Task
  * API
*
  * {ref "vehicle-car"}[Drive a car]
  * {name Gamelib.World.Rules.Vehicles.Wheels}`Wheels`, {name Gamelib.World.Rules.Vehicles.impacts}`impacts`
*
  * {ref "vehicle-race"}[Race through gates]
  * {name Gamelib.World.Rules.Vehicles.race}`race`, {name Gamelib.World.Rules.Vehicles.racers}`racers`, {name Gamelib.World.Rules.Vehicles.Book}`Book`
*
  * {ref "vehicle-aircraft"}[Fly an aircraft]
  * {name Gamelib.World.Rules.Vehicles.foils}`foils`, {name Gamelib.World.Rules.Vehicles.fly}`fly`
*
  * {ref "vehicle-hull"}[Flood and sink a hull]
  * {name Gamelib.World.Rules.Vehicles.leaks}`leaks`, {name Gamelib.World.Rules.fluid}`fluid`
*
  * {ref "vehicle-orbit"}[Plan an orbit]
  * {name Gamelib.World.wells}`wells`, {name Gamelib.World.Rules.Vehicles.transfer}`transfer`, {name Gamelib.World.Rules.Vehicles.lambert}`lambert`
:::

*Add things to use and build*

:::table +header
*
  * Task
  * API
*
  * {ref "matter-hands"}[Carry and throw]
  * {name Gamelib.World.Matter.carry}`carry`
*
  * {ref "matter-craft"}[Make goods in machines]
  * {name Gamelib.World.Matter.Craft}`Craft`, {name Gamelib.World.Matter.convey}`convey`
*
  * {ref "matter-logic"}[Connect doors and levers]
  * {name Gamelib.World.Matter.plates}`plates`, {name Gamelib.World.Matter.switches}`switches`
*
  * {ref "matter-joints"}[Join bodies and break them]
  * {name Gamelib.World.Matter.Joint}`Joint`, {name Gamelib.World.Matter.support}`support`
*
  * {ref "matter-cells"}[Let water and fire flow]
  * {name Gamelib.World.Matter.cells}`cells`, {name Gamelib.World.Rules.fluid}`fluid`, {name Gamelib.World.Matter.Reaction}`Reaction`
*
  * {ref "matter-grow"}[Grow plants]
  * {name Gamelib.World.Matter.Grower}`Grower`
:::

*Add turns, skills and cards*

:::table +header
*
  * Task
  * API
*
  * {ref "turns-scene"}[Take turns]
  * {name Gamelib.World.Rules.Turns.scene}`scene`, {name Gamelib.World.Rules.Turns.turns}`turns`
*
  * {ref "turns-skills"}[Write skills and states]
  * {name Gamelib.World.Rules.Turns.Skill}`Skill`, {name Gamelib.World.Rules.Turns.State}`State`
*
  * {ref "turns-cards"}[Play cards]
  * {name Gamelib.World.Rules.Turns.deckFaults}`deckFaults`
*
  * {ref "turns-board"}[Move on cells]
  * {name Gamelib.World.Rules.Turns.boards}`boards`, {name Gamelib.World.Rules.Turns.Cells.orders}`Cells.orders`
:::

*Add people, towns and nations*

:::table +header
*
  * Task
  * API
*
  * {ref "people-days"}[Give the days a plan]
  * {name Gamelib.World.Rules.People.Calendar}`Calendar`, {name Gamelib.World.Rules.People.routines}`routines`
*
  * {ref "people-work"}[Let people work]
  * {name Gamelib.World.Rules.People.Task}`Task`, {name Gamelib.World.Rules.People.workers}`workers`
*
  * {ref "people-market"}[Buy and sell]
  * {name Gamelib.World.Rules.People.shops}`shops`, {name Gamelib.World.Rules.People.markets}`markets`, {name Gamelib.World.Rules.People.auctions}`auctions`
*
  * {ref "people-groups"}[Found groups and make treaties]
  * {name Gamelib.World.Rules.People.groups}`groups`, {name Gamelib.World.Rules.People.pacts}`pacts`, {name Gamelib.World.Rules.People.treaties}`treaties`
*
  * {ref "people-offers"}[Check prices and draws]
  * {name Gamelib.World.Rules.People.pulls}`pulls`, {name Gamelib.World.Rules.People.courseOf}`courseOf`, {name Gamelib.World.Rules.People.priceFaults}`priceFaults`
:::

*Add contests and sports*

:::table +header
*
  * Task
  * API
*
  * {ref "contest-table"}[Invent a contest]
  * {name Gamelib.World.Rules.Contest.Table.issues}`Table.issues`
*
  * {ref "contest-counts"}[Count points, games and sets]
  * {name Gamelib.World.Rules.Contest.Rung}`Rung`, {name Gamelib.World.Rules.Contest.When.race}`When.race`
*
  * {ref "contest-players"}[Let computer players play a known sport]
  * {name Gamelib.World.Rules.Contest.grid}`grid`, {name Gamelib.World.Rules.Contest.unanswered}`unanswered`, {name Gamelib.World.Rules.Contest.Coach.tricks}`Coach.tricks`
*
  * {ref "contest-season"}[Play a season]
  * {name Gamelib.World.Rules.Contest.pairs_fair}`pairs_fair`, {name Gamelib.World.Rules.Contest.League}`League`, {name Gamelib.World.Rules.Contest.quick}`quick`
:::

*Build and test a map*

:::table +header
*
  * Task
  * API
*
  * {ref "map-house"}[Build a house with a locked door]
  * {name Gamelib.World.Map.House.world}`House.world`, {name Gamelib.World.Map.House.issues}`House.issues`
*
  * {ref "map-ways"}[Measure ways and views]
  * {name Gamelib.World.Map.Ground.missing}`Ground.missing`, {name Gamelib.World.Map.Ground.clue?}`Ground.clue?`, {name Gamelib.World.Map.ground}`ground`
*
  * {ref "map-run"}[Look for a run with the real rules]
  * {name Gamelib.World.Map.crewNeeds}`crewNeeds`, {name Gamelib.World.Map.powerNeeds}`powerNeeds`, {name Gamelib.World.Map.unseen}`unseen`
*
  * {ref "map-proof"}[Prove that nobody gets past an obstacle]
  * {name Gamelib.World.Map.Guarded.never_escapes}`Guarded.never_escapes`, {name Gamelib.World.Map.Obstacle.barred}`Obstacle.barred`, {name Gamelib.World.Map.Obstacle.bars}`Obstacle.bars`
*
  * {ref "map-land"}[Lay out a large land]
  * {name Gamelib.World.Rules.People.marches}`marches`, {name Gamelib.World.Rules.People.Land.grounds?}`Land.grounds?`
:::

*Add controls, sounds and screens*

:::table +header
*
  * Task
  * API
*
  * {ref "show-input"}[Read the controls]
  * {name Gamelib.World.Show.Scheme}`Scheme`, {name Gamelib.World.Show.input}`input`, {name Gamelib.World.Show.recorded}`recorded`
*
  * {ref "show-cues"}[Give each event a sound or an effect]
  * {name Gamelib.World.Show.Row}`Row`, {name Gamelib.World.Show.cues}`cues`
*
  * {ref "show-figures"}[Move the figures]
  * {name Gamelib.World.Show.Clip}`Clip`, {name Gamelib.World.Show.figures}`figures`, {name Gamelib.World.Show.slides}`slides`
*
  * {ref "show-texts"}[Write texts in several languages]
  * {name Gamelib.World.Show.Leaf}`Leaf`, {name Gamelib.World.Show.screens}`screens`, {name Gamelib.World.Show.faults}`faults`
:::

*Check a game*

:::table +header
*
  * Task
  * API
*
  * {ref "check-faults"}[Find words and things without use]
  * {name Gamelib.World.Check.Game.look}`Game.look`, {name Gamelib.World.Check.Game.faults}`Game.faults`
*
  * {ref "check-rates"}[Compare choices]
  * {name Gamelib.World.Check.Rates}`Rates`, {name Gamelib.World.Check.Fair}`Fair`
*
  * {ref "check-pace"}[Check the pace]
  * {name Gamelib.World.Check.Pace}`Pace`
*
  * {ref "check-reach"}[Find dead ends]
  * {name Gamelib.World.Check.Habit}`Habit`, {name Gamelib.World.Check.Chains}`Chains`, {name Gamelib.World.Check.Seats}`Seats`
:::

# Briefs
%%%
tag := "tasks-briefs"
%%%

*Write a brief for a game*

:::table +header
*
  * Task
  * API
*
  * {ref "brief-content"}[Write the content]
  * `Gamelib.Tactic.Brief.Aims`
*
  * {ref "brief-game"}[Write players and the game]
  * —
*
  * {ref "brief-trials"}[Measure the choices]
  * —
*
  * {ref "brief-rows"}[Check the rows of a brief, change a checked brief and list manual checks]
  * {name Gamelib.DesignDoc.guardBrief}`DesignDoc.guardBrief`, {name Gamelib.DesignDoc.Brief.outstanding}`Brief.outstanding`, {name Gamelib.DesignDoc.Brief.unsampled}`Brief.unsampled`, {name Gamelib.DesignDoc.guardBriefRevision}`DesignDoc.guardBriefRevision`
:::

*Work on a brief*

:::table +header
*
  * Task
  * API
*
  * {ref "brief-draft"}[Run only the changed rows of a brief and see the values of a failed sample]
  * {name Gamelib.DesignDoc.Brief.draft}`Brief.draft`
*
  * {ref "brief-sample-rows"}[Check the rows and their changes]
  * {name Gamelib.DesignDoc.guardBrief}`guardBrief`, {name Gamelib.DesignDoc.Brief.outstanding}`Brief.outstanding`, {name Gamelib.DesignDoc.Brief.unsampled}`Brief.unsampled`
*
  * {ref "brief-samples"}[Reject samples that pass whatever the design says]
  * {name Gamelib.DesignDoc.guardBriefSamples}`DesignDoc.guardBriefSamples`
*
  * {ref "brief-aims"}[State aims and record play tests]
  * {name Gamelib.DesignDoc.guardBriefAims}`DesignDoc.guardBriefAims`, {name Gamelib.DesignDoc.Brief.unconfirmed}`Brief.unconfirmed`, {name Gamelib.DesignDoc.Brief.version}`Brief.version`
*
  * {ref "brief-flow"}[Find gaps in the flow of play]
  * {name Gamelib.DesignDoc.Flow.issues}`Flow.issues`, {name Gamelib.DesignDoc.Flow.gaps}`Flow.gaps`, {name Gamelib.DesignDoc.guardBriefFlow}`DesignDoc.guardBriefFlow`
*
  * {ref "brief-measure"}[Compare the flow with a simulation]
  * {name Gamelib.DesignDoc.Flow.clashes}`Flow.clashes`
*
  * {ref "brief-hooks"}[Look for common design mistakes behind the reasons to go on playing]
  * {name Gamelib.DesignDoc.guardBriefHooks}`guardBriefHooks`, {name Gamelib.DesignDoc.Brief.Hook.known}`Brief.Hook.known`, {name Gamelib.Lab.obvious?}`Lab.obvious?`, {name Gamelib.Lab.feigned}`Lab.feigned`
*
  * {ref "brief-whole"}[Find what a programmer or an artist must guess: camera, inputs, units and borrowed rules]
  * {name Gamelib.DesignDoc.guardBriefWhole}`guardBriefWhole`, {name Gamelib.DesignDoc.guardBriefWires}`guardBriefWires`, {name Gamelib.DesignDoc.guardBriefUnits}`guardBriefUnits`, {name Gamelib.DesignDoc.guardBriefBorrowed}`guardBriefBorrowed`
*
  * {ref "brief-fast"}[Keep a brief with many trials fast]
  * {name Gamelib.DesignDoc.Brief.together}`Brief.together`, {name Gamelib.DesignDoc.guardBriefSamples}`DesignDoc.guardBriefSamples`
*
  * {ref "brief-sources"}[Record what each source says, find conflicts and unused sections]
  * {name Gamelib.DesignDoc.Brief.auditNotes}`Brief.auditNotes`, {name Gamelib.DesignDoc.Brief.openNotes}`Brief.openNotes`, {name Gamelib.DesignDoc.Brief.rowsByLocation}`Brief.rowsByLocation`, {name Gamelib.DesignDoc.Brief.snapshot}`Brief.snapshot`
:::

# Rules, stats and placement
%%%
tag := "tasks-rules"
%%%

*Model rules and check assumptions*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-design-review"}[Check a balance change and its dependent rules]
  * {name Gamelib.DesignDoc.requirement}`DesignDoc.requirement`, {name Gamelib.DesignDoc.checked}`DesignDoc.checked`, {name Gamelib.DesignDoc.coverage}`DesignDoc.coverage`, {name Gamelib.DesignDoc.issues}`DesignDoc.issues`
*
  * {ref "modeling-give-content-a-checked-type"}[Derive a reward template with typed asset references]
  * {name}`Catalog`, {name}`Template.derive`, {name}`Template.sample`
*
  * {ref "modeling-swatch-budget"}[Limit an RGB edit to the nearest approved swatch within budget]
  * {name}`RGB.distanceSq`, {name}`RGB.nearest?`, {name}`RGB.nearestWithin?`
*
  * {ref "modeling-record-once"}[Record a reward once]
  * {name Gamelib.System.recordOnce}`System.recordOnce`, {name Gamelib.System.endpoint_recordOnce_iff}`System.endpoint_recordOnce_iff`
*
  * {ref "modeling-check-steps"}[Check a rejected input and continue the same session]
  * {name Gamelib.System.checkSteps}`System.checkSteps`, {name}`System.rejectsAt`, {name}`System.rejectsAtFrom`, {name}`System.rejectsLast`
:::

*Stats, modifiers and resource limits*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-combine-stat-modifiers"}[Combine stat modifiers and find the choices that reach each extreme]
  * {name}`Modifier.bounds`, {name}`Tuning.validWith`
*
  * {ref "modeling-event-burst"}[Find when three events earn a bonus]
  * {name}`Window.firstBurst?`
*
  * {ref "modeling-timed-streak"}[Count consecutive hits before a deadline]
  * {name}`Window.streakTicks`, {name}`Window.firstStreak?`, {name}`Window.firstStreak?_by`, {name}`Window.firstStreak?_eq_some`
*
  * {ref "modeling-distinct-burst"}[Count different actions in a rolling window or overlapping intervals]
  * {name}`Window.firstDistinctBurst?`, {name}`Window.firstDistinctBurst?_first`, {name}`Window.firstDistinctOverlap?`, {name}`Window.firstDistinctOverlap?_first`
*
  * {ref "modeling-distinct-hold"}[Check which participants stay active together]
  * {name}`Window.firstDistinctHold?`, {name}`Window.firstDistinctHold?_first`
*
  * {ref "modeling-spawn-tick"}[Choose a low-cost spawn tick and identify overlapping events]
  * {name}`NatRange.minCost?`, {name}`NatRange.minCost_spec`, {name}`indicesWhere`, {name}`indicesWhere_eq`
*
  * {ref "modeling-schedule-temporary-stat-changes"}[Sum a signed rate or count ticks above a threshold]
  * {name}`TimedEffect.total`, {name}`TimedEffect.uptime`, {name}`Capacity.integralRatOn`
*
  * {ref "modeling-explain-a-blocked-or-replaced-effect"}[Identify blocked requests and trace replacements]
  * {name}`TimedEffect.audit`, {name}`TimedEffect.Audit.decision?`, {name}`TimedEffect.Audit.firstBlocked?`, {name}`TimedEffect.audit_entry`
*
  * {ref "modeling-size-a-stack-limit"}[Size stack limits and identify peak requests]
  * {name}`TimedEffect.requiredLimit`, {name Gamelib.TimedEffect.peakSources}`peakSources`, {name Gamelib.TimedEffect.noBlocks_iff}`noBlocks_iff`, {name}`TimedEffect.count_eq_demand_iff`
*
  * {ref "modeling-fit-the-most-requests-into-a-fixed-number-of-slots"}[Maximize complete requests under a slot limit]
  * {name}`Window.select`, {name}`TimedEffect.selectKey`, {name}`TimedEffect.selectSources`, {name}`TimedEffect.selectKey_finished`
*
  * {ref "modeling-find-the-first-time-a-total-reaches-a-target"}[Find the earliest cumulative target crossing]
  * {name}`TimedEffect.timeTo?`, {name}`Capacity.firstTotal?`, {name}`Capacity.FirstTotal.by_deadline`
*
  * {ref "modeling-keep-a-resource-within-its-limits"}[Find the first recovery or depletion threshold by a deadline]
  * {name}`Tuning.Level.waitFor`, {name}`TimedEffect.timeToLevel?`, {name}`Capacity.FirstAt.by_deadline`
*
  * {ref "modeling-restrict-modifier-combinations"}[Restrict bonuses by equipment or prior choices]
  * {name}`Modifier.Policy.bounds`, {name}`Tuning.validUnder`
*
  * {ref "modeling-share-a-budget-across-stages"}[Limit the total cost of upgrades]
  * {name}`Modifier.Policy.budget`
*
  * {ref "modeling-trigger-a-modifier-at-a-stat-threshold"}[Trigger an effect by current value or find the least reachable value above a threshold]
  * {name}`Modifier.Conditional.bounds`, {name Gamelib.Modifier.Conditional.least?}`Conditional.least?`
*
  * {ref "modeling-compare-stats-on-the-same-equipment-choices"}[Compare multiple stats on the same choices]
  * {name}`Modifier.Policy.tradeoffs`, {name Gamelib.Modifier.Policy.track}`Policy.track`, {name Gamelib.Modifier.Policy.frontier}`Policy.frontier`
*
  * {ref "modeling-measure-success-over-repeated-attempts"}[Compute success probability and variance after repeated attempts]
  * {name}`Distribution.evolve`, {name}`Distribution.variance`, {name}`Distribution.given`
*
  * {ref "modeling-choose-an-action-for-a-finite-horizon"}[Choose an action for a fixed number of turns]
  * {name}`Process.optimize`
*
  * {ref "modeling-simplify-a-proof"}[Simplify validation and coordinate round trips]
  * {name}`Check.validate`, {name}`Motion.Frame.world`, {name}`Motion.Frame.localPoint`
:::

*Movement and collision*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-follow-a-subject-inside-map-bounds"}[Follow a subject inside map bounds]
  * {name}`CameraRig.follow`, {name}`CameraRig.camera`
*
  * {ref "modeling-check-overlapping-camera-shake"}[Check overlapping camera shake]
  * {name}`CameraShake.project`, {name}`CameraShake.firstExcess?`, {name}`Capacity.firstFailure?`, {name}`Capacity.firstFailureDuring?`
*
  * {ref "modeling-keep-subjects-visible-during-shake"}[Find the first tick when a shake setting can hide a subject]
  * {name}`CameraShake.firstIssue?`, {name}`CameraShake.firstIssue_first`, {name}`CameraShake.firstSettingIssue?`, {name}`CameraShake.firstSettingIssue_first`
*
  * {ref "modeling-keep-several-subjects-inside-screen-windows"}[Keep several subjects inside screen windows]
  * {name}`CameraRig.frame`, {name}`CameraRig.frame_spec`
*
  * {ref "modeling-keep-subjects-clear-of-the-hud"}[Keep subjects clear of the HUD]
  * {name}`CameraRig.frameClear`, {name Gamelib.CameraRig.Unobscured.project}`Unobscured.project`
*
  * {ref "modeling-repair-camera-overlays"}[Hide the fewest panels to keep camera targets visible]
  * {name}`CameraRig.frameRepair`, {name}`CameraRig.blockedOverlays`, {name}`CameraRig.frameRepair_spec`
*
  * {ref "modeling-choose-a-zoom-level"}[Choose a zoom level and camera origin]
  * {name}`CameraRig.autoZoom`, {name Gamelib.CameraRig.Shot.camera}`Shot.camera`
*
  * {ref "modeling-track-a-subject-across-zoom-changes"}[Follow a subject from a fractional camera origin]
  * {name}`CameraRig.trackZoom`, {name Gamelib.CameraRig.Zoom.track_still}`Zoom.track_still`
*
  * {ref "modeling-limit-camera-movement-per-frame"}[Limit movement and diagnose a missed camera shot]
  * {name}`CameraRig.trackWithin`, {name Gamelib.CameraRig.panOptions}`panOptions`
*
  * {ref "modeling-find-hud-crossings-between-shots"}[Find HUD crossings between shots]
  * {name}`CameraRig.checkTransition`, {name Gamelib.CameraRig.Shot.obstructions}`Shot.obstructions`, {name Gamelib.CameraRig.Tween.overlap}`Tween.overlap`
*
  * {ref "modeling-tick-grid"}[Align a flash and a chime with a video frame]
  * {name}`TickGrid.timeAt`, {name}`TickGrid.tick?`, {name}`TickGrid.ticks?`, {name}`TickGrid.frame?`
*
  * {ref "modeling-common-clock"}[Choose the smallest integer tick rate for video and audio]
  * {name}`TickGrid.minimumRate?`, {name}`TickGrid.minimumRateWithin?`, {name}`TickGrid.minimumRate?_dvd_iff`, {name}`TickGrid.fit?`
*
  * {ref "modeling-compare-transitions-on-different-clocks"}[Compare linear screen transitions on separate clocks]
  * {name Gamelib.CameraRig.Tween.overlapAt}`Tween.overlapAt`, {name Gamelib.CameraRig.Tween.sampleAt}`Tween.sampleAt`
*
  * {ref "modeling-check-a-screen-animation-schedule"}[Check collisions across a screen animation schedule]
  * {name Gamelib.CameraRig.Tween.firstCollision?}`Tween.firstCollision?`, {name Gamelib.CameraRig.Tween.collisions}`Tween.collisions`, {name Gamelib.CameraRig.Tween.collisionTime?}`Tween.collisionTime?`
*
  * {ref "modeling-viewpoint"}[Check what a 3D camera shows, hides and changes at a cut]
  * {name Gamelib.Viewpoint.issues}`Viewpoint.issues`, {name Gamelib.Viewpoint.crosses}`Viewpoint.crosses`, {name Gamelib.Viewpoint.Chase.along}`Chase.along`, {name Gamelib.Viewpoint.swing}`Viewpoint.swing`
:::

*Settings and display schedules*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-seek-through-setting-changes"}[Seek through setting changes]
  * {name}`Timed.latest?`, {name}`Timed.valueAt`, {name}`Timed.sampleValues`, {name}`Timed.prepare`
*
  * {ref "modeling-combine-two-setting-timelines"}[Combine independent assignments at the same tick]
  * {name}`Timed.combine`, {name}`Timed.combine_replay`
*
  * {ref "modeling-keep-only-changes-in-effective-value"}[Remove redundant setting assignments and compare replays]
  * {name}`TimeOrder.checkFrom`, {name}`TimeOrder.firstViolation?`, {name}`TimeOrder.sort`, {name}`Timed.compact`
*
  * {ref "modeling-find-the-first-replay-difference"}[Find the first disagreement or condition across two settings]
  * {name}`Timed.firstDifference?`, {name}`Timed.firstMatch?`
*
  * {ref "modeling-measure-how-long-settings-disagree"}[Count matching ticks and find the first uninterrupted run]
  * {name}`Timed.matchRuns`, {name}`Window.firstContinuous?`
*
  * {ref "modeling-find-the-longest-display-interval-and-gap"}[Find the longest display interval or interruption]
  * {name}`Window.longestRun?`, {name}`Window.gaps`
*
  * {ref "modeling-seek-display-runs"}[Seek through a display schedule and inspect multiple review windows]
  * {name}`Window.prepareRuns`, {name}`Window.RunIndex.runAt?`, {name}`Window.RunIndex.coveredUntil`, {name}`Window.RunIndex.overlapping`
*
  * {ref "modeling-subtract-blocked-time"}[Clip a display schedule and subtract blocked time]
  * {name}`Window.intersect?`, {name}`Window.clipRuns`, {name}`Window.subtractRuns`, {name}`Window.subtractRuns_spec`
*
  * {ref "modeling-compare-display-coverage"}[Find the first tick when two display schedules differ]
  * {name}`Window.firstDifference?`, {name}`Window.firstDifference?_spec`, {name}`Window.runs_eq_iff`
*
  * {ref "modeling-count-distinct-items-on-screen"}[Count distinct items across overlapping UI layers]
  * {name}`Window.bookingsBy`, {name}`Window.activeAt_bookingsBy`
:::

*Peak demand and slot assignments*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-identify-the-bookings-at-peak-demand"}[Assign numbered slots in input order or identify a shortage]
  * {name}`Booking.routeNumbered`, {name}`Booking.routingPeakWitness`, {name}`Booking.routingShortage?`
*
  * {ref "modeling-assign-shared-slots-by-name"}[Assign shared slots by name or isolate a smallest conflict]
  * {name}`Booking.routePool`, {name}`Booking.routePool_spec`
*
  * {ref "modeling-check-a-proposed-slot-assignment"}[Check a proposed slot assignment]
  * {name}`Booking.checkRouting`, {name}`Booking.checkStable`, {name}`Booking.auditRouting`, {name}`Booking.auditStable`
*
  * {ref "modeling-audit-indexed-channels"}[Audit channel changes on long schedules]
  * {name}`Booking.checkStable`, {name}`consistentBy`, {name}`Booking.auditStable`, {name}`conflictingPairsBy`
*
  * {ref "modeling-repair-a-slot-assignment-within-budget"}[Repair a draft while keeping fixed slots and stable positions]
  * {name}`Booking.repairStable`, {name}`Booking.repairStableWithin`
*
  * {ref "modeling-diagnose-conflicting-fixed-slots"}[Diagnose fixed positions and find replacement slots]
  * {name}`Booking.routeStablePinned`, {name}`Booking.stableOptions`
*
  * {ref "modeling-keep-returning-prompts-in-the-same-slot"}[Keep a returning prompt in the same slot]
  * {name}`Booking.routingPeak`, {name}`Booking.routeStable`, {name}`Booking.routeStableOrConflict`, {name}`Booking.minimumStable`
*
  * {ref "modeling-combine-a-list-of-setting-timelines"}[Combine any number of setting timelines]
  * {name}`Timed.combineMany`
:::

*Routes, race checkpoints and collisions*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-route-a-camera-around-a-panel"}[Route a camera around a panel]
  * {name}`CameraRig.checkPath`, {name}`CameraRig.cameraRoute`, {name Gamelib.CameraRig.detours}`detours`
*
  * {ref "modeling-search-every-valid-camera-origin"}[Search every valid camera origin]
  * {name}`CameraRig.gridRoute`, {name Gamelib.CameraRig.gridShots}`gridShots`, {name Gamelib.CameraRig.clearRegions}`clearRegions`
*
  * {ref "modeling-test-a-doorway-with-different-footprints"}[Check whether an actor fits through a doorway]
  * {name}`FloorPlan.route`, {name}`FloorPlan.follow`
*
  * {ref "modeling-checkpoint-crossings"}[Score race checkpoints strictly before a collision]
  * {name}`Crossing.Trigger`, {name}`Crossing.fraction?`, {name}`Crossing.sweep`, {name}`Crossing.ranked_ties`
*
  * {ref "modeling-finite-gates"}[Count a checkpoint only in the lane the car crosses]
  * {name}`Crossing.Gate`, {name}`Crossing.Gate.trigger?`, {name}`Crossing.sweepGates`
*
  * {ref "modeling-checkpoint-path"}[Find checkpoint times between uneven position samples]
  * {name}`Crossing.Sample`, {name}`Crossing.sweepPath`, {name}`Crossing.sweepPath_isSome_iff`, {name}`Crossing.sweepPath_append`
*
  * {ref "modeling-time-trial-step"}[Stop a time trial at the finish tick within a frame]
  * {name}`TimeTrial.State.sweep`, {name}`TimeTrial.State.advance`, {name}`TimeTrial.State.finishAt?`, {name}`TimeTrial.State.sweepFinish?`
*
  * {ref "modeling-resolve-contact-and-bound-damping"}[Separate overlapping bodies, sweep a capsule and bound damping error]
  * {name}`Motion.Body.separate`, {name}`Motion.Capsule.sweep`, {name}`Motion.damp`, {name}`Motion.dampAuto`
*
  * {ref "modeling-reflect-box"}[Reflect a box at the first contact]
  * {name Gamelib.Motion.Box.sweepClosed}`Box.sweepClosed`, {name Gamelib.Motion.Box.sweepEntry}`Box.sweepEntry`, {name Gamelib.Motion.EntryAxis.reflect}`EntryAxis.reflect`
:::

*Sessions and interaction*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-team-assignments"}[Check team assignments and scores]
  * {name}`TeamRoster.partyFits`, {name}`TeamRoster.partyFits_iff`, {name}`TeamRoster.partyFits_iff_fitsWithin`, {name}`TeamRoster.fits`
*
  * {ref "modeling-party-substitution"}[Replace a player in the same seat]
  * {name}`TeamRoster.substitute?`
*
  * {ref "modeling-win-rate"}[Check a win rate]
  * {name}`proportion?`, {name}`proportion?_of_le`, {name}`proportion?_bounds`, {name}`proportion?_none_iff`
*
  * {ref "modeling-night-hours"}[Count night hours across sessions]
  * {name}`Cycle.Pulse.activeTicks`, {name}`Cycle.Pulse.activeTicks_eq_countP`
*
  * {ref "modeling-cooperative-inputs"}[Check the time between cooperative inputs]
  * {name}`collectRoundWithin`, {name}`collectRoundWithin_iff`
*
  * {ref "modeling-rematch"}[Wait for distinct rematch votes and connected players]
  * {name}`ReadyCheck.submit`, {name}`ReadyCheck.missing`, {name}`ReadyCheck.advance`
*
  * {ref "modeling-rematch-serials"}[Reject a late rematch vote after a withdrawal]
  * {name}`ReadyCheck.Sequenced.submit`, {name}`ReadyCheck.Sequenced.advance`, {name}`ReadyCheck.Sequenced.deliver`, {name}`ReadyCheck.Sequenced.deliver_preserves`
*
  * {ref "modeling-undo-edits"}[Limit undo and redo in an editor]
  * {name}`Undo.start`, {name}`Undo.record`, {name}`Undo.recordIfChanged`, {name}`Undo.undo?`
*
  * {ref "modeling-recover-a-session"}[Locate the first rejected multiplayer turn]
  * {name}`Session.replayChecked`
*
  * {ref "modeling-pause-gameplay-while-a-menu-fade-continues"}[Pause gameplay and audio while a menu fade continues]
  * {name}`Clocks.setPaused`, {name}`Clocks.advance`
:::

*Placement and constraints*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-cover-a-board-with-multi-cell-pieces"}[Generate rotated footprints and enumerate exact covers]
  * {name}`Cover.placements`, {name}`Cover.exactFit`, {name}`Cover.solve`, {name}`Cover.mem_solve_iff_validate`
*
  * {ref "modeling-check-a-saved-inventory-layout"}[Check a saved layout and recover unused cells]
  * {name}`Cover.validate?`, {name}`Cover.Fits`, {name}`Cover.validate_iff`, {name}`Cover.pack_iff_validate`
*
  * {ref "modeling-pack-an-inventory-with-spare-cells"}[Pack multi-cell items with optional rotation and required cells]
  * {name}`Cover.rectangle`, {name}`Cover.pack?`, {name}`Cover.pack_iff`
*
  * {ref "modeling-explain-an-inventory-capacity-failure"}[Identify stranded items and insufficient space or coverage]
  * {name}`Cover.capacityIssue`, {name}`Cover.reachableIssue`
*
  * {ref "modeling-find-an-overloaded-region"}[Find a region with more demand than space]
  * {name}`Cover.overload?`
*
  * {ref "modeling-isolate-competing-items"}[Isolate competing items and list their possible cells]
  * {name}`Cover.conflict?`, {name}`Cover.candidateCells`
*
  * {ref "modeling-find-incompatible-occupancy-requirements"}[Identify required cells that cannot all be occupied]
  * {name}`Cover.coverageConflict?`
*
  * {ref "modeling-check-whether-a-design-choice-is-forced"}[Check for forced choices or find two distinct solutions]
  * {name}`Assignment.support`, {name}`Assignment.classifyBy`, {name}`Assignment.classifyMinimumBy`, {name}`Assignment.optimalSupport`
*
  * {ref "modeling-explain-the-cost-of-combined-requests"}[Explain the cost of combined requests]
  * {name}`Assignment.requestCost`, {name}`Assignment.compareCosts`, {name}`Assignment.compareWithin`
*
  * {ref "modeling-prefix-repairs"}[Find single deletions that restore feasibility]
  * {name}`Assignment.prefixConflict?`, {name}`Assignment.singleRepairs?`, {name}`Assignment.singleRepairs_spec`
*
  * {ref "modeling-budget-deletion"}[Minimize the cost of removing rows]
  * {name}`Assignment.removeRows`, {name}`Assignment.repairByDeletion?`, {name}`Assignment.repairByDeletion_spec`, {name}`Assignment.repairByDeletion_none_iff`
*
  * {ref "modeling-isolate-conflicting-design-requests"}[Diagnose a combination of design requests]
  * {name}`Assignment.restrictRows`, {name}`Assignment.supportWith`, {name}`Assignment.solveWith`, {name}`Assignment.diagnose`
*
  * {ref "modeling-minimize-the-cost-of-unmet-preferences"}[Find the least costly preferences to relax]
  * {name}`Assignment.repair`, {name}`Assignment.repairWithin`
*
  * {ref "modeling-select-a-minimum-cost-subsequence"}[Select a minimum-cost subsequence]
  * {name}`SublistCost.cheapest?`, {name}`SublistCost.cheapestUpward?`, {name}`SublistCost.cheapestBetween?`
*
  * {ref "modeling-cost-then-length"}[Prefer fewer upgrades at equal cost]
  * {name}`SublistCost.costThenLength`, {name}`SublistCost.lengthBudget`, {name}`SublistCost.costThenLength_budget_iff`, {name}`SublistCost.costThenLength_le_iff`
*
  * {ref "modeling-change-selection-budget"}[Filter a catalog without changing the winning selection]
  * {name}`SublistCost.cheapest_filter`
:::

# Movement
%%%
tag := "tasks-movement"
%%%

*Platform jumps and moving surfaces*

:::table +header
*
  * Task
  * API
*
  * {ref "platforming-check-a-platform-jump"}[Find jump speeds that reach a platform under a ceiling]
  * {name Gamelib.Motion.Jump.speeds?}`Jump.speeds?`, {name Gamelib.Motion.Jump.clears}`Jump.clears`
*
  * {ref "platforming-change-direction-in-the-air"}[Check which ledge catches a jump after a direction change]
  * {name Gamelib.Motion.Jump.steer}`Jump.steer`, {name Gamelib.Motion.Jump.landings}`Jump.landings`
*
  * {ref "platforming-catch-a-ledge-between-ticks"}[Detect a thin ledge between ticks]
  * {name Gamelib.Motion.Jump.sweptLandings}`Jump.sweptLandings`, {name Gamelib.Motion.Jump.crossingTime}`Jump.crossingTime`
*
  * {ref "platforming-check-the-approach-to-a-ledge"}[Check for walls and solid undersides before landing]
  * {name Gamelib.Motion.Jump.Flight.blockers}`Flight.blockers`, {name Gamelib.Motion.Jump.Flight.safeLandings}`Flight.safeLandings`
*
  * {ref "platforming-move-obstacles-during-a-jump"}[Check a moving obstacle against a jump or another path]
  * {name Gamelib.Motion.Trajectory.blockers}`Trajectory.blockers`, {name Gamelib.Motion.Jump.Flight.safeLandingsWith}`Flight.safeLandingsWith`
*
  * {ref "platforming-land-on-a-moving-platform"}[Land on a rising or reversing platform]
  * {name Gamelib.Motion.Jump.Flight.movingLandings}`Flight.movingLandings`, {name Gamelib.Motion.Jump.Flight.safeMovingLandings}`Flight.safeMovingLandings`
*
  * {ref "platforming-ride-and-walk-after-touchdown"}[Follow a platform after touchdown and find the edge time]
  * {name Gamelib.Motion.Jump.Flight.rides}`Flight.rides`, {name Gamelib.Motion.Jump.Ride.position?}`Ride.position?`, {name Gamelib.Motion.Jump.Ride.edgeTime?}`Ride.edgeTime?`
*
  * {ref "platforming-check-collisions-after-boarding"}[Check clearance while riding or walking]
  * {name Gamelib.Motion.Jump.Ride.blockers}`Ride.blockers`, {name Gamelib.Motion.Jump.Ride.sweep}`Ride.sweep`
*
  * {ref "platforming-slide-or-bounce-after-impact"}[Calculate sliding or bouncing velocity]
  * {name Gamelib.Motion.Body.impact?}`Body.impact?`, {name Gamelib.Motion.Impact.outgoing?}`Impact.outgoing?`
*
  * {ref "platforming-resolve-simultaneous-contacts"}[Resolve simultaneous contacts or detect a squeeze]
  * {name Gamelib.Motion.Body.respond}`Body.respond`, {name Gamelib.Motion.Impact.joint?}`Impact.joint?`
*
  * {ref "platforming-continue-after-a-bounce"}[Continue through multiple collisions in a tick]
  * {name Gamelib.Motion.TickMotion.run}`TickMotion.run`, {name Gamelib.Motion.TickMotion.Result.resume}`Result.resume`
*
  * {ref "platforming-apply-friction-at-impact"}[Limit slip against a moving surface]
  * {name Gamelib.Motion.Friction.tangent}`Friction.tangent`, {name Gamelib.Motion.TickMotion.respondWith}`TickMotion.respondWith`
*
  * {ref "platforming-pid"}[Limit a platform motor command]
  * {name Gamelib.PID.step}`PID.step`, {name Gamelib.PID.step?}`PID.step?`, {name Gamelib.PID.Sample.command}`PID.Sample.command`, {name Gamelib.PID.Sample.command_bounds}`PID.Sample.command_bounds`
*
  * {ref "platforming-translation-audit"}[Measure translation and rotation errors across a force schedule]
  * {name Gamelib.Motion.TensorBody.audit?}`Motion.TensorBody.audit?`, {name Gamelib.Motion.TensorBody.audit?_bounds}`Motion.TensorBody.audit?_bounds`, {name Gamelib.Motion.TensorBody.auditRotations?}`Motion.TensorBody.auditRotations?`
*
  * {ref "platforming-compound-sweep"}[Find all moving parts that make first contact]
  * {name Gamelib.Motion.MovingPart.contacts}`Motion.MovingPart.contacts`, {name Gamelib.Motion.MovingPart.earliest}`Motion.MovingPart.earliest`
:::

*Dashes, contact and clips*

:::table +header
*
  * Task
  * API
*
  * {ref "planning-grid-dash"}[Stop a grid dash before a wall or map edge]
  * {name}`FloorPlan.dash`, {name Gamelib.FloorPlan.dashHeading}`FloorPlan.dashHeading`, {name}`FloorPlan.dash_spec`, {name}`FloorPlan.dash_full_iff`
*
  * {ref "planning-contact-window"}[Bracket a collision between ticks]
  * {name Gamelib.Quadratic.contactWindow}`Quadratic.contactWindow`, {name Gamelib.Quadratic.contactWindow_spec}`Quadratic.contactWindow_spec`, {name Gamelib.Quadratic.contactWindow_none_iff}`Quadratic.contactWindow_none_iff`
*
  * {ref "assets-moving-contact"}[Search for rotating contacts and solve body constraints]
  * {name Gamelib.Motion.RotationSearch.search}`Motion.RotationSearch.search`, {name Gamelib.Motion.DynamicBody.advance}`Motion.DynamicBody.advance`, {name Gamelib.Motion.Pin.solve?}`Motion.Pin.solve?`
*
  * {ref "assets-coupled-hinge"}[Constrain a hinged rotor]
  * {name Gamelib.Motion.TensorBody}`Motion.TensorBody`, {name Gamelib.Motion.InverseTensor}`Motion.InverseTensor`, {name Gamelib.Motion.AxisJoint.solve?}`Motion.AxisJoint.solve?`, {name Gamelib.Motion.AxisJoint.solve?_spec}`Motion.AxisJoint.solve?_spec`
*
  * {ref "assets-switch-speeds-during-playback"}[Switch speed while retaining fractional progress]
  * {name}`PlaybackClock.change`, {name}`PlaybackClock.events`
*
  * {ref "assets-pause-selected-tracks-on-a-shared-timeline"}[Pause selected tracks across overlapping intervals]
  * {name}`PausePlan.prepare`, {name}`PausePlan.apply`
*
  * {ref "assets-find-the-next-marker-after-a-pause"}[Find the next marker after a pause]
  * {name}`PlaybackClock.toEventGrid`, {name}`EventGrid.through`, {name}`EventGrid.nextIndex?`, {name}`EventGrid.clipIndices`
*
  * {ref "assets-reuse-a-pause-schedule-across-frames"}[Reuse a pause schedule across frames]
  * {name}`PausePlan.index`, {name}`PausePlan.Index.apply`, {name}`PausePlan.Index.nextFree`
*
  * {ref "assets-check-a-flat-figure"}[Check a flat figure that bends with parameters or bones]
  * {name}`Puppet.Keyed.issues`, {name}`Puppet.Model.audit`, {name}`Puppet.Motion.issues`, {name}`Puppet.Attack.issues`
*
  * {ref "assets-window-peak"}[Find the earliest maximum and the first tick over budget]
  * {name}`Window.peakBy`, {name}`Window.firstAbove`, {name}`Window.peakBy_eq`, {name}`Window.firstAbove_eq`
*
  * {ref "assets-check-the-picture-of-a-skill"}[Compare the picture of a skill with its hits]
  * {name}`SpellEffect.Skill.issues`, {name}`SpellEffect.upstaged`, {name}`SpellEffect.covered`
:::

# Routes, plans and dates
%%%
tag := "tasks-plans"
%%%

*Planning routes and AI behavior*

:::table +header
*
  * Task
  * API
*
  * {ref "planning-rank-target"}[Choose a single target by distance and health]
  * {name}`bestBy?`, {name}`bestBy?_eq_head?_mergeSort`, {name}`bestBy?_spec`, {name}`preferBy`
*
  * {ref "planning-patrol-radius"}[Check which rooms are beyond a patrol radius]
  * {name}`Network.Walk`, {name}`Network.distance_eq_some_iff`, {name}`Network.distance_eq_none_iff`, {name}`Network.distance`
*
  * {ref "planning-nearest-exit"}[Find the nearest exit and replay the route]
  * {name}`Network.route`, {name}`Network.returnRoute?`, {name}`Network.follow`, {name}`Network.route_sound`
*
  * {ref "planning-route-cost"}[Compare travel times on proposed routes]
  * {name Gamelib.Network.routeCost?}`Network.routeCost?`, {name Gamelib.Network.cheapestRoute?}`Network.cheapestRoute?`
*
  * {ref "planning-track-return"}[Update terrain on a return trip]
  * {name Gamelib.Network.foldRoute?}`Network.foldRoute?`, {name Gamelib.Network.foldRoute?_append}`Network.foldRoute?_append`
*
  * {ref "planning-shared-routes"}[Check shared routes against a capacity limit]
  * {name Gamelib.Network.RouteLoad}`Network.RouteLoad`, {name Gamelib.Network.edgeLoad}`Network.edgeLoad`, {name Gamelib.Network.failedEdges}`Network.failedEdges`, {name Gamelib.Network.mem_failedEdges}`Network.mem_failedEdges`
*
  * {ref "planning-blocked-route"}[Reroute after a door closes]
  * {name}`Network.BlockedEdge`, {name}`Network.followChecked`, {name}`Network.followChecked_ok_iff`, {name}`Network.followChecked_error_iff`
*
  * {ref "planning-resume-or-interrupt-a-running-behavior"}[Resume AI actions or interrupt them when priorities change]
  * {name}`Routine.sequence`, {name}`Routine.selector`, {name}`Routine.system`
*
  * {ref "planning-detect-a-routine-that-keeps-running"}[Distinguish a running cycle from a search cutoff]
  * {name}`Routine.inspect`, {name}`Orbit.scan`
*
  * {ref "planning-query-a-distant-tick"}[Query distant ticks on a repeating route]
  * {name}`Orbit.prepare`, {name}`Orbit.Table.get?`, {name}`Routine.timeline`
*
  * {ref "planning-counterattack"}[Plan around a counterattack]
  * {name Gamelib.Process.minimax}`Process.minimax`
*
  * {ref "verification-itinerary"}[Check every route through shared exits]
  * {name Gamelib.Network.itinerary?}`Network.itinerary?`, {name Gamelib.Network.itinerary?_spec}`Network.itinerary?_spec`
:::

*Search for plans and costs*

:::table +header
*
  * Task
  * API
*
  * {ref "planning-find-a-reachable-goal"}[Separate a search cutoff from an unreachable goal]
  * {name}`System.findRoute`, {name}`System.checkRoute`, {name}`System.checkRouteBy`
*
  * {ref "planning-resume-exploration"}[Resume a breadth-first search under a state budget]
  * {name Gamelib.System.beginExploreBy}`System.beginExploreBy`, {name Gamelib.System.Exploration.resume}`System.Exploration.resume`, {name Gamelib.System.Exploration.route_sound}`System.Exploration.route_sound`
*
  * {ref "planning-choose-actions-at-each-state"}[Return the shortest route, destination and state diagnostic together]
  * {name}`System.findStateIssueBy`, {name}`System.findStateIssue`, {name}`RouteReport.route`, {name}`RouteReport.map`
*
  * {ref "planning-list-reachable-states"}[List states reachable within a limit or at any depth]
  * {name}`System.checkedStates`, {name}`System.checkedStatesBy`, {name}`StateReport`
*
  * {ref "planning-count-the-fewest-inputs-to-each-state"}[Verify the minimum input count for each state]
  * {name}`System.checkedDepths`, {name}`System.checkDepths`, {name}`System.depthIssues`, {name}`System.DepthSpec.minimal`
*
  * {ref "planning-check-recorded-loop"}[Check whether a recorded run can repeat after setup]
  * {name}`System.checkRun`, {name}`System.checkLoop`, {name}`System.Loops.exactRun`, {name}`System.Loops.exceedsRun`
*
  * {ref "planning-find-a-repeatable-input-sequence"}[Find a repeatable loop or bound consecutive qualifying inputs]
  * {name}`System.findLoop`, {name}`System.longestRun`, {name}`System.Loops.repeatable`
*
  * {ref "planning-detect-a-loop-before-state-discovery-finishes"}[Detect a repeatable loop before exploring all states]
  * {name}`System.longestRun`, {name}`System.findRunOver`
*
  * {ref "planning-find-the-cheapest-action-sequence"}[Minimize action costs that depend on state and emitted events]
  * {name}`System.cheapest`, {name}`System.checkCost`
*
  * {ref "planning-price-actions-available-at-each-state"}[Price actions available at each state]
  * {name}`System.cheapestBy`, {name}`System.cheapestWithinBy`, {name}`System.checkCostWithinBy`, {name}`System.pricedFromBy_append`
*
  * {ref "planning-minimize-energy-under-a-deadline"}[Minimize one cost while limiting another]
  * {name}`System.cheapestWithin`, {name}`System.checkCostWithin`, {name}`System.capped`
*
  * {ref "planning-compare-time-and-energy-across-deadlines"}[Reuse time and energy alternatives across budgets]
  * {name}`System.tradeoffs`, {name}`System.certifyTradeoffs`, {name}`Tradeoff.bestWithin`
*
  * {ref "planning-reuse-local-choices-across-budgets"}[Compare paths with state-dependent choices across budgets]
  * {name}`System.tradeoffsBy`, {name}`System.certifyTradeoffsBy`, {name Gamelib.System.FrontierBySpec.bestWithin}`FrontierBySpec.bestWithin`
*
  * {ref "planning-query-many-budgets"}[Query many budgets]
  * {name}`BudgetIndex.build`, {name}`Tradeoff.index`
*
  * {ref "planning-find-the-maximum-reachable-value"}[Find a maximum reachable value and a shortest witness]
  * {name}`System.peak`, {name}`System.peakBy`
:::

*Traps, dead buttons and recovery*

:::table +header
*
  * Task
  * API
*
  * {ref "planning-find-a-missing-menu-input"}[Find the shortest route to a menu that omits an accepted input]
  * {name}`System.findMissingInput`, {name}`System.findMissingInputBy`, {name}`System.findMissingInput_covers`
*
  * {ref "planning-check-button-availability"}[Find a rejected button or a hidden input that works]
  * {name}`System.diagnoseAvailability`, {name}`System.diagnoseAvailabilityBy`, {name}`System.diagnoseAvailabilityBy_iff`, {name}`System.diagnoseAvailabilityByIndexed`
*
  * {ref "planning-find-rooms-without-a-way-back"}[Find reachable states without a route back]
  * {name}`Transitions.audit`, {name}`Transitions.mem_unreachable`, {name}`Transitions.mem_stranded`
*
  * {ref "planning-table-buttons"}[Compare enabled buttons with every action available in a transition table]
  * {name}`Transitions.diagnoseAvailability`, {name}`Transitions.availabilityAttempts`, {name}`Transitions.availability_iff`
*
  * {ref "planning-repair-buttons"}[Repair missing and stale buttons on every reachable screen]
  * {name}`Transitions.reachableStates`, {name}`Transitions.buttonChanges`, {name}`Transitions.applyButtonChanges`, {name}`Transitions.buttonChangesAt_minimal`
*
  * {ref "planning-shortest-trap"}[Reproduce a trap with the fewest inputs]
  * {name}`Transitions.findStranded`, {name}`Transitions.Strands`, {name}`Transitions.findStranded_sound`, {name}`Transitions.diagnoseStranded`
*
  * {ref "planning-index-transitions"}[Reuse a transition table for replay and route searches]
  * {name}`Transitions.index`, {name}`Transitions.index_step`, {name}`Transitions.index_actionsAt`, {name}`Transitions.index_effective`
*
  * {ref "planning-indexed-audit"}[Separate reachable traps from rooms the player cannot enter]
  * {name}`Transitions.audit`, {name}`Network.cannotReach`, {name}`Network.mem_cannotReach`, {name}`Transitions.findStranded`
*
  * {ref "planning-repair-escapes"}[Add escape routes at minimum cost]
  * {name}`Transitions.repairEscapes?`, {name}`Transitions.blockedEscapes`, {name}`Transitions.blockedEscapes_sound`, {name}`Transitions.repairEscapes_spec`
*
  * {ref "planning-check-for-an-escape-from-every-reachable-state"}[Find a trapping input or the shortest escape keys from each reachable state]
  * {name}`System.recovery`, {name}`System.recoveryKeys`
*
  * {ref "planning-check-for-a-way-back-without-a-purchase"}[Check whether every screen has a way back without a purchase]
  * {name}`System.recoveryWith`, {name}`System.worstRecoveryWith`, {name}`System.permitting`
*
  * {ref "planning-check-recovery-after-a-trigger"}[Verify goal access from every reachable trigger state]
  * {name}`System.recoveryWhen`, {name}`System.recoveryWhen_sound`
*
  * {ref "planning-find-the-shortest-setup-that-misses-an-input-budget"}[Find the shortest setup that misses a state-dependent budget]
  * {name}`System.recoveryMiss`, {name}`System.canEscape`, {name}`System.recoveryMiss_pass`
*
  * {ref "planning-find-the-longest-return-to-a-goal"}[Reproduce the longest minimum escape]
  * {name}`System.worstRecovery`, {name}`System.recoveryPath`
:::

*Keys, hints and rounds*

:::table +header
*
  * Task
  * API
*
  * {ref "maps-clues"}[Find a key that the player can lose]
  * {name Gamelib.AreaMap.softlock}`AreaMap.softlock`, {name Gamelib.AreaMap.reaches?}`AreaMap.reaches?`, {name Gamelib.AreaMap.alwaysReaches?}`AreaMap.alwaysReaches?`
*
  * {ref "maps-hints"}[Give a stuck player a hint, and check walk times, views and clues in rooms]
  * {name Gamelib.AreaMap.hint?}`AreaMap.hint?`, {name Gamelib.AreaMap.unguided}`AreaMap.unguided`, {name Gamelib.AreaMap.losing}`AreaMap.losing`
*
  * {ref "maps-vital"}[Check that lost health cannot trap the player]
  * {name}`AreaMap.Vital.softlock`, {name}`AreaMap.Vital.walkthrough`, {name}`AreaMap.Vital.step_pos`
*
  * {ref "maps-knockout"}[Remove players after each round]
  * {name}`Knockout.cut`, {name}`Knockout.issues`, {name}`Knockout.play`, {name}`Knockout.cut_fair`
:::

*Timetables, deadlines and resets*

:::table +header
*
  * Task
  * API
*
  * {ref "planning-revise-a-timetable-without-moving-past-appointments"}[Reschedule appointments with travel time and shared resources]
  * {name}`Agenda.revise`, {name}`Agenda.Request.prefer`, {name}`Agenda.issue`
*
  * {ref "planning-optimize-appointments-across-the-whole-timetable"}[Maximize scheduled visits or minimize rescheduling and cancellation costs]
  * {name}`Agenda.optimize`, {name}`Agenda.timetable`, {name}`Agenda.isolate`
*
  * {ref "planning-split-independent-appointments-before-optimization"}[Split independent timetable and assignment rows]
  * {name}`Agenda.optimizeGroups`, {name}`Assignment.minimizeComponents`
*
  * {ref "planning-notify-players-about-visible-timetable-changes"}[Notify players when visible appointments change]
  * {name}`Bulletin.diff`, {name}`Bulletin.system`, {name}`Bulletin.apply_run`
*
  * {ref "planning-warning-batches"}[Check warning changes against each input]
  * {name}`Bulletin.withNotices`, {name}`Bulletin.auditBatches`, {name}`Bulletin.BatchAudit`
*
  * {ref "planning-uncertain-deadline"}[Compare an action with an uncertain deadline]
  * {name Gamelib.Window.strictlyBefore?}`Window.strictlyBefore?`
*
  * {ref "planning-minute-deadline"}[Check a deadline within a calendar day]
  * {name Gamelib.DayGate.minuteYmd?}`DayGate.minuteYmd?`, {name Gamelib.DayGate.minuteYmd?_lt_iff}`DayGate.minuteYmd?_lt_iff`
*
  * {ref "planning-reward-period"}[Check a reward period across midnight]
  * {name Gamelib.Window.ofYmd?}`Window.ofYmd?`, {name Gamelib.Window.activeYmd?}`Window.activeYmd?`
*
  * {ref "planning-offset-deadline"}[Compare one deadline across time zones]
  * {name Gamelib.DayGate.utcMinuteYmd?}`DayGate.utcMinuteYmd?`
*
  * {ref "planning-next-day"}[Deliver one item after a calendar change]
  * {name Gamelib.DayGate.valid}`DayGate.valid`, {name Gamelib.DayGate.close?}`DayGate.close?`, {name Gamelib.DayGate.openDay}`DayGate.openDay`, {name Gamelib.DayGate.close_open_iff}`DayGate.close_open_iff`
*
  * {ref "planning-periodic-claim"}[Claim one reward per reset period]
  * {name Gamelib.Cycle.currentIndex?}`Cycle.currentIndex?`, {name Gamelib.Cycle.claimIndex?}`Cycle.claimIndex?`, {name Gamelib.Cycle.claimIndex_reject_before_next}`Cycle.claimIndex_reject_before_next`
:::

*Recharge and cooldowns*

:::table +header
*
  * Task
  * API
*
  * {ref "recharge-size-a-pool-of-rechargeable-uses"}[Size a pool of rechargeable uses]
  * {name}`Recharge.State.run`, {name}`Recharge.minimumCapacity`
*
  * {ref "recharge-recharge-spent-uses-independently"}[Recharge spent uses independently]
  * {name}`Recharge.parallelFull`, {name}`Recharge.Parallel.minimumCapacity`
*
  * {ref "recharge-signal-parallel-charge-returns"}[Signal simultaneous charge returns]
  * {name Gamelib.System.Clock.parallelRecharge}`Clock.parallelRecharge`, {name Gamelib.System.Clock.Cues.parallelRestored}`Clock.Cues.parallelRestored`
*
  * {ref "recharge-compare-recharge-policies"}[Compare recharge policies]
  * {name}`Recharge.parallel_of_serial`, {name}`Recharge.parallel_minimum_le_serial`, {name}`Recharge.parallel_wait_le_serial`
*
  * {ref "recharge-find-the-longest-recharge-period"}[Find the longest recharge period]
  * {name}`Recharge.Mode.periodLimit`, {name}`Recharge.PeriodLimit.allows`
*
  * {ref "recharge-tune-one-period-against-several-play-patterns"}[Tune one period against several play patterns]
  * {name}`Recharge.tune`, {name}`Band.common`, {name}`Band.conflict`
*
  * {ref "recharge-tune-storage-at-a-fixed-recharge-period"}[Tune storage at a fixed recharge period]
  * {name}`Recharge.tuneCapacity`, {name}`Band.closest?`
*
  * {ref "recharge-tune-period-and-storage-together"}[Tune period and storage together]
  * {name}`Recharge.regions`, {name}`Recharge.Adjustment.fit`
*
  * {ref "recharge-diagnose-a-failed-trial"}[Diagnose a failed trial]
  * {name}`Recharge.audit`, {name}`Recharge.auditPool`
:::

# Chances
%%%
tag := "tasks-chances"
%%%

*Checking finite games*

:::table +header
*
  * Task
  * API
*
  * {ref "finite-compare-possible-and-inevitable-progress"}[Check whether every reachable state has a route to the goal]
  * {name}`Model.playable`, {name}`Model.playable?`, {name}`Model.trapRegion?`, {name}`Model.holds`
*
  * {ref "finite-prove-a-bound-for-unbounded-play"}[Prove a state bound for paths of any length]
  * {name}`System.certified`, {name}`System.Reachable`
*
  * {ref "finite-check-a-strategy-profile"}[Test a proposed strategy against unilateral changes]
  * {name}`Contest.pureEquilibria`, {name}`Contest.nash`, {name}`Contest.balanced`
*
  * {ref "finite-estimate-progression-and-audit-generated-content"}[Solve for a stationary distribution or check a proposed one]
  * {name}`Chain.stationary`, {name}`Chain.invariantLaw`, {name}`Chain.stationary_sound`
*
  * {ref "finite-generator-screen"}[Audit generated maps and compare layout diversity]
  * {name}`Distribution.screen`, {name}`GeneratorScreen.audit`, {name}`Distribution.audit_diversity`
*
  * {ref "finite-replay-a-progress-failure"}[Distinguish an unreachable goal from a run that postpones it forever]
  * {name}`Model.softlock`, {name}`System.softlockInputs`, {name}`System.inputsForPath`, {name}`System.softlockInputsBy`
*
  * {ref "finite-search-for-an-ltl-violation"}[Find an infinite run violating an LTL formula]
  * {name}`Model.countertrace`
*
  * {ref "finite-find-mixtures-beyond-two-choices"}[Find mixed strategy profiles and check deviations]
  * {name}`Contest.equilibria`, {name}`Contest.nash`
*
  * {ref "finite-separate-successful-runs-from-abandoned-attempts"}[Find why a deadline table rejects the state list]
  * {name}`Chain.support_valid_iff`, {name}`Chain.byStep_eq_none_iff`
*
  * {ref "finite-which-outcome-comes-first"}[Find the first outcome when restarts are possible]
  * {name}`Chain.firstOutcome`, {name}`Chain.absorb`
*
  * {ref "verification-markov-power"}[Compute an exact probability at a distant tick]
  * {name Gamelib.Chain.power}`Chain.power`, {name Gamelib.Chain.power_expectation}`Chain.power_expectation`, {name Gamelib.Chain.withinFast}`Chain.withinFast`, {name Gamelib.Chain.withinFast_eq}`Chain.withinFast_eq`
:::

*Random rewards and drop rates*

:::table +header
*
  * Task
  * API
*
  * {ref "finite-weighted-reward"}[Compute a reward table’s mean and chance of loss]
  * {name}`Distribution.expectation`, {name}`Distribution.probability`, {name}`Distribution.matchingTickets`
*
  * {ref "finite-compare-rewards-after-a-win"}[Compare rewards after a win]
  * {name}`Distribution.given`, {name}`Distribution.probabilityGiven?`, {name}`Distribution.expectationGiven?`, {name}`Distribution.expectation_given`
*
  * {ref "finite-combine-weighted-draws"}[Combine conditional and independent draws]
  * {name}`Distribution.bind`, {name}`Distribution.productWith`
*
  * {ref "finite-prove-a-mean-stays-constant-over-time"}[Prove a mean stays constant over time]
  * {name}`Distribution.expectation_evolve_of_step`, {name}`Distribution.evolve_add`, {name}`Distribution.evolve_add_of_stable`, {name}`Distribution.evolve_add_of_periodic`
*
  * {ref "finite-find-a-ticket-for-a-recorded-outcome"}[Find a ticket for a recorded outcome]
  * {name}`Distribution.ticketFor`, {name}`Distribution.draw?`, {name}`Distribution.countTickets`, {name}`Distribution.drawFrom?`
*
  * {ref "finite-check-recorded-draws-after-a-patch"}[Check whether old tickets still replay after a patch]
  * {name}`Distribution.firstReplayFailure`, {name}`Distribution.firstTicketChange`, {name}`Distribution.firstTicketWhere`
*
  * {ref "finite-replay-draws-from-a-seed"}[Replay draws from a seed and locate word consumption changes]
  * {name}`TicketSource.run`, {name}`TicketSource.sample`, {name}`TicketSource.Trace.firstDifference`
*
  * {ref "finite-draw-from-a-table-larger-than-the-source-range"}[Validate a saved log for a multiword draw]
  * {name}`TicketSource.checkedResume`
*
  * {ref "finite-audit-rates"}[Check a table of exact probabilities]
  * {name}`Distribution.auditRates`, {name}`Distribution.auditRates_iff`
*
  * {ref "finite-merge-repeated-outcomes"}[Merge repeated outcomes and preserve probabilities]
  * {name}`Distribution.ofEntries?`, {name}`Distribution.totalWeight`, {name}`Distribution.compact`, {name}`Distribution.rates`
*
  * {ref "finite-compare-two-versions-of-a-reward-table"}[Find the largest change in the probability of any group of rewards]
  * {name}`Distribution.totalVariation`, {name}`Distribution.increases`, {name}`Distribution.totalVariation_bind_le`
:::

*Repeated attempts and guarantees*

:::table +header
*
  * Task
  * API
*
  * {ref "finite-find-the-first-success-after-repeated-misses"}[Check changing odds and guaranteed rewards after misses]
  * {name}`FirstHit.draw`, {name}`FirstHit.probabilityBy`, {name}`FirstHit.guarantee`, {name}`FirstHit.expectedAttempts`
*
  * {ref "finite-forced-draw-cost"}[Check when reaching a target agrees with meeting it at the deadline]
  * {name}`FirstHit.reached_eq_evolve`, {name}`FirstHit.Streak.chance_eq_reached`, {name}`FirstHit.Streak.chance_first`
*
  * {ref "finite-reset-after-each-hit"}[Count repeated rewards and carry misses across sessions]
  * {name}`FirstHit.Streak.outcomes`, {name}`FirstHit.Streak.advance`, {name}`FirstHit.Streak.chance`, {name}`FirstHit.Streak.minimumDraws`
*
  * {ref "finite-record-guaranteed-drops"}[Track individual items and inventory after guaranteed draws]
  * {name}`FirstHit.Streak.Guaranteed.check`, {name}`FirstHit.Streak.Guaranteed.check_iff_probability`, {name}`FirstHit.Streak.rewards`, {name}`FirstHit.Streak.advanceRewards`
*
  * {ref "finite-project-ownership"}[Prove that an ownership flag preserves the chance of finding an item]
  * {name}`FirstHit.Streak.rewards_probability_project`, {name}`FirstHit.Streak.rewards_expectation_project`, {name}`FirstHit.Streak.RewardPolicy.outcomes_probability_project`, {name}`FirstHit.Streak.RewardPolicy.outcomes_expectation_project`
*
  * {ref "finite-inventory-odds"}[Change drop rates after collecting an item]
  * {name}`FirstHit.Streak.RewardPolicy`, {name}`FirstHit.Streak.RewardPolicy.outcomes`, {name}`FirstHit.Streak.RewardPolicy.chance_one`
*
  * {ref "finite-stop-collection"}[Distinguish a first success on a particular step from success by that step]
  * {name}`FirstHit.atStep`, {name}`FirstHit.atStep_succ`, {name}`FirstHit.sum_atStep`
*
  * {ref "finite-first-key"}[Measure the wait for a key that the player can spend]
  * {name}`FirstHit.reached_project`, {name}`FirstHit.atStep_project`, {name}`FirstHit.expectedSteps_project`, {name}`FirstHit.minimumDeadline_project`
*
  * {ref "finite-find-the-earliest-attempt-for-a-target-probability"}[Find when a reward reaches or exceeds a target probability]
  * {name}`FirstHit.firstAtLeast`, {name}`FirstHit.firstAbove`
*
  * {ref "finite-budget-for-a-sequence-of-attempts"}[Find a reward budget and expected spending]
  * {name}`FirstHit.probabilityWithin`, {name}`FirstHit.minimumBudget`, {name}`FirstHit.spending`, {name}`FirstHit.expectedSpend`
*
  * {ref "finite-budget-for-several-rewards-after-odds-reset"}[Budget for multiple rewards with independent resets]
  * {name}`FirstHit.completionCosts`, {name}`Distribution.chanceWithin`, {name}`Distribution.minimumCost`
*
  * {ref "finite-change-the-next-attempt-after-a-draw"}[Change prices and odds after each result]
  * {name}`AttemptPlan.outcomes`, {name}`AttemptPlan.stopReason`, {name}`AttemptPlan.completionCosts`
*
  * {ref "finite-choose-a-draw-using-the-remaining-budget"}[Adapt each draw to remaining funds and attempts]
  * {name}`AttemptPolicy.outcomes`, {name}`AttemptPolicy.successChance`, {name}`AttemptPolicy.minimumBudget`
*
  * {ref "finite-replay-a-policy-from-a-seed"}[Replay changing prices and odds from a seed]
  * {name}`AttemptPolicy.offer`, {name}`AttemptPolicy.replay`, {name}`AttemptPolicy.replay_possible`
*
  * {ref "finite-find-a-policy-change-on-an-unrecorded-branch"}[Measure the chance of reaching a changed offer]
  * {name}`AttemptPolicy.exposure`, {name}`AttemptPolicy.exposureChance`, {name}`AttemptPolicy.exposureChance_eq_zero_iff`
*
  * {ref "finite-resume-a-save-across-a-policy-patch"}[Verify that a patch preserves seeded draws and save validation]
  * {name}`AttemptPolicy.replay_eq_of_no_change`, {name}`AttemptPolicy.resume_of_no_change`, {name}`AttemptPolicy.checkedResume_eq_of_no_change`
*
  * {ref "finite-compare-save-upgrade-paths"}[Compare a direct upgrade with one that writes an intermediate save]
  * {name}`Migration.thenUpgrade`, {name}`Migration.convertSave_chain`, {name}`Migration.resume_converted_chain`
*
  * {ref "finite-choose-the-best-draw-after-each-result"}[Maximize success within a budget and an attempt limit]
  * {name}`AttemptMenu.best`, {name}`AttemptMenu.best_choice_eq_find`, {name}`AttemptMenu.policy`, {name}`AttemptMenu.minimumBudget`
*
  * {ref "finite-find-the-fewest-attempts-at-a-fixed-budget"}[Find the fewest attempts at a fixed budget]
  * {name}`AttemptMenu.reaches`, {name}`AttemptMenu.minimumAttempts`, {name}`Threshold.findGrowing?`
*
  * {ref "finite-trade-attempts-for-budget"}[Trade attempts for budget at a target probability]
  * {name}`AttemptMenu.resourceFrontier`, {name}`Threshold.minimalPairs`, {name}`Threshold.minimalPairsFrom`
*
  * {ref "finite-compare-first-draws-and-their-costs"}[Compare first draws, success probabilities and spending]
  * {name}`AttemptMenu.actionValues`, {name}`AttemptMenu.startWith?`
*
  * {ref "finite-minimize-spending-at-maximum-success"}[Minimize expected spending at maximum success]
  * {name}`AttemptMenu.efficient`, {name}`AttemptPolicy.expectedSpend`
*
  * {ref "finite-reuse-decisions-across-repeated-draws"}[Reuse optimal decisions across repeated draws]
  * {name}`AttemptMenu.solve`, {name}`AttemptMenu.solveMany`, {name}`AttemptMenu.solveEfficient`, {name}`AttemptMenu.solveEfficientMany`
:::

*Cards and shuffled schedules*

:::table +header
*
  * Task
  * API
*
  * {ref "finite-draw-cards-without-replacement"}[Draw a hand without replacement and count matches]
  * {name}`Deck.draw`, {name}`Deck.probabilityAt`, {name}`Deck.weights`
*
  * {ref "finite-replay-an-ordered-draw"}[Replay card draws and recover tickets from original positions]
  * {name}`Deck.deal`, {name}`Deck.recover_tickets`
*
  * {ref "finite-exchange-hand"}[Exchange cards before the first turn]
  * {name}`Deck.redraw?`, {name}`Deck.redraw?_iff`, {name}`Deck.redraw?_spec`
*
  * {ref "finite-indexed-deck"}[Draw by remaining position and branch from a previous turn]
  * {name}`Deck.prepare`, {name}`Deck.Index.draw?`, {name}`Deck.Index.size`, {name}`Deck.Index.toList`
*
  * {ref "finite-encode-by-value"}[Encode long draw requests by card value]
  * {name}`Deck.ticketsFor`
*
  * {ref "finite-pick-one-event-per-group-and-shuffle-the-schedule"}[Assign shuffled events to distinct slots and replay them]
  * {name}`Lineup.schedule`, {name}`Lineup.scheduleIssue`, {name}`Lineup.ticketForSchedule`
*
  * {ref "finite-calculate-event-odds-for-one-week"}[Calculate event odds in a shuffled schedule]
  * {name}`Lineup.slotProbability`, {name}`Lineup.slotCount`
*
  * {ref "finite-update-event-odds-after-an-observation"}[Update event odds after an observation]
  * {name}`Lineup.jointProbability`, {name}`Lineup.conditionalProbability`, {name}`Lineup.pairCount`
:::

# Money and balance
%%%
tag := "tasks-money"
%%%

*Economy and production*

:::table +header
*
  * Task
  * API
*
  * {ref "economy-count-batches"}[Count whole batches for an order]
  * {name Gamelib.Rounding.ceilDiv}`Rounding.ceilDiv`, {name Gamelib.Rounding.ceilDiv?}`Rounding.ceilDiv?`, {name Gamelib.Rounding.ceilDiv_le_iff}`Rounding.ceilDiv_le_iff`
*
  * {ref "economy-fund-a-sequence-of-payments"}[Compute the starting reserve for a plan]
  * {name}`Budget.required`, {name}`Budget.required_append`, {name}`Budget.closing?`, {name}`Budget.closing_append`
*
  * {ref "economy-reconcile-item-counts-with-events"}[Reconcile inventory snapshots with ordered grants and costs]
  * {name}`Ledger.findIssue`, {name}`Exchange.discrepancy?`, {name}`Ledger.audit`, {name}`Exchange.inventoryCounts`
*
  * {ref "economy-verify-the-sender-and-recipient"}[Check direct transfers and routes through intermediate owners]
  * {name}`Ledger.byOwner`, {name}`Exchange.transfer`, {name}`Exchange.transferVia`, {name}`Exchange.run_transferVia`
*
  * {ref "economy-find-repeatable-gains"}[Find a repeatable profit within a starting budget]
  * {name}`System.profitable`, {name}`System.opportunity`, {name}`System.findTraceResult`, {name}`Trace.actions`
*
  * {ref "economy-reward-increase"}[Find the first reward decrease or increase above a cap]
  * {name}`Growth.value`, {name}`Growth.firstJump`, {name}`Growth.firstJump_eq_some_iff`
*
  * {ref "economy-bound-cash-over-any-number-of-trades"}[Find the maximum cash balance or a repeatable gain]
  * {name}`System.auditCash`
*
  * {ref "economy-fund-repeated-attempts-with-several-resources"}[Fund repeated attempts with several resources and refunds]
  * {name}`FirstHit.minimumStock`, {name}`FirstHit.minimumGrant`, {name}`FirstHit.stockDraw`, {name}`Exchange.affordablePrefix`
*
  * {ref "economy-track-balances-when-payouts-vary-by-outcome"}[Track balances when payouts vary by outcome]
  * {name}`FirstHit.stockOutcomes`, {name}`FirstHit.PayoutAttempt`
*
  * {ref "economy-replay-recorded-payouts"}[Replay recorded payouts and check the final inventory]
  * {name}`FirstHit.replayStock`, {name}`FirstHit.replayStock_spec`
*
  * {ref "economy-check-crafting-and-exchanges-across-several-resources"}[Find a production cycle or bound each resource]
  * {name}`Exchange.canPay`, {name}`Exchange.runChecked`, {name}`Exchange.audit`, {name}`Exchange.required`
*
  * {ref "economy-indexed-settlement"}[Settle many resource kinds and locate the first unpaid exchange]
  * {name}`Exchange.settle`, {name}`Exchange.runChecked`, {name}`Exchange.runChecked_append`
*
  * {ref "economy-check-production"}[Check a fixed recipe sequence against a final inventory goal]
  * {name}`Exchange.checkProduction`, {name}`Exchange.requiredFor`, {name}`Exchange.checkProduction_iff`
*
  * {ref "economy-find-the-smallest-grants-that-unlock-crafting"}[Find grants that fit an inventory budget]
  * {name}`Exchange.supplies`
*
  * {ref "economy-minimize-two-costs"}[Minimize two natural or rational costs]
  * {name}`Pareto.frontier₂`, {name}`Pareto.frontierRat`
*
  * {ref "economy-trade-off-grants-against-crafting-steps"}[Compare crafting actions with inventory grants]
  * {name}`Exchange.supplyFrontier`
*
  * {ref "economy-compare-crafting-time-with-recipe-count"}[Minimize crafting time or recipe count under a deadline]
  * {name}`Exchange.leastCost`, {name}`Exchange.planWithin`
*
  * {ref "economy-sum-production-and-consumption-over-many-cycles"}[Sum resource changes over repeated cycles]
  * {name}`Orbit.Table.totals`, {name}`Orbit.Totals.get?`
*
  * {ref "economy-size-a-reserve-for-repeated-production"}[Size a sustainable reserve or quantify recurring losses]
  * {name}`Orbit.Totals.reserve`, {name}`Orbit.Reserve.canFund?`
*
  * {ref "economy-find-the-first-inventory-shortage"}[Find the first tick with insufficient stock]
  * {name}`Orbit.Totals.firstShortage`
:::

*Simulate a game and test its balance*

:::table +header
*
  * Task
  * API
*
  * {ref "balance-clear"}[Keep luck out of a claim about wins, and store the result of a long trial]
  * {name Gamelib.Lab.Wins}`Lab.Wins`, {name Gamelib.Lab.Gap}`Lab.Gap`, {name Gamelib.Lab.Mean}`Lab.Mean`, {name Gamelib.Lab.StoredTrials}`Lab.StoredTrials`
*
  * {ref "balance-lab"}[Test the balance of a whole game with repeatable runs and compare versions]
  * {name}`Lab.trial`, {name}`Lab.Band.judge`, {name}`Lab.Band.holds`, {name}`Lab.dead`
*
  * {ref "balance-audit"}[Review matchups, picks, growth, goals and luck]
  * {name Gamelib.Lab.lopsided}`Lab.lopsided`, {name Gamelib.Lab.Taste.check}`Lab.Taste.check`, {name Gamelib.Lab.flats}`Lab.flats`, {name Gamelib.Lab.pace}`Lab.pace`
*
  * {ref "balance-dial"}[Test if a choice of an amount is a real choice]
  * {name Gamelib.Lab.Dial.verdict}`Lab.Dial.verdict`, {name Gamelib.Lab.Dial.shift}`Lab.Dial.shift`, {name Gamelib.Lab.Dial.paired}`Lab.Dial.paired`
*
  * {ref "balance-two-sides"}[Compare the records of games between two sides, with draws and both seats]
  * {name Gamelib.Lab.plays}`Lab.plays`, {name Gamelib.Lab.Match}`Lab.Match`, {name Gamelib.Lab.rate}`Lab.rate`, {name Gamelib.Lab.bothSeats}`Lab.bothSeats`
*
  * {ref "balance-players"}[Let computer players test any game, and find a simple strategy that wins too often]
  * {name Gamelib.Lab.Game}`Lab.Game`, {name Gamelib.Lab.Player}`Lab.Player`, {name Gamelib.Lab.Player.slips}`Lab.Player.slips`, {name Gamelib.Lab.Player.reacts}`Lab.Player.reacts`
*
  * {ref "balance-strong"}[Check whether the balance holds for strong players]
  * {name Gamelib.Lab.Thinker}`Lab.Thinker`, {name Gamelib.Lab.climb}`Lab.climb`, {name Gamelib.Lab.verdict}`Lab.verdict`, {name Gamelib.Lab.exploit}`Lab.exploit`
*
  * {ref "balance-careers"}[Test growth and permanent upgrades over many runs]
  * {name}`Perk.issues`, {name}`Perk.offer`, {name}`Career.play`, {name}`Career.wonBy`
:::

# Proofs and recordings
%%%
tag := "tasks-proofs"
%%%

*Verification guide*

:::table +header
*
  * Task
  * API
*
  * {ref "verification-1-find-overlapping-rules"}[Find inputs that match multiple rows]
  * {name}`Decision.labels`, {name}`Decision.audit`
*
  * {ref "verification-input-agreement"}[Check a result with incomplete input]
  * {name}`Decision.agreement`, {name}`Decision.agreement_agreed_iff`
*
  * {ref "verification-readings"}[Test a rule when sources disagree]
  * {name}`Readings.verdict`, {name Gamelib.Readings.firstSeparating?}`Readings.firstSeparating?`, {name Gamelib.Readings.firstDecisive?}`Readings.firstDecisive?`, {name}`Readings.consistent`
*
  * {ref "verification-find-a-playable-route-to-a-choice"}[Find a path that selects a row or explain why it never wins]
  * {name}`Decision.branch`, {name}`Decision.blocker`, {name}`System.findTransition`
*
  * {ref "verification-check-every-natural-number"}[Prove exact coverage of all natural numbers]
  * {name}`Band.partitioned_iff`, {name}`Band.resolve`
*
  * {ref "verification-compare-two-versions-of-a-range-table"}[Find every range where a revised rule changes the result]
  * {name}`Band.diff`, {name}`Band.mapOutput`
*
  * {ref "verification-measure-the-impact-of-a-reward-change"}[Measure the share of players affected by a rule change]
  * {name}`Band.impact`, {name Gamelib.Band.affectedShare}`affectedShare`, {name Gamelib.Band.meanChange}`meanChange`, {name Gamelib.Band.meanAmong?}`meanAmong?`
*
  * {ref "verification-budget-compensation-for-a-reward-change"}[Budget compensation for a reward change]
  * {name}`Band.compensation`
*
  * {ref "verification-3-prove-that-a-goal-remains-reachable"}[Prove that every reachable state has a path to a goal]
  * {name}`Progress.issues`, {name}`Progress.safe`
*
  * {ref "verification-compose-design-requirements"}[Check requirements on an object]
  * {name}`Requirement`, {name}`Specification.Valid`
*
  * {ref "verification-first-failure"}[Check an offer and report the first failure]
  * {name}`Check.passes`, {name}`Check.firstFailure?`, {name}`Check.failures`
*
  * {ref "verification-distinguish-sampled-histories-from-exhaustive-checks"}[Prove that at least one trace exists and each trace meets its obligations]
  * {name}`Rulebook.Valid`
*
  * {ref "verification-rule-suite"}[Check a shared model with reusable rules and named failures]
  * {name Gamelib.RuleSuite.on}`RuleSuite.on`, {name Gamelib.RuleSuite.combine}`RuleSuite.combine`, {name Gamelib.RuleSuite.audit}`RuleSuite.audit`, {name Gamelib.RuleSuite.guardCases}`RuleSuite.guardCases`
*
  * {ref "verification-evaluation"}[Evaluate an artifact with external observations]
  * {name Gamelib.Evaluation.Request.task}`Request.task`, {name Gamelib.Evaluation.Request.responseSchema}`Request.responseSchema`, {name Gamelib.Evaluation.Request.evaluateJson}`Request.evaluateJson`, {name Gamelib.Evaluation.Request.evaluate}`Request.evaluate`
*
  * {ref "verification-check-revision"}[Detect a weaker timing check and track its dependencies]
  * {name}`Check.newlyAccepted`, {name}`Check.Refines`, {name Gamelib.DesignDoc.Brief.snapshot}`Brief.snapshot`, {name Gamelib.DesignDoc.Brief.auditCitations}`Brief.auditCitations`
*
  * {ref "verification-trace-design"}[Find rules affected by changes to Lean declarations]
  * {name Gamelib.DesignDoc.capture}`DesignDoc.capture`, {name Gamelib.DesignDoc.attach}`DesignDoc.attach`, {name Gamelib.RuleSuite.guardAffected}`RuleSuite.guardAffected`, {name Gamelib.RuleSuite.affected}`RuleSuite.affected`
*
  * {ref "verification-outcomes"}[Distinguish a cutoff from an exclusion]
  * {name Gamelib.Verification.Outcome.route}`Verification.Outcome.route`, {name Gamelib.Verification.Outcome.contact}`Verification.Outcome.contact`, {name Gamelib.Verification.Outcome.conclusive}`Verification.Outcome.conclusive`
:::

*Traces and recordings*

:::table +header
*
  * Task
  * API
*
  * {ref "verification-2-find-the-first-violation-in-a-trace"}[Find the first failure in an input trace]
  * {name}`System.monitor`, {name}`Failure`
*
  * {ref "verification-replay-projection"}[Prove that the pickup log matches every successful replay]
  * {name}`System.replay_projection`, {name}`System.runFrom_induct`, {name}`System.runFrom_cons_iff`
*
  * {ref "verification-find-a-shortest-contract-violation"}[Search for a shortest accepted run that violates a rule]
  * {name}`System.findBreach`
*
  * {ref "verification-search-several-checks-in-one-pass"}[Check several opening and transition rules in one search]
  * {name}`ReplayAudit.combine`
*
  * {ref "verification-button-availability"}[Check accepted and rejected inputs with different choices on each screen]
  * {name}`System.findInputIssueBy`, {name}`System.findInputIssueBy_sound`, {name}`System.diagnoseInputIssueBy`, {name}`System.diagnoseInputIssueBy_sound`
*
  * {ref "verification-inspect-the-first-stop-in-a-recording"}[Locate the first rejected input or failed transition]
  * {name}`ReplayAudit.inspect`, {name}`ReplayAudit.inspectFrom`, {name}`ReplayAudit.map`, {name}`ReplayReport.map`
*
  * {ref "verification-find-a-specific-first-error-or-rejection"}[Reproduce a specific error or rejected input]
  * {name}`ReplayAudit.findStop`, {name}`StopFilter`
*
  * {ref "verification-report-failures-after-the-first-error"}[Collect simultaneous and later errors in a replay]
  * {name}`ReplayAudit.collect`, {name}`ReplayAudit.ofLists`, {name}`ReplayAudit.filterEach`, {name Gamelib.ReplayAudit.timeline}`timeline`
*
  * {ref "verification-snapshot-regressions"}[Find when a warning appears, disappears or returns]
  * {name}`IssueDelta.between`, {name}`ReplayAudit.changes`, {name}`ReplayAudit.regressions`, {name}`ReplayAudit.changesBy`
*
  * {ref "verification-check-table"}[Locate failing rows and rules even when their labels repeat]
  * {name}`Check.tableFailures`, {name}`Check.firstTableFailure?`, {name}`Check.mem_tableFailures_iff`
*
  * {ref "verification-index-snapshot-warnings"}[Compare large warning lists by asset ID]
  * {name}`IssueDelta.addedBy`, {name}`IssueDelta.betweenBy`, {name}`ReplayAudit.changesBy`, {name}`ReplayAudit.regressionsBy`
*
  * {ref "verification-reproduce-an-exact-event-sequence"}[Reproduce a recorded sequence of signals]
  * {name}`System.signalRoute`
*
  * {ref "verification-reproduce-selected-events-or-complete-steps"}[Select an event channel or reconstruct inputs from observed steps]
  * {name}`System.mapSignals`, {name}`System.runFrom_translate`, {name}`Observation.capture`, {name}`Observation.reproduce`
*
  * {ref "verification-check-whether-a-recording-identifies-the-inputs"}[Check whether a recording identifies one input list or find an alternative route]
  * {name}`Observation.classifyRecording`, {name}`System.otherRoute`
*
  * {ref "verification-find-the-shortest-ambiguous-recording"}[Test a recording format for ambiguous input histories]
  * {name}`Observation.findAmbiguity`
*
  * {ref "verification-diagnose-a-recording-that-fails-to-replay"}[Find the longest reproducible prefix and distinguish an unreachable final state]
  * {name}`System.signalPrefix`, {name}`System.diagnoseSignals`
*
  * {ref "verification-seek-and-branch-a-gameplay-recording"}[Seek and branch a gameplay recording]
  * {name}`System.recording`, {name Gamelib.System.Recording.resume}`Recording.resume`, {name Gamelib.System.Recording.resume_error_input}`Recording.resume_error_input`, {name Gamelib.System.Recording.Reader.resume}`Reader.resume`
*
  * {ref "verification-advance-time-between-recorded-inputs"}[Advance time between inputs]
  * {name}`System.clockedRecording`, {name}`System.Clock.byTick`, {name}`System.Clock.pair`, {name Gamelib.System.Recording.prepare}`Recording.prepare`
*
  * {ref "verification-countdown-refills"}[Add time before a countdown expires]
  * {name Gamelib.System.Clock.countdownWithRefills?}`Clock.countdownWithRefills?`
*
  * {ref "verification-read-clock-and-input-signals-together"}[Read clock and input signals together]
  * {name Gamelib.System.Recording.Reader.signals}`Reader.signals`, {name Gamelib.System.Recording.signalsAt}`Recording.signalsAt`
*
  * {ref "verification-skip-silent-ticks-in-a-recording"}[Skip silent ticks between inputs]
  * {name Gamelib.System.Recording.Forecast}`Recording.Forecast`, {name Gamelib.System.Recording.Reader.sparseSignals}`Reader.sparseSignals`
*
  * {ref "verification-combine-timer-and-resource-signals"}[Combine timer and resource signals]
  * {name Gamelib.System.Clock.Cues.remaining}`Clock.Cues.remaining`, {name Gamelib.System.Clock.Cues.restored}`Clock.Cues.restored`, {name Gamelib.System.Clock.Cues.reached}`Clock.Cues.reached`
*
  * {ref "verification-switch-a-resource-rate-during-play"}[Switch a resource rate during play]
  * {name}`System.withModes`, {name Gamelib.System.Clock.byMode}`Clock.byMode`, {name Gamelib.System.Clock.Cues.byMode}`Clock.Cues.byMode`
*
  * {ref "verification-charge-for-a-mode-switch"}[Retry or skip a failed input while preserving earlier inputs at the same tick]
  * {name}`System.Checked.diagnose`, {name Gamelib.System.Checked.Interruption.retry}`Interruption.retry`, {name Gamelib.System.Checked.Interruption.repair?}`Interruption.repair?`
*
  * {ref "verification-pause-a-clock-without-blocking-input"}[Pause a clock without blocking input]
  * {name Gamelib.System.Clock.pausable}`Clock.pausable`, {name Gamelib.System.Clock.Cues.pausable}`Clock.Cues.pausable`
*
  * {ref "verification-summarize-a-long-replay"}[Summarize a replay in chunks]
  * {name}`System.foldSignals`, {name}`System.endpoint`
*
  * {ref "verification-keep-the-total-before-a-failed-input"}[Keep the event summary before a rejected input or rule violation]
  * {name}`System.monitorFold`, {name}`System.monitorFoldFrom`
:::

*Event cascades and predicted inputs*

:::table +header
*
  * Task
  * API
*
  * {ref "finite-commit-an-event-cascade"}[Commit a chain of reactions only if it finishes within budget]
  * {name}`Reaction`, {name}`System.react`
*
  * {ref "finite-correct-prediction"}[Correct a predicted input after the confirmed checkpoint]
  * {name}`System.predict`, {name}`System.Prediction.correct`, {name}`System.Prediction.correct_replay`, {name}`System.Prediction.correctMany`
*
  * {ref "finite-confirm-prediction"}[Append predicted inputs and release only newly confirmed events]
  * {name}`System.Prediction.extend`, {name}`System.Prediction.confirmBefore`, {name}`System.Prediction.confirmBefore_trans`, {name}`System.Prediction.extend_confirmBefore`
*
  * {ref "finite-pending-prediction"}[Resume at an absolute tick, buffer new inputs or keep a replay]
  * {name}`System.Prediction.compact`, {name}`System.Prediction.Live.start`, {name}`System.Prediction.Live.correctMany`, {name}`System.Prediction.Live.extend`
:::

*Stories, clues and mysteries*

:::table +header
*
  * Task
  * API
*
  * {ref "verification-detect-an-early-reveal"}[Detect a premature reveal in text, art or sound]
  * {name}`Disclosure.firstLeak?`, {name}`Disclosure.Safe`
*
  * {ref "verification-check-whether-clues-identify-a-guest"}[Check how many secrets remain possible after each clue]
  * {name}`Disclosure.possible`, {name}`Disclosure.firstBelow?`
*
  * {ref "verification-check-whether-one-guess-becomes-too-likely"}[Detect a guess that becomes too likely after a clue]
  * {name}`Disclosure.posterior`, {name}`Disclosure.posteriorProbability?`, {name}`Disclosure.firstRisk?`, {name}`Disclosure.firstExposure?`
*
  * {ref "verification-find-the-fewest-questions-needed-to-solve-a-mystery"}[Find scenarios that no question can distinguish]
  * {name}`Inquiry.ambiguity?`
*
  * {ref "verification-audit-an-inquiry"}[Trace a question tree and locate the first failing scenario]
  * {name}`Inquiry.trace`, {name}`Inquiry.traceWith`, {name}`Inquiry.Trace.spent`, {name}`Inquiry.firstIssue`
*
  * {ref "verification-minimize-the-cost-of-clues"}[Minimize the cost of clues or cap questions and spending together]
  * {name}`Inquiry.minimumCost?`, {name}`Inquiry.solveWith`, {name}`Inquiry.runWith`
*
  * {ref "verification-rule-out-a-short-question-budget"}[Rule out insufficient question and spending budgets]
  * {name}`Inquiry.depthBound`, {name}`Inquiry.budgetBound`
*
  * {ref "verification-contextual-dialogue"}[Change a dialogue page or ending with the current state]
  * {name Gamelib.Dialogue.Script.contextual}`Dialogue.Script.contextual`, {name Gamelib.Dialogue.Script.contextual_step}`Dialogue.Script.contextual_step`
*
  * {ref "verification-dialogue-knowledge"}[Find a line that reveals an unknown fact]
  * {name Gamelib.Dialogue.Script.auditKnowledgeAt}`Dialogue.Script.auditKnowledgeAt`, {name Gamelib.Dialogue.Script.auditKnowledge}`Dialogue.Script.auditKnowledge`, {name Gamelib.Dialogue.Script.conflict?}`Dialogue.Script.conflict?`, {name Gamelib.Dialogue.Script.auditKnowledge_spec}`Dialogue.Script.auditKnowledge_spec`
*
  * {ref "verification-story-measure"}[Measure choices, reading time and replay of a story]
  * {name Gamelib.Dialogue.Script.plays?}`Dialogue.Script.plays?`, {name Gamelib.Dialogue.Script.luck?}`Dialogue.Script.luck?`, {name Gamelib.Dialogue.Script.idleChoices?}`Dialogue.Script.idleChoices?`, {name Gamelib.Dialogue.Script.tally?}`Dialogue.Script.tally?`
:::

# Text, keys and focus
%%%
tag := "tasks-text"
%%%

*Dialogue, localization and captions*

:::table +header
*
  * Task
  * API
*
  * {ref "text-check-branching-dialogue"}[Write conditional dialogue and find a shortest path to a broken menu]
  * {name}`Dialogue.Script.choices`, {name}`Dialogue.Script.audit`
*
  * {ref "text-audit-grant"}[Find dialogue paths that skip or repeat a quest reward]
  * {name}`Dialogue.Script.auditReward`, {name}`Dialogue.Script.inspectReward`, {name}`Dialogue.Script.rewardIssue?`, {name}`Dialogue.Script.auditReward_spec`
*
  * {ref "text-check-whether-every-conversation-ends"}[Find a dialogue trap, replay a loop or bound every conversation]
  * {name}`Dialogue.Script.completion`
*
  * {ref "text-find-the-choice-that-closes-a-route"}[Check an ending list or find a choice that blocks an ending and a shortest alternative]
  * {name}`Dialogue.Script.endingAccess`, {name}`Dialogue.Script.auditEndings`, {name}`Dialogue.Script.endingId?`
*
  * {ref "text-find-a-missing-translation-during-play"}[Reproduce a translation or layout error on a playable path]
  * {name}`Dialogue.Script.auditText`
*
  * {ref "text-check-for-indistinguishable-replies"}[Find two visible replies that display the same label]
  * {name}`Dialogue.Script.auditLabels`
*
  * {ref "text-first-label-per-key"}[Apply scene labels before menu defaults]
  * {name}`firstByKey`, {name}`firstByKey_eq`, {name}`firstByKey_lookup`
*
  * {ref "text-group-lines-by-speaker"}[Group subtitle lines by speaker in delivery order]
  * {name}`groupValuesByKey`, {name}`groupValuesByKey_lookup`, {name}`groupValuesByKey_eq_groupByKey`
*
  * {ref "text-first-key-conflict"}[Find the first conflicting value for a key]
  * {name}`keyConflict?`, {name}`keyConflict?_eq_none_iff`
*
  * {ref "text-show-an-exact-fraction"}[Display a reduced fraction in localized text]
  * {name}`TextPart.format`
*
  * {ref "text-fit-translated-dialogue-into-a-text-box"}[Fit dialogue into a fixed number of lines]
  * {name}`LineWrap.fit`, {name}`Localizer.substitute`
*
  * {ref "text-size-one-dialogue-box-for-several-translations"}[Size one box for several translations]
  * {name}`LineWrap.sharedWidth`
*
  * {ref "text-check-one-playback-interval"}[Find a single playback interval that contains a caption]
  * {name}`Window.prepareEnclosures`, {name}`Window.EnclosureIndex.lookup?`, {name}`Window.prepareEnclosures_eq_none`
:::

*Keys, screens and input areas*

:::table +header
*
  * Task
  * API
*
  * {ref "controls-event-gaps"}[Check the time between events]
  * {name}`Cadence.checkGaps`, {name}`Cadence.firstGapViolation`
*
  * {ref "controls-constrain-a-repeating-event-by-its-deadlines"}[Constrain a repeating event by its deadlines]
  * {name}`Cadence.Schedule.fit`, {name Gamelib.Cadence.Schedule.periods}`Schedule.periods`, {name Gamelib.Cadence.Schedule.delays}`Schedule.delays`
*
  * {ref "controls-resolve-conflicts-between-buffer-recordings"}[Resolve conflicts between buffer recordings]
  * {name}`Band.fit`, {name}`Band.firstConflict?`, {name}`Band.singleRemovals`, {name}`Band.bestSettings`
*
  * {ref "controls-show-legal-settings"}[Show legal settings before the player chooses a value]
  * {name}`Band.feasibleRanges`, {name}`Band.feasibleRanges_spec`, {name}`Band.fit_ranges_eq`
*
  * {ref "controls-explain-why-live-controls-fail"}[Explain a failed live controller]
  * {name}`ResponseGame.challenges`, {name}`ResponseGame.impossible_iff`
*
  * {ref "layout-bold-menu"}[Check a bold menu with slanted plates and fast input]
  * {name}`Menu.Screen.issues`, {name}`Menu.Nav.issues`, {name}`Menu.Nav.quickest`, {name}`Menu.Change.issues`
*
  * {ref "modeling-map-pointer"}[Map a pointer between viewports]
  * {name}`Rect.mapPoint?`, {name}`Rect.mapPoint?_isSome`, {name}`Rect.mapPoint?_contains`, {name}`Rect.mapPoint?_self`
*
  * {ref "modeling-find-the-first-failing-pixel"}[Locate the first failure in row order]
  * {name}`Rect.firstRegionIssue`, {name}`Rect.firstRegionIssue_spec`
:::

*Settings, focus and dialogs*

:::table +header
*
  * Task
  * API
*
  * {ref "controls-restore-a-setting-after-changing-slider-steps"}[Restore a setting after changing slider steps]
  * {name}`Slider.nearest`, {name}`Slider.within`
*
  * {ref "controls-recover-a-previous-slider-position"}[Recover a previous slider position]
  * {name}`Slider.sources`, {name}`Slider.recover?`, {name}`Threshold.equalRange?`
*
  * {ref "controls-find-focus-traps-on-one-screen"}[Find unreachable widgets and focus traps by device]
  * {name}`Panel.focusPaths`
*
  * {ref "controls-dialog-focus-audit"}[Check focus inside a dialog for one device]
  * {name}`Panel.focusPlanAudit`, {name}`Panel.focusPlanAudit_spec`, {name}`Panel.CanNavigate`
*
  * {ref "controls-reproduce-focus-trap"}[Reproduce a focus trap with the fewest inputs]
  * {name}`Panel.diagnoseFocusTrap`, {name}`Panel.diagnoseFocusTrap_found`, {name}`Panel.diagnoseFocusTrap_subset`
*
  * {ref "controls-repair-focus"}[Repair a focus trap within a budget]
  * {name}`Panel.repairFocus?`, {name}`Panel.repairFocus_spec`, {name}`Panel.addFocusMoves`, {name}`Panel.addFocusMoves_replay`
*
  * {ref "controls-check-whether-a-device-can-perform-every-action"}[Verify access to each required action from every reachable focus position]
  * {name}`Panel.activationPath`, {name}`Panel.auditActions`
*
  * {ref "controls-activation-budget"}[Limit key presses per action from each reachable focus position]
  * {name}`Panel.diagnoseActivationBudget`, {name}`Panel.activationBudgetIssue?`, {name}`Panel.diagnoseActivationBudget_clear`
*
  * {ref "controls-minimize-presses-for-a-sequence-of-actions"}[Minimize presses across several actions]
  * {name}`Panel.actionSequence`
*
  * {ref "controls-follow-controller-focus-across-screens"}[Find the shortest setup for a broken controller key and inspect its cause]
  * {name}`Panel.diagnoseRequiredKeys`, {name}`Panel.firstKeyIssue`, {name}`Panel.diagnoseRequiredKeys_found`, {name}`Panel.diagnoseRequiredKeys_clear`
*
  * {ref "controls-key-outcomes"}[Check a key’s action, focus destination, emitted cues or rejection]
  * {name}`KeyOutcome`, {name}`Panel.keyOutcome`, {name}`Panel.keyOutcome_activate_iff`, {name}`Panel.firstKeyMismatch`
*
  * {ref "controls-input-parity"}[Compare confirm and click on the focused widget]
  * {name}`Panel.InputParity`, {name}`Panel.compareInputs`, {name}`Panel.InputParity.sameChange`, {name}`Panel.firstInputMismatch`
*
  * {ref "controls-restore-focus-through-nested-dialogs"}[Restore the opening widget after nested dialogs]
  * {name}`Panel.modalController`, {name}`Panel.modalStep`
*
  * {ref "controls-detect-unbounded-dialog-nesting"}[Check maximum nesting and repeatable dialog loops]
  * {name}`Panel.nesting`, {name}`System.focusOverflow`, {name}`Panel.findFocusGrowth`
:::

# Equipment and assets
%%%
tag := "tasks-assets"
%%%

*Equipment and assets*

:::table +header
*
  * Task
  * API
*
  * {ref "assets-unit-direction"}[Check a spotlight cone without rounding directions]
  * {name Gamelib.UnitDirection.ofVector}`UnitDirection.ofVector`, {name Gamelib.UnitDirection.cosine}`UnitDirection.cosine`, {name Gamelib.RootRatio.atLeast}`RootRatio.atLeast`, {name Gamelib.RootRatio.bounds?}`RootRatio.bounds?`
:::

*Inventory rules and mounts*

:::table +header
*
  * Task
  * API
*
  * {ref "assets-require-exactly-one-matching-accessory"}[Check properties of related objects]
  * {name}`Graph`, {name}`Rule.needs`, {name}`violations`
*
  * {ref "assets-check-a-character-and-its-mounted-assets"}[Check mounted assets, palettes and allowed slots]
  * {name}`Assembly.audit`, {name}`VisualRule`
*
  * {ref "assets-inspect-mounted-loadout"}[Check mounted revisions and compare the measured colors of a blade and its HUD icon]
  * {name Gamelib.AssetEvidence}`AssetEvidence`, {name Gamelib.Inspection.evidenceIssue?}`Inspection.evidenceIssue?`, {name Gamelib.Assembly.evidenceIssue?}`Assembly.evidenceIssue?`, {name Gamelib.AssetEvidence.index}`AssetEvidence.index`
*
  * {ref "assets-add-delays-along-a-mount-path"}[Check large catalogs for duplicates, missing links and cycles]
  * {name}`Assembly.prepareAudit`, {name}`Assembly.prepareAudit_errors`
*
  * {ref "assets-review-exceptions-across-game-states"}[Review exceptions across game states]
  * {name}`MountPlan.reviewWaivers`, {name Gamelib.MountPlan.reviewReachable}`reviewReachable`, {name Gamelib.MountPlan.activeWaivers}`activeWaivers`, {name Gamelib.MountPlan.activeReachable}`activeReachable`
*
  * {ref "assets-choose-a-theme-before-the-next-player-input"}[Choose a theme before seeing the player’s next move]
  * {name}`VariantPlan.strategy`, {name}`VariantPlan.display`
*
  * {ref "assets-budget-for-every-player-branch"}[Reserve enough for every playable theme change]
  * {name}`VariantPlan.budgetStrategy`, {name}`VariantPlan.budgetDisplay`
*
  * {ref "assets-find-the-minimum-live-budget"}[Find the minimum budget or bound it after a cutoff]
  * {name}`VariantPlan.minimumBudget`, {name}`VariantPlan.minimumBudget_spec`
:::

*Strike timing and equipment appearance*

:::table +header
*
  * Task
  * API
*
  * {ref "assets-check-impact-timing"}[Align impact sound with blade contact and the first spark, then diagnose conflicting windows]
  * {name Gamelib.MarkerFacts}`MarkerFacts`, {name Gamelib.MarkerFacts.time}`MarkerFacts.time`, {name Gamelib.MarkerFacts.lag}`MarkerFacts.lag`, {name Gamelib.MarkerFacts.lagWithin}`MarkerFacts.lagWithin`
*
  * {ref "assets-color-issues"}[Locate failed visual rules and inspect the RGB channels to change]
  * {name}`VisualRule.issues`, {name}`VisualRule.mem_issues`, {name}`VisualRule.Issue.channelEdits?`, {name}`VisualRule.channelEdits?_spec`
*
  * {ref "assets-check-equipped-model-and-icon"}[Find the first equipment change that leaves a stale model or HUD icon]
  * {name}`Assembly.readSlot`, {name}`Assembly.firstSlotIssue?`, {name}`Assembly.slotIssues`, {name}`System.firstStateIssue?`
*
  * {ref "assets-restore-equipped-icon"}[Check the equipped item and its rebuilt icon at each save point]
  * {name}`SaveCodec.checkRestore`, {name}`SaveCodec.firstRestoreIssue?`, {name}`SaveCodec.Restores`, {name}`SaveCodec.restores_iff_firstRestoreIssue`
:::

*Inventory transfers and attachments*

:::table +header
*
  * Task
  * API
*
  * {ref "assets-find-appearance-issue"}[Find a shortest route to a broken attachment or a visual mismatch]
  * {name}`Assembly.firstAppearanceIssue?`, {name}`Assembly.findAppearanceIssue`, {name}`Assembly.findAppearanceIssue_found`, {name}`Assembly.appearance_of_unreachable`
*
  * {ref "assets-check-a-carried-item-across-game-states"}[Check attachment and appearance changes across game states]
  * {name}`MountPlan.findIssue`, {name}`MountPlan.fullAudit`, {name}`Assembly.auditChange`
*
  * {ref "assets-detect-duplicated-or-lost-attachments"}[Detect lost or duplicated attachments]
  * {name}`MountPlan.attachmentLedger`, {name}`MountPlan.ledger`
*
  * {ref "assets-check-inventory-across-several-characters"}[Verify handoffs and required owners]
  * {name}`Assembly.attachmentPathsFor`, {name}`Assembly.attachmentPaths_nodup`, {name}`MountPlan.attachmentAudit`, {name}`MountPlan.ownerAudit`
*
  * {ref "assets-check-the-destination-slot-of-a-move"}[Verify recorded moves between slots]
  * {name}`MountPlan.placementAudit`, {name}`MountPlan.placementLedger`
*
  * {ref "assets-move-a-container-with-its-contents"}[Move a container with all nested items]
  * {name}`MountPlan.relocationAudit`, {name}`Relocation.check`
*
  * {ref "assets-mix-moves-with-grants-and-consumption"}[Mix container moves, grants and consumption]
  * {name}`MountPlan.editAudit`, {name}`PlacementEdit.check`, {name}`RelocationIssue.index?`, {name}`PlacementEdit.run_error`
*
  * {ref "assets-check-joins-and-departures-during-a-handoff"}[Check party changes and equipment together]
  * {name}`MountPlan.rosterAudit`, {name}`RosterEdit.check`, {name}`RosterIssue.index?`, {name}`RosterEdit.check_members`
*
  * {ref "assets-bring-equipment-into-and-out-of-the-party"}[Declare equipment on arrival or departure]
  * {name}`Loadout`, {name}`RosterEdit.joinWith`, {name}`RosterEdit.leaveWith`
*
  * {ref "assets-compare-mounted-assets"}[Compare IDs and visual properties across mounted parts]
  * {name}`Assembly.auditPairs`, {name}`MountPair.allPairs`
:::

*Catalog selection*

:::table +header
*
  * Task
  * API
*
  * {ref "assets-count-audit"}[Check a quota against several other quotas]
  * {name}`Assignment.CountRule.auditCounts`, {name}`Assignment.CountAudit`, {name}`Assignment.countProfiles`
*
  * {ref "assets-compatible-count-audit"}[Check a quota with incompatible items]
  * {name}`Assignment.CountRule.auditCompatibleCounts`, {name}`Assignment.compatibleCountProfiles`
*
  * {ref "assets-count-where"}[Audit a quota after checking the full selection]
  * {name}`Assignment.CountRule.auditCountsWhere`, {name}`Assignment.solveCountedExcept`
*
  * {ref "assets-charge-once-for-shared-resources"}[Limit or price distinct resources]
  * {name}`Assignment.Limit.distinct`, {name}`Assignment.Objective.shared`, {name}`Assignment.sharedKeys`, {name}`Assignment.forcedKeys`
*
  * {ref "assets-keep-several-budgets-while-minimizing-delay"}[Keep several budgets while minimizing delay]
  * {name}`Assignment.Limit`, {name}`Assignment.Limit.accepts`, {name}`Assignment.Limit.excess`, {name}`Assignment.minimizeWithin`
*
  * {ref "assets-check-metadata"}[Check image and sound metadata before loading]
  * {name Gamelib.AssetMetadata.audit}`AssetMetadata.audit`, {name Gamelib.AssetMetadata.png}`AssetMetadata.png`, {name Gamelib.AssetMetadata.wav}`AssetMetadata.wav`, {name Gamelib.AssetMetadata.wavCheckedMask}`wavCheckedMask`
:::

# Sound
%%%
tag := "tasks-sound"
%%%

*Sound feedback and beats*

:::table +header
*
  * Task
  * API
*
  * {ref "audio-check-feedback-on-accepted-and-rejected-inputs"}[Inspect the state and response at the first faulty input]
  * {name}`System.diagnoseInputIssue`, {name}`InputReport.route`, {name}`System.InputEvidence`, {name}`System.diagnoseInputIssue_sound`
*
  * {ref "audio-count-distinct-pulses-across-layers"}[Count distinct pulses and limit starts in a rolling window]
  * {name}`Window.runs`, {name}`Window.onsets`, {name}`Window.onsetOverloads`
*
  * {ref "audio-sample-a-timeline-by-subdividing-windows"}[Skip uniform intervals while sampling a timeline]
  * {name}`Window.sampleRuns`
*
  * {ref "audio-give-sound-and-effects-a-shared-period"}[Give sound and effects a shared period]
  * {name}`Cadence.Tracks.fit`, {name Gamelib.Cadence.Tracks.conflict}`Tracks.conflict`, {name Gamelib.Cadence.Timing.events}`Timing.events`
*
  * {ref "audio-count-channels-for-repeating-clips-across-a-window"}[Count channels for repeating clips across a window]
  * {name}`Cadence.Timing.bookings`, {name Gamelib.Cadence.Timing.demand}`Timing.demand`, {name Gamelib.Cadence.Timing.channels_iff}`Timing.channels_iff`
*
  * {ref "audio-size-a-bus-for-indefinite-playback"}[Size a bus for indefinite playback]
  * {name}`Cycle.activeCopies`, {name}`Cycle.peakCopies`, {name}`Cadence.Timing.peakDemand`, {name}`Cadence.Timing.firstDemand_eq_none_iff`
*
  * {ref "audio-combine-tracks-with-different-periods"}[Combine tracks with different periods]
  * {name}`Cadence.Mix.onBus`, {name}`Cadence.Mix.firstPeakTick`, {name}`Cadence.Mix.firstDemand_eq_none_iff`, {name}`Cadence.Mix.firstOverload?`
*
  * {ref "audio-find-the-beat-index-at-a-tick"}[Find the beat index at a tick]
  * {name}`Cycle.indexAt?`, {name}`Cycle.indices`, {name}`Cycle.before`, {name}`Cycle.count`
*
  * {ref "audio-schedule-two-events-on-each-pulse"}[Schedule two events on each pulse]
  * {name}`EventGrid`, {name}`EventGrid.indices`, {name}`EventGrid.waitTicks`, {name}`TransitionRule.earliestOnEvents?`
*
  * {ref "audio-find-the-first-simultaneous-start"}[Find the first simultaneous start]
  * {name}`Cycle.intersect`, {name}`Cycle.common`, {name}`Cadence.Mix.alignedStarts`
*
  * {ref "audio-align-a-scene-change-with-musical-beats"}[Align a scene change with musical beats]
  * {name}`TransitionRule.earliestOn?`, {name}`TransitionRule.earliestAligned?`, {name}`TransitionRule.onCycle`
*
  * {ref "audio-start-preparation-before-a-beat"}[Start preparation before a beat]
  * {name}`TransitionRule.plan?`, {name}`TransitionRule.requestFor?`, {name}`TransitionRule.withLead`
*
  * {ref "audio-hold-a-prepared-scene-until-the-beat"}[Hold a prepared scene until the beat]
  * {name}`TransitionRule.bufferedPlan?`, {name}`TransitionRule.minimumHold?`, {name}`TransitionRule.Plan.waitAfter`
*
  * {ref "audio-find-the-first-overlap-of-recurring-windows"}[Find the first overlap of recurring windows]
  * {name}`Cycle.Pulse.nextActive`, {name}`Cycle.Pulse.fromTick`, {name}`Cycle.Pulse.hasOverlapBy`, {name}`Cycle.Pulse.nextOverlap`
*
  * {ref "audio-size-a-bus-when-only-some-tracks-can-peak-together"}[Size a bus when only some tracks can peak together]
  * {name}`Cadence.Mix.peakDemand_pair`, {name}`Cadence.Mix.decomposition`, {name}`Cadence.Mix.overlapCount`, {name}`Cycle.Pulse.residues`
*
  * {ref "modeling-lane-chart"}[Check a chart with lanes for hands, difficulty and score]
  * {name}`LaneChart.plan?`, {name}`LaneChart.Chart.rate`, {name}`LaneChart.tally`
:::

*Voices and channels*

:::table +header
*
  * Task
  * API
*
  * {ref "audio-limit-overlapping-sounds-and-effects"}[Size an audio bus and identify overlapping clips]
  * {name}`Capacity.peak`, {name}`Capacity.peakPoint`, {name}`Capacity.peakDuring`, {name}`Capacity.peakPointDuring`
*
  * {ref "audio-debounce-sound-triggers"}[Suppress repeated sound triggers before booking voices]
  * {name}`Timeline.debounce`, {name}`Timeline.Debouncer.push`, {name}`Timeline.Debouncer.pushBatches`, {name}`Timeline.Debouncer.through`
*
  * {ref "audio-vary-footstep-cooldown"}[Change footstep cooldowns without losing earlier triggers]
  * {name}`Timeline.Debouncer.Bounded.start`, {name}`Timeline.Debouncer.Bounded.push`, {name}`Timeline.Debouncer.Bounded.lastAccepted?`, {name}`Timeline.Debouncer.Bounded.Issue`
*
  * {ref "audio-simulate-voice-stealing-on-an-audio-bus"}[Size a voice pool and identify the first dropped clip]
  * {name}`VoicePool.required`, {name}`VoicePool.firstLoss`, {name}`VoicePool.prepare`, {name}`VoicePool.frames`
*
  * {ref "audio-compare-voice-policy"}[Check channel counts, priorities and ties against a reference policy]
  * {name}`VoicePool.allocationIssue`, {name}`VoicePool.AllocationIssue`, {name}`VoicePool.SameAllocation`, {name}`VoicePool.allocationIssue_eq_none_iff`
*
  * {ref "audio-infer-channel-count"}[Infer every compatible voice limit from a recording]
  * {name}`VoicePool.Allocation.inferCapacity`, {name}`VoicePool.CapacityMatch.accepts`, {name}`VoicePool.Allocation.inferCapacity_spec`
*
  * {ref "audio-shared-recorded-capacity"}[Find a common channel count or two conflicting recordings]
  * {name}`VoicePool.CapacityMatch.shared`, {name}`VoicePool.CapacityMatch.shared_spec`, {name}`VoicePool.CapacityMatch.shared_accepts`, {name}`VoicePool.Allocation.inferCapacity_accepts`
*
  * {ref "audio-repair-voice-limits"}[Find a channel count that fails the fewest scene checks]
  * {name}`VoicePool.Limits.feasible?`, {name}`VoicePool.Limits.conflict?`, {name}`VoicePool.Limits.singleRepairs?`, {name}`VoicePool.Limits.failedAt`
*
  * {ref "audio-guarantee-a-minimum-playback-time"}[Guarantee minimum playback for selected sounds]
  * {name}`VoicePool.minimumFor`, {name}`VoicePool.shortfalls`
*
  * {ref "audio-choose-priorities-for-a-fixed-voice-limit"}[Compare sound priorities at a fixed voice limit]
  * {name}`VoicePool.bestPriority`, {name}`VoicePool.shortfallCost`
*
  * {ref "audio-share-one-priority-policy-across-scenes"}[Share one priority policy across scenes]
  * {name}`VoicePool.Scenario`, {name}`VoicePool.bestAcross`
*
  * {ref "audio-carry-playback-across-scene-transitions"}[Carry playback across scene transitions]
  * {name}`Booking.Segment.compile`
*
  * {ref "audio-require-playback-above-a-gain-threshold"}[Require playback above a gain threshold]
  * {name}`VoicePool.gainMinimum`, {name}`VoicePool.gainDurations`
*
  * {ref "audio-protect-dialogue-and-replace-the-oldest-ambience"}[Protect dialogue and replace the oldest ambience]
  * {name}`VoicePool.Admission.frames`, {name Gamelib.VoicePool.Stealing.victim_spec}`Stealing.victim_spec`
*
  * {ref "audio-grouped-voices"}[Limit overlapping footsteps while protecting dialogue]
  * {name}`VoicePool.Grouped`, {name}`VoicePool.Grouped.count`, {name}`VoicePool.Grouped.admit`, {name}`VoicePool.Admission.frames`
*
  * {ref "audio-grouped-capacity"}[Size a shared voice pool with fixed group limits]
  * {name}`VoicePool.Grouped.withCapacity`, {name}`VoicePool.Grouped.limits`, {name}`VoicePool.Grouped.leastForDurations`, {name}`VoicePool.Grouped.minimumFor`
*
  * {ref "audio-grouped-warning"}[Find a warning that disappears with more voices]
  * {name}`VoicePool.Grouped.frameLimits`, {name}`VoicePool.Grouped.frameLimits_passes`, {name}`VoicePool.Limits.minimum`, {name}`VoicePool.Limits.safeFrom`
*
  * {ref "audio-size-a-pool-with-protected-voices"}[Size a pool with protected voices and playback minimums]
  * {name Gamelib.VoicePool.Stealing.minimumFor}`Stealing.minimumFor`, {name Gamelib.VoicePool.Admission.shortfalls}`Admission.shortfalls`, {name Gamelib.VoicePool.Stealing.leastForDurations}`Stealing.leastForDurations`
*
  * {ref "audio-choose-effects-under-a-shared-budget"}[Maximize total value under a shared budget]
  * {name}`Capacity.allocate`, {name}`Capacity.frontier`
*
  * {ref "audio-play-every-clip-with-the-fewest-channels"}[Pack every clip into the fewest channels]
  * {name}`Booking.channels`
*
  * {ref "audio-route-clips-to-eligible-channels"}[Assign eligible channels or isolate a conflict]
  * {name}`Booking.routeChannels`, {name}`Booking.routeChannelsOrConflict`, {name}`Booking.channelOptions`, {name}`Booking.channelOptionsWith`
*
  * {ref "audio-keep-channel-changes-within-budget"}[Keep fixed channels and limit the cost of reassignments]
  * {name}`Booking.routePreferred`, {name}`Booking.routeWithin`
:::

*Volume, fades and music*

:::table +header
*
  * Task
  * API
*
  * {ref "audio-find-clip"}[Find the clip at a playback tick]
  * {name Gamelib.segmentAt?}`segmentAt?`, {name Gamelib.segmentBoundaries}`segmentBoundaries`
*
  * {ref "audio-crossfade-two-clips"}[Crossfade two clips]
  * {name}`Ramp.fraction`, {name}`Fade.progress_eq_fraction`, {name}`Fade.crossfade`, {name}`Fade.above`
*
  * {ref "audio-index-a-fixed-history"}[Seek repeatedly through a fixed history]
  * {name}`SnapshotLog.withIndex`
*
  * {ref "audio-find-the-peak-combined-gain"}[Find the peak combined gain across overlapping fades]
  * {name}`GainMix.peakTick`, {name}`GainMix.peak_le_iff`, {name}`VoicePool.PlaybackIndex.totalGain`
*
  * {ref "audio-duck-music-during-playback"}[Check music ducking during interrupted playback]
  * {name}`VoicePool.ducks`, {name}`Duck.Request.fixedAttack`, {name}`Duck.attenuation`, {name}`Duck.firstGap`
*
  * {ref "audio-change-volume-during-a-fade"}[Change volume during a fade]
  * {name}`GainMix.liveTotal`, {name Gamelib.GainMix.livePeak}`livePeak`, {name Gamelib.GainMix.liveFirstExcess}`liveFirstExcess`, {name}`Timed.firstFailure?`
*
  * {ref "audio-require-uninterrupted-playback-across-volume-changes"}[Require uninterrupted playback across volume changes]
  * {name}`GainMix.liveRuns`, {name}`Window.totalTicks`, {name}`Window.continuous`, {name}`Window.meetsDuration`
*
  * {ref "audio-keep-dialogue-above-background-music"}[Keep dialogue above background music]
  * {name}`GainMix.firstDeficit`, {name Gamelib.GainMix.Balance}`Balance`, {name}`Fade.knots`
*
  * {ref "audio-find-the-loudest-safe-background-mix"}[Find the loudest safe background mix]
  * {name}`GainMix.backgroundRange`, {name}`LinearLimit.solve`
*
  * {ref "audio-map-a-safe-range-to-slider-positions"}[Map a safe range to slider positions]
  * {name}`GainMix.backgroundSlider`, {name}`Slider.positions`, {name}`Slider.closest`
*
  * {ref "audio-fit-a-mix-to-a-gain-limit"}[Find the first gain excess and reduce the master volume]
  * {name}`GainMix.firstExcess`, {name}`GainMix.firstExcessWithValue`, {name}`GainMix.fit`
*
  * {ref "audio-keep-dialogue-fixed-while-reducing-music"}[Adjust music while keeping dialogue fixed]
  * {name}`GainMix.fitSlider`, {name}`GainMix.sliderVolume`
*
  * {ref "audio-find-the-range-that-preserves-required-sounds"}[Keep required sounds above a threshold within a mix budget]
  * {name}`GainMix.sliderRange`, {name}`GainMix.sliderRange_spec`
:::

# Loading, saves and playing together
%%%
tag := "tasks-systems"
%%%

*Loading and scene transitions*

:::table +header
*
  * Task
  * API
*
  * {ref "transitions-schedule-a-cut-under-audio-and-memory-limits"}[Schedule a cut under audio and memory limits]
  * {name}`LoadBudget.transitionRule`, {name}`TransitionRule.Resources.plan?`
*
  * {ref "transitions-query-one-calendar-at-many-ticks"}[Query active tasks at many ticks]
  * {name}`Capacity.index`, {name}`BookingIndex.lookup`, {name}`Capacity.auditIndex`, {name}`Capacity.AuditIndex.firstFailureDuring?`
*
  * {ref "transitions-first-request"}[Keep the first request for each asset]
  * {name}`distinctFirstBy`, {name}`distinctFirstBy_cons`, {name}`distinctFirst`, {name}`find_distinctFirstBy`
*
  * {ref "transitions-turn-damage"}[Sum damage per turn]
  * {name}`sumByKey`, {name}`sumByKey_lookup`, {name}`mem_sumByKey`
*
  * {ref "transitions-set-pieces"}[Count distinct items in each set]
  * {name}`countDistinctByKey`, {name}`countDistinctByKey_lookup`
*
  * {ref "transitions-missing-objectives"}[Find missing objectives before a scene change]
  * {name}`countDistinct`, {name}`completionRatio?`, {name}`missingDistinct`, {name}`completedAll`
*
  * {ref "transitions-catalog-size"}[Check a catalog with hidden objectives]
  * {name}`completedCatalog?`, {name}`completedCatalog?_none_iff`, {name}`completedCatalog?_some_iff`, {name}`completedCatalog?_true_iff`
*
  * {ref "transitions-count-wins"}[Count missions with at least one win]
  * {name}`countDistinctWhere`, {name}`countDistinctWhere_eq`
*
  * {ref "transitions-run-objectives"}[Complete every objective in one run]
  * {name}`completedAllWhere`, {name}`completedAllWhere_eq`, {name}`completedAllWhere_iff`
*
  * {ref "transitions-check-manifest"}[Check a delivery manifest]
  * {name}`matchesDistinct`, {name}`matchesDistinct_iff`
*
  * {ref "transitions-unique-winner"}[Award first place only to a sole winner]
  * {name}`uniqueBest?`, {name}`uniqueBest?_eq_some_iff`
*
  * {ref "transitions-agreed-checkpoint"}[Restore a checkpoint when the newest copies agree]
  * {name}`agreedBest?`, {name}`agreedBest?_eq_some_iff`
*
  * {ref "transitions-ready"}[Take eligible rows from a queue]
  * {name}`extractReady`, {name}`extractReady_fst`, {name}`extractReady_sublist`, {name}`extractReady_perm`
*
  * {ref "transitions-values-for"}[List the entries of one player]
  * {name}`valuesFor`, {name}`mem_valuesFor`
*
  * {ref "transitions-unique-checkpoint"}[Load one checkpoint per profile]
  * {name}`lookupUnique?`, {name}`lookupUnique?_eq_some_iff`
*
  * {ref "transitions-exclusive-controller"}[Check who controls a device]
  * {name}`lookupExclusive?`, {name}`lookupExclusive?_eq_some_iff`
*
  * {ref "transitions-roster-scores"}[Keep players with one score or load scores in roster order]
  * {name}`lookupUniqueMany?`
*
  * {ref "transitions-minimize-peak-memory-across-loading-windows"}[Minimize peak memory across loading windows]
  * {name}`Assignment.Objective.peakShared`, {name}`Capacity.peakBy`, {name}`Capacity.peakPointBy`, {name}`Capacity.peakTimeBy`
*
  * {ref "transitions-minimize-cumulative-memory-under-a-peak-limit"}[Minimize cumulative memory under a peak limit]
  * {name}`Assignment.Objective.totalShared`, {name}`Capacity.integralBy`
*
  * {ref "transitions-choose-between-keeping-and-reloading-an-asset"}[Choose between keeping and reloading an asset]
  * {name}`Assignment.Objective.acquisitions`, {name}`Capacity.acquisitionCost`
*
  * {ref "transitions-carry-assets-across-a-scene-transition"}[Carry assets across a scene transition]
  * {name}`Capacity.acquisitionsFrom`, {name}`Capacity.releasesFrom`, {name}`Assignment.Objective.acquisitionsFrom`
*
  * {ref "transitions-limit-loading-costs-across-consecutive-ticks"}[Limit loading costs across consecutive ticks]
  * {name}`Capacity.acquisitionWindows`, {name}`Assignment.Objective.peakAcquisitions`
*
  * {ref "transitions-keep-a-rolling-budget-across-scene-transitions"}[Keep a rolling budget across scene transitions]
  * {name}`LoadBudget.advance`, {name}`Assignment.Objective.peakAcquisitionsWithHistory`
*
  * {ref "transitions-resume-a-schedule-and-find-its-remaining-peak"}[Resume a schedule and find its remaining peak]
  * {name}`Booking.suffixAt`, {name}`Capacity.peakAfter`, {name}`Capacity.peakPointAfter`, {name}`Capacity.peakTimeAfter`
*
  * {ref "transitions-find-the-earliest-affordable-transition"}[Find the earliest affordable transition]
  * {name}`LoadBudget.earliestTransition?`, {name}`Threshold.firstBetween?`
*
  * {ref "transitions-find-a-cut-that-fits-graphics-audio-and-cue-timing"}[Find a cut that fits graphics, audio and cue timing]
  * {name}`LoadBudget.transitionRule`, {name}`TransitionRule.all`, {name}`TransitionRule.resolve`
*
  * {ref "transitions-allow-for-a-delayed-scene-change"}[Allow for a delayed scene change]
  * {name}`TransitionRule.firstFailure?`, {name}`TransitionRule.tolerate`, {name}`TransitionRule.longestWindow?`
*
  * {ref "transitions-minimize-the-cost-of-missed-transition-cues"}[Minimize the cost of missed transition cues]
  * {name}`TransitionRule.prefer`, {name}`TransitionRule.tradeoffs`, {name}`TransitionRule.withinPenalty`
*
  * {ref "transitions-reserve-memory-while-waiting-for-a-beat"}[Reserve memory while waiting for a beat]
  * {name}`Capacity.roomFor`, {name}`TransitionRule.storedPlan?`, {name}`TransitionRule.Plan.reserve`
*
  * {ref "transitions-budget-all-three-transition-phases"}[Budget all three transition phases]
  * {name}`TransitionRule.Resources.plan?`, {name Gamelib.TransitionRule.Resources.bookings}`Resources.bookings`, {name Gamelib.TransitionRule.Resources.requiredLimit}`Resources.requiredLimit`, {name Gamelib.TransitionRule.Resources.Fits}`Resources.Fits`
:::

*Replay and save data*

:::table +header
*
  * Task
  * API
*
  * {ref "systems-replay-a-failing-input"}[Replay an input sequence that violates a state check]
  * {name}`System.violation`, {name}`System.replay`, {name}`Check.failures`
*
  * {ref "systems-find-stale-equipment"}[Find a shortest input sequence that leaves an equipment slot out of sync]
  * {name}`Assembly.firstSlotFailure?`, {name}`Assembly.firstSlotFailure?_read`, {name}`Assembly.findSlotIssue`, {name}`Assembly.Index.findSlotIssue`
*
  * {ref "systems-partial-checkpoint"}[Restore a checkpoint without refunding retry costs]
  * {name}`Checkpoint.first`, {name}`Checkpoint.system`, {name}`Checkpoint.run_record`, {name}`Checkpoint.saved_origin`
*
  * {ref "systems-checkpoint-diagnosis"}[Find a retry that refunds elapsed time]
  * {name}`Checkpoint.findFailure`, {name}`Checkpoint.diagnose`, {name}`Checkpoint.findFailure_clear`
*
  * {ref "systems-checkpoint-record"}[Prove the timer formula for every trace through a search limit]
  * {name}`Checkpoint.findFailure_record`, {name}`RouteResult.ExcludesThrough`, {name}`RouteResult.Spec.excludes`, {name}`System.run_record`
:::

*Time trials, leaderboards and seasons*

:::table +header
*
  * Task
  * API
*
  * {ref "systems-save-a-time-trial-after-the-final-lap"}[Check lap order, resume a time trial and update personal records]
  * {name}`TimeTrial.run`, {name}`TimeTrial.finish`, {name Gamelib.TimeTrial.Result.updated}`Result.updated`
*
  * {ref "systems-rank-personal-bests-and-display-ties"}[Rank personal bests and show a player outside the top rows]
  * {name}`Leaderboard.rows`, {name}`Leaderboard.rankSorted`, {name}`Leaderboard.view`
*
  * {ref "systems-rank-lower-times-first"}[Rank lower times or penalties in their original units]
  * {name Gamelib.Leaderboard.Direction.lower}`Leaderboard.lower`, {name}`Leaderboard.rows`, {name}`Leaderboard.view`
*
  * {ref "systems-reuse-a-leaderboard-across-player-queries"}[Page through standings and center the display on a player]
  * {name Gamelib.Leaderboard.Direction.higher}`Leaderboard.higher`, {name}`Leaderboard.index`, {name Gamelib.Leaderboard.Index.page}`Index.page`, {name Gamelib.Leaderboard.Index.around}`Index.around`
*
  * {ref "systems-include-every-player-tied-at-a-cutoff"}[Include every player tied at a cutoff]
  * {name Gamelib.Leaderboard.Index.ranks}`Index.ranks`, {name Gamelib.Leaderboard.Index.rankCount}`Index.rankCount`, {name Gamelib.Leaderboard.Index.rankOffset}`Index.rankOffset`
*
  * {ref "systems-budget-rank-rewards-with-ties"}[Budget prizes and overlapping bonuses]
  * {name Gamelib.Leaderboard.Index.rewardBudget}`Index.rewardBudget`, {name}`Leaderboard.grants`
*
  * {ref "systems-close-a-season-after-a-submission-grace-period"}[Close play before the submission deadline]
  * {name}`Season.accepted`, {name}`Season.settle`, {name}`Season.settled_stable`
*
  * {ref "systems-reject-backdated-submissions-during-live-play"}[Reject backdated submissions and freeze results]
  * {name}`Season.beginLedger`, {name Gamelib.Season.Ledger.ingest}`Ledger.ingest`, {name Gamelib.Season.Ledger.advance}`Ledger.advance`
*
  * {ref "systems-claim-a-season-reward-as-one-bundle"}[Retry a season award without partial credit]
  * {name Gamelib.Leaderboard.Index.rewards}`Index.rewards`, {name}`Claims.bundles`, {name}`Claims.bundles_rollback`
*
  * {ref "systems-merge-a-batch-of-new-scores"}[Merge new scores without replaying earlier submissions]
  * {name Gamelib.Leaderboard.Index.update}`Index.update`, {name Gamelib.Leaderboard.Direction.update_eq}`Direction.update_eq`
*
  * {ref "systems-plurality"}[Count votes for the next map]
  * {name Gamelib.plurality}`plurality`, {name Gamelib.mem_plurality}`mem_plurality`
*
  * {ref "systems-producer-volume"}[Find the largest producers by volume]
  * {name Gamelib.weightedPlurality}`weightedPlurality`, {name Gamelib.voteWeight}`voteWeight`
*
  * {ref "systems-rank-by-ties"}[Rank a tied group by its head-to-head results]
  * {name Gamelib.tieKeys}`tieKeys`, {name Gamelib.rankByTies}`rankByTies`
*
  * {ref "systems-before-cutoff"}[Finish before a signal]
  * {name Gamelib.beforeCutoff?}`beforeCutoff?`, {name Gamelib.beforeCutoff?_append}`beforeCutoff?_append`
*
  * {ref "systems-count-streaks"}[Track the current and best streak]
  * {name Gamelib.streaks}`streaks`, {name Gamelib.StreakCount.step}`StreakCount.step`, {name Gamelib.weightedStreaks}`weightedStreaks`, {name Gamelib.keyStreaks}`keyStreaks`
*
  * {ref "systems-recent-mean"}[Keep recent entries and average valid times]
  * {name Gamelib.recent}`recent`, {name Gamelib.recentMean?}`recentMean?`
*
  * {ref "systems-recent-within"}[Keep replay blocks within a memory budget]
  * {name Gamelib.recentWithin}`recentWithin`, {name Gamelib.recentWithin_append}`recentWithin_append`
:::

*Recovery and save migration*

:::table +header
*
  * Task
  * API
*
  * {ref "systems-save-owner"}[Load a save only for its owner]
  * {name Gamelib.SaveSlot.readOwned?}`SaveSlot.readOwned?`
*
  * {ref "systems-recover-prebattle-save"}[Recover a damaged prebattle save without changing the regular save]
  * {name}`SaveSlots.latest?`, {name}`SaveSlots.latestValid?`, {name}`SaveSlots.write`, {name}`SaveSlots.index`
*
  * {ref "systems-check-a-save-format-for-lost-progress"}[Identify changed saves and pairs of states with identical data]
  * {name}`SaveCodec.findLoss`, {name}`SaveCodec.diagnoseLoss`, {name}`SaveCodec.diagnoseLossBy`, {name}`SaveCodec.findCollision`
*
  * {ref "systems-save-envelope"}[Check the version and checksum before decoding a save]
  * {name}`SaveCodec.enveloped`, {name}`SaveCodec.readEnvelope`, {name}`SaveCodec.enveloped_restores_iff`, {name}`SaveCodec.checkExact`
*
  * {ref "systems-check-gameplay-after-a-partial-save"}[Detect changed gameplay after a partial save]
  * {name}`SaveCodec.inspectReloads`, {name}`SaveCodec.firstLoss`, {name}`SaveCodec.findDrift`, {name}`Observation.findDifference`
*
  * {ref "systems-check-saves-across-game-versions"}[Check save compatibility across releases]
  * {name}`Migration.findFailure`, {name}`Migration.resume`
*
  * {ref "systems-check-converted-save"}[Detect lost progress or equipment before writing an upgraded save]
  * {name}`Migration.checkedConvert`, {name}`Migration.checkedWrite`, {name}`Migration.checkpointIssue?`, {name}`Migration.resume_checked`
*
  * {ref "systems-batch-save-upgrades"}[Convert existing saves and locate failed records]
  * {name}`Migration.checkedBatch`, {name}`Migration.conversionIssues`, {name}`Migration.checkedBatch_error_iff_head`
*
  * {ref "systems-search-save-upgrades"}[Find the shortest route to a broken checkpoint upgrade]
  * {name}`Migration.findCheckpointIssue`, {name}`Migration.findCheckpointIssueBy`, {name}`Migration.checkpoints_of_unreachable`
*
  * {ref "systems-count-a-submitted-run-only-once"}[Return the first accepted result on submission retries]
  * {name}`ReceiptBook.run`, {name}`ReceiptBook.Event.fresh`
*
  * {ref "systems-retry-a-timed-out-submission"}[Verify the queued keys and payloads after replaying a batch without dispatching it]
  * {name}`Outbox.enqueueMany_keys`, {name}`Outbox.enqueueMany_lookup`, {name}`Outbox.runFrom_enqueueMany`, {name}`Outbox.replay_enqueueMany`
*
  * {ref "systems-resume-a-queue-after-a-restart"}[Resume interrupted requests in order]
  * {name}`Outbox.recover`, {name}`Outbox.system`, {name}`Outbox.run_tickets`
*
  * {ref "systems-merge-receipts-from-two-devices"}[Reconcile accepted runs and report conflicting scores]
  * {name}`ReceiptBook.merge`, {name}`ReceiptBook.merge_runs_iff`
:::

*Multiplayer and balance*

:::table +header
*
  * Task
  * API
*
  * {ref "systems-rewind-shot"}[Judge a delayed shot against a past snapshot]
  * {name Gamelib.LagCompensation.receive}`LagCompensation.receive`, {name Gamelib.LagCompensation.receive_ok_iff}`LagCompensation.receive_ok_iff`, {name Gamelib.LagCompensation.receive_stale}`LagCompensation.receive_stale`
*
  * {ref "systems-stream-recovery"}[Resume an ordered stream after loss or expiry]
  * {name Gamelib.StreamRecovery.receive}`StreamRecovery.receive`, {name Gamelib.StreamRecovery.timeout?}`StreamRecovery.timeout?`, {name Gamelib.StreamRecovery.reconnect}`StreamRecovery.reconnect`
*
  * {ref "systems-recover-prediction"}[Recover missing inputs and prove prediction convergence]
  * {name Gamelib.System.Prediction.missingTicks}`System.Prediction.missingTicks`, {name Gamelib.System.Prediction.converge}`System.Prediction.converge`, {name Gamelib.System.Prediction.reconcile}`System.Prediction.reconcile`, {name Gamelib.System.Prediction.reconcile_ok}`System.Prediction.reconcile_ok`
*
  * {ref "systems-restore-snapshot"}[Restore a race after permanent input loss]
  * {name Gamelib.System.Prediction.Live.restore}`System.Prediction.Live.restore`, {name Gamelib.System.Prediction.Live.restore_covers}`System.Prediction.Live.restore_covers`
*
  * {ref "systems-team-belief"}[Choose a team plan under partial observation]
  * {name Gamelib.Belief.observe}`Belief.observe`, {name Gamelib.Belief.share}`Belief.share`, {name Gamelib.Belief.predict}`Belief.predict`, {name Gamelib.Belief.secure?}`Belief.secure?`
*
  * {ref "systems-team-learning"}[Update a noisy observation and optimize team decisions]
  * {name Gamelib.TeamLearning.posterior}`TeamLearning.posterior`, {name Gamelib.TeamLearning.bestPlan?}`TeamLearning.bestPlan?`, {name Gamelib.TeamLearning.Bandit.choose?}`TeamLearning.Bandit.choose?`
*
  * {ref "systems-meta-patches"}[Track strategy adoption across patches]
  * {name Gamelib.MetaDynamics.copyBetter}`MetaDynamics.copyBetter`, {name Gamelib.MetaDynamics.advance}`MetaDynamics.advance`, {name Gamelib.MetaDynamics.schedule}`MetaDynamics.schedule`, {name Gamelib.MetaDynamics.copyBetter_improves}`MetaDynamics.copyBetter_improves`
*
  * {ref "systems-strategy-population"}[Forecast multiple strategies and certify a fixed point]
  * {name Gamelib.Population.counts}`Population.counts`, {name Gamelib.Population.updateCounts}`Population.updateCounts`, {name Gamelib.Population.forecastCounts}`Population.forecastCounts`, {name Gamelib.Population.forecast_equilibrium}`Population.forecast_equilibrium`
*
  * {ref "systems-all-allocations"}[Check every opening strategy allocation]
  * {name Gamelib.Population.allSettleBy}`Population.allSettleBy`, {name Gamelib.Population.allSettleBy_spec}`Population.allSettleBy_spec`, {name Gamelib.Population.auditSettlement}`Population.auditSettlement`
*
  * {ref "systems-coupled-economy"}[Check a shared cap across two currencies]
  * {name Gamelib.CurrencyNetwork.stable}`CurrencyNetwork.stable`, {name Gamelib.CurrencyNetwork.stable_iff}`CurrencyNetwork.stable_iff`
*
  * {ref "systems-currency-network"}[Bound an entire currency network]
  * {name Gamelib.CurrencyNetwork.stable}`CurrencyNetwork.stable`, {name Gamelib.CurrencyNetwork.advance_within}`CurrencyNetwork.advance_within`
*
  * {ref "systems-market-convergence"}[Bound the time for prices and balances to settle]
  * {name Gamelib.LinearMarket.contracts}`LinearMarket.contracts`, {name Gamelib.LinearMarket.decay}`LinearMarket.decay`, {name Gamelib.LinearMarket.horizon}`LinearMarket.horizon`, {name Gamelib.LinearMarket.converge}`LinearMarket.converge`
*
  * {ref "systems-nonlinear-market"}[Distinguish nonlinear decay, cycles and rising prices]
  * {name Gamelib.MarketDynamics.converge}`MarketDynamics.converge`, {name Gamelib.MarketDynamics.diverge}`MarketDynamics.diverge`, {name Gamelib.MarketDynamics.classify}`MarketDynamics.classify`, {name Gamelib.MarketDynamics.oscillates}`MarketDynamics.oscillates`
*
  * {ref "systems-cover-a-bill"}[Pay a bill from several funds in order]
  * {name Gamelib.Budget.cover}`Budget.cover`, {name Gamelib.Budget.cover_shortfall}`Budget.cover_shortfall`, {name Gamelib.Budget.cover_conservation}`Budget.cover_conservation`, {name Gamelib.Budget.cover_length}`Budget.cover_length`
:::

*Prerequisites and progress*

:::table +header
*
  * Task
  * API
*
  * {ref "systems-missing-results"}[Check a reward with missing results]
  * {name Gamelib.Milestone.tally?}`Milestone.tally?`, {name Gamelib.Milestone.tallyFor?}`Milestone.tallyFor?`, {name Gamelib.Milestone.Tally.meets?}`Milestone.Tally.meets?`
*
  * {ref "systems-batch-purchase"}[Cancel payment and receipts if delivery fails]
  * {name}`Effect.batch`, {name}`Effect.batch_append`, {name}`Effect.batch_flatten`
*
  * {ref "systems-retry-a-reward-when-inventory-is-full"}[Retry blocked rewards and prevent duplicate claims]
  * {name}`Claims.system`, {name}`Claims.request`, {name}`System.run_receipts`
*
  * {ref "systems-diagnose-circular-prerequisites"}[Identify unlocks blocked by circular prerequisites]
  * {name Gamelib.Unlock.plan?}`Unlock.plan?`, {name}`Unlock.blocked`, {name}`Unlock.unreachable`
*
  * {ref "systems-saved-rewards"}[Check saved rewards after an upgrade]
  * {name}`Unlock.availability`, {name}`Unlock.newlyUsable`, {name}`Unlock.mem_newlyUsable`
*
  * {ref "systems-stage-chain"}[Open stages in order]
  * {name}`Unlock.chain`, {name}`Unlock.chain_grants`
*
  * {ref "systems-check-unlock-order"}[Check a submitted unlock order]
  * {name}`Unlock.replay`, {name}`Unlock.replayIndices`, {name}`Unlock.ReplayIssue`, {name}`Unlock.replay_spec`
*
  * {ref "systems-check-deadlines-and-eventual-progress"}[Check response deadlines and find states where progress can stall]
  * {name}`Response.obligations`, {name}`Progress.stalls`
:::

*Feedback, contrast and playback*

:::table +header
*
  * Task
  * API
*
  * {ref "systems-check-response-delays-and-repeated-flashes"}[Check flash timing and compare rolling windows with disjoint blocks]
  * {name}`CueRule.satisfied`, {name}`Quota.violations`, {name}`Quota.blocks`, {name}`Quota.sumViolations`
*
  * {ref "systems-check-a-complete-feedback-recording"}[Find unexpected cues after all feedback requirements pass]
  * {name}`CueRule.satisfied`, {name}`CuePlan.issues`
*
  * {ref "systems-linear-rgb-bytes"}[Decode linear RGB bytes with a custom channel function]
  * {name}`RGB.relativeLuminance`, {name}`RGB.relativeLuminance_bounds`
*
  * {ref "systems-translucent-srgb"}[Reuse a definite contrast result at higher precision]
  * {name}`SRGB.channel_refines`, {name}`SRGB.luminance_refines`, {name}`SRGB.contrast_stable`, {name}`SRGB.inkContrast_stable`
*
  * {ref "systems-trace-feedback-errors-to-replay-signals"}[Trace feedback errors to replay signals]
  * {name}`CueProgram.occurrences`, {name}`CueProgram.planSignals`, {name}`CuePlan.locate`
:::

*Trigger timing and cue attribution*

:::table +header
*
  * Task
  * API
*
  * {ref "systems-check-feedback-while-a-game-runs"}[Catch late or duplicated feedback during gameplay]
  * {name}`CuePlan.liveIssues`, {name}`CuePlan.replayAudit`
*
  * {ref "systems-generate-feedback-rules-from-actual-triggers"}[Generate response windows from gameplay events]
  * {name}`CueProgram.replayAudit`, {name}`CueSession`
*
  * {ref "systems-check-feedback-in-a-repeating-game"}[Search repeating games with bounded feedback windows]
  * {name}`CueProgram.watch`, {name Gamelib.CueProgram.findTickIssue}`findTickIssue`
*
  * {ref "systems-advance-several-feedback-ticks-per-input"}[Inspect simultaneous feedback failures]
  * {name}`CueTick.issues`, {name}`CueProgram.firstIssues`, {name}`CueProgram.firstIssues_append`
*
  * {ref "systems-find-the-earliest-failure-in-game-time"}[Find a selected first feedback failure by time and input count]
  * {name}`CueProgram.earliestIssue`, {name Gamelib.CueProgram.earliestIssueWithin}`earliestIssueWithin`, {name Gamelib.CueProgram.issueTradeoffs}`issueTradeoffs`, {name Gamelib.CueProgram.failureTime}`failureTime`
*
  * {ref "systems-check-match-result"}[Check a matchmaker's role assignment or prove a shortage]
  * {name}`Matching.checkResult`, {name}`Matching.checkResult_impossible`, {name}`Matching.solve`, {name}`Matching.solve_spec`
:::
