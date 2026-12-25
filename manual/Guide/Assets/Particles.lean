import VersoManual
import Gamelib.Presentation.Markers.Loop
import Gamelib.Presentation.ParticleBudget
import Gamelib.Presentation.ParticlePeak
import Gamelib.Presentation.ParticlePlayback
import Gamelib.Presentation.ParticleReport.Copies
import Gamelib.Presentation.ParticleReport.Launch
import Gamelib.Presentation.ParticleReport.Layers
import Gamelib.Presentation.ParticleReport.Overload
import Gamelib.Presentation.Particles.Peak
import Gamelib.Presentation.SpellEffect
import Gamelib.Time.WindowPeak

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Budget overlapping particle effects" =>
%%%
tag := "assets-budget-overlapping-particle-effects"
%%%

A landing emits four sparks immediately, plus a stream at `3/2` particles per tick for six ticks. Each spark lasts three ticks. A puff of haze adds three particles at tick 4. Haze costs twice as much per particle as sparks.

Import `Gamelib.Presentation.Particles.Peak`.

```lean
namespace AssetsExamples.BudgetOverlappingParticleEffects
open Gamelib Particle

def sparks : Emitter String where
  id := "sparks"
  start := 2
  burst := 4
  duration := 6
  count := 3
  period := 2
  lifetime := 3

def haze : Emitter String where
  id := "haze"
  start := 4
  burst := 3
  lifetime := 2

def effects := [sparks,haze]
def cost (source : String) := if source == "haze" then 2 else 1

#guard (List.range 11).map sparks.births == [0,0,5,2,1,2,1,2,0,0,0]
#guard sparks.live 9 == 2
#guard peak effects (fun _ => 1) == (4,11)
#guard peak effects cost == (4,14)
#guard firstOverload effects cost 10 == some 4
#guard firstOverload effects cost 14 == none

-- Reduce only the haze burst to fit ten units.
#guard peak [sparks,{haze with burst := 1}] cost == (4,10)
end AssetsExamples.BudgetOverlappingParticleEffects
```

The stream adds `count / period` each tick, starting on the burst tick. Whole particles spawn immediately and the fractional remainder carries forward. Set `phase` to the initial remainder in units of `1 / period`. With `phase := 1` and `period := 2`, the stream starts half a particle ahead. A zero duration still allows the burst.

Particles born at tick `t` occupy slots from `t` through `t + lifetime - 1`. The last sparks spawn at tick 7 and expire at tick 10. Use `Emitter.live` or `Particle.loadAt` to sample a tick directly, including the tail after emission stops. The cost is a fixed integer per live particle supplied by the designer. It estimates demand in the chosen units without measuring rendering time.

`Particle.schedule` groups births by emitter and tick. Repeated IDs share the cost function and contribute separately. To inspect the sources at an overloaded tick, call `Capacity.activeAt () (schedule effects) tick`. To list all overloaded intervals, use {ref "audio-limit-overlapping-sounds-and-effects"}[the capacity checks] with `Particle.budget limit cost`.

`Emitter.bookings_eq` proves that skipping empty spans produces the same batches as a tick scan. A dense stream still needs one booking per emitting tick. `Particle.schedule_load` proves agreement with direct samples at every tick. `peak_spec` gives the earliest maximum, with tick zero for an empty scene. `firstOverload_spec` locates the first strict excess or proves the limit holds throughout.

# Trigger particles from animation markers
%%%
tag := "assets-trigger-particles-from-animation-markers"
%%%

A footstep repeats at ticks 1, 4 and 7. Each puff starts two ticks later. Cancelling at tick 8 removes the pending puff at tick 9. The puff from tick 6 still occupies two slots through tick 9.

Import `Gamelib.Presentation.Markers.Loop`, `Gamelib.Presentation.Particles.Peak`.

```lean
namespace AssetsExamples.TriggerParticlesFromAnimationMarkers
open Gamelib Particle

def strideLoop : Window := ⟨0,3,by decide⟩
def steps : Timeline Nat String := [⟨1,"step"⟩]
def puffs (cue : String) : List (Emitter String) :=
  if cue == "step" then
    [{ id := "dust", start := 2, burst := 2, lifetime := 4 }]
  else []

def pending := trigger puffs (strideLoop.loopEvents steps 0 8)
def dust := Particle.stopAt pending 8

#guard pending.map Emitter.start == [3,6,9]
#guard dust.map Emitter.start == [3,6]
#guard (Particle.stopAt dust 10).map Emitter.start == [3,6]
#guard (Particle.stopAt dust 6).map Emitter.start == [3]
#guard firstOverload dust (fun _ => 1) 3 == some 6
#guard loadAt dust (fun _ => 1) 9 == 2
#guard loadAt dust (fun _ => 1) 10 == 0
end AssetsExamples.TriggerParticlesFromAnimationMarkers
```

Each template's `start` is a delay from the marker. `trigger` preserves marker order and duplicates. When reading markers in chunks, append the resulting lists. `trigger_append` proves that this gives the same effects as reading the combined timeline.

Use `Particle.stopAt` only when emission should end. It drops starts at or after the cut and stops new births from ongoing streams. Existing particles expire normally. `Particle.stopAt_stopAt` proves that the earlier cut wins in either order. `loadAt_stopAt` proves that earlier samples stay unchanged and the load never increases at any tick.

# Sample a late tick in a looping effect
%%%
tag := "assets-sample-a-late-tick-in-a-looping-effect"
%%%

Use `Particle.loopLoadAt` to check a single tick of a {ref "assets-repeat-markers-after-an-intro"}[repeating clip]. Each step below starts a puff two ticks later. At the sampled tick, the previous puff has one tick left. A new puff doubles the load unless emission stops at that tick.

Import `Gamelib.Presentation.ParticlePlayback`.

```lean
namespace AssetsExamples.SampleALateTickInALoopingEffect
open Gamelib Particle

def strideLoop : Window := ⟨0,3,by decide⟩
def steps : Timeline Nat Unit := [⟨1,()⟩]
def puffs (_ : Unit) : List (Emitter String) :=
  [{ id := "dust", start := 2, burst := 2, lifetime := 4 }]

def tick := 3 * 10^50 + 3
#guard loopLoadAt strideLoop steps puffs (fun _ => 1) tick == 4
#guard loopLoadAt strideLoop steps puffs (fun _ => 1) tick (cut := tick) == 2
#guard loopLoadAt strideLoop steps puffs (fun _ => 1) (tick+1) (cut := tick) == 0
end AssetsExamples.SampleALateTickInALoopingEffect
```

The sample and the optional cut use elapsed clip ticks. The sampler counts births through the sample and subtracts births that have expired. It visits each marker and its templates once. Arithmetic costs depend on the size of the numbers and the rate denominator. Neither long lifetimes nor long emission streams require enumerating repeats.

A single burst has no partial repeats, even if particles survive for many loops. Here one particle expires just as a new one arrives.

Import `Gamelib.Presentation.ParticlePlayback`.

```lean
namespace AssetsExamples.SampleALateTickInALoopingEffect2
open Gamelib Particle

def cycle : Window := ⟨0,3,by decide⟩
def loops := 10^50
def trail (_ : Unit) : List (Emitter Nat) :=
  [{ id := 1, start := 0, lifetime := 3*loops, positive := by decide, burst := 1 }]

#guard loopLoadAt cycle [⟨0,()⟩] trail id (3*loops) == loops
#guard loopLoadAt cycle [⟨0,()⟩] trail id (3*loops) (cut := 3*loops) == loops-1
end AssetsExamples.SampleALateTickInALoopingEffect2
```

`Emitter.birthStop` gives an exclusive bound on birth ticks. If all births occur at the start, it returns `start + 1` even for a long stream.

`loopLoadAt_uncut` proves agreement with replay from tick zero. `loopLoadAt_eq` proves agreement with replay followed by `Particle.stopAt` for any cut. For a peak or the first overloaded tick across a finite scene, use {ref "assets-budget-overlapping-particle-effects"}[the schedule checks].

# Count overlapping fractional streams
%%%
tag := "assets-count-overlapping-fractional-streams"
%%%

Use `Emitter.cycleLive` when a fixed cadence triggers an emitter. A new stream starts every tick below. Each stream adds `2/3` of a particle per tick with an initial remainder of `1/3`. At tick 5, the six streams have produced 1, 1, 2, 3, 3 and 4 particles, counting from newest to oldest. Four of the 14 have expired. Cutting at tick 5 also prevents four births.

Import `Gamelib.Presentation.ParticlePlayback`.

```lean
namespace AssetsExamples.CountOverlappingFractionalStreams
open Gamelib Particle

def cadence : Cycle := ⟨0,1,by decide⟩
def spray : Emitter Unit where
  id := ()
  start := 0
  lifetime := 3
  duration := 10^50
  count := 2
  period := 3
  phase := 1

#guard spray.cycleBirthsBefore cadence 6 == 14
#guard spray.cycleLive cadence 5 == 10
#guard spray.cycleLive cadence 5 (cut := 5) == 6
#guard Series.floorSum 6 2 3 3 == 14
end AssetsExamples.CountOverlappingFractionalStreams
```

`cycleBirthsBefore` excludes its endpoint. Each repeat starts with its own phase. The calculation adds `Emitter.total` for completed streams and uses `Series.floorSum n step base denom` for the remaining streams. This function sums `(step*i + base) / denom` for indices 0 through `n-1`, rounding each term down. Its recursion follows the Euclidean algorithm. A zero denominator yields zero under Lean's natural division. Emitters require a positive period.

`Series.floorSum_eq` proves agreement with summing the terms individually. `Emitter.cycleLive_eq` proves that the result matches sampling every triggered emitter with the same cut.

# Find a peak and the first tick over budget
%%%
tag := "assets-window-peak"
%%%

An effect adds one light every three ticks until twelve lights are on. The scene has room for eight. Tick 27 needs the ninth light. The load reaches twelve at tick 36 and stays there.

Import `Gamelib.Time.WindowPeak`.

```lean
namespace AssetsExamples.WindowPeak
open Gamelib

def lights (t : Nat) := min 12 (t / 3)
def cap (_ b : Nat) := lights (b-1)

theorem covers (a b t : Nat) (_ : a ≤ t) (hi : t < b) : lights t ≤ cap a b := by
  unfold cap lights
  omega

def scene : Window := ⟨0,120,by decide⟩
#guard scene.peakBy lights cap covers == (36,12)
#guard scene.firstAbove lights cap covers 8 == some 27
#guard scene.firstAbove lights cap covers 12 == none
end AssetsExamples.WindowPeak
```

Supply a score at each tick and an upper bound for each half-open interval. Here the load never drops, so the final included tick gives a valid bound. For a load that rises and falls, the final tick can miss a spike. Lean checks the bound proof in both calls.

The search skips a range when its bound cannot beat the best score so far. A loose bound can require a full scan. `Window.peakBy_eq` and `Window.firstAbove_eq` prove that changing the bound preserves the result when both bounds cover every interval.

# Size a particle pool for indefinite playback
%%%
tag := "assets-size-a-particle-pool-for-indefinite-playback"
%%%

The loop alone needs four slots. An opening flash costs eight slots and overlaps the first puff at tick 2. A budget of nine fails even though it covers every later repetition.

Import `Gamelib.Presentation.ParticlePeak`.

```lean
namespace AssetsExamples.SizeAParticlePoolForIndefinitePlayback
open Gamelib Particle

def clipLoop : Window := ⟨2,5,by decide⟩
def cues : Timeline Nat String := [⟨1,"flash"⟩,⟨2,"puff"⟩]
def effects (cue : String) : List (Emitter Nat) :=
  if cue == "flash" then [{ id := 2, start := 0, lifetime := 3, burst := 4 }]
  else [{ id := 1, start := 0, lifetime := 4, burst := 2 }]

def demand := loopPeak clipLoop cues effects id
#guard (loopPeak clipLoop [⟨2,"puff"⟩] effects id).2 == 4
#guard demand.2 == 10
#guard loopLoadAt clipLoop cues effects id demand.1 > 9
#guard loopWindowLoad clipLoop cues effects id 5 9 == 6
#guard loopPeakIn clipLoop cues effects id ⟨5,9,by decide⟩ == (5,4)
#guard loopPeakIn clipLoop cues effects id ⟨6,10^50,by decide⟩ == (8,4)

example (budget : Nat) (fits : demand.2 ≤ budget) (t cut : Nat) :
    loopLoadAt clipLoop cues effects id t cut ≤ budget :=
  (loopPeak_cuts_iff clipLoop cues effects id budget).mp fits t cut
end AssetsExamples.SizeAParticlePoolForIndefinitePlayback
```

`loopPeak` returns a tick that attains the highest load and the load at that tick. Earlier ties are possible. `loopPeak_le_iff` covers every tick of uninterrupted playback. `loopPeak_cuts_iff` covers every tick and every shared cutoff, including the tail after cancellation.

Use `loopPeakIn` for the earliest maximum in a half-open window of elapsed ticks. Particles born before the window still count. At tick 5, the puff from tick 2 overlaps the new puff. They cost four slots together. Starting the query at tick 6 moves the first peak to tick 8.

`loopWindowLoad` counts the cost of every particle alive at any point in the window, once per particle. The three puffs touching `[5,9)` cost six slots in total. At most four slots are busy at once. Empty and reversed intervals return zero.

One period later, a repeating emitter contributes the previous load plus any survivors from the first copy. Only a one-time intro effect can lose particles across that step. The all-time search covers tick zero, possible losses from the intro, and one period after the first copies expire. A window query also skips repeated periods once the load has settled.

Both searches split large intervals. They skip an interval when its `loopPeakBound` cannot beat the best sample. The search probes the middle and end of a range before descending, keeping earlier ties eligible. Several sources with peaks at different times can still require a tick-by-tick search.

# Diagnose the first particle overload
%%%
tag := "assets-diagnose-the-first-particle-overload"
%%%

A flash costs four slots. A puff adds two slots at tick 2 and three more at tick 3. The peak costs nine slots, but a budget of five already fails at tick 2. The report lists the two sources active at that first failure.

Import `Gamelib.Presentation.ParticleReport.Overload`.

```lean
namespace AssetsExamples.DiagnoseTheFirstParticleOverload
open Gamelib Particle

def clipLoop : Window := ⟨2,5,by decide⟩
def cues : Timeline Nat String := [⟨1,"flash"⟩,⟨2,"puff"⟩]
def effects (cue : String) : List (Emitter String) :=
  if cue == "flash" then [{ id := "glow", start := 0, lifetime := 3, burst := 2 }]
  else [{ id := "dust", start := 0, lifetime := 4, burst := 2 },
        { id := "dust", start := 1, lifetime := 1, burst := 3 }]
def cost (id : String) := if id == "glow" then 2 else 1

def report := loopOverloadReport clipLoop cues effects cost 5
#guard (loopPeak clipLoop cues effects cost).2 == 9
#guard report.map (fun r => (r.tick,r.load)) == some (2,6)
#guard report.map (fun r => r.contributions.map fun row =>
  (row.marker.event,row.source,row.count,row.load)) ==
  some [("flash","glow",2,4),("puff","dust",2,2)]
#guard firstLoopOverload clipLoop cues effects cost 6 == some 3
#guard firstLoopOverloadIn clipLoop cues effects cost ⟨4,7,by decide⟩ 5 == none
#guard loopOverloadReportUntil clipLoop cues effects cost 2 5 == none

def tailWindow : Window := ⟨4,7,by decide⟩
def tailReport := loopOverloadReportIn clipLoop cues effects cost tailWindow 1 (cut := 3)
#guard tailReport.map (fun r => (r.tick,r.load)) == some (4,2)
#guard (loopContributionsUntil clipLoop cues effects cost 4 3).map (·.source) == ["dust"]
#guard loopOverloadReportIn clipLoop cues effects cost tailWindow 2 (cut := 3) == none
end AssetsExamples.DiagnoseTheFirstParticleOverload
```

`firstLoopOverload` returns the earliest tick strictly above the limit. `firstLoopOverloadIn` restricts the search to a half-open window. Earlier particles still count. The search caps scores at one unit above the limit so all violations tie and the earliest wins.

Use `loopContributions` to inspect any tick. Each row combines all live repeats of one marker and one emitter template. Rows follow declaration order and omit zero costs. The zero-based `markerIndex` and `templateIndex` distinguish duplicate declarations. `loopContributions_source` verifies both lookups. `loopContributions_sum` proves the rows account for the full load.

`loopOverloadReportUntil` stops births at the supplied cut. `loopLoadAt_tail` proves that the load can only stay level or fall after the last allowed birth tick. A missing report therefore covers the entire tail. To request only the failing tick, use `firstLoopOverloadUntil`.

Use `loopOverloadReportIn` to check a half-open observation window. The optional `cut` defaults to the window end. With births disabled from tick 3, two dust particles born at tick 2 remain at tick 4. They exceed a one-slot limit at the first observed tick. A two-slot limit covers the whole window.

For a single sample, import `Gamelib.Presentation.ParticleReport.Contributions`. The last two arguments to `loopContributionsUntil` are the observation tick and the exclusive birth cutoff, in the same order as `loopLoadAt`. The rows retain the original marker and template indices even after emission stops.

# Fit synchronized effects into a particle budget
%%%
tag := "assets-loop-copy-limit"
%%%

A beacon uses eight slots on the first tick of each cycle. Each player adds a three-slot trail on the third tick. Three players fit in a ten-slot pool because the beacon and trails peak at different times. A fourth player would raise the load to twelve at tick 2.

Import `Gamelib.Presentation.ParticleReport.Copies`, `Gamelib.Presentation.ParticleReport.Overload`.

```lean
namespace AssetsExamples.LoopCopyLimit
open Gamelib Particle

def cycle : Window := ⟨0,4,by decide⟩
def cues : Timeline Nat String := [⟨0,"beacon"⟩,⟨2,"trail"⟩]
def effects (cue : String) : List (Emitter String) :=
  [{ id := cue, start := 0, lifetime := 1, burst := 1 }]
def fixed (id : String) := if id == "beacon" then 8 else 0
def player (id : String) := if id == "trail" then 3 else 0

#guard loopCopyLimit cycle cues effects fixed player 10 == .maximum 3
#guard loopCopyLimit cycle cues effects fixed player 7 == .infeasible
#guard loopCopyLimit cycle cues effects fixed (fun _ => 0) 10 == .unlimited
#guard (loopOverloadReport cycle cues effects (copyCost fixed player 4) 10).map
  (fun r => (r.tick,r.load)) == some (2,12)
end AssetsExamples.LoopCopyLimit
```

{name Gamelib.Particle.loopCopyLimit}`Particle.loopCopyLimit` takes two per-particle costs. The fixed cost applies once. Each synchronized copy adds the second cost. A source can contribute to both. Use separate marker times for effects with different phases.

A result of `.maximum 0` means the fixed layer fits alone. With `.infeasible`, even that layer exceeds the budget. An additional layer with zero peak permits unlimited copies if the fixed layer fits.

{name Gamelib.Particle.loopCopyLimit_iff}`Particle.loopCopyLimit_iff` characterizes the safe counts for every tick and every shared emission cutoff. The search divides the budget by one copy's peak to bound the count, then uses binary search on the combined peak. Pass {name Gamelib.Particle.copyCost}`Particle.copyCost` to {ref "assets-diagnose-the-first-particle-overload"}[the overload report] to locate the first failure for a proposed count.

# Budget effects that start independently
%%%
tag := "assets-independent-particle-loops"
%%%

A beacon costs eight slots every four ticks. A trail costs three every five ticks. With a pool of fifteen slots, any two trails fit alongside the beacon. A third trail can push the total to seventeen. The example constructs launch times that produce that overload.

Import `Gamelib.Presentation.ParticleReport.Layers`.

```lean
namespace AssetsExamples.IndependentParticleLoops
open Gamelib Particle

def layer (period : Window) (offset slots : Nat) :=
  loopLayer period [⟨offset,()⟩]
    (fun _ => [{ id := (), start := 0, lifetime := 1, burst := slots }])
    (fun _ => 1)

def beacon := layer ⟨0,4,by decide⟩ 0 8
def trail := layer ⟨0,5,by decide⟩ 2 3
def tick := beacon.alignmentTick trail

#guard beacon.copyLimit trail 15 == .maximum 2
#guard beacon.combined trail (beacon.align tick)
  (List.replicate 3 (trail.align tick)) tick == 17
#guard beacon.combined trail ⟨2,10⟩ [⟨0,2⟩,⟨0,3⟩,⟨4,9⟩] 2 == 11
end AssetsExamples.IndependentParticleLoops
```

Each {name Gamelib.Particle.Launch}`Particle.Launch` gives a global start and an exclusive global emission cutoff. In the last check, the first trail stops before its first birth and the third has yet to start. The second trail contributes three slots alongside the beacon. Particles born before a cutoff can survive it.

{name Gamelib.Particle.LoopLayer.copyLimit_iff}`Particle.LoopLayer.copyLimit_iff` covers every start, cutoff and observation tick. The base launch can move too. {name Gamelib.Particle.LoopLayer.combined_align}`Particle.LoopLayer.combined_align` proves that shifting the starts to align the local peaks attains the bound. If launch order is constrained, the limit remains safe but can exclude feasible counts. For a shared clock and cutoff, use {ref "assets-loop-copy-limit"}[the synchronized calculation].

# Bound particle load during a launch window
%%%
tag := "assets-launch-peak"
%%%

A trail starts at tick 2, 3 or 4. It emits two particles one tick later and eight particles four ticks later. A pool has eleven slots, including three reserved for other effects. Four trails fit during ticks 3 through 5. Extending the check through tick 6 brings the larger burst into view and reduces capacity to one.

Import `Gamelib.Presentation.ParticleReport.Launch`.

```lean
namespace AssetsExamples.LaunchPeak
open Gamelib Particle

def cycle : Window := ⟨0,6,by decide⟩
def cues : Timeline Nat Nat := [⟨1,2⟩,⟨4,8⟩]
def effects (n : Nat) : List (Emitter Unit) :=
  [{ id := (), start := 0, lifetime := 1, burst := n }]
def starts : Window := ⟨2,5,by decide⟩
def peak := launchPeakIn cycle cues effects (fun _ => 1) starts
def capacity := launchCopyLimitIn cycle cues effects (fun _ => 1) starts

#guard peak ⟨3,6,by decide⟩ == ⟨3,⟨2,4⟩,2⟩
#guard peak ⟨5,6,by decide⟩ == ⟨5,⟨4,6⟩,2⟩
#guard peak ⟨3,7,by decide⟩ == ⟨6,⟨2,7⟩,8⟩
#guard capacity ⟨3,6,by decide⟩ 3 11 == .maximum 4
#guard capacity ⟨3,7,by decide⟩ 3 11 == .maximum 1
def risk := firstLaunchOverloadIn cycle cues effects (fun _ => 1) starts ⟨3,7,by decide⟩ 3 11
#guard risk 1 == none
#guard risk 2 == some ⟨6,⟨2,7⟩,19⟩
#guard risk 5 == some ⟨3,⟨2,4⟩,13⟩
end AssetsExamples.LaunchPeak
```

Both windows exclude their stop tick. Use a one-tick observation window to query a single frame. {name Gamelib.Particle.launchPeakIn_spec}`Particle.launchPeakIn_spec` proves that the report gives the earliest peak and the latest start that attains it at that tick. Its emission cutoff falls one tick after the observation.

{name Gamelib.Particle.launchCopyLimitIn_iff}`Particle.launchCopyLimitIn_iff` covers every combination of starts in the specified window and arbitrary emission cutoffs. All copies may start together. The reservation stays constant throughout the observation window. To include later particle lifetimes, extend the observation window.

With five trails, the first excess occurs at tick 3 with thirteen slots in use. Waiting for the largest burst would miss this earlier failure. {name Gamelib.Particle.firstLaunchOverloadIn_spec}`Particle.firstLaunchOverloadIn_spec` proves that every permitted schedule fits before the reported tick. At that tick, repeating the reported launch for every copy attains the largest possible total, including the reservation. If the reservation alone exceeds the budget, the first observation already fails even with zero copies.

# Trace an overload to its particle emitters
%%%
tag := "assets-launch-contributions"
%%%

Two copies of a loop share a pool with three reserved slots. Each copy emits a flash and two identical puffs. The puffs share an ID, so the report uses template indices to distinguish them. At tick 5 the two flashes cost eight slots and the four puffs cost four. The reservation brings the total to fifteen.

Import `Gamelib.Presentation.ParticleReport.Launch`.

```lean
namespace AssetsExamples.LaunchContributions
open Gamelib Particle

def cycle : Window := ⟨0,6,by decide⟩
def cues : Timeline Nat Unit := [⟨0,()⟩]
def puff : Emitter String := { id := "puff", start := 1, lifetime := 3, burst := 1 }
def effects (_ : Unit) : List (Emitter String) :=
  [{ id := "flash", start := 0, lifetime := 2, burst := 1 },puff,puff]
def cost (id : String) := if id == "flash" then 4 else 1

def risk := firstLaunchOverloadIn cycle cues effects cost ⟨4,7,by decide⟩ ⟨4,9,by decide⟩ 3 12 2
def rows (x : Launch) (t : Nat) :=
  (launchContributions cycle cues effects cost x t 2).map fun r =>
    (r.templateIndex,r.source,r.count,r.load)

#guard risk == some ⟨5,⟨4,6⟩,15⟩
#guard risk.map (fun r => rows r.launch r.tick) ==
  some [(0,"flash",2,8),(1,"puff",2,2),(2,"puff",2,2)]
#guard rows ⟨4,6⟩ 6 == [(1,"puff",2,2),(2,"puff",2,2)]
#guard rows ⟨4,6⟩ 8 == []
end AssetsExamples.LaunchContributions
```

Pass the same copy count to both calls. The report describes the schedule that reproduces {ref "assets-launch-peak"}[the first possible excess]. Each row aggregates all live repetitions across those copies. Zero-cost rows drop out. Global time controls the launch and cutoff. The marker time in each row stays local to the loop.

{name Gamelib.Particle.mem_launchContributions}`Particle.mem_launchContributions` relates each positive row to its zero-based marker and template indices. {name Gamelib.Particle.firstLaunchOverloadIn_total}`Particle.firstLaunchOverloadIn_total` proves that the reservation plus the row loads equals the reported total.

# Bound a dense particle stream
%%%
tag := "assets-bound-a-dense-particle-stream"
%%%

A stream adds `2/3` of a particle per tick for 120 ticks. It produces 80 particles in total. Each particle lives for four ticks, so at most three are alive together. A pool of three suffices if the stream repeats every 123 ticks. Starting another stream every tick instead requires 320 slots at full load.

Import `Gamelib.Presentation.ParticlePeak`.

```lean
namespace AssetsExamples.BoundADenseParticleStream
open Gamelib Particle

def stream : Emitter Unit :=
  { id := (), start := 0, lifetime := 4, duration := 120, count := 2, period := 3 }
def clipLoop : Window := ⟨0,123,by decide⟩
def cue : Timeline Nat Unit := [⟨0,()⟩]
def effects (_ : Unit) := [stream]
def cost (_ : Unit) := 1

#guard stream.total == 80
#guard stream.liveBound == 3
#guard stream.cycleLiveBound ⟨0,1,by decide⟩ == 320
#guard stream.cycleLive ⟨0,1,by decide⟩ 122 == 320
#guard loopWindowLoad clipLoop cue effects cost 0 123 == 80
#guard loopPeakBound clipLoop cue effects cost 0 123 == 3
#guard loopPeakIn clipLoop cue effects cost ⟨0,123,by decide⟩ == (4,3)
end AssetsExamples.BoundADenseParticleStream
```

`Emitter.liveBound` accounts for the initial burst and the largest possible fractional carry after the burst expires. `Emitter.cycleLiveBound` uses the smaller of two limits. One counts overlapping copies and multiplies by the bound for a single copy. The other counts how many periods cover a particle lifetime and multiplies by the total births per copy.

`loopPeakBound` limits each source separately. For a repeating source it only needs the final period of the query, since the same phase in a later period contributes at least as much. `loopLoadAt_le_peakBound` and `loopPeakBound_le_window` prove that the result covers every tick and never exceeds `loopWindowLoad`. Use `loopPeakIn` for the exact peak when the bound exceeds the budget.

# Reduce bursts in priority order
%%%
tag := "assets-reduce-bursts-in-priority-order"
%%%

A glow starts at tick 0 and fog starts at tick 2. Both ask for six particles. Each glow particle costs two units and each fog particle costs one. Reserve at least one glow particle and two fog particles.

Import `Gamelib.Presentation.ParticleBudget`.

```lean
namespace AssetsExamples.ReduceBurstsInPriorityOrder
open Gamelib Particle

def glow : Request String where
  effect := { id := "glow", start := 0, lifetime := 4, burst := 6 }
  minimum := 1

def fog : Request String where
  effect := { id := "fog", start := 2, lifetime := 3, burst := 6 }
  minimum := 2

def cost (name : String) := if name == "glow" then 2 else 1

def sizes (requests : List (Request String)) :=
  (fitBursts cost 9 requests).toOption.map (List.map Emitter.burst)

#guard sizes [glow,fog] == some [3,3]
#guard sizes [fog,glow] == some [6,1]
private def checkResult1 : Bool :=
  match fitBursts cost 3 [glow,fog] with
    | .error tick => tick == 2
    | .ok _ => false
#guard checkResult1
end AssetsExamples.ReduceBurstsInPriorityOrder
```

With glow first, the two mandatory fog particles leave seven units for glow. Three glow particles fit, and the remaining unit buys a third fog particle. With fog first, all six fog particles fit alongside the one mandatory glow particle. At a budget of three, the minimums alone need four units at tick 2.

`fitBursts` takes requests in priority order. It reserves every minimum and every continuous stream before assigning extra particles. Set `minimum` equal to the requested burst to protect it in full. The result keeps the input order, emitter IDs, start times, lifetimes and stream settings. It maximizes the burst counts in priority order, so moving an expensive effect earlier can reduce the total particle count.

`fitBursts_spec` proves that the result fits at every tick. No other allowed result has a larger burst at the first position where the counts differ. On failure, the error tick is the first overload of `baseline`. Every allowed result exceeds the budget at that tick.

Each adjustable burst uses `Capacity.peakDuring` over its lifetime. This includes earlier particles still alive at the start and excludes arrivals at the end. The calculation divides the remaining budget by the per-particle cost. Zero-cost bursts keep their full size.

Compiled code indexes the mandatory load once and adds each accepted burst to {ref "audio-compare-extra-reservations-on-one-timeline"}[the load index]. The index covers both the initial bursts and the last particles from continuous emission. The minimum check searches this same index for the first overload before allocating any extra particles.

# Check the picture of a skill
%%%
tag := "assets-check-the-picture-of-a-skill"
%%%

A bomb hits a circle of three meters after one second. Its ring must show this circle early enough, and the blast must
fade soon. The check compares the plan of the picture with the rules of the skill.

Import `Gamelib.Presentation.SpellEffect`.

```lean
namespace AssetsExamples.SkillPicture
open Gamelib SpellEffect

def demands : Demands := { grounds := [⟨60,84,48⟩,⟨92,90,96⟩], react := 0.5 }
def ring (radius : Float) : Layer :=
  { name := "ring", area := .disc 6 0 radius, color := ⟨250,205,80⟩, opacity := 0.9
    start := 0, full := 0.1, fade := 1, stop := 1.2 }
def blast : Layer :=
  { name := "blast", area := .disc 6 0 3, color := ⟨250,205,80⟩
    start := 1, full := 1, fade := 1.1, stop := 1.5 }
def bomb (radius : Float) : Skill :=
  { name := "bomb", rank := 2, strikes := [⟨1,1.1,.disc 6 0 3⟩], layers := [ring radius,blast] }

def hides : Issue → Bool
  | .hidden .. => true
  | _ => false
def overstates : Issue → Bool
  | .overstates .. => true
  | _ => false

#guard (bomb 3).issues demands == []
-- A small ring hides a part of the danger. A large ring shows danger where nothing happens.
#guard (bomb 2).issues demands |>.any hides
#guard (bomb 4).issues demands |>.any overstates
end AssetsExamples.SkillPicture
```

{name Gamelib.SpellEffect.upstaged}`SpellEffect.upstaged` finds a plain attack that looks stronger than an ultimate. {name Gamelib.SpellEffect.covered}`SpellEffect.covered` finds a warning
that disappears under the pictures of other skills. The checks read the plan. Look at the finished effect in the camera of
the game too.
