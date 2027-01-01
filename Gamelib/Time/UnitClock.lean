import Gamelib.Core.Rate
import Gamelib.Time.TickGrid

/-! Convert tagged frame and tick positions and whole timelines through exact timestamps in seconds. -/

namespace Gamelib

namespace UnitClock
inductive Second
inductive Millisecond
inductive Frame
inductive Tick

abbrev Seconds := Quantity Second Rat
abbrev Milliseconds := Quantity Millisecond Rat

def seconds (ms : Milliseconds) : Seconds := (Rate.mk (1/1000)).apply ms

def milliseconds (s : Seconds) : Milliseconds := (Rate.mk 1000).apply s

@[simp] theorem milliseconds_seconds (ms : Milliseconds) :
    milliseconds (seconds ms) = ms := by
  cases ms
  simp only [milliseconds,seconds,Rate.apply,Quantity.mk.injEq]
  grind

@[simp] theorem seconds_milliseconds (s : Seconds) :
    seconds (milliseconds s) = s := by
  cases s
  simp only [milliseconds,seconds,Rate.apply,Quantity.mk.injEq]
  grind

end UnitClock

/-- A discrete clock with a typed rate per second. Use a separate unit tag
for each timeline whose positions must stay distinct. -/
structure UnitClock (U : Type) where
  rate : Rate U UnitClock.Second
  origin : UnitClock.Seconds := ⟨0⟩
  positive : 0 < rate.value := by decide +kernel

instance {U : Type} : DecidableEq (UnitClock U)
  | ⟨a,b,_⟩, ⟨x,y,_⟩ =>
    decidable_of_iff (a = x ∧ b = y) (by simp)

instance {U : Type} : Repr (UnitClock U) where
  reprPrec v _ := "UnitClock " ++ repr (v.rate,v.origin)

namespace UnitClock
variable {U V D : Type} (source : UnitClock U)

def grid : TickGrid := ⟨source.origin.value,source.rate.value,source.positive⟩

def timeAt (position : Quantity U) : Seconds := ⟨source.grid.timeAt position.value⟩

/-- Reject timestamps before the origin and between samples. -/
def position? (time : Seconds) : Option (Quantity U) :=
  (source.grid.tick? time.value).map Quantity.mk

theorem position?_iff (time : Seconds) (position : Quantity U) :
    source.position? time = some position ↔ source.timeAt position = time := by
  cases position
  cases time
  simp [position?,Option.map_eq_some_iff,TickGrid.tick?_eq_some_iff,timeAt]

/-- Convert positions without rounding. Both clocks can have nonzero origins. -/
def convert? (target : UnitClock V) (position : Quantity U) : Option (Quantity V) :=
  target.position? (source.timeAt position)

theorem convert?_iff (target : UnitClock V) (i : Quantity U) (j : Quantity V) :
    source.convert? target i = some j ↔ source.timeAt i = target.timeAt j := by
  rw [convert?,position?_iff,eq_comm]

theorem convert?_reverse {target : UnitClock V} {i : Quantity U} {j : Quantity V}
    (ok : source.convert? target i = some j) : target.convert? source j = some i :=
  (target.convert?_iff source j i).mpr ((source.convert?_iff target i j).mp ok).symm

/-- Duration of a sample count in seconds, independent of the clock origin. -/
def elapsed (count : Quantity U) : Seconds := ⟨count.value / source.rate.value⟩

/-- Convert durations, ignoring offsets on both clocks. Reject fractional target counts. -/
def convertSpan? (target : UnitClock V) (count : Quantity U) : Option (Quantity V) :=
  ({target with origin := ⟨0⟩} : UnitClock V).position? (source.elapsed count)

theorem convertSpan?_iff (target : UnitClock V) (a : Quantity U) (b : Quantity V) :
    source.convertSpan? target a = some b ↔ source.elapsed a = target.elapsed b := by
  rw [convertSpan?,position?_iff]
  simp [timeAt,grid,TickGrid.timeAt,elapsed,Rat.zero_add,eq_comm]

/-- Apply speed to a count of elapsed units. The clock origin contributes
no extra travel time. The distance unit follows the speed's numerator. -/
def distance (speed : Rate D Second) (elapsed : Quantity U) : Quantity D Rat :=
  speed.apply (source.elapsed elapsed)

section Timelines
variable {A : Type} (target : UnitClock V)

/-- Resolve absolute seconds without sorting or combining simultaneous events. -/
def timestamps (events : Timeline (Quantity U) A) : Timeline Rat A :=
  events.map fun e => ⟨(source.timeAt e.atTime).value,e.event⟩

/-- Change clocks without rounding. Reject the whole timeline if any position
is unrepresentable. Use `playback?` to enforce order and an end position. -/
def timeline? (events : Timeline (Quantity U) A) : Option (Timeline (Quantity V) A) :=
  events.mapM fun e => (source.convert? target e.atTime).map fun t => ⟨t,e.event⟩

theorem timeline?_iff (events : Timeline (Quantity U) A) (out : Timeline (Quantity V) A) :
    source.timeline? target events = some out ↔
      source.timestamps events = target.timestamps out := by
  unfold timeline? timestamps
  induction events generalizing out with
  | nil => cases out <;> simp
  | cons x xs ih =>
    cases out with
    | nil => simp [List.mapM_cons,Option.bind_eq_some_iff]
    | cons y ys =>
      cases x
      cases y
      simp [List.mapM_cons,Option.bind_eq_some_iff,Option.map_eq_some_iff,
        convert?_iff,ih,timeAt]
      grind

/-- The first off-grid event. The index starts at zero. A negative target
position precedes the target origin. Otherwise the position is fractional. -/
structure TimingIssue (From To : Type) where
  index : Nat
  position : Quantity From
  targetPosition : Quantity To Rat

instance {U V : Type} : DecidableEq (TimingIssue U V)
  | ⟨a,b,c⟩, ⟨x,y,z⟩ =>
    decidable_of_iff (a = x ∧ b = y ∧ c = z) (by simp)

instance {U V : Type} : Repr (TimingIssue U V) where
  reprPrec v _ := "TimingIssue " ++ repr (v.index,v.position,v.targetPosition)

private def scanTimes : Nat → Timeline (Quantity U) A → Option (TimingIssue U V)
  | _, [] => none
  | i, e::es =>
    if (source.convert? target e.atTime).isSome then scanTimes (i+1) es
    else
      let t := source.timeAt e.atTime
      some ⟨i,e.atTime,⟨(t.value-target.origin.value)*target.rate.value⟩⟩

/-- Diagnose exact conversion before applying any sorting or stop-time policy. -/
def timelineIssue? (events : Timeline (Quantity U) A) := source.scanTimes target 0 events

theorem timelineIssue?_none (events : Timeline (Quantity U) A) :
    source.timelineIssue? target events = none ↔ (source.timeline? target events).isSome := by
  unfold timelineIssue? timeline?
  generalize 0 = i
  induction events generalizing i with
  | nil => simp [scanTimes]
  | cons e es ih =>
    rw [scanTimes,List.mapM_cons]
    cases h : source.convert? target e.atTime with
    | none => simp
    | some tick =>
      simp only [Option.isSome_some,↓reduceIte,ih]
      cases es.mapM (fun e => (source.convert? target e.atTime).map fun t => ⟨t,e.event⟩ :
        Timed (Quantity U) A → Option (Timed (Quantity V) A)) <;> simp

/-- Produce a native timeline for the target clock. The target origin and
the converted stop are inclusive. Equal ticks preserve input order. -/
def playback? (stop : Quantity U) (events : Timeline (Quantity U) A) :=
  target.grid.frame? (source.timeAt stop).value (source.timestamps events)

theorem playback?_iff (stop : Quantity U) (events : Timeline (Quantity U) A)
    (duration : Nat) (ticks : Timeline Nat A) :
    source.playback? target stop events = some (duration,ticks) ↔
      target.timeAt ⟨duration⟩ = source.timeAt stop ∧
      target.grid.times ticks = source.timestamps events ∧
      ticks.Pairwise (fun x y => x.atTime ≤ y.atTime) ∧
      ∀ x ∈ ticks, x.atTime ≤ duration := by
  simp only [playback?,TickGrid.frame?_eq_some_iff,timeAt,Quantity.mk.injEq]

end Timelines

end UnitClock
end Gamelib
