import Gamelib.Core.Decimal
import Gamelib.Time.Spacetime.Basic
import Gamelib.Presentation.Puppet.Picture

/-! Clips of a flat puppet: curves for channels of numbers, and events at ticks. Check the seam of a loop and play the events of a mix.

A channel can be a parameter or a joint of a bone. The keys lie at whole ticks. A looping clip needs a key at its end, so that its seam can close. -/

namespace Gamelib.Puppet

/-- The way from a key to the next one. `soft` begins and ends without speed. -/
inductive Ease where | hold | line | soft deriving Repr, BEq, DecidableEq, Inhabited

structure Key where
  at_ : Nat
  value : Float
  ease : Ease := .soft
  deriving Repr, BEq, Inhabited

abbrev Curve := List Key
/-- A curve through values at ticks, with the same way between all keys. -/
def Curve.of (l : List (Nat × Float)) (ease : Ease := .soft) : Curve := l.map fun (t,x) => ⟨t,x,ease⟩

/-- The value at a time in ticks. The first and the last key hold outside of the keys. -/
def Curve.at_ (c : Curve) (t : Float) : Float :=
  match c with
  | [] => 0
  | [k] => k.value
  | k :: n :: rest =>
    if t ≤ k.at_.real then k.value
    else if t < n.at_.real then
      let x := (t-k.at_.real)/(n.at_.real-k.at_.real)
      k.value + (n.value-k.value)*(match k.ease with | .hold => 0 | .line => x | .soft => x*x*(3-2*x))
    else Curve.at_ (n :: rest) t

/-- A clip of `length` ticks with `rate` ticks in a second. An event at tick `k` belongs to the first picture at or after `k`. -/
structure Clip (C : Type) where
  name : String
  length : Nat
  loops : Bool := false
  rate : Nat := 30
  tracks : List (C × Curve)
  events : Timeline Nat String := []
  deriving Repr, Inhabited

namespace Clip
variable {C : Type} [BEq C]

inductive Issue (C : Type) where
  | empty
  /-- The keys do not rise or lie after the end. -/
  | keys (channel : C)
  | twice (channel : C)
  /-- The event lies at the end or after it, so it never happens. -/
  | event (name : String)
  /-- The last value of the loop is not the first one. -/
  | jump (channel : C) (size : Float)
  /-- The curve arrives at the seam with another speed than it leaves with. The number counts units per second. -/
  | kink (channel : C) (size : Float)
  deriving Repr, BEq

/-- The place in the clip after `t` ticks. A clip without a loop stays at its end. -/
def local_ (c : Clip C) (t : Float) : Float :=
  let l := c.length.real
  if t ≤ 0 then 0 else if c.loops then t-l*(t/l).floor else min t l

/-- The value of a channel after `t` ticks. A channel without a curve has none. -/
def value? (c : Clip C) (channel : C) (t : Float) : Option Float :=
  (c.tracks.find? (·.1 == channel)).map fun (_,k) => k.at_ (c.local_ t)

/-- Check the keys, the events and the seam. `jump` is the greatest step at the seam and `kink` the greatest change of speed, per second. With `turns` a difference of whole
turns is no jump for this channel. -/
def issues (c : Clip C) (jump kink : C → Float) (turns : C → Bool := fun _ => false) : List (Issue C) :=
  if c.length == 0 || c.rate == 0 || c.tracks.isEmpty then [.empty] else
  let l := c.length.real
  (c.tracks.flatMap fun (n,k) =>
    (if k.isEmpty || !((k.zip (k.drop 1)).all fun (a,b) => a.at_ < b.at_) || k.any (fun x => c.length < x.at_ || !x.value.isFinite) then [.keys n] else
    if !c.loops then [] else
    let d := k.at_ l - k.at_ 0
    let d := if turns n then shortTurn d else d
    -- A hundredth of a tick gives the speed on each side of the seam.
    let v := (k.at_ 0.01 - k.at_ 0 - (k.at_ l - k.at_ (l-0.01)))*100*c.rate.real
    (if d.abs ≤ jump n then [] else [.jump n d]) ++ if v.abs ≤ kink n then [] else [.kink n v]) ++
    if 1 < c.tracks.countP (·.1 == n) then [.twice n] else []) ++
  c.events.filterMap fun e => if c.length ≤ e.atTime then some (.event e.event) else none

/-- The events in the ticks from `a` up to `b`, without `b`. A looping clip starts again at its length. -/
def fired (c : Clip C) (a b : Nat) : Timeline Nat String :=
  (List.range' a (b-a)).flatMap fun t =>
    let k := if c.loops then t%c.length else t
    (c.events.filter fun e => e.atTime == k && k < c.length).map fun e => ⟨t,e.event⟩

omit [BEq C] in
/-- Pictures that follow each other lose no event and repeat none, at any frame rate. -/
theorem fired_append (c : Clip C) {a b d : Nat} (ab : a ≤ b) (bd : b ≤ d) : c.fired a b ++ c.fired b d = c.fired a d := by
  have h : List.range' a (b-a) ++ List.range' b (d-b) = List.range' a (d-a) := by
    have := List.range'_append_1 (s := a) (m := b-a) (n := d-b)
    rwa [show a+(b-a) = b by omega,show b-a+(d-b) = d-a by omega] at this
  simp only [fired,← List.flatMap_append,h]

/-- The number of ticks whose events have happened at a time in seconds. -/
def ticks (c : Clip C) (t : Float) : Nat := if t < 0 then 0 else (t*c.rate.real+1e-6).floor.toUInt64.toNat+1

/-- A common mistake: look only at the tick of each picture. At a low frame rate it misses events. -/
def sampled (c : Clip C) (times : List Float) : List String :=
  times.flatMap fun t => (c.fired (c.ticks t-1) (c.ticks t)).map (·.event)

end Clip

/-- Let one clip fade into another one. The first one has run for `age` seconds, and the change takes `fade` seconds. `echo` means that the first clip still
sends its events while it fades. The answer lists the events of both with their times in seconds after the change. -/
def mixEvents {C : Type} [BEq C] (a b : Clip C) (age fade until_ : Float) (echo : Bool) (dts : List Float) : List (Float × String × String) := Id.run do
  let mut t := 0
  let mut out := #[]
  -- The change comes between two pictures, so the first clip has sent the events up to its age.
  let mut (x,y) := (a.ticks age,0)
  for dt in 0 :: dts do
    t := t+dt
    if until_ < t then break
    if echo && t ≤ fade then
      let n := a.ticks (age+t)
      for e in a.fired x n do out := out.push (t,a.name,e.event)
      x := n
    let n := b.ticks t
    for e in b.fired y n do out := out.push (t,b.name,e.event)
    y := n
  return out.toList

/-- Two equal events of different clips within `gap` seconds, for example one foot that steps twice in a mix. -/
def doubled (l : List (Float × String × String)) (gap : Float) : List (Float × String) :=
  l.zipIdx.flatMap fun ((t,c,e),i) => (l.drop (i+1)).filterMap fun (u,d,f) => if e == f && c != d && (u-t).abs ≤ gap then some (u,e) else none

end Gamelib.Puppet
