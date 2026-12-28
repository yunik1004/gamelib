import Gamelib.Core.Decimal
import Gamelib.Presentation.Puppet.Picture

/-! Hanging parts of a flat puppet, such as hair, ribbons and cloth. Each part is a row of pendulums that a moving root drags along.

The model is simple. A link swings in the plane of the picture, it does not push back on the link above it, and only sideways motion of the root
moves it. Angles are degrees from the direction of gravity and turn to the left, so a positive swing moves the tip to the right. Lengths are pixels and times are seconds. -/

namespace Gamelib.Puppet

/-- One pendulum. `drag` slows the swing, per second. A share of about two thirds of the speed is gone after the time `1/drag`. The angle times `gain` goes to the channel `out`. -/
structure Hang.Link where
  out : String
  length : Float
  drag : Float
  gain : Float := 1
  deriving Repr, BEq, Inhabited

/-- What one unit of a channel does to the root: a shift to the right in pixels and a turn to the left in degrees. -/
structure Hang.Pull where
  channel : String
  shift : Float := 0
  lean : Float := 0
  deriving Repr, BEq, Inhabited

/-- From where an output counts its angle: from the direction of gravity, from the leaning root, or each link from the link above it, as a row of bones needs. -/
inductive Hang.Against where | gravity | root | above deriving Repr, BEq, DecidableEq, Inhabited

/-- A hanging part. `gravity` counts pixels per square second, so it also sets the scale of the drawing. -/
structure Hang where
  name : String
  pulls : List Hang.Pull
  links : List Hang.Link
  gravity : Float := 4000
  against : Hang.Against := .root
  deriving Repr, BEq, Inhabited

/-- How the game steps the swing. `frame` takes one step for each picture, and this can explode at a low frame rate. `split` cuts each picture into steps of at most
this length in seconds. -/
inductive Hang.Solver where
  | frame
  | split (most : Float)
  deriving Repr, BEq, Inhabited

namespace Hang

/-- The root and, for each link, the angle and its speed. Both are radians. -/
structure State where
  root : Float := 0
  speed : Float := 0
  swing : Array (Float × Float)
  deriving Repr, Inhabited

variable (h : Hang)

def root (value : String → Float) : Float := h.pulls.foldl (fun x p => x + p.shift*value p.channel) 0
def lean (value : String → Float) : Float := h.pulls.foldl (fun x p => x + p.lean*value p.channel) 0
/-- All links hang straight down. -/
def still (value : String → Float) : State := {root := h.root value, swing := (h.links.map fun _ => (0,0)).toArray}

/-- One picture later. The root moves with a constant speed during the picture, and a change of its speed pushes the links. -/
def step (solver : Solver) (s : State) (value : String → Float) (dt : Float) : State := Id.run do
  if dt ≤ 0 then return s
  let root := h.root value
  let speed := (root-s.root)/dt
  let n := match solver with | .frame => 1 | .split most => max 1 (min 10000 (dt/most).ceil.toUInt64.toNat)
  let d := dt/n.real
  let mut swing := s.swing
  let mut push := speed-s.speed
  for _ in [0:n] do
    let mut kick := push
    push := 0
    for l in h.links, i in [0:swing.size] do
      let (a,w) := swing[i]!
      let pull := -(h.gravity/l.length)*a.sin
      let start := w - kick*a.cos/l.length
      let (a',w') := match solver with
        | .frame => (a+start*d,start+(pull-l.drag*start)*d)
        | .split _ =>
          let w' := (start+pull*d)*(-l.drag*d).exp
          (a+w'*d,w')
      -- The next link feels the change of the speed at the tip.
      kick := kick + l.length*(w'*a'.cos-w*a.cos)
      swing := swing.set! i (a',w')
  return {root, speed, swing}

/-- The values for the channels of the links. -/
def out (s : State) (value : String → Float) : List (String × Float) :=
  let angle (i : Nat) := Angle.degrees (s.swing.getD i (0,0)).1
  h.links.zipIdx.map fun (l,i) => (l.out,l.gain*(angle i - match h.against with
    | .gravity => 0 | .root => h.lean value | .above => if i == 0 then h.lean value else angle (i-1)))

/-- The outputs after each picture, with the times. `value` gives the channels at a time. -/
def run (solver : Solver) (dts : List Float) (value : Float → String → Float) : Array (Float × List (String × Float)) := Id.run do
  let mut s := h.still (value 0)
  let mut t := 0
  let mut out := #[(0.0,h.out s (value 0))]
  for dt in dts do
    t := t+dt
    s := h.step solver s (value t) dt
    out := out.push (t,h.out s (value t))
  return out

/-- Pictures of equal length for a time in seconds. -/
def steady (rate : Nat) (time : Float) : List Float := List.replicate (time*rate.real).ceil.toUInt64.toNat (1/rate.real)
/-- A game that stutters: short pictures with one of 50 and one of 120 milliseconds in each group of six. -/
def uneven (time : Float) : List Float := Id.run do
  let mut out := #[]
  let mut t := 0
  let mut i := 0
  while t < time && out.size < 100000 do
    let dt := [1/60,1/60,0.05,1/60,0.12,1/60].getD (i%6) 1
    out := out.push dt
    t := t+dt
    i := i+1
  return out.toList

/-- A quick motion of one channel from one value to another one in `ramp` seconds. The other channels stay at zero. -/
def nudge (channel : String) (a b : Float) (ramp : Float := 0.15) (t : Float) (c : String) : Float :=
  if c == channel then a + (b-a)*(max 0 (min 1 (if ramp ≤ 0 then 1 else t/ramp))) else 0

/-- Limits of the designer. The largest swing counts in units of the output channel. The part is at rest when all outputs stay within `calm` of their end. -/
structure Wish where
  soonest : Float := 0.2
  latest : Float := 1.5
  most : Float
  calm : Float := 1
  /-- The greatest difference of the largest swing between two frame rates, as a share. -/
  differ : Float := 0.25
  deriving Repr, BEq, Inhabited

inductive Issue where
  /-- The swing grows without an end or gives no number at this frame rate. -/
  | explodes (rate : String)
  | wide (rate : String) (swing : Float)
  | slow (rate : String) (seconds : Float)
  /-- The part follows like a stick. -/
  | stiff (rate : String) (seconds : Float)
  /-- The part swings differently at another frame rate than at the first one. -/
  | depends (rate : String) (share : Float)
  deriving Repr, BEq

/-- The largest output and the time after which all outputs stay near their end. -/
def settle (solver : Solver) (dts : List Float) (value : Float → String → Float) (calm : Float) : Float × Float :=
  let l := h.run solver dts value
  -- All links hang straight down in the end.
  let last := h.out (h.still (value 1e9)) (value 1e9)
  l.foldl (fun (peak,time) (t,o) =>
    let peak := o.foldl (fun m (_,x) => if x.abs ≤ m then m else x.abs) peak
    let far := (o.zip last).any fun ((_,x),(_,y)) => !((x-y).abs ≤ calm)
    (peak,if far then t else time)) (0,0)

/-- Move one channel and watch the part at several frame rates and in a game that stutters. -/
def issues (solver : Solver) (value : Float → String → Float) (w : Wish) : List Issue :=
  let time := 2*w.latest+2
  let tests := ([60,144,30,15].map fun r => (s!"{r} per second",steady r time)) ++ [("uneven",uneven time)]
  let results := tests.map fun (n,dts) => (n,h.settle solver dts value w.calm)
  let first := ((results.head?).map (·.2.1)).getD 0
  results.flatMap fun (n,peak,seconds) =>
    if !(peak ≤ 1000) then [.explodes n] else
    (if w.most < peak then [.wide n peak] else []) ++ (if w.latest < seconds then [.slow n seconds] else []) ++
    (if seconds < w.soonest then [.stiff n seconds] else []) ++
    let share := (peak-first).abs/max 1e-9 first
    if w.differ < share then [.depends n share] else []

end Hang
end Gamelib.Puppet
