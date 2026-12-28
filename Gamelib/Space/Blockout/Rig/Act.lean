import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Rig
import Gamelib.Verification.Balance.Lab

/-! Play a level with `Rig` as a list of acts: walk, take, pull, carry, jump and let go. Each act sees the places of the solids and of the
body, so it corrects itself as a player does. Add noise to measure how often a clumsy player succeeds. -/

namespace Gamelib.Blockout.Rig

open Angle (radians)

/-- A place in world coordinates at the start of the level. With `on` it moves with this solid. -/
structure Spot where
  at_ : Vec
  on : Option String := none
  deriving Repr, BEq, Inhabited

instance : Coe Vec Spot := ⟨fun v => {at_ := v}⟩

/-- What the hands do during an act.
* `free` hangs down and lets go.
* `take` stretches the hands to two spots and holds what they touch there. `none` leaves a hand free. Give points a little inside the solid, so the
  hands touch it. A hand that holds something else lets go first.
* `keep` holds on and carries the hands at this place relative to the shoulders: ahead, to the right and up, in lengths of the arm.
* `pull` holds on and pushes the hands down, so the body goes up, and lifts the foot.
* `hang` holds on with long arms. -/
inductive Grip where
  | free
  | take (left right : Option Spot)
  | keep (at_ : Vec)
  | pull
  | hang
  deriving Repr, BEq, Inhabited

/-- When an act ends.
* `near` waits until the torso is this close to a spot, measured along the ground.
* `held` waits for this number of hands that hold.
* `holds` waits until this number of hands holds this solid.
* `above` waits until the body stands upright with its foot at least this high.
* `passed` waits until the torso is past a spot in this direction. With `rising` the body must also move in this direction with this speed.
* `moved` waits until the center of a solid is in a zone and slower than half a meter per second.
* `past` waits until the center of a solid is past a place in this direction.
* `tipped` waits until a solid leans by this many degrees from its start.
* `opened` waits until a door is away.
* `after` waits for a number of seconds.
* `either` ends with the first of two. -/
inductive Until where
  | near (at_ : Spot) (within : Float := 0.3)
  | held (count : Nat)
  | holds (solid : String) (count : Nat)
  | above (height : Float)
  | passed (at_ along : Vec) (rising : Float := 0)
  | moved (solid : String) (zone : Zone)
  | past (solid : String) (at_ along : Vec)
  | tipped (solid : String) (degrees : Float)
  | opened (door : String)
  | after (seconds : Float)
  | either (a b : Until)
  deriving Repr, BEq, Inhabited

/-- One act. The body walks `toward` a spot, or with `swing` along this direction in time with its own movement, as on a swing. It jumps once
when it is within `leap` of the spot `edge`. The act fails after `limit` seconds. -/
structure Act where
  name : String
  toward : Option Spot := none
  hands : Grip := .free
  edge : Option (Spot × Float) := none
  swing : Option Vec := none
  face : Option Vec := none
  /-- The share of the full speed. -/
  pace : Float := 1
  ends : Until
  limit : Float := 8
  deriving Repr, BEq, Inhabited

/-- The faults of a player. `aim` moves each wanted place of a hand by up to this many meters along each axis, once per act. `stray` turns the walk by up to
this many degrees, with a new angle every quarter of a second. With `late` the player goes on with the act before for
up to this many seconds. -/
structure Clumsy where
  aim : Float := 0
  stray : Float := 0
  late : Float := 0
  deriving Repr, BEq, Inhabited

/-- The result of a list of acts. `failed` is the position of the first act that did not end in time. The torso below the floor of the
level counts as a fall. -/
structure Run where
  state : State
  /-- The input of each tick. `Rig.replay` gives the same end. -/
  script : Array Effort
  failed : Option Nat
  fell : Bool := false
  /-- The seconds at the end of each finished act. -/
  times : List Float := []
  deriving Repr, Inhabited

def Run.done (x : Run) : Bool := x.failed.isNone

variable (r : Rig)

/-- The place of a spot now. -/
def spot (s : State) (p : Spot) : Vec := match p.on with
  | none => p.at_
  | some n => match r.level.index? n with
    | some i => (s.bodies.getD i default).frame.toWorld ((r.level.solids[i]?.map fun x => x.start.toLocal p.at_).getD {})
    | none => p.at_

def ended (s : State) (since : Nat) : Until → Bool
  | .near p d => (r.spot s p - s.part r.torso).flat.length ≤ d
  | .held n => n ≤ s.left.toList.length + s.right.toList.length
  | .holds n k => (r.level.index? n).any fun i => k ≤ ([s.left,s.right].filterMap id).countP (·.solid == i)
  | .above h => s.stands && h - 0.03 ≤ (r.feet s).z && 0.8 < (s.bodies.getD r.torso default).frame.ez.z
  | .passed p d v => let b := s.bodies.getD r.torso default; 0 ≤ (b.frame.at_ - p).dot d.unit && v ≤ b.velocity.dot d.unit
  | .moved n z => (r.level.index? n).any fun i => let b := s.bodies.getD i default; z.holds b.frame.at_ && b.velocity.length < 0.5
  | .past n p d => 0 ≤ (r.place s n - p).dot d
  | .tipped n a => (r.level.index? n).any fun i =>
    let f := (s.bodies.getD i default).frame
    let g := ((r.level.solids[i]?).map (·.start)).getD {}
    let up (h : Frame) : Vec := ⟨h.ex.z,h.ey.z,h.ez.z⟩
    (up f).dot (up g) ≤ (radians a).cos
  | .opened n => (r.level.index? n).any s.open_.contains
  | .either a b => ended s since a || ended s since b
  | .after t => t ≤ (s.steps-since).real*r.level.tick

/-- A part from -1 to 1. -/
private def share (d : Lab.Dice) : Float × Lab.Dice := let (n,d) := d.roll 2001; (n.real/1000 - 1,d)
private def shares (d : Lab.Dice) : Vec × Lab.Dice :=
  let (x,d) := share d; let (y,d) := share d; let (z,d) := share d; (⟨x,y,z⟩,d)

/-- The input of an act in this state. `offLeft` and `offRight` move the wanted places of the hands and `turn` is a wrong direction in degrees. -/
def effort (s : State) (a : Act) (offLeft offRight : Vec := {}) (turn : Float := 0) (leapt : Bool := false) : Effort :=
  let body := s.bodies.getD r.torso default
  let to := a.toward.map fun p => (r.spot s p - body.frame.at_).flat
  let way : Vec := match a.swing,to with
    | some d,_ =>
      let d := d.flat.unit
      let v := body.velocity.dot d
      d.scale (if v < -0.05 then -1 else 1)
    | none,some d => if 0.4 < d.length then d.unit else d.scale 2.5
    | none,none => {}
  let move := (Frame.spin Vec.up turn way).scale a.pace
  let ahead := match a.face with
    | some f => f.flat.unit
    | none => if a.swing.isNone && 0.1 < way.length then way.unit else s.facing
  let right := ahead.cross Vec.up
  let set (v : Vec) : Vec := ahead.scale v.x + right.scale v.y + Vec.up.scale v.z
  let hand (side : Float) (p : Option Spot) (off : Vec) : Hand := match p with
    | none => {}
    | some p =>
      let i := if side < 0 then r.leftHand else r.rightHand
      let to := r.spot s p + off
      {aim := some ((to - r.shoulder s side).scale (1/r.puppet.reach)),grip := (s.part i - to).length < (if (if side < 0 then s.left else s.right).isSome then 0.3 else 0.2)}
  let both (h : Hand) : Hand × Hand := ({h with grip := s.left.isSome},{h with grip := s.right.isSome})
  -- The shoulders are this part of an arm above both hands.
  let high (part : Float) : Bool :=
    ((s.left.toList.map fun _ => r.leftHand) ++ s.right.toList.map fun _ => r.rightHand).all fun i => (s.part i).z + part*r.puppet.reach < (r.shoulder s 0).z
  let palms := (s.part r.leftHand + s.part r.rightHand).scale 0.5
  let past := (r.shoulder s 0 - palms).dot ahead/r.puppet.reach
  let over := 0.1 < past && high 0.2
  let (left,right) : Hand × Hand := match a.hands with
    | .free => ({},{})
    | .take l q => (hand (-1) l offLeft,hand 1 q offRight)
    | .keep v => both {aim := some (set v)}
    | .pull =>
      -- First straight up, then over the edge, then ahead on the belly.
      both {aim := some (set (if over then ⟨-0.9,0,-0.42⟩ else if high 0.7 then ⟨-0.5,0,-0.87⟩ else ⟨0.1,0,-1⟩))}
    | .hang => both {aim := some ⟨0,0,1⟩}
  let near := a.edge.any fun (p,d) => (r.spot s p - body.frame.at_).flat.length ≤ d
  {move,left,right,face := some ahead,jump := (near && !leapt && s.stands) || (a.hands == .pull && !s.grounded && (high 0.6 || over && past < 0.4))}

/-- Play the acts in their order. The dice decide the faults of `clumsy`. -/
def play (g : Ground) (acts : List Act) (clumsy : Clumsy := {}) (dice : Lab.Dice := .ofSeed 0) (from_ : State := r.begin_) : Run := Id.run do
  let mut s := from_
  let mut d := dice
  let mut script := #[]
  let mut times := []
  let mut last : Option Act := none
  for (a,k) in acts.zipIdx do
    let since := s.steps
    let (l,d1) := shares d
    let (q,d2) := shares d1
    let (wait,d3) := share d2
    d := d3
    let wait := (wait.abs*clumsy.late/r.level.tick).toUInt64.toNat
    let mut turn : Float := 0
    let mut leapt := false
    let most := (a.limit/r.level.tick).toUInt64.toNat
    let mut done := false
    for i in [0:most] do
      if r.ended s since a.ends then
        done := true
        break
      if i % 12 = 0 && clumsy.stray != 0 then
        let (x,d4) := share d
        turn := x*clumsy.stray
        d := d4
      let e : Effort := if i < wait then (last.map fun b => {r.effort s b (leapt := true) with jump := false}).getD {}
        else r.effort s a (l.scale clumsy.aim) (q.scale clumsy.aim) turn leapt
      if e.jump && s.stands then leapt := true
      s := r.step g s e
      script := script.push e
      if (s.part r.torso).z < r.level.floor then return ⟨s,script,some k,true,times.reverse⟩
    if !done && !r.ended s since a.ends then return ⟨s,script,some k,false,times.reverse⟩
    times := r.time s :: times
    last := some a
  return ⟨s,script,none,false,times.reverse⟩

/-- Play a recorded input again. -/
def replay (g : Ground) (script : Array Effort) (from_ : State := r.begin_) : State := script.foldl (r.step g) from_

/-- The acts for a ledge: go to the wall, hold its edge with both hands, pull up and stand on top. `lip` is a point of the edge and `into` points
over it. The hands are `wide` apart. -/
def mount (lip : Spot) (into : Vec) (jump : Bool := false) (wide : Float := 0.4) : List Act :=
  let u := into.flat.unit
  let side := u.cross Vec.up
  let on (v : Vec) : Spot := {lip with at_ := lip.at_ + v}
  let hold (y : Float) : Option Spot := some (on (u.scale 0.06 + side.scale (y*wide/2) + ⟨0,0,0.02⟩))
  [ {name := "go to the wall",toward := some (on (u.scale (-0.45))),face := some u,ends := .near (on (u.scale (-0.4))) 0.15},
    {name := "stretch",toward := some (on {}),face := some u,hands := .take (hold (-1)) (hold 1),ends := .after (if jump then 0.35 else 0)},
    {name := "hold the edge",toward := some (on {}),face := some u,hands := .take (hold (-1)) (hold 1)
     edge := if jump then some (on {},1) else none,ends := .held 2,limit := 4},
    {name := "pull up",toward := some (on (u.scale 1)),face := some u,hands := .pull,ends := .passed (lip.at_ + u.scale 0.15) u,limit := 4},
    {name := "stand up",toward := some (on (u.scale 1.5)),face := some u,ends := .above lip.at_.z,limit := 4} ]

/-- Play `count` clumsy runs, with one seed for each run from `first` on. -/
def runs (acts : List Act) (clumsy : Clumsy) (count : Nat) (first : Nat := 0) : List Run :=
  let g := r.ground
  Lab.sweep count fun k => r.play g acts clumsy (.ofSeed (first+k))

/-- The number of clumsy runs that finish. Test on seeds that you did not use for the design. -/
def tally (acts : List Act) (clumsy : Clumsy) (count : Nat) (first : Nat := 0) : Nat := (r.runs acts clumsy count first).countP (·.done)

/-- The acts that fail in clumsy runs, with the number of failures. -/
def trouble (acts : List Act) (clumsy : Clumsy) (count : Nat) (first : Nat := 0) : List (String × Nat) :=
  let fails := (r.runs acts clumsy count first).filterMap (·.failed)
  acts.zipIdx.filterMap fun (a,i) => if fails.contains i then some (a.name,fails.count i) else none

/-- A clumsy player starts again after each failure, at most `tries` times. The answer holds the total time and the number of failures, or `none` if no try succeeds. -/
def persist (g : Ground) (acts : List Act) (clumsy : Clumsy) (seed : Nat) (tries : Nat := 10) : Option (Float × Nat) := Id.run do
  let mut time : Float := 0
  for k in [0:tries] do
    let x := r.play g acts clumsy (.ofSeed (seed*1000+k))
    time := time + r.time x.state
    if x.done then return some (time,k)
  return none

end Gamelib.Blockout.Rig
