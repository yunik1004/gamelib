import Gamelib.Space.Envelope
import Gamelib.World.Map.Run

/-! Prove that no input leads past an obstacle, such as a gap, a wall or a locked door.

`Obstacle.limits` reads the walls and the moving things, and the size and speed of a walking body, from a world. It gives an `Envelope`: cells in which the body can be, cells with a support, and the
greatest speeds. `Obstacle.bars` searches every movement within these limits, for every list of orders and every timing.

**Proved in Lean.** `Envelope.survey_proved`: the search misses no movement within the limits. `Guarded.never_escapes`: in a game with the guard no order leads past the obstacle, whatever the
rules are and however the numbers round. The guard sends a body back to its start if it breaks the limits.

**Not proved.** That a game without the guard keeps the limits. The limits follow from the laws of the world and the rule `walk`, with a margin. `Obstacle.barred` compares them with random runs
and with the best run of a search.

Limits: the body is upright, has legs and consists of capsules and balls on one axis. Jumps, walks, ladders, doors, belts and things with a drive count. A door counts as open, and a thing with a
meter as broken, until you list its name in `shut`. Other bodies with a mass, bouncy things, water, wind and planets have no limits here, and the answer names them. For other rules that move the
body, such as a dash, give their speeds in `push` and `toss`. -/

namespace Gamelib.World.Map
open Blockout (Vec Shape Frame)
open Angle (radians)

/-- The part of a world that a proof covers. `low` and `high` are its corners. In a `side` view the body keeps its second coordinate.
* `cell` is the size of a cell. A wall at any place must be at least one and a half cells thick. A thinner one counts only if it lies in the middle of its cells. A smaller cell proves more and
takes longer.
* A fall of `drop` meters onto an edge can turn into speed along the ground. The guard stops a body that gets more.
* `push` and `toss` are more speed along the ground and upward, in meters per second, for rules other than `walk`.
* A body below the height `pit` has fallen and starts again.
* `shut` names doors that stay shut and things that do not break. -/
structure Region where
  low : Vec
  high : Vec
  side : Bool := true
  cell : Float := 0.5
  drop : Float := 1
  push : Float := 0
  toss : Float := 0
  pit : Float := -1e6
  shut : List String := []
  deriving Repr, Inhabited

/-- One unit of an envelope is a micrometer. -/
private def unit : Float := 1000000
private def whole (x : Float) : Int := (x*unit).floor.toInt64.toInt
private def natural (x : Float) : Nat := (x*unit).ceil.toUInt64.toNat

namespace Region
variable (r : Region)
def key (p : Vec) : Envelope.Cell := let c := (natural r.cell : Int); (whole p.x/c,whole p.y/c,whole p.z/c)
def middle (k : Envelope.Cell) : Vec :=
  let at_ (i : Int) := (Float.ofInt i + 0.5)*r.cell
  ⟨at_ k.1,if r.side then r.low.y else at_ k.2.1,at_ k.2.2⟩
/-- Cells that the region holds. -/
def cells : List Envelope.Cell :=
  let (x0,y0,z0) := r.key r.low
  let (x1,y1,z1) := r.key r.high
  let span (a b : Int) := (List.range (b-a+1).toNat).map fun i : Nat => a + i
  (span x0 x1).flatMap fun x => (if r.side then [y0] else span y0 y1).flatMap fun y => (span z0 z1).map fun z => (x,y,z)
/-- The edge of the region. A movement that leaves here counts as a way past the obstacle, so the proof does not depend on the size of the region. -/
def edge (k : Envelope.Cell) : Bool :=
  let (x0,y0,z0) := r.key r.low
  let (x1,y1,z1) := r.key r.high
  k.1 == x0 || k.1 == x1 || k.2.2 == z1 || (!r.side && (k.2.1 == y0 || k.2.1 == y1)) || k.2.2 == z0 && whole r.pit < z0*natural r.cell
end Region

/-- The reason why a world has no limits. -/
inductive Unbounded where
  | region
  /-- The body is not upright, has no legs or another shape, or a number is not finite. -/
  | body
  /-- A speed is so great that the search would look at too many cells. -/
  | speed
  /-- The start has no support or lies outside of the region. -/
  | start
  /-- This thing can give any speed: it bounces, or it is a body with a mass. -/
  | thing (name : String)
  | area (name : String)
  | wells
  deriving Repr, BEq

/-- A body that must not get into an area: the rules, the world at the start, the body and the goal. -/
structure Obstacle (σ : Type) where
  rules : Rule σ
  start : World
  who : Id
  goal : Area

/-! ## The limits -/

/-- What a proof knows of the body. `balls` are the heights and radii of the balls that stand for it, over the feet. -/
private structure Body where
  balls : List (Float × Float)
  legs : Float
  walk : Float
  jump : Float
  climb : Float
  pull : Float
  slope : Float

private def body? (w : World) (i : Id) : Option Body := do
  let t ← w.thing? i
  guard (t.upright && 0 < t.legs && 0 < t.mass && !t.parts.isEmpty && t.on.isNone)
  let s := t.stand
  let balls ← t.parts.toList.mapM fun p => if 1e-6 < p.frame.at_.flat.length || 0 < p.bounce then none else match p.shape with
    | .capsule r h => some [(s + p.frame.at_.z - h/2 + r,r),(s + p.frame.at_.z,r),(s + p.frame.at_.z + h/2 - r,r)]
    | .ball r => some [(s + p.frame.at_.z,r)]
    | _ => none
  let b : Body := {balls := balls.flatten,legs := t.legs,walk := t.base "walk",jump := t.base "jump",climb := t.base "climb" 2,pull := w.gravity*t.base "weight" 1,slope := t.base "slope" 50}
  guard ((b.walk + b.jump + b.climb + b.pull + b.slope + b.legs).isFinite && 0 < b.pull && 0 ≤ b.walk && 0 ≤ b.jump && b.balls.all fun (_,r) => 0 < r)
  some b

/-- A solid thing at the places that it can have, each with the place one tick later. A thing with one place is a wall, unless it can open or break. -/
private structure Block where
  thing : Thing
  poses : Array (Frame × Frame)
  wall : Bool

private def Block.of (r : Region) (w : World) (t : Thing) : Block :=
  let shut := r.shut.contains t.name
  let door := 0 < t.base "door" && !shut
  if door then
    let f := t.frame
    let slide := f.dir ⟨t.base "slidex",t.base "slidey",t.base "slidez"⟩
    let hinge := f.toWorld ⟨t.base "hingex",t.base "hingey",0⟩
    let open_ (k : Float) : Frame := let g := {f with at_ := f.at_ + slide.scale k}; if t.base "swing" == 0 then g else g.turn hinge f.ez (t.base "swing"*k)
    let step := w.tick/max w.tick (t.base "door")
    ⟨t,(Array.range 9).map fun k => (open_ (k.real/8),open_ (min 1 (k.real/8 + step))),false⟩
  else match t.drive with
  | .still => ⟨t,#[(t.frame,t.frame)],shut || t.meters.isEmpty && t.base "block" ≤ 0⟩
  | d =>
    let period := match d with | .turn _ rate .. => if rate.abs < 1e-6 then 0 else 360/rate.abs | .swing _ _ p .. | .path _ p _ => p | .still => 0
    let n := max 1 (Blockout.parts (period/0.05) 2000)
    ⟨t,(Array.range n).map fun k => let time := period*k.real/n.real; (t.pose time,t.pose (time + w.tick)),false⟩

/-- The greatest speed of a point of the block. -/
private def Block.speed (b : Block) (tick : Float) : Float :=
  let reach := b.thing.parts.foldl (fun m p => max m (p.frame.at_.length + p.shape.reach)) 0
  b.poses.foldl (init := 0) fun m (f,g) => max m (((g.at_ - f.at_).length + reach*((g.ex - f.ex).length + (g.ey - f.ey).length + (g.ez - f.ez).length))/tick)

/-- The cells in which the body can be, the cells in which its feet stand, and the greatest way up in one tick from the cells with a support. -/
private structure Marks where
  free : Std.HashSet Envelope.Cell := ∅
  stand : Std.HashSet Envelope.Cell := ∅
  support : Std.HashMap Envelope.Cell Nat := ∅

private def Marks.hold (m : Marks) (k : Envelope.Cell) (way : Nat) : Marks := {m with support := m.support.insert k (max (m.support.getD k 0) way)}

/-- The greatest speed upward after the contact with an edge. An edge turns a part of the run into height. -/
private def clip (up run : Float) : Float := (up + (up*up + run*run).sqrt)/2 + 0.3

/-- Compute limits that contain each run. A thing that moves, opens or breaks never blocks the body, but the body can jump from each place that it visits. The computation measures the solids at sample
points and adds a margin, so compare it with runs by `Obstacle.strays`. -/
def Obstacle.limits {σ : Type} (o : Obstacle σ) (r : Region) : Except Unbounded Envelope := do
  let w := ready o.start
  if !(0 < r.cell && 0 ≤ r.drop && 0 ≤ r.push && 0 ≤ r.toss && (r.cell + r.drop + r.push + r.toss + r.low.x + r.low.y + r.low.z + r.high.x + r.high.y + r.high.z + r.pit).isFinite) then throw .region
  if 400000 < ((r.high.x - r.low.x)/r.cell + 2)*((r.high.z - r.low.z)/r.cell + 2)*(if r.side then 1 else (r.high.y - r.low.y)/r.cell + 2) then throw .region
  if !w.wells.isEmpty then throw .wells
  let some b := body? w o.who | throw .body
  let dt := w.tick
  let tall := b.balls.foldl (fun m (h,c) => max m (h + c)) 0
  -- Only what comes near the region counts. A movement that leaves the region ends the proof.
  let inside (p : Vec) (far : Float) : Bool :=
    let on (x low high : Float) : Bool := low - far ≤ x && x ≤ high + far
    on p.x r.low.x r.high.x && on p.z (r.low.z - tall) (r.high.z + tall) && on p.y r.low.y (if r.side then r.low.y else r.high.y)
  for a in w.areas do
    if (50 < a.density || a.flow != {}) && inside a.at_ (a.size.length/2 + 1) then throw (.area a.name)
  let mut blocks : Array Block := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if i == o.who || t.gone || !t.solid || t.parts.isEmpty || t.on.any (·.1 == o.who) then continue
    let b := Block.of r w t
    let far := t.reach + 1
    if !b.poses.any fun (f,_) => inside f.at_ far then continue
    if 0 < t.mass || t.on.isSome || t.parts.any (0 < ·.bounce) then throw (.thing t.name)
    blocks := blocks.push b
  let carry := blocks.foldl (fun m b => max m (if b.wall then 0 else b.speed dt)) 0
  let belt := blocks.foldl (fun m b => b.thing.parts.foldl (fun m p => max m p.belt.length) m) 0
  let run := b.walk + carry + belt + r.push
  let half := r.cell*(if r.side then 0.7072 else 0.8661)
  let steep := (radians b.slope).cos - 0.02
  let e := r.cell/2
  let offsets : List Vec := if r.side then [-e,-e/2,0,e/2,e].map fun x => ⟨x,0,0⟩ else [-e,0,e].flatMap fun x => [-e,0,e].map fun y => ⟨x,y,0⟩
  -- A cell has 27 parts, 9 in a side view. The body cannot be in a cell if it stands deep in some wall in each part. So walls that meet at a seam leave no way through.
  let thirds := [-2*e/3,0,2*e/3]
  let parts : List Vec := thirds.flatMap fun x => (if r.side then [0] else thirds).flatMap fun y => thirds.map fun z => ⟨x,y,z⟩
  -- Places in a cell for the contacts. The body does not touch an edge where it would stand deep in a wall.
  let spots : List Vec := offsets.flatMap fun d => [-e,0,e].map fun z => d + ⟨0,0,z⟩
  let down := (whole (b.pull*dt*dt)).toNat - 2
  let mut m : Marks := {}
  for k in r.cells do
    let p := r.middle k
    if p.z + e < r.pit then continue
    let mut full : Nat := 0
    let mut stuck : Nat := 0
    let mut stands := false
    let mut touches := false
    let mut up : Float := 0
    for block in blocks do
      let some (f,_) := block.poses[0]? | continue
      if !block.wall || tall + 1.2*r.cell + 0.5 < (p - f.at_).length - block.thing.reach then continue
      for part in block.thing.parts do
        let at_ : Frame := ⟨f.toWorld part.frame.at_,f.dir part.frame.ex,f.dir part.frame.ey,f.dir part.frame.ez⟩
        let gap (q : Vec) : Float := (part.shape.gap (at_.toLocal q)).1
        for (h,c) in b.balls do
          if c + half ≤ gap (p + ⟨0,0,h⟩) then continue
          for (d,i) in parts.zipIdx do
            if !full.testBit i && gap (p + d + ⟨0,0,h⟩) + half/3 < c - 0.15 then full := full ||| (1 <<< i)
          for (d,i) in spots.zipIdx do
            if !stuck.testBit i && gap (p + d + ⟨0,0,h⟩) < c - 0.2 then stuck := stuck ||| (1 <<< i)
    if full + 1 == 1 <<< parts.length then continue
    for block in blocks do
      for (f,_) in block.poses do
        let far := (p - f.at_).length - block.thing.reach
        if tall + 1.2*r.cell + 0.5 < far then continue
        let rise := if block.wall then 0 else block.speed dt
        for part in block.thing.parts do
          let at_ : Frame := ⟨f.toWorld part.frame.at_,f.dir part.frame.ex,f.dir part.frame.ey,f.dir part.frame.ez⟩
          let gap (q : Vec) : Float × Vec := part.shape.gap (at_.toLocal q)
          -- The feet stand on a surface in this cell.
          if (gap p).1 ≤ half + 0.1 then
            for d in offsets do
              if let some (way,n) := rayShape part.shape at_ (p + d + ⟨0,0,e+0.02⟩) ⟨0,0,-1⟩ (r.cell+0.04) then
                if 1e-6 < way && steep ≤ n.z then
                  stands := true
                  up := max up (b.jump + rise)
          -- The body touches a slope or an edge.
          for (h,c) in b.balls do
            if c + half + 0.1 < (gap (p + ⟨0,0,h⟩)).1 then continue
            -- On a ladder a jump adds to the climb.
            if 0 < block.thing.base "ladder" then up := max up (b.climb + clip b.jump run + rise)
            for (d,i) in spots.zipIdx do
              if stuck.testBit i then continue
              let (x,n) := gap (p + d + ⟨0,0,h⟩)
              if c + 0.05 < x then continue
              touches := true
              if 0.02 < (at_.dir n).z then up := max up (clip b.jump run + rise)
              -- Friction at a wall can stop a fall, but it lifts nobody, unless the wall itself moves up.
              else if 0 < rise + belt then up := max up (rise + belt)
    m := {m with free := m.free.insert k}
    if stands then m := {m with stand := m.stand.insert k}
    if touches && up == 0 && !stands then m := m.hold k down
    else if 0 < up || stands then m := m.hold k (natural ((up + r.toss + b.pull*dt)*dt))
  let top := m.support.fold (fun m _ v => max m v) 0
  let high := max 1 (r.high.z - max r.low.z r.pit)
  -- The speed along the ground from a fall onto an edge lasts for a whole flight, because nobody brakes in the air without an order.
  let aside := (2*b.pull*r.drop).sqrt/2 + carry
  let air := (b.jump + (b.jump*b.jump + 2*b.pull*high).sqrt)/b.pull
  let lift := natural (b.legs + 0.1 + carry*dt)
  let fast := natural (run*dt)
  let env : Envelope := {
    cell := natural r.cell,run := fast,side := if r.side then 0 else fast,rise := max top lift
    fall := natural (((2*b.pull*high).sqrt + b.pull*dt + carry)*dt) + natural 0.1
    gravity := down
    slip := natural (0.15 + aside*air),jolt := natural (0.1 + aside*dt)
    free := m.free.contains,support := m.support.get?,stand := m.stand.contains,lift }
  let passed (x : Nat) := 2*x/env.cell + 3
  if 100000 < passed (env.run + env.jolt)*passed env.wide*passed (env.fall + env.rise) then throw .speed
  return env

/-! ## The proof -/

/-- The answer of `Obstacle.bars`. -/
inductive Barrier where
  /-- No movement within the limits reaches the goal. -/
  | proved
  /-- The limits allow a way to this place. They ignore much, so this is not a run. -/
  | open_ (at_ : Vec)
  | unbounded (why : Unbounded)
  | cutoff
  deriving Repr, BEq

namespace Obstacle
variable {σ : Type} (o : Obstacle σ)

/-- The feet of the body at the start. -/
def feet : Vec := ((ready o.start).things.getD o.who default).foot

/-- Cells that a proof must keep empty: the goal with a margin of half a cell, and the edges of the region. -/
def escapes (r : Region) (k : Envelope.Cell) : Bool :=
  let d := r.middle k - o.goal.at_
  let near (x size : Float) : Bool := x.abs ≤ (size + r.cell)/2
  r.edge k || near d.x o.goal.size.x && near d.y o.goal.size.y && near d.z o.goal.size.z

/-- Search all movements within limits that somebody has computed. -/
def closes (r : Region) (e : Envelope) : Barrier :=
  if (e.support (r.key o.feet)).isNone then .unbounded .start else
  -- The limits and the region must use the same cells.
  if e.cell ≠ natural r.cell then .cutoff else
  match e.survey (r.key o.feet) (o.escapes r) 4000000 with
  | .proved => .proved
  | .found k => .open_ (r.middle k)
  | .unsupported => .unbounded .start
  | .cutoff => .cutoff

/-- Prove that nobody gets into the goal, whatever the orders are. -/
def bars (r : Region) : Barrier := match o.limits r with
  | .error e => .unbounded e
  | .ok e => o.closes r e

end Obstacle

/-- A run with a guard. `at_` is the place of the feet. `states` holds the movements within the limits that fit the run. `broken` is the first tick at which the guard sent the body back, with the
place. -/
structure Guarded (σ : Type) where
  world : World
  memory : σ
  at_ : Vec
  states : List Envelope.State
  ticks : Nat := 0
  broken : Option (Nat × Vec) := none

namespace Guarded
variable {σ : Type} (o : Obstacle σ) (r : Region) (e : Envelope)

/-- The states of a body at rest. -/
def rest (p : Vec) : List Envelope.State := e.rest (r.key p) (whole p.x) (whole p.y) (whole p.z)

/-- The body stands at the start again, as it was there. -/
def home (w : World) (m : σ) (ticks : Nat) (broken : Option (Nat × Vec)) : Guarded σ :=
  {world := {w with things := w.things.set! o.who ((ready o.start).things.getD o.who default)},memory := m,at_ := o.feet,states := rest r e o.feet,ticks,broken}

/-- In a side view the body keeps its second coordinate. -/
private def flat (r : Region) (w : World) (who : Id) (y : Float) : World :=
  if r.side then {w with things := w.things.modify who fun t => {t with frame.at_.y := y,velocity.y := 0}} else w

/-- One tick of the game and of the guard. After a fall, and after a tick that breaks the limits, the body returns to the start. In a side view it keeps its second coordinate. -/
def tick (s : Guarded σ) (orders : Array Order) : Guarded σ :=
  let (w,m) := Check.stepWith o.rules orders s.world s.memory
  let n := s.ticks + 1
  let w := flat r w o.who s.at_.y
  let p := (w.things.getD o.who default).foot
  if p.z < r.pit then home o r e w m n s.broken else
  match e.track s.states false (whole p.x) (whole p.y) (whole p.z) with
  | [] => home o r e w m n (s.broken.or (some (s.ticks,p)))
  | t :: more => {s with world := w,memory := m,at_ := p,states := t :: more,ticks := n}

/-- Play the orders of each tick with the guard. -/
def run (orders : List (Array Order)) : Guarded σ :=
  let w := ready o.start
  orders.foldl (tick o r e) (home o r e w (o.rules.start w) 0 none)

/-- The states begin at the start, keep the limits and stand where the body stands. -/
private def Good (s : Guarded σ) : Prop := s.states ≠ [] ∧ ∀ t ∈ s.states, e.Motion (r.key o.feet) t ∧ t.x = whole s.at_.x ∧ t.y = whole s.at_.y ∧ t.z = whole s.at_.z

private theorem home_good (h : rest r e o.feet ≠ []) (w : World) (m : σ) (n : Nat) (b : Option (Nat × Vec)) : Good o r e (home o r e w m n b) :=
  ⟨h,fun _ mem => e.rest_motion mem⟩

private theorem tick_good (h : rest r e o.feet ≠ []) {s : Guarded σ} (now : Array Order) (good : Good o r e s) : Good o r e (tick o r e s now) := by
  unfold tick
  simp only
  split
  · exact home_good o r e h ..
  · split
    · exact home_good o r e h ..
    · rename_i eq
      exact ⟨by simp,fun x mem => e.track_motion (fun s mem => (good.2 s mem).1) (eq ▸ mem)⟩

/-- After every list of orders, the feet stand in no cell of `escapes`. So no order leads past the obstacle. This statement holds for a game with the guard, for all rules and for every rounding of its
numbers. -/
theorem never_escapes (proof : o.closes r e = .proved) (stand : (rest r e o.feet).isEmpty = false) (orders : List (Array Order)) :
    o.escapes r (r.key (run o r e orders).at_) = false := by
  have stand : rest r e o.feet ≠ [] := by simpa using stand
  have good : ∀ (l : List (Array Order)) (s : Guarded σ), Good o r e s → Good o r e (l.foldl (tick o r e) s) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun s h => ih _ (tick_good o r e stand a h)
  obtain ⟨some_,all⟩ := good orders _ (home_good o r e stand (ready o.start) (o.rules.start (ready o.start)) 0 none)
  change (run o r e orders).states ≠ [] at some_
  change ∀ t ∈ (run o r e orders).states, e.Motion (r.key o.feet) t ∧ t.x = whole (run o r e orders).at_.x ∧ t.y = whole (run o r e orders).at_.y ∧ t.z = whole (run o r e orders).at_.z at all
  obtain ⟨t,here⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨motion,x,y,z⟩ := all t here
  unfold Obstacle.closes at proof
  split at proof
  · cases proof
  split at proof
  · cases proof
  · rename_i same
    split at proof
    · rename_i ok
      have := e.survey_proved ok motion
      simp only [Decidable.not_not] at same
      simpa only [Envelope.State.at_,Region.key,x,y,z,same] using this
    all_goals cases proof
end Guarded

/-! ## Comparison with runs -/

/-- Orders of somebody who presses the buttons at random, for each tick. In a side view it goes only along the first axis. -/
def mash (who : Id) (seed : Nat) (ticks : Nat) (side : Bool := true) (hold : Nat := 10) : List (Array Order) := Id.run do
  let mut d : Lab.Dice := Lab.Dice.ofSeed (1000+seed)
  let mut out := #[]
  let mut now : Array Order := #[]
  for k in [0:ticks] do
    if k % max 1 hold == 0 then
      let (a,d₁) := d.roll 360
      let (b,d₂) := d₁.roll 14
      d := d₂
      let aim : Vec := if side then (if a % 4 == 0 then ⟨-1,0,0⟩ else ⟨1,0,0⟩) else .heading a.real
      let press (yes : Bool) (o : Order) : Array Order := if yes then #[o] else #[]
      now := press (b % 7 != 0) {who,verb := "go",aim} ++ press (b % 2 == 0) {who,verb := "jump"} ++ press (b % 3 != 0) {who,verb := "climb",aim := ⟨0,0,1⟩}
    out := out.push now
  return out.toList

namespace Obstacle
variable {σ : Type} (o : Obstacle σ)

/-- Play orders with the guard and find the first tick that breaks the limits. `none` means that the guard never acts, so the run is the same as without it. -/
def strays (r : Region) (e : Envelope) (orders : List (Array Order)) : Option (Nat × Vec) := (Guarded.run o r e orders).broken

/-- Nobody gets past the obstacle: `bars` gives a proof, `runs` random runs of fifteen seconds stay within its limits, and a search for a fast run does not find the goal. The edge of the region counts
as a way past the obstacle, so a region that is too small gives `false`. -/
@[inline] def barred (r : Region) (runs : Nat := 24) : Bool :=
  (o.limits r).toOption.any fun e => o.closes r e == .proved &&
    (Lab.parallel (List.range runs) fun k => (o.strays r e (mash o.who k (o.start.ticks 15) r.side)).isNone).all id &&
    ({rules := o.rules,start := o.start,who := o.who,goal := o.goal.at_,near := (min o.goal.size.x (min o.goal.size.y o.goal.size.z))/2,width := 8,rounds := 40} : Run σ).best?.isNone

end Obstacle
end Gamelib.World.Map
