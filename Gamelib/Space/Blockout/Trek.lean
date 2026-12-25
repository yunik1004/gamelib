import Gamelib.Space.Blockout.Play

/-! Cross open land with real sizes: walk, climb, glide, swim and stay out of sight. -/

namespace Gamelib.Blockout

/-- Stamina rules. Speeds are meters per second and costs are points per second. A glider sinks
at `sink`. Stamina returns on the ground. A landing faster than `hard` hurts the player. -/
structure Stamina where
  full : Float := 100
  regain : Float := 30
  climb : Float := 2
  climbCost : Float := 10
  swim : Float := 3
  swimCost : Float := 6
  glide : Float := 8
  sink : Float := 1.6
  glideCost : Float := 4
  hard : Float := 16
  deriving Repr, Inhabited

/-- Rising air lifts a glider at `speed` inside a zone. -/
structure Wind where
  zone : Zone
  speed : Float
  deriving Repr, Inhabited

/-- Open land. `water` is the level of the sea. Players cannot climb the solids in `smooth`.
Without a `glider` the player falls. -/
structure Trek where
  level : Blockout
  stamina : Stamina := {}
  water : Option Float := none
  winds : List Wind := []
  smooth : List String := []
  glider : Bool := true
  deriving Repr, Inhabited

namespace Trek

structure Act where
  input : Input := {}
  glide : Bool := false
  deriving Repr, BEq, Inhabited

/-- `least` is the lowest stamina so far. `mark` counts the marks that the player has reached. -/
structure State where
  world : World
  player : Player
  stamina : Float
  least : Float
  mark : Nat := 0
  hurt : Nat := 0
  drowned : Bool := false
  deriving Repr, Inhabited

variable (t : Trek)

/-- Heights of a player relative to the water at which the player starts to swim. -/
private def deep (z : Float) : Bool := t.water.any fun w => z < w - 1

/-- Move the player for one step and leave the clock of the level unchanged. The player climbs by
moving against a steep surface and glides in the air. Without stamina the player falls from a wall, closes the glider or drowns. -/
def move (beat : Beat) (s : State) (a : Act) : State := Id.run do
  if s.drowned then return s
  let g := t.level
  let k := t.stamina
  let p := s.player
  let dt := g.tick
  let move := a.input.move.flat
  let calm : Blockout := {g with gravity := 0}
  let mut cost : Float := 0
  let mut level := g
  let mut q := p
  let mut input := a.input
  let mut climbs := false
  if t.deep p.at_.z then
    let up := ((t.water.getD 0) - 1 - p.at_.z)*3
    level := calm
    cost := k.swimCost
    q := {p with velocity := (move.scale k.swim) + ⟨0,0,min 2 up⟩,ground := none}
    input := {}
  else if let (some (n,i),true) := (p.wall,0 < s.stamina && p.down ≤ 0) then
    let into := move.dot (n.flat.unit)
    if into < -0.3 && !((g.solids[i]?).any fun c => t.smooth.contains c.name) && !a.input.jump then
      -- Climb along the surface and press against it.
      let up := (Vec.up - n.scale n.z).unit
      let side := move - n.flat.unit.scale into
      level := calm
      cost := k.climbCost
      climbs := true
      q := {p with velocity := up.scale k.climb + side.scale k.climb - n.scale 1,ground := none}
      input := {}
  else if a.glide && t.glider && p.ground.isNone && 0 < s.stamina && p.down ≤ 0 then
    let lift := t.winds.find? (·.zone.holds p.at_)
    let z := match lift with
      | some w => min w.speed (p.velocity.z + 2*g.gravity*dt)
      | none => max (-k.sink) (p.velocity.z - g.gravity*dt)
    level := {calm with runner := {g.runner with speed := k.glide}}
    cost := k.glideCost
    q := {p with velocity := {p.velocity with z}}
  let scene := beat.at_ s.world
  let (r,w) := level.stepPlayer scene s.world q input
  -- A climb gives no upward speed. Otherwise a player who lets go again and again rises without stamina.
  let r := if climbs then {r with velocity := {r.velocity with z := min 0 r.velocity.z}} else r
  let left := if 0 < cost then s.stamina - cost*dt
    else if r.ground.isSome then min k.full (s.stamina + k.regain*dt) else s.stamina
  let landed := p.ground.isNone && r.ground.isSome && p.velocity.z < -k.hard
  return {s with
    world := w, player := r, stamina := max 0 left, least := min s.least (max 0 left)
    hurt := s.hurt + if landed then 1 else 0
    drowned := left ≤ 0 && t.deep r.at_.z}

/-- Move the player, then advance the level by one step. -/
def step (beat : Beat) (s : State) (a : Act) : State :=
  if s.drowned then s else
  let r := t.move beat s a
  {r with world := t.level.stepBodies (beat.at_ s.world) r.world (some beat.calm)}

def begin_ (at_ : Vec) (stamina : Float := t.stamina.full) : State :=
  ⟨t.level.begin_,{at_},stamina,stamina,0,0,false⟩

structure Leg where
  act : Act
  steps : Nat
  deriving Repr, BEq, Inhabited

/-- Marks lead the search in order. The journey ends when the player stands on the last one. -/
structure Journey where
  start : Vec
  marks : List Vec
  near : Float := 3
  deriving Repr, Inhabited

private def lost (s : State) : Bool := s.drowned || s.player.at_.z < t.level.floorAt s.world.steps

private def Journey.next (j : Journey) (marks : Array Vec) (s : State) : State :=
  match marks[s.mark]? with
  | some m =>
    let last := s.mark+1 = marks.size
    if (m - s.player.at_).length < j.near && (!last || s.player.ground.isSome) then {s with mark := s.mark+1} else s
  | none => s

/-- Play a script. The result has reached all marks if `mark` equals their number. -/
def replay (j : Journey) (script : List Leg) (stamina : Float := t.stamina.full) : State := Id.run do
  let marks := j.marks.toArray
  let mut s := t.begin_ j.start stamina
  for beat in t.level.beats (script.foldl (fun n (l : Leg) => n + l.steps) 0), a in script.flatMap fun l => List.replicate l.steps l.act do
    s := j.next marks (t.step beat s a)
    if s.mark = marks.size || t.lost s then return s
  return s

inductive Outcome where
  | found (script : List Leg)
  | stuck (script : List Leg) (at_ : Vec) (stamina : Float)
  deriving Repr, Inhabited

def Outcome.script? : Outcome → Option (List Leg)
  | .found s => some s
  | .stuck .. => none

/-- Search for a journey without a hard landing. `width` states continue after each decision of
`hold` steps. `stuck` does not prove that no journey exists. -/
def search (j : Journey) (width : Nat := 10) (hold : Nat := 16) (decisions : Nat := 300)
    (stamina : Float := t.stamina.full) : Outcome := Id.run do
  let marks := j.marks.toArray
  let fixed := Scene.fixed t.level
  let mut beats : Array Beat := #[]
  let mut world := t.level.begin_
  let mut beam : Array (State × List Leg) := #[(t.begin_ j.start stamina,[])]
  let mut far : Float × State × List Leg := (1e9,t.begin_ j.start,[])
  let left (s : State) : Float := Id.run do
    let p := s.player.at_
    let some m := marks[s.mark]? | return -1e9
    let rise := max 0 (m.z - p.z - 0.5)
    -- A player who lacks the stamina for the rest of a climb waits first. The weight is small
    -- enough that a climb still counts as progress if the full stamina is too little.
    let need := min t.stamina.full (rise/t.stamina.climb*t.stamina.climbCost)
    let mut sum := (m - p).flat.length + 3*rise + 0.5*max 0 (need - s.stamina)
    for i in [s.mark+1:marks.size] do sum := sum + (marks.getD i {} - marks.getD (i-1) {}).length
    -- A reached mark always counts more than a short way.
    return sum - 10000*s.mark.toFloat
  for _ in [0:decisions] do
    for _ in [0:hold] do
      let scene := t.level.scene fixed world
      world := t.level.stepBodies scene world
      beats := beats.push ⟨scene,world⟩
    let mut next : Array (Float × State × List Leg) := #[]
    let mut seen : Std.HashSet (Int × Int × Int × Nat × Bool × Int × List Nat) := ∅
    for (s,path) in beam do
      let e := ((marks.getD s.mark {}) - s.player.at_).flat.unit
      let turns := [0.0,-40,40,-90,90].map fun a => Frame.spin Vec.up a e
      let runs : List Act := turns.map fun m => {input := {move := m}}
      let more : List Act := if s.player.ground.isSome then [{input := {move := e,jump := true}}]
        else {glide := true} :: (e.scale 0.3 :: turns.take 3).map fun m => {input := {move := m},glide := true}
      for a in {} :: (runs ++ more) do
        let mut r := s
        let mut used := 0
        for _ in [0:hold] do
          if t.lost r || r.mark = marks.size then break
          r := j.next marks (t.step (beats.getD r.world.steps default) r a)
          used := used+1
        if s.hurt < r.hurt || t.lost r then continue
        if r.mark = marks.size then return .found (⟨a,used⟩ :: path).reverse
        let q := r.player.at_
        let key := (q.x.round.toInt64.toInt,q.y.round.toInt64.toInt,q.z.round.toInt64.toInt,r.mark,r.player.ground.isSome,
          (r.stamina*5/t.stamina.full).round.toInt64.toInt,r.world.removed ++ r.world.open_)
        if seen.contains key then continue
        seen := seen.insert key
        next := next.push (left r,r,⟨a,used⟩ :: path)
    if next.isEmpty then break
    let best := next.qsort fun a b => a.1 < b.1
    if let some x := best[0]? then if x.1 < far.1 then far := x
    beam := (beamOf best width).map (·.2)
  return .stuck far.2.2.reverse far.2.1.player.at_ far.2.1.stamina

/-- A result with its time in seconds and its lowest stamina. A replay confirms it. -/
def journey? (j : Journey) (width : Nat := 10) (decisions : Nat := 300)
    (stamina : Float := t.stamina.full) : Option (Float × Float) := do
  let script ← (t.search j width (decisions := decisions) (stamina := stamina)).script?
  let s := t.replay j script stamina
  guard (s.mark = j.marks.length && s.hurt = 0)
  return ((script.foldl (fun n (l : Leg) => n + l.steps) 0).toFloat * t.level.tick,s.least)

end Trek

/-- The line from `a` to `b` meets the ground of `hills`. The check looks at eight points in each cell and finds each change between above and below.
A line through a tunnel or a hole is free. -/
private def Scene.hills? (c : Scene) (a b : Vec) : Bool := match c.solid.shape with
  | .hills cell h => Id.run do
    let a := c.now.toLocal a
    let d := c.now.toLocal b - a
    let count := max 1 (parts (8*d.flat.length/cell) 100000)
    let mut last : Option Bool := none
    for i in [0:count+1] do
      let p := a + d.scale (i.toFloat/count.toFloat)
      let above : Option Float := (Shape.height? cell h p.x p.y).map fun (z,_,_) => p.z - z
      if let some gap := above then
        if -2 ≤ gap && gap < 0.02 || last == some (decide (gap < 0)) then return true
      last := above.map fun gap => decide (0 ≤ gap)
    return false
  | _ => false

/-- The solids at time zero that block a view, without the `removed` ones. Compute them once for many lines and use `Scene.clear`. -/
def Scene.blocks (g : Blockout) (removed : List Nat := []) : Array Scene :=
  (Scene.fixed g).filter fun c => c.solid.kind == .block && !removed.contains c.index

/-- A straight line between two points meets none of these solids. On `hills` a peak that is narrower than an eighth of a cell can stay unseen. -/
def Scene.clear (scene : Array Scene) (a b : Vec) : Bool := Id.run do
  if scene.any (·.hills? a b) then return false
  let scene := scene.filter fun c => !(c.solid.shape matches .hills ..)
  let d := b - a
  let far := d.length
  let e := d.unit
  let mut s := 0
  -- Each step is at least five centimeters long.
  for _ in [0:parts (far/0.05)+1] do
    if far ≤ s then return true
    let p := a + e.scale s
    let gap := scene.foldl (init := 1e9) fun m c =>
      -- A ball around a solid gives a quick lower limit of the distance.
      let ball := (p - c.now.at_).length - c.reach
      if m < ball then m else min m (c.solid.shape.gap (c.now.toLocal p)).1
    if gap < 0.02 then return false
    s := s + max 0.05 (0.6*gap)
  return true

/-- A straight line between two points meets no solid. The test uses the solids at time zero
without the `removed` ones. On `hills` a peak that is narrower than an eighth of a cell can stay unseen. -/
def sees (g : Blockout) (a b : Vec) (removed : List Nat := []) : Bool := Scene.clear (Scene.blocks g removed) a b

/-- A guard walks along `stops` once per `period`, looks in the direction of its movement and sees
players up to `range` meters away within `cone` degrees on both sides. During a pause the guard looks in the direction of the last movement.
A guard with one stop looks in the direction `facing`. -/
structure Guard where
  stops : Array Vec
  period : Float
  range : Float
  cone : Float := 60
  facing : Vec := ⟨1,0,0⟩
  deriving Repr, Inhabited

/-- The place and the direction of a guard at a time. -/
def Guard.pose (w : Guard) (time : Float) : Vec × Vec :=
  let n := w.stops.size
  let u := (time/w.period - (time/w.period).floor) * n.toFloat
  let i := u.floor.toUInt64.toNat
  let a := w.stops.getD (i % n) {}
  let b := w.stops.getD ((i+1) % n) {}
  -- The current leg or the last one before it with a length.
  let leg := (List.range n).findSome? fun k =>
    let d := w.stops.getD ((i+1+n-k) % n) {} - w.stops.getD ((i+n-k) % n) {}
    if d.length < 1e-6 then none else some d
  (a + (b-a).scale (u - u.floor),(leg.getD w.facing).unit)

def Guard.notices (w : Guard) (g : Blockout) (time : Float) (p : Vec) (removed : List Nat := []) : Bool :=
  let (at_,dir) := w.pose time
  let d := p - at_
  d.length ≤ w.range && (radians w.cone).cos ≤ dir.dot d.unit && g.sees (at_ + ⟨0,0,1.5⟩) (p + ⟨0,0,1.2⟩) removed

/-- Seconds at which a guard sees the player during a script, checked twice per second. -/
def Trek.seen (t : Trek) (guards : List Guard) (j : Trek.Journey) (script : List Trek.Leg) : List Float := Id.run do
  let marks := j.marks.toArray
  let mut s := t.begin_ j.start
  let mut out := #[]
  let every := max 1 (parts (0.5/t.level.tick).round)
  for beat in t.level.beats (script.foldl (fun n (l : Trek.Leg) => n + l.steps) 0), a in script.flatMap fun l => List.replicate l.steps l.act do
    s := j.next marks (t.step beat s a)
    if s.world.steps % every = 0 then
      let time := t.level.time s.world
      if guards.any fun w => w.notices t.level time s.player.at_ (s.world.removed ++ s.world.open_) then out := out.push time
  return out.toList

end Gamelib.Blockout
