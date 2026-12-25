import Gamelib.Space.Blockout.Basic
import Std.Data.HashSet

/-! Play a blockout: follow a script, search for a run and let many players move together. -/

namespace Gamelib.Blockout

/-- The course between a start and a finish. `marks` guide the search in order. A player reaches
a mark at `near` meters, measured without the height. The finish is the last zone. A run must take the
solids in `takes` first. A mark near such a solid counts after a player has taken it. In a race, an item that one player takes counts for all. -/
structure Trail where
  level : Blockout
  start : Vec
  marks : List Vec := []
  finish : Zone
  near : Float := 2
  takes : List String := []
  /-- A mark counts only for a player at most this many meters above it. Set it if the player must come down to a mark,
  for example to a portal in the floor. `none` ignores the height. -/
  high : Option Float := none
  deriving Repr, Inhabited

/-- Hold an input for some steps. -/
structure Hold where
  input : Input
  steps : Nat
  deriving Repr, BEq, Inhabited

/-- The state of one run. `mark` counts the marks that the player has reached. -/
structure Run where
  world : World
  player : Player
  mark : Nat := 0
  deriving Repr, Inhabited

variable (c : Trail)

/-- Start a run after some steps of the clock. -/
def Trail.begin_ (steps : Nat := 0) : Run :=
  ⟨((c.level.beats steps).back?.map (·.calm)).getD c.level.begin_,{at_ := c.start},0⟩

def Trail.targets : Array Vec := (c.marks ++ [c.finish.at_]).toArray

/-- A run has removed this solid. An item whose `gone` time has passed is lost and not taken. -/
private def World.took (w : World) (i : Nat) : Bool := w.removed.contains i && !w.expired.contains i

/-- The solids in `takes` that nobody has taken. -/
private def Trail.lacks (w : World) : List Solid :=
  if c.takes.isEmpty then [] else c.level.solids.zipIdx.toList.filterMap fun (s,i) => if c.takes.contains s.name && !w.took i then some s else none

/-- The run has everything in `takes`. An unknown name is never taken. -/
private def Trail.stocked (w : World) : Bool := c.takes.all fun n => (c.level.index? n).any w.took

/-- The number of the next mark for a player at `p` who runs to `aim`, a place at mark `m`. -/
private def Trail.passed (targets : Array Vec) (w : World) (m : Nat) (aim p : Vec) : Nat :=
  match targets[m]? with
  | some t => if m+1 < targets.size && (aim - p).flat.length < c.near && c.high.all (p.z - t.z ≤ ·) && (c.lacks w).all (fun s => c.near < (s.at_ - t).flat.length) then m+1 else m
  | none => m

private def Trail.advance (beats : Array Beat) (targets : Array Vec) (r : Run) (i : Input) : Run :=
  let (w,p) := c.level.step (beats.getD r.world.steps default) r.world r.player i
  ⟨w,p,c.passed targets w r.mark (targets.getD r.mark {}) p.at_⟩

def Trail.won (r : Run) : Bool :=
  c.stocked r.world && r.player.ground.isSome && c.finish.holds r.player.at_
def Trail.fallen (r : Run) : Bool := r.player.at_.z < c.level.floorAt r.world.steps

/-- Play a script. The run stops at the finish or after a fall. -/
def Trail.replay (script : List Hold) (r : Run := c.begin_) : Run := Id.run do
  let beats := c.level.beats (r.world.steps + script.foldl (fun n (h : Hold) => n + h.steps) 0)
  let targets := c.targets
  let mut r := r
  for h in script do
    for _ in [0:h.steps] do
      if c.won r || c.fallen r then return r
      r := c.advance beats targets r h.input
  return r

/-- Rules for the search. A decision holds for `hold` steps. `width` runs continue after each
decision. With `carry` the search also carries and throws solids. `clean` rejects runs in which a solid knocks the player down. -/
structure Hunt where
  width : Nat := 12
  hold : Nat := 8
  decisions : Nat := 200
  clean : Bool := true
  carry : Bool := false
  /-- Turns away from the direction of the next mark, in degrees. -/
  angles : List Float := [0,-35,35,-80,80]
  deriving Repr, Inhabited

/-- Meters along the marks that remain. Height that the player lacks counts four times, because a
falling player also moves forward. -/
private def remaining (targets : Array Vec) (r : Run) : Float := Id.run do
  let mut sum := match targets[r.mark]? with
    | some t => 4 * max 0 (t.z - r.player.at_.z - 0.5)
    | none => 0
  let mut from_ := r.player.at_
  for k in [r.mark:targets.size] do
    let t := targets.getD k {}
    sum := sum + (t - from_).flat.length
    from_ := t
  -- A reached mark always counts more than a short way.
  return sum - 10000*r.mark.toFloat

/-- Keep `width` runs of a sorted list: one half with the most progress and the rest spread over the others. -/
def beamOf {A : Type} (best : Array A) (width : Nat) : Array A :=
  let half := best.extract 0 (width/2)
  let rest := best.extract (width/2) best.size
  let gap := max 1 (rest.size / (width - width/2))
  let spread := rest.zipIdx.filterMap fun (x,k) => if k % gap = 0 then some x else none
  half ++ spread.extract 0 (width - width/2)

/-- `stuck` gives the most advanced script and its last position. It does not prove that no run
exists. -/
inductive Outcome where
  | found (script : List Hold)
  | stuck (script : List Hold) (at_ : Vec)
  deriving Repr, Inhabited

def Outcome.script? : Outcome → Option (List Hold)
  | .found s => some s
  | .stuck .. => none

/-- Search for a run that starts after some steps of the clock. The search keeps the most advanced
runs after each decision. `replay` confirms a result. -/
def Trail.run? (hunt : Hunt := {}) (steps : Nat := 0) : Outcome := Id.run do
  let targets := c.targets
  let first := c.begin_ steps
  let fixed := Scene.fixed c.level
  -- The beats grow with the search.
  let mut beats : Array Beat := Array.replicate steps default
  let mut world := first.world
  let mut beam : Array (Run × List Hold) := #[(first,[])]
  let mut far : Float × List Hold × Vec := (1e9,[],c.start)
  for _ in [0:hunt.decisions] do
    for _ in [0:hunt.hold] do
      let scene := c.level.scene fixed world
      world := c.level.stepBodies scene world
      beats := beats.push ⟨scene,world⟩
    let mut next : Array (Float × Run × List Hold) := #[]
    let mut seen : Std.HashSet (Int × Int × Int × Bool × Nat × List Nat × Bool × Int) := ∅
    for (r,path) in beam do
      let to := ((targets.getD r.mark {}) - r.player.at_).flat
      let inputs : List Input := if 0 < r.player.down then [({} : Input)] else
        let e := to.unit
        let runs := hunt.angles.map fun a => (Frame.spin Vec.up a e)
        ({} : Input) :: runs.map (fun m => {move := m}) ++
          (if r.player.ground.isSome || 0 < r.player.flight || r.player.floats then (runs.take 3).map fun m => {move := m,jump := true} else [])
      let inputs := if hunt.carry then inputs ++ inputs.map ({· with hold := true}) else inputs
      for i in inputs do
        let mut s := r
        let mut used := 0
        let mut done := false
        for _ in [0:hunt.hold] do
          if done then break
          s := c.advance beats targets s i
          used := used+1
          done := c.won s || c.fallen s
        if c.won s && !(hunt.clean && r.player.hits < s.player.hits) then
          return .found ({input := i,steps := used} :: path).reverse
        if c.fallen s || (hunt.clean && r.player.hits < s.player.hits) then continue
        let a := s.player.at_
        let key := ((a.x*2).round.toInt64.toInt,(a.y*2).round.toInt64.toInt,(a.z*2).round.toInt64.toInt,
          s.player.ground.isSome,s.mark,s.world.removed ++ s.world.open_,s.player.held.isSome,(s.player.flight*2).round.toInt64.toInt)
        if seen.contains key then continue
        seen := seen.insert key
        next := next.push (remaining targets s,s,{input := i,steps := used} :: path)
    if next.isEmpty then break
    let best := next.qsort fun a b => a.1 < b.1
    if let some (d,r,path) := best[0]? then
      if d < far.1 then far := (d,path,r.player.at_)
    beam := (beamOf best hunt.width).map (·.2)
  return .stuck far.2.1.reverse far.2.2

/-- The seconds of a script. -/
def seconds (level : Blockout) (script : List Hold) : Float :=
  (script.foldl (fun n (h : Hold) => n + h.steps) 0).toFloat * level.tick

/-- The search and an independent replay agree. -/
def Trail.confirms (script : List Hold) (steps : Nat := 0) (clean : Bool := true) : Bool :=
  let r := c.replay script (c.begin_ steps)
  c.won r && (!clean || r.player.hits = 0)

/-- The seconds of the first script that `Trail.run?` finds, if an independent replay finishes with it. With `hunt.clean` the replay must also
take no hit. A faster run can exist. -/
def Trail.best? (hunt : Hunt := {}) (steps : Nat := 0) : Option Float :=
  (c.run? hunt steps).script?.bind fun s => if c.confirms s steps hunt.clean then some (seconds c.level s) else none

/-- A computer player. `delay` counts the steps between two decisions and `aim` is the greatest
error of its direction in degrees. In `skill` of 100 decisions it looks ahead for `sight` steps and
compares a run, a jump, a wait and two turns. Otherwise it runs and jumps over gaps. In `grip` of
100 decisions it grabs a rival within reach, and both are slow for half a second. -/
structure Bot where
  start : Vec
  delay : Nat := 14
  skill : Nat := 80
  sight : Nat := 28
  aim : Float := 10
  grip : Nat := 0
  /-- The bot carries a solid with `toss` and throws it at an enemy or a solid that breaks. -/
  throws : Bool := false
  /-- In a ball round the bot stays between the ball and the own goal. -/
  keeper : Bool := false
  /-- The bot runs this many meters to the left of the marks. -/
  lane : Float := 0
  /-- The bot waits at an edge until ground is within a jump, for example a ferry. It avoids each fall that it foresees
  and jumps up to a higher mark. In water it swims to the depth of the mark. With zero `aim` it never
  steps aside, as in a side view. In a race it returns to the last mark after three seconds without progress. -/
  patient : Bool := false
  deriving Repr, Inhabited

/-- What the players of a round try to do.
* `race` runs along the marks of the trail. A rival is a player who is ahead.
* `survive` stays near `center`. A fall is final, and the round ends when `stop` players are out.
* `haul` carries `items` from the pile to the nest of the own team. Bot `i` plays for `teams[i]`.
  When the pile is empty, players steal from the fullest other nest. A fall returns the item. A
  grab takes the item of an opponent.
* `goals` moves the free solid `ball`. Zone `k` is the goal of team `k`, and a ball in it is a point
  for the other team. Then the ball returns to its start. `nests` of the result holds the points.

In a race a player who falls into a rising floor leaves the round if the last mark is below it. -/
inductive Rules where
  | race
  | survive (center : Vec) (stop : Nat)
  | haul (pile : Zone) (nests : Array Zone) (items : Nat) (teams : Array Nat)
  | goals (ball : String) (homes : Array Zone) (teams : Array Nat)
  deriving Repr, Inhabited

/-- The result of a round with many players. Times are seconds. -/
structure Race where
  finished : List (Nat × Float)
  /-- The last ground of each player who fell. -/
  falls : List Vec
  /-- The places where a solid knocked a player down. -/
  hits : List Vec
  /-- Fast contacts between players. -/
  bumps : Nat
  left : List Nat
  /-- Players who left a survival round, in order. -/
  out : List (Nat × Float) := []
  grabs : Nat := 0
  /-- Items in each nest and in the pile. A carried item counts for the pile. -/
  nests : List Nat := []
  pile : Nat := 0
  /-- The last places of the players in `left`. -/
  places : List Vec := []
  deriving Repr

/-- The next state of a simple random source. The upper bits are the most random ones. -/
def draw (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
private def unitRandom (s : UInt64) : Float := (s >>> 33).toNat.toFloat / 2147483648

/-- Ground at most half a meter below a point of the world at this step. -/
private def footing (scene : Array Scene) (w : World) (p : Vec) : Bool :=
  scene.any fun c => c.solid.kind.stands && !w.absent c.index &&
    let f := (((w.bodies[c.index]?).join).map (·.frame)).getD c.next
    [0.0,0.25].any fun d => (c.touch f (p - ⟨0,0,d⟩) 0.3).isSome

/-- Run all bots at once. In a race each bot runs to its next mark and returns to its last mark
after a fall. Players are solid and push each other aside. The order of the players changes in
each step. The bots do not foresee other players, so the result is an estimate. -/
def Trail.play (rules : Rules) (bots : List Bot) (time : Float) (seed : Nat := 1) : Race := Id.run do
  let g := c.level
  let targets := c.targets
  let team := bots.toArray
  let goal (b : Bot) (m : Nat) : Vec :=
    let a := targets.getD m {}
    let from_ := if m = 0 then c.start else targets.getD (m-1) {}
    a + (Vec.up.cross (a - from_).flat.unit).scale b.lane
  let last := parts (time/g.tick)
  let beats := g.beats (last + bots.foldl (fun m b => max m (if b.patient then 2*b.sight else b.sight)) 0)
  let mut world := g.begin_
  let mut runs : Array (Option (Player × Nat)) := team.map fun b => some ({at_ := b.start},0)
  let mut plans : Array Input := team.map fun _ => {}
  let mut rng : UInt64 := .ofNat seed
  let mut finished := #[]
  let mut falls : Array Vec := #[]
  let mut solid : Array Vec := team.map (·.start)
  let mut bumps := 0
  let mut hits : Array Vec := #[]
  let mut out := #[]
  let mut grabs := 0
  -- The step until which a grab slows a player.
  let mut slow : Array Nat := team.map fun _ => 0
  let mut rested : Array Nat := team.map fun _ => 0
  let mut holds : Array Bool := team.map fun _ => false
  -- For patient bots: the mark, the least distance to it, the step of the last progress and the way back.
  let mut tries : Array (Nat × Float × Nat × Bool) := team.map fun _ => (0,1e9,0,false)
  let pause := parts (3/g.tick)
  -- The greatest distance of a jump on flat ground, with a small reserve.
  let leap := 0.85*2*g.runner.jump/(max 0.1 g.gravity)*g.runner.speed
  let mut pile := match rules with | .haul _ _ n _ => n | _ => 0
  let mut nests : Array Nat := match rules with | .haul _ z _ _ => z.map fun _ => 0 | .goals _ z _ => z.map fun _ => 0 | _ => #[]
  let side (i : Nat) : Nat := match rules with | .haul _ _ _ t => t.getD i 0 | .goals _ _ t => t.getD i 0 | _ => i
  let ball := match rules with | .goals b _ _ => g.index? b | _ => none
  for t in [0:last] do
    if runs.all (·.isNone) then break
    if let .survive _ stop := rules then if stop ≤ out.size then break
    let beat := beats.getD t default
    let scene := beat.at_ world
    for k in [0:team.size] do
      let i := (t+k) % team.size
      let some bot := team[i]? | continue
      let some (p,m) := (runs[i]?).join | continue
      let rich := (List.range nests.size).foldl (init := (none : Option Nat)) fun best n =>
        if n == side i || nests.getD n 0 = 0 then best
        else if best.all fun m => nests.getD m 0 < nests.getD n 0 then some n else best
      let target : Vec := match rules with
        -- An item at the mark comes first. The lane of the bot could miss it.
        | .race => (((c.lacks world).find? fun s => (s.at_ - targets.getD m {}).flat.length ≤ c.near).map (·.at_)).getD (goal bot m)
        | .survive center _ => center
        | .goals _ homes _ =>
          -- Run behind the ball, then through it to the goal of the opponents.
          let b := ((ball.bind fun k => (world.bodies[k]?).join).map (·.frame.at_)).getD {}
          let goal := ((homes.toList.zipIdx.find? (·.2 != side i)).map (·.1.at_)).getD {}
          let line := (goal - b).flat.unit
          let own := (homes[side i]?).getD ⟨{},{}⟩
          let danger := (b - own.at_).flat.length
          if bot.keeper && 7 < danger then
            let spot := own.at_ + (b - own.at_).flat.unit.scale 3
            if (spot - p.at_).flat.length < 0.3 then p.at_ else spot
          else
          let from_ := (p.at_ - b).flat
          let behind := from_.dot line
          let wide := (from_ - line.scale behind).length
          if behind < 0 && wide < 0.8 then b + line.scale 2
          else
            -- Do not touch the ball on the way around it.
            let turn := if from_.dot (Vec.up.cross line) < 0 then (-2.5 : Float) else 2.5
            let back := b - line.scale 2.2
            if 0 ≤ behind then back + (Vec.up.cross line).scale turn else back
        | .haul z homes _ _ =>
          if holds.getD i false then (homes.getD (side i) z).at_
          else if 0 < pile then z.at_ else ((rich.bind (homes[·]?)).getD z).at_
      let mut target := target
      if bot.patient && rules matches .race then
        let (mark,least,since,back) := tries.getD i (0,1e9,0,false)
        let away := (target - p.at_).length
        let home := if m = 0 then bot.start else goal bot (m-1)
        let next := if mark != m then (m,away,t,false)
          else if back then if (home - p.at_).flat.length < 0.5 && p.ground.isSome || since + pause < t then (m,1e9,t,false) else (m,least,since,true)
          else if away + 0.2 < least then (m,away,t,false)
          else if since + pause < t && c.near < (home - p.at_).length then (m,1e9,t,true) else (m,least,since,false)
        tries := tries.set! i next
        if next.2.2.2 then target := home
      if p.down ≤ 0 && (t+i) % (max 1 bot.delay) = 0 then
        rng := draw rng
        let to := (target - p.at_).flat.unit
        let e := Frame.spin Vec.up (bot.aim*(2*unitRandom rng - 1)) to
        let ahead := p.at_ + e.scale (0.12*g.runner.speed)
        rng := draw rng
        if unitRandom rng * 100 < bot.skill.toFloat then
          let left := Frame.spin Vec.up 50 e
          let right := Frame.spin Vec.up (-50) e
          let menu : List Input := [{move := e},{}] ++
            -- In a side view the bot steps back instead of aside.
            (if bot.patient && bot.aim == 0 then [{move := -e}] else [{move := left},{move := right}]) ++
            if p.ground.isSome || 0 < p.flight || p.floats then {move := e,jump := true} :: (if bot.patient then [{jump := true}] else []) else []
          let mut best : Input := {move := e}
          let mut least : Float := 1e9
          for a in menu do
            let mut q := p
            -- A patient bot follows a jump until it lands. It stops at its next decision.
            for n in [0:if bot.patient then 2*bot.sight else bot.sight] do
              if bot.sight ≤ n && q.ground.isSome then break
              q := (g.stepPlayer ((beats.getD (t+n) default).at_ world) world q (if bot.patient && bot.delay ≤ n then {} else a)).1
              if q.hits != p.hits || q.at_.z < g.floorAt (t+n) then break
            let aim := target
            -- A knock costs twenty meters. A drop costs more than a wait.
            let fell := if bot.patient && q.at_.z < g.floorAt (t+bot.sight) + 0.3 then 40 else 0
            let below := if bot.patient && q.floats then 2*(aim.z - q.at_.z).abs else if bot.patient && q.ground.isSome then 2*(max 0 (aim.z - q.at_.z - 0.3)) else 0
            let cost := fell + below + (aim - q.at_).flat.length + (if q.hits != p.hits then 20 else 0) +
              6*(max 0 ((min aim.z p.at_.z) - q.at_.z - 0.6)) + (if q.ground.isSome then 0 else 0.5)
            if cost < least then
              least := cost
              best := a
          plans := plans.set! i best
        else if bot.patient && p.ground.isSome &&
            (List.range 6).any (fun n => !footing scene world (p.at_ + e.scale ((bot.delay.toFloat*g.tick+0.12)*g.runner.speed*(n.toFloat+1)/6))) &&
            (List.range 8).all (fun n => [-1.0,0.0,1.0].all fun z => !footing scene world (p.at_ + e.scale (leap*(n.toFloat+1)/8) + ⟨0,0,z⟩)) then
          plans := plans.set! i {}
        else plans := plans.set! i {move := e, jump := if bot.patient && p.floats then p.at_.z < target.z
          else (p.ground.isSome || 0 < p.flight || p.floats) && !footing scene world ahead}
      if p.down ≤ 0 && (t+i) % (max 1 bot.delay) = 0 && 0 < bot.grip && slow.getD i 0 ≤ t then
        rng := draw rng
        if unitRandom rng * 100 < bot.grip.toFloat then
          let rival := (List.range team.size).find? fun j => j != i && slow.getD j 0 ≤ t &&
            ((runs[j]?).join).any fun (o,n) => (o.at_ - p.at_).length < 1.2 && o.down ≤ 0 && match rules with
              | .race => m < n || (m == n && (goal bot m - o.at_).flat.length < (goal bot m - p.at_).flat.length)
              | .survive .. => true
              | .goals .. => side j != side i
              | .haul .. => side j != side i && holds.getD j false
          if let some j := rival then
            grabs := grabs+1
            let until_ := t + parts (0.5/g.tick)
            slow := (slow.set! i until_).set! j until_
            if holds.getD j false && !holds.getD i false then holds := (holds.set! j false).set! i true
      let plan := plans.getD i {}
      let plan := if t < slow.getD i 0 then {move := plan.move.scale 0.2} else plan
      -- Carry a solid until a target is ahead. After a throw the bot waits for a second.
      let aimed := p.held.isSome && scene.any fun c =>
        let d := c.now.at_ - p.at_
        let along := d.dot p.facing
        !world.absent c.index && ((c.solid.hurts && 0 < c.solid.launch) || c.solid.breaks.isSome) &&
          1.5 < along && along < 9 && (d - p.facing.scale along).flat.length < 1
      if aimed then rested := rested.set! i (t + parts (1/g.tick))
      let plan := {plan with hold := bot.throws && !aimed && rested.getD i 0 ≤ t}
      let (q,w) := g.stepPlayer scene world p plan
      -- A jump lasts one step. A flight continues until the next decision.
      if q.ground.isSome || (q.flight ≤ 0 && !q.floats) then plans := plans.modify i ({· with jump := false})
      world := w
      if q.hits != p.hits then hits := hits.push p.at_
      if q.ground.isSome then solid := solid.set! i q.at_
      let m' := c.passed targets world m (goal bot m) q.at_
      let fell := q.at_.z < g.floorAt t
      let done := !fell && rules matches .race && q.ground.isSome && c.finish.holds q.at_ && c.stocked world
      -- A player who leaves the round or starts again drops the carried solid.
      if fell || done then world := {world with held := world.held.filter (some · != q.held)}
      if fell then
        let home := if m = 0 then bot.start else goal bot (m-1) + ⟨0,0,1⟩
        falls := falls.push (solid.getD i {})
        if holds.getD i false then
          pile := pile+1
          holds := holds.set! i false
        if (rules matches .survive ..) || home.z < g.floorAt t then
          out := out.push (i,(t+1).toFloat*g.tick)
          runs := runs.set! i none
        else
          runs := runs.set! i (some ({at_ := home,down := 1,hits := q.hits},m))
      else if done then
        finished := finished.push (i,(t+1).toFloat*g.tick)
        runs := runs.set! i none
      else
        runs := runs.set! i (some (q,if rules matches .race then m' else 0))
        if let .haul z homes _ _ := rules then
          if holds.getD i false then
            if (homes[side i]?).any (·.holds q.at_) then
              nests := nests.modify (side i) (·+1)
              holds := holds.set! i false
          else if 0 < pile && z.holds q.at_ then
            pile := pile-1
            holds := holds.set! i true
          else if let some n := rich then
            if pile = 0 && 0 < nests.getD n 0 && (homes[n]?).any (·.holds q.at_) then
              nests := nests.modify n (· - 1)
              holds := holds.set! i true
    -- Push players apart who overlap.
    let r := g.runner.radius
    for i in [0:team.size] do
      for j in [i+1:team.size] do
        if let (some (a,m),some (b,n)) := ((runs[i]?).join,(runs[j]?).join) then
          let d := b.at_ - a.at_
          if d.x.abs < 2*r && d.y.abs < 2*r && d.z.abs < g.runner.height then
            let f := d.flat
            let l := f.length
            if l < 2*r then
              let e := if l < 1e-6 then Vec.mk 1 0 0 else f.scale (1/l)
              let s := (b.velocity - a.velocity).dot e
              if s < -1 then bumps := bumps+1
              let v := e.scale (if s < 0 then s/2 else 0)
              let x := e.scale ((2*r-l)/2)
              runs := (runs.set! i (some ({a with at_ := a.at_ - x,velocity := a.velocity + v},m))).set! j
                (some ({b with at_ := b.at_ + x,velocity := b.velocity - v},n))
    world := g.stepBodies (beat.at_ world) world (some beat.calm)
    if let (.goals _ homes _,some k) := (rules,ball) then
      -- The ball leaves the shared beats, so the next step does not put it back into the goal.
      let reset (s : Solid) : World := {world with bodies := world.bodies.set! k (some {frame := s.start}),touched := k :: world.touched.filter (· != k)}
      if let (some b,some s) := ((world.bodies[k]?).join,g.solids[k]?) then
        if let some z := homes.findIdx? (·.holds b.frame.at_) then
          nests := nests.mapIdx fun n x => if n == z then x else x+1
          world := reset s
        else if b.frame.at_.z < g.floorAt t then world := reset s
  return ⟨finished.toList,falls.toList,hits.toList,bumps,(List.range team.size).filter fun i => ((runs[i]?).join).isSome,
    out.toList,grabs,nests.toList,pile + (holds.toList.filter id).length,
    runs.toList.filterMap fun r => r.map (·.1.at_)⟩

/-- Run a race. -/
def Trail.race (bots : List Bot) (time : Float) (seed : Nat := 1) : Race := c.play .race bots time seed

/-- A part of the course. Target zero is the start, target `k` is mark `k`, and the last target is the finish. A player
who stands within `near` meters of the mark `dst` has finished. The items in `takes` do not count. -/
def Trail.between (src dst : Nat) : Trail :=
  let all := (c.start :: c.marks).toArray
  if c.marks.length < dst then {c with start := all.getD src c.start,marks := c.marks.drop src,takes := []}
  else {c with
    start := all.getD src c.start, marks := (c.marks.take (dst-1)).drop src, takes := []
    finish := ⟨all.getD dst c.start,⟨2*c.near,2*c.near,2*c.near⟩⟩}

/-- A player who does nothing at a place keeps it for some seconds, without a hit or a fall.
Use it for checkpoints and start places. -/
def keeps (g : Blockout) (p : Vec) (time : Float) : Bool := Id.run do
  let mut w := g.begin_
  let mut q : Player := {at_ := p}
  for beat in g.beats (parts (time/g.tick)) do
    (w,q) := g.step beat w q {}
    if 0 < q.hits || q.at_.z < g.floorAt w.steps then return false
  return q.ground.isSome && (q.at_ - p).flat.length < 1

/-- Pairs of still solids that overlap by more than `depth` meters at the corners or along the
axis of the first one. Overlaps are often intended, so read the list and do not reject it. -/
def overlaps (g : Blockout) (depth : Float := 0.05) : List (String × String) :=
  let still := (Scene.fixed g).toList.filter fun c => !c.moves && c.solid.kind == .block
  still.flatMap fun a => still.filterMap fun b =>
    if a.index != b.index && a.solid.shape.probes.any (fun (p,r) =>
      (b.touch b.now (a.now.toWorld p) r).any fun (d,_) => depth < d) then some (a.solid.name,b.solid.name) else none

end Gamelib.Blockout
