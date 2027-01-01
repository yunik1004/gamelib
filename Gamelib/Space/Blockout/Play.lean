import Gamelib.Core.Decimal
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
  /-- Names of solids that are back after a fall in a race, for example an item that the next try needs or a plank that broke. A solid that disappeared because it needs one of them
  comes back only with its own name here. All players share the solids, so a fall of one player brings them back for all. A search and a replay stop at a fall and do not use this. -/
  returns : List String := []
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
  return sum - 10000*r.mark.real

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
  (script.foldl (fun n (h : Hold) => n + h.steps) 0).real * level.tick

/-- The search and an independent replay agree. -/
def Trail.confirms (script : List Hold) (steps : Nat := 0) (clean : Bool := true) : Bool :=
  let r := c.replay script (c.begin_ steps)
  c.won r && (!clean || r.player.hits = 0)

/-- The seconds of the first script that `Trail.run?` finds, if an independent replay finishes with it. With `hunt.clean` the replay must also
take no hit. A faster run can exist. -/
def Trail.best? (hunt : Hunt := {}) (steps : Nat := 0) : Option Float :=
  (c.run? hunt steps).script?.bind fun s => if c.confirms s steps hunt.clean then some (seconds c.level s) else none

/-- A computer player. `delay` counts the steps between two decisions. The seed gives the step of the first decision, so equal bots react equally early over many seeds. `aim` is the greatest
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
  grab takes the item of an opponent if the own hands are empty.
* `goals` moves the free solid `ball`. Zone `k` is the goal of team `k`, and a ball in it is a point
  for the other team. Then the ball returns to its start. `nests` of the result holds the points.

In a race a player who falls into a rising floor leaves the round if the place of the new start is below it. This place
lies one meter above the last mark. Before the first mark it is the start of the player. -/
inductive Rules where
  | race
  | survive (center : Vec) (stop : Nat)
  | haul (pile : Zone) (nests : Array Zone) (items : Nat) (teams : Array Nat)
  | goals (ball : String) (homes : Array Zone) (teams : Array Nat)
  deriving Repr, Inhabited

/-- The result of a round with many players. Times are seconds.
A time can lie between two steps. `arrivals` gives the order for equal times. So the order in which the players move in a step does not decide a place. -/
structure Race where
  /-- The players in the finish with their times, the winner first. The time is the moment when the body enters the finish on a straight way between two steps.
  A player who lands in the finish arrives at the end of the step. -/
  finished : List (Nat × Float)
  /-- The last ground of each player who fell. -/
  falls : List Vec
  /-- The places where a solid knocked a player down. -/
  hits : List Vec
  /-- Fast contacts between players. -/
  bumps : Nat
  left : List Nat
  /-- Players who left the round, the first one first. The time is the moment when the body passes the lowest height of the level. In a survival round
  the round ends after the step in which `stop` players are out, so the list can be longer than `stop`. -/
  out : List (Nat × Float) := []
  grabs : Nat := 0
  /-- Items in each nest and in the pile. A carried item counts for the pile. -/
  nests : List Nat := []
  pile : Nat := 0
  /-- Where the players in `left` stand at the end, in the order of their numbers. This is not a ranking. `finished` has the order of the arrivals, also if two arrive in one step. -/
  places : List Vec := []
  deriving Repr

/-- The next state of a simple random source. The upper bits are the most random ones. -/
def draw (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
/-- The lot of a player in the round with this seed. The lots of players only put equal arrivals in order. The lots of teams choose between equal nests. Over many seeds each number wins
equally often. -/
def lot (seed player : Nat) : UInt64 := (List.range (player+2)).foldl (fun s _ => draw s) (.ofNat seed ^^^ 0x9E3779B97F4A7C15)
/-- Sort players with their times, the earliest first. For equal times the lower `lot` is first. The order of the input does not matter. -/
def arrivals (seed : Nat) (l : List (Nat × Float)) : List (Nat × Float) :=
  l.mergeSort fun a b => a.2 < b.2 || (a.2 == b.2 && lot seed a.1 ≤ lot seed b.1)
/-- A random source of its own for one purpose, so that it changes no other random choice of the round. -/
private def source (seed : Nat) (purpose : UInt64) : UInt64 := draw (draw (.ofNat seed ^^^ purpose))
/-- The numbers below `n` in a random order, and the next state of the source. -/
private def shuffle (n : Nat) (s : UInt64) : Array Nat × UInt64 :=
  (List.range (n-1)).foldl (init := (Array.range n,s)) fun (l,s) k =>
    let s := draw s
    (l.swapIfInBounds k (k + (s >>> 33).toNat % (n-k)),s)
/-- For each bot a random number of steps below its `delay`. -/
private def phases (seed : Nat) (team : Array Bot) : Array Nat := (team.foldl (init := ((#[] : Array Nat),source seed 0xD1B54A32D192ED03)) fun (l,s) b =>
  let s := draw s
  (l.push ((s >>> 33).toNat % max 1 b.delay),s)).1
private def unitRandom (s : UInt64) : Float := (s >>> 33).toNat.real / 2147483648

/-- Ground at most half a meter below a point of the world at this step. -/
private def footing (scene : Array Scene) (w : World) (p : Vec) : Bool :=
  scene.any fun c => c.solid.kind.stands && !w.absent c.index &&
    let f := (((w.bodies[c.index]?).join).map (·.frame)).getD c.next
    [0.0,0.25].any fun d => (c.touch f (p - ⟨0,0,d⟩) 0.3).isSome

/-- The next place of a bot at `p` that moves a ball at `ball`. The bot runs behind the ball, then through it to the goal `goal` of the opponents.
A keeper stays near its `own` goal while the ball is far away. -/
private def Bot.dribble (bot : Bot) (p ball own goal : Vec) : Vec :=
  let line := (goal - ball).flat.unit
  if bot.keeper && 7 < (ball - own).flat.length then
    let spot := own + (ball - own).flat.unit.scale 3
    if (spot - p).flat.length < 0.3 then p else spot
  else
  let from_ := (p - ball).flat
  let behind := from_.dot line
  let wide := (from_ - line.scale behind).length
  if behind < 0 && wide < 0.8 then ball + line.scale 2
  else
    -- Do not touch the ball on the way around it.
    let turn := if from_.dot (Vec.up.cross line) < 0 then (-2.5 : Float) else 2.5
    let back := ball - line.scale 2.2
    if 0 ≤ behind then back + (Vec.up.cross line).scale turn else back

/-- The cost of a plan that moves the bot from `p` to `q`, in meters. A knock costs twenty meters. A drop costs more than a wait. -/
private def Bot.cost (bot : Bot) (aim : Vec) (p q : Player) (floor : Float) : Float :=
  let fell := if bot.patient && q.at_.z < floor + 0.3 then 40 else 0
  let below := if bot.patient && q.floats then 2*(aim.z - q.at_.z).abs else if bot.patient && q.ground.isSome then 2*(max 0 (aim.z - q.at_.z - 0.3)) else 0
  fell + below + (aim - q.at_).flat.length + (if q.hits != p.hits then 20 else 0) +
    6*(max 0 ((min aim.z p.at_.z) - q.at_.z - 0.6)) + (if q.ground.isSome then 0 else 0.5)

/-- The progress of a patient bot on its way to mark `m`: the mark, the least distance to it, the step of the last progress and whether the bot walks back to `home`.
It walks back after `pause` steps without progress. -/
private def patience (last : Nat × Float × Nat × Bool) (m t pause : Nat) (near : Float) (target home : Vec) (p : Player) : Nat × Float × Nat × Bool :=
  let (mark,least,since,back) := last
  let away := (target - p.at_).length
  if mark != m then (m,away,t,false)
  else if back then if (home - p.at_).flat.length < 0.5 && p.ground.isSome || since + pause < t then (m,1e9,t,false) else (m,least,since,true)
  else if away + 0.2 < least then (m,away,t,false)
  else if since + pause < t && near < (home - p.at_).length then (m,1e9,t,true) else (m,least,since,false)

/-- Push players apart who overlap, in the order of this step. The number counts the fast contacts. -/
private def jostle (body : Runner) (order : Array Nat) (runs : Array (Option (Player × Nat))) : Array (Option (Player × Nat)) × Nat := Id.run do
  let r := body.radius
  let mut runs := runs
  let mut bumps := 0
  for h : a in [0:order.size] do
    let i := order[a]
    for h : b in [a+1:order.size] do
      let j := order[b]
      if let (some (a,m),some (b,n)) := ((runs[i]?).join,(runs[j]?).join) then
        let d := b.at_ - a.at_
        if d.x.abs < 2*r && d.y.abs < 2*r && d.z.abs < body.height && d.flat.length < 2*r then
          let e := d.flat.unitOr ⟨1,0,0⟩ 1e-6
          let s := (b.velocity - a.velocity).dot e
          if s < -1 then bumps := bumps+1
          let v := e.scale (if s < 0 then s/2 else 0)
          let x := e.scale ((2*r - d.flat.length)/2)
          runs := (runs.set! i (some ({a with at_ := a.at_ - x,velocity := a.velocity + v},m))).set! j
            (some ({b with at_ := b.at_ + x,velocity := b.velocity - v},n))
  return (runs,bumps)

/-! ## A round in steps -/

/-- What stays the same during a round. -/
private structure Field where
  c : Trail
  rules : Rules
  team : Array Bot
  targets : Array Vec
  beats : Array Beat
  /-- The number of the ball. -/
  ball : Option Nat
  /-- The numbers of the solids in `returns`. -/
  back : List Nat
  /-- The steps without progress after which a patient bot walks back. -/
  pause : Nat
  /-- A bot decides in the steps `t` for which its delay divides `t` plus its phase. -/
  phases : Array Nat
  /-- The numbers of the teams in the order of their lots. The first one counts for equal nests, and among several opponents. -/
  teams : List Nat
  /-- The greatest distance of a jump on flat ground, with a small reserve. -/
  leap : Float

/-- The state of a round. All arrays have one element for each bot, except `nests`. -/
private structure Round where
  world : World
  /-- The players with their next marks. A player who has finished or left has none. -/
  runs : Array (Option (Player × Nat))
  /-- The inputs until the next decisions. -/
  plans : Array Input
  rng : UInt64
  /-- The order of the players in this step, for turns, grabs and pushes, with a random source of its own. -/
  order : Array Nat
  deck : UInt64
  /-- The last ground of each player. -/
  solid : Array Vec
  /-- The step until which a grab slows a player, and the step until which a player does not carry after a throw. -/
  slow : Array Nat
  rested : Array Nat
  /-- The players who carry an item. -/
  holds : Array Bool
  /-- For patient bots: the mark, the least distance to it, the step of the last progress and the way back. -/
  tries : Array (Nat × Float × Nat × Bool)
  pile : Nat
  nests : Array Nat
  finished : Array (Nat × Float) := #[]
  falls : Array Vec := #[]
  hits : Array Vec := #[]
  out : Array (Nat × Float) := #[]
  bumps : Nat := 0
  grabs : Nat := 0

private def Round.run? (x : Round) (i : Nat) : Option (Player × Nat) := (x.runs[i]?).join
private def Round.holds? (x : Round) (i : Nat) : Bool := x.holds.getD i false
private def Round.hold (x : Round) (i : Nat) (on : Bool) : Round := {x with holds := x.holds.set! i on}
private def Round.plan (x : Round) (i : Nat) (p : Input) : Round := {x with plans := x.plans.set! i p}
/-- A new random number below one. -/
private def Round.roll (x : Round) : Float × Round := let rng := draw x.rng; (unitRandom rng,{x with rng})

namespace Field
variable (f : @& Field)

private def g : Blockout := f.c.level
/-- The team of a bot. Without teams each bot is alone. -/
private def side (i : Nat) : Nat := match f.rules with | .haul _ _ _ t | .goals _ _ t => t.getD i 0 | _ => i

/-- The place of a mark for a bot, in its lane beside the mark. -/
private def goal (b : Bot) (m : Nat) : Vec :=
  let a := f.targets.getD m {}
  let from_ := if m = 0 then f.c.start else f.targets.getD (m-1) {}
  a + (Vec.up.cross (a - from_).flat.unit).scale b.lane

/-- The fullest nest of another team. For equal nests the lot of the round decides. -/
private def richest (i : Nat) (x : Round) : Option Nat :=
  f.teams.foldl (init := (none : Option Nat)) fun best n =>
    if n == f.side i || x.nests.getD n 0 = 0 then best
    else if best.all fun m => x.nests.getD m 0 < x.nests.getD n 0 then some n else best

/-! ### Decisions -/

/-- The place to which a bot runs under the rules. An item at a mark comes first, because the lane of the bot could miss it. -/
private def target (i : Nat) (bot : Bot) (p : Player) (m : Nat) (x : Round) : Vec := match f.rules with
  | .race => (((f.c.lacks x.world).find? fun s => (s.at_ - f.targets.getD m {}).flat.length ≤ f.c.near).map (·.at_)).getD (f.goal bot m)
  | .survive center _ => center
  | .goals _ homes _ =>
    let b := ((f.ball.bind fun k => (x.world.bodies[k]?).join).map (·.frame.at_)).getD {}
    bot.dribble p.at_ b ((homes[f.side i]?).getD ⟨{},{}⟩).at_ ((((f.teams.find? (· != f.side i)).bind (homes[·]?)).map (·.at_)).getD {})
  | .haul z homes _ _ =>
    if x.holds? i then (homes.getD (f.side i) z).at_
    else if 0 < x.pile then z.at_ else (((f.richest i x).bind (homes[·]?)).getD z).at_

/-- A patient bot in a race walks back to its last mark after some time without progress. -/
private def retry (t i : Nat) (bot : Bot) (p : Player) (m : Nat) (target : Vec) (x : Round) : Vec × Round :=
  if !(bot.patient && f.rules matches .race) then (target,x) else
  let home := if m = 0 then bot.start else f.goal bot (m-1)
  let next := patience (x.tries.getD i (0,1e9,0,false)) m t f.pause f.c.near target home p
  (if next.2.2.2 then home else target,{x with tries := x.tries.set! i next})

/-- The inputs that a bot compares: a run in the direction `e`, a wait, two turns and a jump. In a side view the bot steps back instead of aside. -/
private def menu (bot : Bot) (p : Player) (e : Vec) : List Input :=
  [{move := e},({} : Input)] ++
    (if bot.patient && bot.aim == 0 then [{move := -e}] else [{move := Frame.spin Vec.up 50 e},{move := Frame.spin Vec.up (-50) e}]) ++
    if p.ground.isSome || 0 < p.flight || p.floats then {move := e,jump := true} :: (if bot.patient then [{jump := true}] else []) else []

/-- The player after an input of `sight` steps. A patient bot follows a jump until it lands. It stops at its next decision. -/
private def foresee (t : Nat) (world : World) (bot : Bot) (p : Player) (a : Input) : Player := Id.run do
  let mut q := p
  for n in [0:if bot.patient then 2*bot.sight else bot.sight] do
    if bot.sight ≤ n && q.ground.isSome then break
    q := (f.g.stepPlayer ((f.beats.getD (t+n) default).at_ world) world q (if bot.patient && bot.delay ≤ n then {} else a)).1
    if q.hits != p.hits || q.at_.z < f.g.floorAt (t+n) then break
  return q

/-- The input of the menu with the least cost. -/
private def ponder (t : Nat) (world : World) (bot : Bot) (p : Player) (target e : Vec) : Input :=
  ((menu bot p e).foldl (init := (({move := e} : Input),(1e9 : Float))) fun (best,least) a =>
    let cost := bot.cost target p (f.foresee t world bot p a) (f.g.floorAt (t+bot.sight))
    if cost < least then (a,cost) else (best,least)).1

/-- The input without a look ahead: run and jump over gaps. A patient bot waits at an edge until ground is within a jump. -/
private def react (scene : Array Scene) (world : World) (bot : Bot) (p : Player) (target e : Vec) : Input :=
  let speed := f.g.runner.speed
  let ground (way z : Float) : Bool := footing scene world (p.at_ + e.scale way + ⟨0,0,z⟩)
  let edge := bot.patient && p.ground.isSome && (List.range 6).any (fun n => !footing scene world (p.at_ + e.scale ((bot.delay.real*f.g.tick+0.12)*speed*(n.real+1)/6)))
  if edge && (List.range 8).all (fun n => [-1.0,0.0,1.0].all fun z => !ground (f.leap*(n.real+1)/8) z) then {}
  else {move := e, jump := if bot.patient && p.floats then p.at_.z < target.z
    else (p.ground.isSome || 0 < p.flight || p.floats) && !footing scene world (p.at_ + e.scale (0.12*speed))}

/-- Choose the next input. The direction has a random error. -/
private def decide_ (t i : Nat) (scene : Array Scene) (bot : Bot) (p : Player) (target : Vec) (x : Round) : Round :=
  let (error,x) := x.roll
  let e := Frame.spin Vec.up (bot.aim*(2*error - 1)) (target - p.at_).flat.unit
  let (luck,x) := x.roll
  x.plan i (if luck * 100 < bot.skill.real then f.ponder t x.world bot p target e else f.react scene x.world bot p target e)

/-- Grab a rival within reach. Among several rivals the first one in the order of this step counts. Both are slow for half a second, and an item changes its owner. -/
private def grab (t i : Nat) (bot : Bot) (p : Player) (m : Nat) (x : Round) : Round :=
  if !(0 < bot.grip && x.slow.getD i 0 ≤ t) then x else
  let (luck,x) := x.roll
  if !(luck * 100 < bot.grip.real) then x else
  let rival := x.order.find? fun j => j != i && x.slow.getD j 0 ≤ t &&
    (x.run? j).any fun (o,n) => (o.at_ - p.at_).length < 1.2 && o.down ≤ 0 && match f.rules with
      | .race => m < n || (m == n && (f.goal bot m - o.at_).flat.length < (f.goal bot m - p.at_).flat.length)
      | .survive .. => true
      | .goals .. => f.side j != f.side i
      | .haul .. => f.side j != f.side i && x.holds? j
  match rival with
  | none => x
  | some j =>
    let until_ := t + parts (0.5/f.g.tick)
    let x := {x with grabs := x.grabs+1,slow := (x.slow.set! i until_).set! j until_}
    if x.holds? j && !x.holds? i then (x.hold j false).hold i true else x

/-- A solid to throw at is ahead: an enemy that a stomp removes, or a solid that breaks. -/
private def aimed (scene : Array Scene) (world : World) (p : Player) : Bool := p.held.isSome && scene.any fun c =>
  let d := c.now.at_ - p.at_
  let along := d.dot p.facing
  !world.absent c.index && ((c.solid.hurts && 0 < c.solid.launch) || c.solid.breaks.isSome) &&
    1.5 < along && along < 9 && (d - p.facing.scale along).flat.length < 1

/-- The input of this step. A bot carries a solid until a target is ahead. After a throw it waits for a second. -/
private def input (t i : Nat) (scene : Array Scene) (bot : Bot) (p : Player) (x : Round) : Input × Round :=
  let plan := x.plans.getD i {}
  let plan := if t < x.slow.getD i 0 then {move := plan.move.scale 0.2} else plan
  let aimed := aimed scene x.world p
  let x := if aimed then {x with rested := x.rested.set! i (t + parts (1/f.g.tick))} else x
  ({plan with hold := bot.throws && !aimed && x.rested.getD i 0 ≤ t},x)

/-! ### After the step of a player -/

/-- The player leaves the round after the part `part` of the step: the number, the time and the round without the player. -/
private def leave (t i : Nat) (part : Float) (x : Round) : (Nat × Float) × Round := ((i,(t.real+part)*f.g.tick),{x with runs := x.runs.set! i none})
private def release (q : Player) (x : Round) : Round := {x with world := {x.world with held := x.world.held.filter (some · != q.held)}}

/-- The solids in `returns` are whole and at their places again. -/
private def renew (x : Round) : Round :=
  if f.back.isEmpty then x else
  let stays (i : Nat) : Bool := !f.back.contains i
  let w := x.world
  {x with world := {w with removed := w.removed.filter stays,cracked := w.cracked.filter (stays ·.1),expired := w.expired.filter stays}}

/-- The player falls out of the level and starts again at the last mark. In a survival round, or if the floor is above the place of the new start, the player is out. An item goes back to
the pile. -/
private def fall (t i : Nat) (bot : Bot) (p q : Player) (m : Nat) (x : Round) : Round :=
  let x := release q x
  let x := {x with falls := x.falls.push (x.solid.getD i {})}
  let x := if x.holds? i then {x with pile := x.pile+1}.hold i false else x
  let home := if m = 0 then bot.start else f.goal bot (m-1) + ⟨0,0,1⟩
  if (f.rules matches .survive ..) || home.z < f.g.floorAt t then
    let above := p.at_.z - f.g.floorAt t
    let (now,x) := f.leave t i (if above ≤ 0 then 0 else min 1 (above/(p.at_.z - q.at_.z))) x
    {x with out := x.out.push now}
  else let x := if f.rules matches .race then f.renew x else x
    {x with runs := x.runs.set! i (some ({at_ := home,down := 1,hits := q.hits},m))}

/-- The part of a straight step from `p` to `q` before the point enters the zone. It is zero if `p` is in the zone. -/
private def entry (z : Zone) (p q : Vec) : Float :=
  let along (at_ size p q : Float) := let out := (p - at_).abs - size/2; if out ≤ 0 then 0 else min 1 (out/(q - p).abs)
  max (along z.at_.x z.size.x p.x q.x) (max (along z.at_.y z.size.y p.y q.y) (along z.at_.z z.size.z p.z q.z))

/-- The player stands in the finish with all items. A player who was in the air arrives at the end of the step. -/
private def finish (t i : Nat) (p q : Player) (x : Round) : Round :=
  let (now,x) := f.leave t i (if p.ground.isNone then 1 else entry f.c.finish p.at_ q.at_) (release q x)
  {x with finished := x.finished.push now}

/-- Take an item from the pile or from the fullest nest, or put it into the own nest. -/
private def carry (i : Nat) (at_ : Vec) (x : Round) : Round := match f.rules with
  | .haul z homes _ _ =>
    if x.holds? i then
      if (homes[f.side i]?).any (·.holds at_) then {x with nests := x.nests.modify (f.side i) (·+1)}.hold i false else x
    else if 0 < x.pile && z.holds at_ then {x with pile := x.pile-1}.hold i true
    else match f.richest i x with
      | some n => if x.pile = 0 && (homes[n]?).any (·.holds at_) then {x with nests := x.nests.modify n (· - 1)}.hold i true else x
      | none => x
  | _ => x

/-- One step of one bot: decide, grab, move, and then fall, finish or go on. -/
private def turn (t i : Nat) (scene : Array Scene) (x : Round) : Round :=
  match f.team[i]?,x.run? i with
  | some bot,some (p,m) =>
    let (target,x) := f.retry t i bot p m (f.target i bot p m x) x
    let x := if p.down ≤ 0 && (t + f.phases.getD i 0) % (max 1 bot.delay) = 0 then f.grab t i bot p m (f.decide_ t i scene bot p target x) else x
    let (plan,x) := f.input t i scene bot p x
    let (q,world) := f.g.stepPlayer scene x.world p plan
    let x := {x with
      world
      -- A jump lasts one step. A flight continues until the next decision.
      plans := if q.ground.isSome || (q.flight ≤ 0 && !q.floats) then x.plans.modify i ({· with jump := false}) else x.plans
      hits := if q.hits != p.hits then x.hits.push p.at_ else x.hits
      solid := if q.ground.isSome then x.solid.set! i q.at_ else x.solid}
    let race := f.rules matches .race
    if q.at_.z < f.g.floorAt t then f.fall t i bot p q m x
    else if race && q.ground.isSome && f.c.finish.holds q.at_ && f.c.stocked x.world then f.finish t i p q x
    else
      let mark := if race then f.c.passed f.targets x.world m (f.goal bot m) q.at_ else 0
      f.carry i q.at_ {x with runs := x.runs.set! i (some (q,mark))}
  | _,_ => x

/-- Count a goal and put the ball back to its start, also after a fall. The ball leaves the shared beats, so the next step does not put it back into the goal. -/
private def score (t : Nat) (x : Round) : Round := match f.rules,f.ball with
  | .goals _ homes _,some k => match (x.world.bodies[k]?).join,f.g.solids[k]? with
    | some b,some s =>
      let reset (x : Round) : Round :=
        {x with world := {x.world with bodies := x.world.bodies.set! k (some {frame := s.start}),touched := k :: x.world.touched.filter (· != k)}}
      match homes.findIdx? (·.holds b.frame.at_) with
      | some z => reset {x with nests := x.nests.mapIdx fun n x => if n == z then x else x+1}
      | none => if b.frame.at_.z < f.g.floorAt t then reset x else x
    | _,_ => x
  | _,_ => x

/-- The round is over: nobody runs, or enough players are out. -/
private def over (x : Round) : Bool := x.runs.all (·.isNone) || match f.rules with | .survive _ stop => stop ≤ x.out.size | _ => false

/-- The state before the first step. -/
private def begin_ (seed : Nat) : Round :=
  let each {A : Type} (a : A) : Array A := f.team.map fun _ => a
  { world := f.g.begin_, runs := f.team.map fun b => some ({at_ := b.start},0), plans := each {}, rng := .ofNat seed, order := #[], deck := source seed 0x8CB92BA72F3D8DD7
    solid := f.team.map (·.start)
    slow := each 0, rested := each 0, holds := each false, tries := each (0,1e9,0,false)
    pile := match f.rules with | .haul _ _ n _ => n | _ => 0
    nests := match f.rules with | .haul _ z _ _ | .goals _ z _ => z.map fun _ => 0 | _ => #[] }

end Field

/-- Run all bots at once. In a race each bot runs to its next mark and returns to its last mark
after a fall. Players are solid and push each other aside. No number of a player or a team has an advantage over many seeds:
the seed gives the step of the first decision of each bot, a new random order of the players for the turns, grabs and pushes of each step, and lots for
equal nests and equal places. These choices have random sources of their own. The bots do not foresee other players, so the result is an estimate. -/
def Trail.play (rules : Rules) (bots : List Bot) (time : Float) (seed : Nat := 1) : Race := Id.run do
  let g := c.level
  let last := parts (time/g.tick)
  let team := bots.toArray
  let f : Field := {
    c,rules,team,phases := phases seed team
    teams := ((List.range (match rules with | .haul _ z _ _ | .goals _ z _ => z.size | _ => 0)).map fun n => (n,(0 : Float))) |> arrivals seed |>.map (·.1)
    targets := c.targets,pause := parts (3/g.tick),leap := 0.85*2*g.runner.jump/(max 0.1 g.gravity)*g.runner.speed
    beats := g.beats (last + bots.foldl (fun m b => max m (if b.patient then 2*b.sight else b.sight)) 0)
    ball := match rules with | .goals b _ _ => g.index? b | _ => none
    back := c.returns.filterMap g.index?}
  let mut x := f.begin_ seed
  for t in [0:last] do
    if f.over x then break
    let beat := f.beats.getD t default
    let scene := beat.at_ x.world
    let (order,deck) := shuffle team.size x.deck
    x := {x with order,deck}
    for i in order do x := f.turn t i scene x
    let (runs,fast) := jostle g.runner order x.runs
    x := f.score t {x with runs,bumps := x.bumps+fast,world := g.stepBodies (beat.at_ x.world) x.world (some beat.calm)}
  return {
    finished := arrivals seed x.finished.toList,falls := x.falls.toList,hits := x.hits.toList,bumps := x.bumps,left := (List.range team.size).filter fun i => (x.run? i).isSome
    out := arrivals seed x.out.toList,grabs := x.grabs,nests := x.nests.toList,pile := x.pile + (x.holds.toList.filter id).length
    places := x.runs.toList.filterMap fun r => r.map (·.1.at_)}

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
