import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Play

/-! Let two to four players solve a level together. Each of them has an own body and own powers. `Crew.Search` finds solutions and
dead ends, `Crew.Timing` replays them, and `Crew.Compare` tests an exact map. -/

namespace Gamelib.Blockout

open Angle (radians)

/-- What a power does to a solid while a player uses it.
* `pin` stops the clock of a solid that spins, swings or follows a path. It goes on from the same place afterwards.
* `show_` brings a solid of `Crew.hidden` into the level.
* `hide` takes a solid away. -/
inductive Crew.Effect where
  | pin
  | show_
  | hide
  deriving Repr, BEq, Inhabited

/-- A power over one solid. The player uses it within `reach` meters between the middle of the body and the surface of the solid. The effect
ends `lasts` seconds after the last use. With `walks` the player can move and jump while using it. Without `walks` the use first brings the player to a halt, and the effect
begins when this player stands still on the ground. So nobody uses such a power in a jump, in a slide or on the head of a friend who walks. -/
structure Crew.Power where
  solid : String
  effect : Effect
  reach : Float := 4
  lasts : Float := 0
  walks : Bool := false
  deriving Repr, BEq, Inhabited

/-- One player of a crew. `body` replaces the runner of the level. A `statue` stands in the level and never acts. Others can still use it as
a step or push it. -/
structure Crew.Mate where
  name : String
  start : Vec
  body : Runner := {}
  powers : List Power := []
  statue : Bool := false
  deriving Repr, BEq, Inhabited

/-- A level for players who help each other. All of them must stand in `finish` at the same time, after somebody has taken each item of `takes`.
A solid in `hidden` is away until a power shows it. A solid that comes back waits until no player and no free solid is in its place.
With `side` the level is a side view, and each player keeps the second coordinate.

A player can stand on the head of another one and moves along with it. The head holds only while the lower player stands too, so nobody jumps from a friend in the air. A jump from a head adds no speed of the lower player. Players who walk
into each other share their speed, so several players push a heavy solid harder. With `firm` nobody can push a player who stands on the ground without a move input. Otherwise such a player gives way slowly. A push never moves a player faster than the own run. The one with the lowest feet moves first in each step.
A fall of one player ends the run. -/
structure Crew where
  level : Blockout
  mates : List Crew.Mate
  finish : Zone
  takes : List String := []
  hidden : List String := []
  side : Bool := false
  firm : Bool := false
  deriving Repr, Inhabited

/-- The input of one player in one step. `use` holds the button of the powers. The nearest solid within reach answers. -/
structure Crew.Act where
  input : Input := {}
  use : Bool := false
  deriving Repr, BEq, Inhabited

namespace Crew

/-- `lag` counts the steps for which each solid was pinned. `live` lists the effects with their solids and the step at which they end. `away`
lists the solids that are not in the level because of a power. -/
structure State where
  world : World
  players : Array Player
  lag : Array Nat := #[]
  live : List (Nat × Effect × Nat) := []
  away : List Nat := []
  deriving Inhabited

/-- A problem in the declaration of a crew. -/
inductive Issue where
  | level (issue : Blockout.Issue)
  | noMate
  | badBody (mate : String)
  | sameName (mate : String)
  /-- The two players overlap at the start. -/
  | crowded (a b : String)
  /-- `hidden`, `takes` or a power names no solid. -/
  | unknown (solid : String)
  /-- A power cannot do this to the solid. Only a solid with its own movement can be pinned, and only a solid of `hidden` can be shown.
  A power cannot show or hide a plate, a door with plates or a solid that reacts to forces. -/
  | badPower (mate solid : String)
  /-- No power shows this hidden solid. -/
  | lost (solid : String)
  deriving Repr, BEq

variable (c : Crew)

/-- List the problems. A crew after `without` can have `lost` solids, and this is no mistake. -/
def issues : List Issue :=
  let g := c.level
  let find (n : String) := g.solids.find? (·.name == n)
  let powers := c.mates.flatMap fun m => m.powers.map (m.name,·)
  let plate (n : String) := g.solids.any (·.pressed.contains n)
  let firm (n : String) := (find n).any fun s => s.pressed.isEmpty && !plate n && !(s.drive matches .free ..) && !(s.drive matches .hinge ..)
  (g.issues.map .level) ++ (if c.mates.isEmpty then [.noMate] else []) ++
  (c.mates.filterMap fun m => if ({g with runner := m.body} : Blockout).issues.contains .badRunner then some (.badBody m.name) else none) ++
  ((repeatedValues (c.mates.map (·.name))).map .sameName) ++
  (c.mates.zipIdx.flatMap fun (a,i) => c.mates.zipIdx.filterMap fun (b,j) =>
    if i < j && (a.start - b.start).flat.length < a.body.radius + b.body.radius && (a.start.z - b.start.z).abs < min a.body.height b.body.height then some (.crowded a.name b.name) else none) ++
  (((c.hidden ++ c.takes ++ powers.map (·.2.solid)).eraseDups.filter fun n => (find n).isNone).map .unknown) ++
  (powers.filterMap fun (m,p) => match p.effect with
    | .pin => if (find p.solid).any fun s => (s.drive matches .spin ..) || (s.drive matches .swing ..) || (s.drive matches .path ..) then none else some (.badPower m p.solid)
    | .show_ => if c.hidden.contains p.solid && firm p.solid then none else some (.badPower m p.solid)
    | .hide => if firm p.solid && !c.hidden.contains p.solid then none else some (.badPower m p.solid)) ++
  (c.hidden.filter fun n => !powers.any fun (_,p) => p.solid == n && p.effect == .show_).map .lost

/-- The same level without one player. -/
def without (name : String) : Crew := {c with mates := c.mates.filter (·.name != name)}
/-- One player never acts, but the body stays in the level. -/
def idle (name : String) : Crew := {c with mates := c.mates.map fun m => if m.name == name then {m with statue := true} else m}
/-- One player has no power over a solid. -/
def unable (name solid : String) : Crew :=
  {c with mates := c.mates.map fun m => if m.name == name then {m with powers := m.powers.filter (·.solid != solid)} else m}
/-- One player gets another body, for example one without a high jump. -/
def shaped (name : String) (body : Runner) : Crew := {c with mates := c.mates.map fun m => if m.name == name then {m with body} else m}
/-- Only the first players take part. -/
def only (count : Nat) : Crew := {c with mates := c.mates.take count}

/-- The weight in kilograms that some players can push together over flat still ground. A heavier solid stays where it is while they push. The limit compares
`mass*accel` of the players with the friction of the engine. `grip` belongs to the ground below the solid and `under` to the ground below the players. The own
grip of the solid does not count on still ground. Near the limit a solid moves very slowly, so design with a margin of a quarter.
This limit is not enough for a puzzle. A player who runs against a heavier solid again and again moves it a little each time. Measure this with
`Stage.creep` of `Crew.Timing`, and add a brake such as a belt that runs back. -/
def pushLimit (names : List String) (grip : Float := 1) (under : Float := 1) : Float :=
  (c.mates.filter (names.contains ·.name)).foldl (fun s m => s + m.body.mass*m.body.accel) 0*under/(0.6*grip*c.level.gravity)

/-- The way of one player who is alone, without hidden solids. Combine it with `Trail.shut` and `Trail.bars` to prove that one player never
reaches a place, whatever the inputs are. -/
def alone (name : String) (finish : Zone := c.finish) : Option Trail :=
  (c.mates.find? (·.name == name)).map fun m =>
    let kept := c.level.solids.filter fun s => !c.hidden.contains s.name
    {level := {c.level with runner := m.body,solids := kept},start := m.start,finish}

/-- The solid as it stands at a time, without its movement. It stays a guided solid on a way without a length. A still solid could press a player
whom it already touches through the floor. -/
def frozen (s : Solid) (time : Float) : Solid :=
  let u := max 0 (time - s.wait)
  let turns := match s.drive with
    | .spin axis rate _ phase => s.turns ++ [(axis,rate*u + phase)]
    | .swing axis angle period _ phase => s.turns ++ [(axis,angle * (radians (360*(u/period) + phase)).sin)]
    | _ => s.turns
  {s with drive := .path #[{},{}] 1,at_ := (s.pose time).at_,turns,gone := none}

/-- A crew with everything that all its runs share. A run ends after the last of the `beats`. -/
structure Stage where
  crew : Crew
  beats : Array Beat
  fixed : Array Scene
  bodies : Array Blockout
  powers : Array (Array (Nat × Power))
  hidden : List Nat
  takes : List (Option Nat)
  guided : List Nat
  loose : List Nat
  plates : List Nat
  /-- No power can act, so untouched solids follow the beats. -/
  plain : Bool
  deriving Inhabited

def stage (seconds : Float := 90) : Stage :=
  let g := c.level
  let pick (f : Solid → Bool) := g.solids.zipIdx.toList.filterMap fun (s,i) => if f s then some i else none
  let powers := (c.mates.map fun m => (m.powers.filterMap fun p => (g.index? p.solid).map (·,p)).toArray).toArray
  let names := g.solids.toList.flatMap (·.pressed)
  { crew := c, beats := g.beats (parts (seconds/g.tick)), fixed := Scene.fixed g
    bodies := (c.mates.map fun m => {g with runner := m.body}).toArray, powers
    hidden := c.hidden.filterMap g.index?, takes := c.takes.map g.index?
    guided := pick fun s => (s.drive matches .spin ..) || (s.drive matches .swing ..) || (s.drive matches .path ..)
    loose := pick fun s => s.drive matches .free .., plates := pick fun s => names.contains s.name
    plain := c.hidden.isEmpty && powers.all (·.isEmpty) }

namespace Stage
variable (s : Stage)

def begin_ : State :=
  let w := s.crew.level.begin_
  {world := {w with open_ := s.hidden}, players := (s.crew.mates.map fun m => {at_ := m.start}).toArray
   lag := s.crew.level.solids.map fun _ => 0,away := s.hidden}

def body (i : Nat) : Runner := ((s.bodies[i]?).map (·.runner)).getD {}
private def levels (r : Runner) : List Float := [r.radius,r.height/2,r.height-r.radius]

/-- The solid with the delay of its pins. -/
private def late (x : State) (i : Nat) : Solid :=
  let k := s.crew.level.solids.getD i default
  let lag := x.lag.getD i 0
  if lag = 0 then k else {k with wait := k.wait + lag.real*s.crew.level.tick}

/-- The place of a solid now. -/
def place (x : State) (i : Nat) : Frame := match (x.world.bodies[i]?).join with
  | some b => b.frame
  | none => (s.late x i).pose (s.crew.level.time x.world)

/-- The head of a player as a small platform. It also carries. -/
private def head (i : Nat) (p : Player) : Scene :=
  let r := s.body i
  let shape := Shape.cylinder r.radius r.height
  let f : Frame := {at_ := p.at_ + ⟨0,0,r.height/2⟩}
  -- The drive keeps the head out of the rules for walls that never move.
  ⟨{name := "",shape,at_ := f.at_,drive := .free 1 1,kind := .cloud,belt := p.velocity.flat},f,f,shape.reach,s.fixed.size+i,false⟩

/-- The solid that the powers of a player reach first, with the power. -/
def target? (x : State) (i : Nat) : Option (Nat × Power) := do
  let p ← x.players[i]?
  let own ← s.powers[i]?
  let chest := p.at_ + ⟨0,0,(s.body i).height/2⟩
  let best := own.foldl (init := (none : Option (Float × Nat × Power))) fun best (k,q) =>
    if x.world.removed.contains k then best else
    let gap := ((s.crew.level.solids.getD k default).shape.gap ((s.place x k).toLocal chest)).1
    if gap ≤ q.reach && best.all (gap < ·.1) then some (gap,k,q) else best
  best.map (·.2)

/-- Keep players apart who overlap, and stop a jump against a player who cannot move up. `old` holds the players before the step, and nobody can push the players in `rooted`.
Nobody pushes a player into a solid of `scene`. -/
private def part (scene : Array Scene) (old players : Array Player) (rooted : List Nat) : Array Player := Id.run do
  let mut all := players
  for _ in [0:4] do
    for i in [0:all.size] do
      for j in [i+1:all.size] do
        let (a,b) := (all.getD i default,all.getD j default)
        let (ra,rb) := (s.body i,s.body j)
        let l := (b.at_ - a.at_).flat.length
        let overlap := min (a.at_.z + ra.height) (b.at_.z + rb.height) - max a.at_.z b.at_.z
        if l < ra.radius + rb.radius && 0.3 < overlap then
          let e := if l < 1e-6 then Vec.mk 1 0 0 else (b.at_ - a.at_).flat.scale (1/l)
          let near := min 0 ((b.velocity - a.velocity).dot e)
          let share := if rooted.contains i == rooted.contains j then rb.mass/(ra.mass + rb.mass) else if rooted.contains i then 0 else 1
          let gap := ra.radius + rb.radius - l
          all := (all.set! i {a with at_ := a.at_ - e.scale (gap*share),velocity := a.velocity + e.scale (near*share)}).set! j
            {b with at_ := b.at_ + e.scale (gap*(1-share)),velocity := b.velocity - e.scale (near*(1-share))}
  for i in [0:all.size] do
    for j in [0:all.size] do
      let (a,b) := (all.getD i default,all.getD j default)
      let (ra,rb) := (s.body i,s.body j)
      let over := a.at_.z + ra.height - b.at_.z
      if i != j && a.at_.z < b.at_.z && 0.02 < over && over ≤ 0.3 && (b.at_ - a.at_).flat.length < ra.radius + rb.radius/2 then
        let low := ((old[i]?).map (·.at_.z)).getD a.at_.z
        all := all.set! i {a with at_ := {a.at_ with z := max (min low a.at_.z) (a.at_.z - over)},velocity := {a.velocity with z := min 0 a.velocity.z}}
  -- A push gives nobody more speed than the own run. A deep overlap needs several steps to end.
  let deep (r : Runner) (p : Vec) : Float := scene.foldl (init := 0) fun m c =>
    if !(c.solid.kind == .block) || c.solid.toss.isSome || c.reach + r.height < (c.next.at_ - p).length then m else
      (levels r).foldl (fun m h => ((c.touch c.next (p + ⟨0,0,h⟩) r.radius).map (·.1)).elim m (max m)) m
  for i in [0:all.size] do
    let (was,now,p) := (old.getD i default,players.getD i default,all.getD i default)
    let r := s.body i
    let way := (p.at_ - was.at_).flat
    let most := max (now.at_ - was.at_).flat.length (r.speed*s.crew.level.tick)
    let fast := max now.velocity.flat.length r.speed
    let at_ := if most < way.length then {was.at_ + way.unit.scale most with z := p.at_.z} else p.at_
    let velocity := if fast < p.velocity.flat.length then {p.velocity.flat.unit.scale fast with z := p.velocity.z} else p.velocity
    let push := (at_ - now.at_).flat
    let at_ := if 1e-6 < push.length && max 0.02 (deep r {now.at_ with z := at_.z}) < deep r at_ then {now.at_ with z := at_.z} else at_
    all := all.set! i {p with at_,velocity}
  return all

/-- Advance the level and all players by one step. -/
def step (x : State) (acts : Nat → Act) : State := Id.run do
  let g := s.crew.level
  let n := x.world.steps
  let beat := s.beats.getD n default
  -- Powers act first.
  let mut live := if x.live.isEmpty then [] else x.live.filter (n < ·.2.2)
  let mut still : List Nat := []
  if !s.plain then
    for i in [0:x.players.size] do
      if (acts i).use && (x.players.getD i default).down ≤ 0 then
        if let some (k,p) := s.target? x i then
          let q := x.players.getD i default
          if p.walks || q.ground.isSome && q.velocity.flat.length < 1e-3 then
            live := (k,p.effect,n + 1 + parts (p.lasts/g.tick)) :: live.filter fun (j,e,_) => !(j == k && e == p.effect)
          if !p.walks then still := i :: still
  let on (e : Effect) : List Nat := live.filterMap fun (k,f,_) => if f == e then some k else none
  let mut away : List Nat := []
  if !s.plain then
    let shown := on .show_
    -- A solid does not come back into a player or into a free solid.
    let blocked (k : Nat) : Bool := x.away.contains k &&
      let solid := s.late x k
      let c : Scene := ⟨solid,{},{},solid.shape.reach,k,false⟩
      let f := solid.pose (g.time x.world)
      (x.players.toList.zipIdx.any fun (p,i) => (levels (s.body i)).any fun h => (c.touch f (p.at_ + ⟨0,0,h⟩) (s.body i).radius).isSome) ||
      s.loose.any fun j => ((x.world.bodies[j]?).join).any fun b =>
        !x.world.removed.contains j && (g.solids.getD j default).shape.probes.any fun (q,r) => (c.touch f (b.frame.toWorld q) (max r 0.01)).isSome
    away := (s.hidden.filter fun k => !shown.contains k) ++ (on .hide)
    away := away ++ (x.away.filter fun k => !away.contains k && blocked k)
  let pinned := on .pin
  let mut w := if s.plain then x.world else {x.world with open_ := (x.world.open_.filter fun k => !x.away.contains k) ++ away}
  let mut scene := beat.at_ w
  if !s.plain then
    let t := g.time w
    for k in s.guided do
      if (pinned.contains k || 0 < x.lag.getD k 0) && !w.absent k then
        let solid := s.late x k
        if pinned.contains k then
          let f := solid.pose t
          scene := scene.modify k fun c => {c with solid := frozen solid t,now := f,next := f,moves := false}
        else scene := scene.modify k fun c => {c with solid,now := solid.pose t,next := solid.pose (t+g.tick)}
  -- The lowest player moves first, so the others follow on the heads.
  let order := (List.range x.players.size).mergeSort fun i j => (x.players.getD i default).at_.z ≤ (x.players.getD j default).at_.z
  let mut players := x.players
  for i in order do
    let act := acts i
    let input := if still.contains i then {act.input with move := {},jump := false} else act.input
    let heads := (List.range players.size).filterMap fun j =>
      let q := players.getD j default
      if j = i || q.ground.isNone then none else some (s.head j q)
    let p := players.getD i default
    let (q,w') := (s.bodies.getD i default).stepPlayer (scene ++ heads.toArray) w p input
    w := w'
    players := players.set! i (if s.crew.side then {q with at_ := {q.at_ with y := p.at_.y},velocity := {q.velocity with y := 0}} else q)
  let rooted := if s.crew.firm then order.filter fun i => (players.getD i default).ground.isSome && ((acts i).input.move == {} || still.contains i) else []
  players := s.part scene x.players players rooted
  let world := g.stepBodies scene w (if s.plain then some beat.calm else none)
  let world := if s.plain then world else {world with open_ := (world.open_.filter fun k => !away.contains k) ++ away}
  return {world,players,live,away,lag := pinned.eraseDups.foldl (fun l k => l.modify k (·+1)) x.lag}

/-- Everybody stands in the finish, and the crew has all items. -/
def won (x : State) : Bool :=
  !x.players.isEmpty && x.players.all (fun p => p.ground.isSome && s.crew.finish.holds p.at_) &&
    s.takes.all fun k => k.any fun k => x.world.removed.contains k && !x.world.expired.contains k
def fallen (x : State) : Bool := x.players.any (·.at_.z < s.crew.level.floorAt x.world.steps)

end Stage

/-- Hits of all players together. -/
def State.hits (x : State) : Nat := x.players.foldl (· + ·.hits) 0

end Crew
end Gamelib.Blockout
