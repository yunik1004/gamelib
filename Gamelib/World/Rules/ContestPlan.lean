import Gamelib.World.Rules.ContestTable

/-! What a computer player of a contest wants and how a side plays, all as data, and the pure tools that find a pass or a shot. `ContestMind` uses it.

* `Aims.of` reads from a table where a ball scores, whether it must fall, how often a side may touch it, whether it has to bounce in the court of the others, and whether somebody runs around bases.
* A `Tactic` has the habits of a side: who goes to the ball, man or zone defence, the shape in attack, the taste for shots, passes and runs, and its `Play`s.
* A `Play` is a set play in stages. Each other player of the side has a job: go to a spot, cut to it, or stand in the way of the enemy who marks a partner.
* A `Coach` joins the table, the tools, the tactics for each score and clock, and the senses and errors of the players. -/

namespace Gamelib.World.Rules.Contest
open Blockout (Vec)

/-- What a table wants from a player. `goals` are the kinds of the zones where a ball scores, and `falls` says that it must come from above. `court` is the kind of the zone of the own half where a
ball must not land. `bounces` is the number of bounces that lose the ball, or zero if they do not count. `touches` is the longest run of touches, and zero means no limit. `single` forbids two
touches of one player. `serve` is the kind of the zone for a service, `behind` tells that there is an offside, `rival` that a thrower meets a striker, and `own` that each side has its own ball.
`values` holds the points of a ball in a goal from at least so many meters, `alternate` says that partners must hit in turn, and `bad` are the kinds of the places that cost something. -/
structure Aims where
  goals : List String := []
  falls : Bool := false
  court : Option String := none
  bounces : Nat := 0
  touches : Nat := 0
  single : Bool := false
  serve : Option String := none
  behind : Bool := false
  rival : Bool := false
  own : Bool := false
  values : List (Float × Nat) := [(0,1)]
  alternate : Bool := false
  bad : List String := []
  deriving Repr, BEq, Inhabited

/-- Read the aims from a table. -/
def Aims.of (t : Table) : Aims := Id.run do
  let gives (v : List Verdict) (l : List Who) : Bool := v.any fun | .give x .. => l.contains x | _ => false
  let scores := t.rows.filter fun r => r.on == "enter" && gives r.then_ [.foes,.last,.started] && !gives r.then_ [.others] && r.what != "" && !r.if_.any (fun | .first _ => true | _ => false) &&
    !r.if_.contains (.same .last .against)
  let courts := t.rows.filter fun r => r.on == "bounce" && r.what != "" && !r.what.contains '#' && (r.if_.contains (.same .owner .others) || gives r.then_ [.foes])
  let twice := t.rows.any fun r => r.on == "touch" && gives r.then_ [.others] && r.if_ == [.twice]
  let run := (t.rows.filterMap fun r => if r.on == "touch" && gives r.then_ [.others] then r.if_.findSome? (fun | .run n => some (n-1) | _ => none) else none).head?
  return {
    goals := (scores.map (·.what)).eraseDups
    falls := !scores.isEmpty && scores.all (·.if_.contains .falls)
    court := (courts.head?).map (·.what)
    bounces := if courts.isEmpty then 0 else if (courts.head?).any fun r => gives r.then_ [.foes] then 1 else 2
    touches := run.getD 0
    single := twice
    serve := t.rows.findSome? fun r => if r.on == "bounce" && r.what.contains '#' then some r.what else none
    behind := t.rows.any (·.if_.contains .ahead)
    rival := t.restarts.any (·.rival.isSome)
    own := t.restarts.any (·.each)
    values := let l := scores.map fun r => ((r.if_.findSome? (fun | .far x => some x | _ => none)).getD 0,(r.then_.findSome? (fun | .give _ _ n => some n | _ => none)).getD 1);
      if l.isEmpty then [(0,1)] else l
    alternate := t.rows.any fun r => r.on == "touch" && r.if_ == [.again] && gives r.then_ [.others]
    bad := (t.rows.filter fun r => r.on == "enter" && r.then_.contains .back).map (·.what) }

/-! ## How a side plays -/

/-- What a player without the ball does in one stage of a play. A spot has the meters in front of the goal that the side attacks, and the meters to the left as seen toward this goal. `cut` also asks
for the ball. `screen n` stands in the way of the enemy who is nearest to the partner number `n`. `free` lets the player choose. -/
inductive Job where | spot (front left : Float) | cut (front left : Float) | screen (partner : Nat) | free deriving Repr, BEq, Inhabited

/-- A set play. `on` is the `why` of a restart, such as `corner`, or empty for a side that gets the ball in play. Each stage lasts `seconds`, and the last one goes on. The jobs of a stage belong to
the players of the side in the order of the world, without the keeper. `weight` is the share of its use. -/
structure Play where
  name : String
  on : String := ""
  stages : List (List Job)
  seconds : Float := 1.5
  weight : Nat := 10
  deriving Repr, BEq, Inhabited

/-- The habits of a side.
* `press` players go to an enemy with the ball, if the ball is at most the part `block` of the way to the other goal. They stop `gap` meters before the enemy, and with zero they go for the ball.
* `mark` from 0 to 1 is how close the others follow one enemy each, `stand` meters on the way to the own goal. With spots in `zone` they guard these places instead, in front of the own goal, and the
spots move with the ball by the part `slide`. `grab` is how often in a second somebody in reach tries to steal.
* `spots` is the shape in attack, in front of the other goal as in `Job`. Without it, a player goes from the place of the start with the part `follow` of the way of the ball. Each one looks up to
`roam` meters around for a free place.
* `crash` players go to the place where the own shot comes down.
* `far` is the least distance of a shot in meters. `feint` from 0 to 1 is how often a run with the ball begins with a step to the other side while an enemy is near.
* `shoot`, `pass`, `long` (passes above 20 meters), `carry`, `risk` (the fear of a loss) and `wait` (to keep the ball) multiply what these choices are worth. -/
structure Tactic where
  name : String := ""
  press : Nat := 1
  block : Float := 1
  gap : Float := 0
  mark : Float := 0.7
  stand : Float := 1.5
  zone : List (Float × Float) := []
  slide : Float := 0.25
  grab : Float := 1
  spots : List (Float × Float) := []
  follow : Float := 0.6
  roam : Float := 4
  crash : Nat := 1
  far : Float := 0
  feint : Float := 0
  shoot : Float := 1
  pass : Float := 1
  long : Float := 1
  carry : Float := 1
  risk : Float := 1
  wait : Float := 1
  plays : List Play := []
  deriving Repr, BEq, Inhabited

/-- When a side changes its tactic: its lead in the first good of `Table.best` lies between `low` and `high`, and at most `left` seconds of the last period remain. -/
structure Phase where
  low : Int := -1000000
  high : Int := 1000000
  left : Float := 1e9
  tactic : Tactic
  deriving Repr, BEq, Inhabited

/-- A kind of computer player. `tools`, `grips` and `dribble` are the orders that it knows. A body whose stats do not allow one does not try it. The first fitting phase of `plans` replaces `tactic`.
`hope` is the usual worth of an attack in points, so a player with a worse shot goes on with the attack.

Senses: a player sees the ball and others if nothing solid is between them, up to `sight` meters, and inside the angle `view` in degrees around the way to the ball. It remembers a place for `memory`
seconds. With `tells` partners also tell each other what they see. With `knows` everybody knows all places, as on a radar. Each player looks around after `react` seconds, and answers a new way
of the ball only after this time.

Errors: `noise` is the error of its aim in degrees. With `learn` from 0 to 1 it leans to the side where an enemy has often played before, and a striker expects the throw that came often.

For runs around `places` of a `course`: `dare` is the part by which a runner overrates its time, and `lead` the meters that it leaves the place before the throw. `strike` is the zone for a thrower,
and `edge` how far from its middle the throws go, as a part of its size. `avoid` are kinds of zones where no ball should come down, beside those that the table punishes.
A striker with `guess` waits for the throw with this verb, and meets every other one late. -/
structure Coach where
  table : Table
  tools : List Tool
  grips : List Grip := []
  dribble : Option String := none
  tactic : Tactic := {}
  plans : List Phase := []
  hope : Float := 0.08
  react : Float := 0.2
  memory : Float := 3
  view : Float := 220
  sight : Float := 200
  tells : Bool := true
  knows : Bool := false
  noise : Float := 1
  learn : Float := 0
  places : List String := []
  strike : String := "strike"
  edge : Float := 0.3
  dare : Float := 0
  lead : Float := 0
  avoid : List String := []
  guess : Option String := none
  deriving Repr, Inhabited

/-- The tactic for a lead and the seconds that are left. -/
def Coach.now (c : Coach) (lead : Int) (left : Float) : Tactic := ((c.plans.find? fun p => p.low ≤ lead && lead ≤ p.high && left ≤ p.left).map (·.tactic)).getD c.tactic

/-- Mistakes in a coach: no tool, a verb that two things share, a play without jobs, a play for a restart that the table does not have, and plays that are never chosen. -/
def Coach.issues (c : Coach) : List String :=
  let verbs := c.tools.map (·.verb) ++ c.grips.map (·.verb) ++ c.dribble.toList
  let plays := (c.tactic :: c.plans.map (·.tactic)).flatMap (·.plays)
  (if c.tools.isEmpty then ["no tool"] else []) ++
  (if verbs.eraseDups.length < verbs.length then ["one verb means two things"] else []) ++
  plays.filterMap fun p =>
    if p.stages.isEmpty || p.stages.all (·.isEmpty) then some s!"the play '{p.name}' has no jobs" else
    if p.on != "" && !c.table.restarts.any (·.why == p.on) then some s!"the play '{p.name}' waits for '{p.on}', which no restart has" else
    if p.weight == 0 then some s!"nobody chooses the play '{p.name}'" else none

/-! ## Passes and shots -/

/-- How free the way of a ball is: 1 without enemies, and less for each one near the line. -/
def lane (foes : List Vec) (a b : Vec) (width : Float := 2) : Float :=
  let way := (b - a).flat
  let n := way.length
  foes.foldl (init := 1) fun v p =>
    let q := (p - a).flat
    let along := if n < 0.01 then 0 else within 0 n (q.dot way/n)
    let off := (q - way.scale (along/max 0.01 n)).length
    let wide := width*(0.4 + 0.6*along/max 1 n)
    if along ≤ 0.3 || wide ≤ off then v else v*(0.25 + 0.75*off/wide)

/-- A stroke that brings a ball to a place: the tool, the aim with its height and the power. The flight times go up until the tool is fast enough and no wall or net is in the way. `low` is the least
flight time in seconds. `held` is for a ball in the hands, which starts beside the body at the best height of the tool, and `drop` asks for a ball that falls at the goal. -/
def solve (w : World) (i : Id) (ball : Thing) (from_ goal : Vec) (tools : List Tool) (low : Float := 0.15) (drop held : Bool := false) : Option (Tool × Vec × Float) := Id.run do
  let from0 := from_
  let arm := w.stat i "arm" 1
  let quiet := still w
  for k in tools do
    if k.rolls then continue
    let from_ := match held,w.thing? i with
      | true,some t => {t.at_ + (goal - t.at_).flat.unit.scale (girth t + radius ball + 0.06) with z := t.foot.z + k.best}
      | _,_ => from0
    let d := (goal - from_).flat.length
    let spin := (Vec.up.cross (goal - from_).flat.unit).scale (k.top*0.1047)
    let mut time := max (max low (d/max 1 (k.fast*arm))) (if drop then 0.55 + d/14 else 0)
    for _ in [0:7] do
      let (v,miss) := reachTo w ball from_ goal time spin 5
      let speed := v.length
      let down := v.z - w.gravity*time < -1
      if miss < 0.5 && k.slow ≤ speed && speed ≤ k.fast*arm && (!drop || down) then
        -- Four parts of the way must be free.
        let mut free := true
        let mut p := from_
        for j in [1:5] do
          let q := if j == 4 then goal else (after w ball ⟨from_,v,spin,false⟩ (time*j.real/4)).at_
          let way := q - p
          -- Keep the ball clear of an edge below it.
          let under : Vec := if j == 1 then {} else ⟨0,0,-(radius ball + 0.1)⟩
          if (quiet.ray (p + under) way.unit (max 0 (way.length - (if j == 4 then 0.4 else 0)))).isSome then free := false
          p := q
        if free then return some (k,v,(speed - k.slow)/max 0.01 (k.fast*arm - k.slow))
      time := time*1.3 + 0.04
  return none

end Gamelib.World.Rules.Contest
