import Gamelib.World.Rules.ContestPlan
import Gamelib.Verification.Balance.Strong.Score

/-! Questions of a design about a contest, answered from real runs: which tactic beats which, whether one trick wins against everybody, where the points come from, and which strokes nobody can reach.

* `grid` plays every choice of one list against every choice of another one, for example tactics against tactics, or the throws of one player against what the other one expects.
* `Coach.tricks` gives players who do only one thing. If one of them beats the coach, the table or the numbers are wrong.
* `tries` lists the strokes of a recorded run with their points, and `mix` counts them by any label, such as the tool or the distance to the goal.
* `reached` plays a stroke without any error to many places, and tells how late the nearest enemy comes.

Limits: the answers hold for these computer players. `tries` gives the points to the last stroke before them, so an own goal of a defender counts for the defender. -/

namespace Gamelib.World.Rules.Contest
open Blockout (Vec)

/-! ## Choices against choices -/

/-- Play each choice of `a` against each one of `b`, with the seeds from `first` on. `play` gives the points for the first one: 1000 for a win, -1000 for a loss, and `none` for a stopped game. -/
def grid (a : List α) (b : List β) (runs : Nat) (play : α → β → Nat → Option Int) (first : Nat := 0) (tasks : Nat := 1) : List (List Lab.ScoreSum) :=
  a.map fun x => b.map fun y => .run runs (play x y) first tasks

/-- The choices of the first list that beat somebody, while no choice of the second list beats them. Nobody has an answer to them, so they make a choice useless. `z` standard errors must explain no
result. Give the rows of `grid`. -/
def unanswered (names : List String) (rows : List (List Lab.ScoreSum)) (z : Rat := 5/2) : List String :=
  let lost (s : Lab.ScoreSum) : Bool := {s with sum := -s.sum}.above 0 z
  (names.zip rows).filterMap fun (n,r) => if r.any (·.above 0 z) && !r.any lost then some n else none

/-- The result of a recorded run for the first of two sides, as points for a `ScoreSum`. `low` is for strokes, where fewer is better. -/
def result (w : World) (log : Array (Float × Event)) (one two : String) (good : String := "point") (low : Bool := false) : Int :=
  let sum (s : String) : Float := let h := w.head? s
    log.foldl (fun (n : Float) ((_,e) : Float × Event) => if e.kind == "point" && e.what == good && e.whom == h then n + e.amount else n) 0
  let (a,b) := (sum one,sum two)
  if a == b then 0 else if (b < a) != low then 1000 else -1000

/-- Players with one habit: they shoot from anywhere, shoot only from `far` meters on, never shoot, only run with the ball, only pass far, all go to the ball, try to steal in each tick, or
never try to
steal. Play each one against the coach. None of them may win clearly. -/
def Coach.tricks (c : Coach) (far : Float := 10) : List (String × Coach) :=
  let k := c.tactic
  let with_ (name : String) (k : Tactic) : String × Coach := (name,{c with tactic := {k with name},plans := []})
  [with_ "shoot always" {k with shoot := 1000},with_ "shoot only far" {k with shoot := 1000,far},with_ "never shoot" {k with shoot := 0,far := 1e9},with_ "only run" {k with carry := 1000},
    with_ "only long" {k with pass := 1000,long := 1000},with_ "all press" {k with press := 100,block := 2},with_ "always steal" {k with grab := 1000},with_ "never steal" {k with grab := 0}]

/-! ## Where the points come from -/

/-- One stroke of a run: who played with which tool and from where, the points that it gave, and whether the same side had the ball next. -/
structure Try where
  who : Id
  side : String
  verb : String
  at_ : Vec
  time : Float
  points : Float := 0
  kept : Bool := false
  deriving Repr, Inhabited

/-- All strokes of a recorded run with the tools `verbs`. `w` is any state of this run. -/
def tries (w : World) (log : Array (Float × Event)) (verbs : List String) (good : String := "point") : Array Try := Id.run do
  let side (i : Option Id) : String := ((i.bind w.thing?).map (·.side)).getD ""
  let mut out : Array Try := #[]
  let mut open_ := false
  for (time,e) in log do
    if e.kind == "played" || e.kind == "caught" then
      if open_ then out := out.modify (out.size - 1) fun t => {t with kept := side e.who == t.side}
      open_ := e.kind == "played" && verbs.contains e.what
      if open_ then out := out.push {who := e.who.getD 0,side := side e.who,verb := e.what,at_ := e.at_,time}
    else if e.kind == "point" && e.what == good && side e.whom != "" then
      if open_ then out := out.modify (out.size - 1) fun t => {t with points := t.points + (if side e.whom == t.side then e.amount else -e.amount)}
  return out

/-- One line of a report: how often, how many points, and how often the own side kept the ball. -/
structure Share where
  name : String
  count : Nat := 0
  points : Float := 0
  kept : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Count strokes by a label. Each of `names` has a line, so a zone or a tool that nobody uses shows a zero. -/
def mix (l : Array Try) (label : Try → String) (names : List String := []) : List Share :=
  l.foldl (init := names.map fun name => {name}) fun out t =>
    let n := label t
    let out := if out.any (·.name == n) then out else out ++ [{name := n}]
    out.map fun s => if s.name == n then {s with count := s.count + 1,points := s.points + t.points,kept := s.kept + if t.kept then 1 else 0} else s

/-- A label for `mix`: the distance to the goal of the side in bands that end at `steps` meters, such as `0-7`. `goal` gives the place to which a side plays. -/
def bands (goal : String → Vec) (steps : List Nat) (t : Try) : String :=
  let d := (t.at_ - goal t.side).flat.length
  match (List.zip (0 :: steps) steps).find? fun (_,b) => d < b.real with
  | some (a,b) => s!"{a}-{b}"
  | none => s!"{steps.getLastD 0}+"

/-- Faults of a mix: lines that nobody uses, lines without a point, and one line with more than the part `most` of all strokes. -/
def mixFaults (l : List Share) (scores : Bool := true) (most : Float := 0.8) : List String :=
  let all := l.foldl (fun n s => n + s.count) 0
  l.flatMap fun s => if s.count == 0 then [s!"nobody plays '{s.name}'"] else
    (if scores && s.points ≤ 0 then [s!"'{s.name}' gives no point"] else []) ++ if 1 < l.length && most*all.real < s.count.real then [s!"almost all play '{s.name}'"] else []

/-! ## Strokes without an error -/

/-- A stroke without an error to one place. Without a tool nobody can play to this place from there. `time` is the flight in seconds, and `late` are the seconds by which the nearest enemy
comes too late:
above zero nobody reaches the ball. -/
structure Reach where
  goal : Vec
  tool : Option String := none
  time : Float := 0
  late : Float := 0
  deriving Repr, Inhabited

/-- Play the ball `b` from `from_` to each of `goals` without an error, as fast as the tools allow. `held` is for a ball in the hands. `hands` is the reach of an enemy in meters, and `react` the time
before the run. If all goals are late, the one who strikes always wins, and if none is late, a good stroke is worth nothing. -/
def reached (w : World) (i b : Id) (from_ : Vec) (goals : List Vec) (tools : List Tool) (held : Bool := false) (hands : Float := 1) (react : Float := 0.2) : List Reach :=
  let ball := (w.thing? b).getD {name := "",mass := 1}
  goals.map fun goal => match solve w i ball from_ goal tools (held := held) with
    | none => {goal}
    | some (k,v,_) =>
      let time := (goal - from_).flat.length/max 0.1 v.flat.length
      let run := w.things.zipIdx.foldl (init := (1e9 : Float)) fun m (t,j) => if t.gone || t.legs ≤ 0 || !w.hostile i j then m else
        min m (react + max 0 ((t.at_ - goal).flat.length - hands - girth t)/max 0.1 (w.stat j "walk" 1))
      {goal,tool := some k.verb,time,late := run - time}

/-- Evenly spread places of a zone, `n` in each direction, at the height of its middle. -/
def Zone.spread (z : Zone) (n : Nat := 3) : List Vec := (List.range n).flatMap fun x => (List.range n).filterMap fun y =>
  let f (k : Nat) (s : Float) : Float := ((k.real + 0.5)/n.real - 0.5)*s
  let p : Vec := ⟨z.at_.x + f x z.size.x,z.at_.y + f y z.size.y,z.at_.z⟩
  if z.holds p then some p else none

end Gamelib.World.Rules.Contest
