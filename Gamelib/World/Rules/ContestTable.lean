import Gamelib.World.Rules.ContestField

/-! The laws of a contest as data. A `Table` tells what a judge does when something happens in the world: a ball comes into a goal, bounces twice, leaves the field, a runner comes home, a blow
lands, or time is over. Football, tennis, golf, baseball, basketball and a new game differ only in their tables. `ContestTables` has ready ones.

* A `Row` has an event, tests and verdicts. The first row that fits an event decides, and the others do not count.
* A `Rung` looks at the goods of the sides, for example points, games, strikes and outs, and has verdicts too. So points make games, games make sets, and three strikes make an out.
* A `Restart` tells where and how play goes on.

Any number of sides can take part, and a side can be one person. The score is not in the table: it lies as goods with the thing that stands for a side. -/

namespace Gamelib.World.Rules.Contest

/-- The sides that a test or a verdict means. `last` touched the ball last, and `others` are all sides but this one. `owner` has the zone of the event, and `foes` are all sides but the owner.
`actor` and `victim` are the sides of `who` and `whom` in the event. `server` starts play after a point, and `receivers` are all other sides. `ball` is the side of the ball, if each side has its own
one. `lead` is the side that a rung has found, and `rest` are all others. `started` put the ball into play last, and `against` are all sides but it. For a person, `last`, `actor`, `victim` and
`lead` mean the player, and `rival` is the one whom the restart has put opposite the starter, such as a batter. -/
inductive Who where | last | others | owner | foes | actor | victim | server | receivers | ball | lead | rest | started | against | rival | all deriving Repr, DecidableEq, Inhabited

/-- What must be true for a row or a rung.
* `same a b`: both are the same side. `first why`: nobody has touched the ball since the starter of the restart `why` played it.
* `taken why`: a partner has just caught or played the ball of this starter as the next one. Then `seen` still tells about the way of this ball.
* `bounces n` and `run n`: at least so many bounces since the last touch, and touches of this side in a row. `twice`: the player touched the ball two times in a row. `again`: no partner touched it
between two   touches of this player, for doubles that hit in turn.
* `seen what`: since the last touch the ball was in this zone, or it touched a thing of this kind.
* `in_ kind`: the event is inside such a zone. `in_ kind who`: this side owns the zone.
* `fly who`: this side played the ball just before this touch, and it has not bounced since. `every good n k`: the sum of this good over all sides leaves `k` after division by `n`.
* `far m`: the last play was so many meters away on the ground. `hard x` and `falls`: the amount of the event is at least `x`, or below zero. `away m`: the ball is farther than this from the event.
* `ahead`: the player stood ahead of the last enemies at the pass. See `Table.behind`.
* `kept`: this player took the own ball into the hands again after a dribble. `knows who fact`: this person has the fact, and it is not empty.
* `held`: somebody has the ball in the hands. `has who good n`: this side has at least `n`. `level good n`: all sides have exactly `n`. `own who good n`: this person has at least `n`. -/
inductive Test where
  | same (a b : Who)
  | first (why : String)
  | taken (why : String)
  | bounces (n : Nat)
  | run (n : Nat)
  | twice
  | again
  | seen (what : String)
  | in_ (kind : String) (owner : Option Who := none)
  | far (meters : Float)
  | hard (amount : Float)
  | falls
  | away (meters : Float)
  | fly (who : Who)
  | every (good : String) (n k : Nat)
  | ahead
  | kept
  | knows (who : Who) (fact : String)
  | held
  | has (who : Who) (good : String) (n : Nat)
  | level (good : String) (n : Nat)
  | own (who : Who) (good : String) (n : Nat)
  | not (t : Test)
  | any (l : List Test)
  deriving Repr, BEq, Inhabited

/-- What the judge does.
* `give who good n` gives goods to sides, and `credit` to a person. `clear` takes goods from all sides, `drop` from some, and `debit` from a person, so that two fouls become one card.
* `stop why who` stops play. The side `who` starts again with the restart `why`. With several sides the next one after the last touch starts.
* `later why who seconds` stops play only if this side loses the ball within the time, and then at the place of this event. So an advantage goes on.
* `serve who` makes a side the server, and `turn` makes the next one the server.
* `send who seconds` takes a person off the field. With zero the person does not come back.
* `learn who fact value` teaches a person a fact, for example that they run. If `who` means no person here, all players of these sides learn it.
* `move kind` puts the ball at the zone whose kind ends with the amount of the event, such as `tee3`. `renew name` starts a limit again.
* `back` puts the ball where it was played last. `ends` changes the ends. `finish who` ends the contest, and with several sides nobody has won. `tell` makes an event. -/
inductive Verdict where
  | give (who : Who) (good : String) (n : Nat := 1)
  | credit (who : Who) (good : String) (n : Nat := 1)
  | clear (goods : List String)
  | drop (who : Who) (goods : List String)
  | debit (who : Who) (goods : List String)
  | stop (why : String) (who : Who)
  | later (why : String) (who : Who) (seconds : Float)
  | serve (who : Who)
  | turn
  | send (who : Who) (seconds : Float := 0)
  | learn (who : Who) (fact value : String)
  | move (kind : String)
  | renew (limit : String)
  | back
  | ends
  | finish (who : Who)
  | tell (kind : String)
  deriving Repr, BEq, Inhabited

/-- One law. `on` is the kind of an event of the world, such as `enter`, `bounce`, `knock`, `touch` (also a stroke or a catch), `caught`, `rest`, `bump`, `hit`, `home`, or `time` for a `Limit`.
`what` is a kind of zone or thing in the event, or its text. An empty text fits all.
The events `enter`, `leave`, `bounce`, `knock` and `rest` mean balls. For a person with the stat `watched` they are `player enter` and so on.
The sign `#` in `what` stands for the number that a restart has chosen with `Place.nth`. -/
structure Row where
  on : String
  what : String := ""
  if_ : List Test := []
  then_ : List Verdict
  deriving Repr, BEq, Inhabited

/-- When a rung acts.
* `race good to lead cap`: a side has `to` and leads each other side by `lead`, or it has `cap` and leads. A cap of zero means none.
* `round done n key low lead`: each side has the same number of `done` and at least `n`, and one side is ahead in `key` by `lead`. With `low` the smallest number is ahead. Use it for holes, innings
and shots in turn.
* `tied done n key low`: the same, but nobody is ahead alone.
* `beyond done n key`: one side leads in `key` by more than each other one can still get, if each of its `n` tries gives at most one. Use it for shots in turn and for holes that a side wins.
* `person good n`: a person of the sides has `n`. -/
inductive When where
  | race (good : String) (to : Nat) (lead : Nat := 1) (cap : Nat := 0)
  | round (done : String) (n : Nat) (key : String) (low : Bool := false) (lead : Nat := 1)
  | tied (done : String) (n : Nat) (key : String) (low : Bool := false)
  | beyond (done : String) (n : Nat) (key : String)
  | person (good : String) (n : Nat)
  deriving Repr, BEq, Inhabited

/-- A step of the score: if `when_` and all tests in `if_` hold, the verdicts in `then_` follow. -/
structure Rung where
  when_ : When
  if_ : List Test := []
  then_ : List Verdict
  deriving Repr, BEq, Inhabited

/-- Where play starts again. `own` and `foe` are zones of the starting side and of another side, or zones without an owner. `near` is the nearest point of any zone of this kind, for example of a
side line or a corner. `nth kind good n` is the zone whose kind ends with the sum of this good over all sides, modulo `n` if `n` is above zero: `tee0`, `tee1` and so on. -/
inductive Place where | here | own (kind : String) | foe (kind : String) | near (kind : String) | nth (kind good : String) (n : Nat := 0) deriving Repr, BEq, Inhabited

/-- How play goes on after a stop. The ball waits at `place`, and after `delay` seconds the starting side can play it. Enemies stay `away` meters from it.
* The one who starts is the nearest player. With `skill` it is the player with the most of this stat, and with `turns` the players of the side start in turn.
* `keeps`: with `turns`, the players of a side change only after each so many of the sum of this good, for example after two games in doubles.
* `hand`: the starter stands at the place with the ball in the hands. `home`: all players first go back to the places where they began.
  With a `rival` in the table the side that starts takes the places of the side that started first.
* `rival`: a player of the next side stands at another place, such as a batter. With `turns` these players also change in turn, and the starter has the most of `skill`.
  Without it the same one stays.
* `each`: each side has its own ball, and all balls wait at the place side by side. -/
structure Restart where
  why : String
  place : Place := .here
  delay : Float := 1
  away : Float := 0
  skill : String := ""
  turns : Bool := false
  keeps : Option (String × Nat) := none
  hand : Bool := false
  home : Bool := false
  rival : Option Place := none
  each : Bool := false
  deriving Repr, BEq, Inhabited

/-- Who serves. The server changes after each `every` of the sum of a good, counted from the side that began, with `plus` added first. Service by whole games needs no entry, because the verdict
`turn` does it. -/
structure Serving where
  if_ : List Test := []
  good : String := "point"
  every : Nat := 1
  plus : Nat := 0
  deriving Repr, BEq, Inhabited

/-- When a limit runs: `side` while one side has the ball, `holder` while one person has it, and `play` from the start of play. -/
inductive Spell where | side | holder | play deriving Repr, DecidableEq, Inhabited

/-- A limit that runs while play goes on. At its end the event `time` comes with this name. With `meters` above zero it counts the way of the one who has the ball in the hands, and not seconds. -/
structure Limit where
  name : String
  seconds : Float := 0
  over : Spell := .side
  meters : Float := 0
  deriving Repr, BEq, Inhabited

/-- The laws of a contest. `name` is the name of the thing that stands for it and holds its facts. Without `sides` all sides of players with the stat `watched` or the fact `mind` take part, in the
order of the world. `ball` is the name or the kind of its balls, and an empty text means all balls.

The clock has `periods` of `seconds`. With `stops` it waits while play stops, and with `waits` a period ends only after the flight of the ball. Each period begins with the restart `start`, and the
sides begin in turn. With `swaps` they change the ends. After the last period the first good of `best` in which one side is ahead alone decides. A true flag means that fewer is better. If nobody is
ahead, the next table of the judge follows, for extra time or a shootout.

At the start of each period all sides lose the goods in `fresh`, for example the fouls of a team. With `farthest`, each side has its own ball, and the one whose ball is farthest from its next place
plays first. The list has the places of the `course`, and the fact `turn` of the contest names the side. `Who.started` is this side in the event of a stroke.

`dribble` is the verb whose touches count as a dribble for `Test.kept`.

`goal` is the kind of the zones that a side defends. They give the direction for `Test.ahead`: a player is ahead past the enemy number `behind` from the goal, past the ball and in the other half. -/
structure Table where
  name : String := "match"
  sides : List String := []
  ball : String := ""
  rows : List Row := []
  rungs : List Rung := []
  restarts : List Restart := []
  start : String := "start"
  service : List Serving := []
  limits : List Limit := []
  seconds : Float := 0
  periods : Nat := 1
  stops : Bool := false
  waits : Bool := false
  swaps : Bool := false
  best : List (String × Bool) := [("point",false)]
  goal : String := "goal"
  behind : Nat := 2
  fresh : List String := []
  farthest : List String := []
  dribble : Option String := some "dribble"
  deriving Repr, BEq, Inhabited

/-! ## Counts -/

/-- A side with `own` has won against a side with `other`. -/
def ahead (to lead cap own other : Nat) : Bool := (to ≤ own && other + lead ≤ own) || (cap != 0 && cap ≤ own && other < own)

/-- Two sides never win the same race. -/
theorem ahead_once {to lead cap a b : Nat} (pos : 0 < lead) (h : ahead to lead cap a b = true) : ahead to lead cap b a = false := by
  simp only [ahead,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,ne_eq] at h
  cases e : ahead to lead cap b a with
  | false => rfl
  | true =>
    simp only [ahead,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,ne_eq] at e
    omega

/-- The only one of some numbers that is better than each other one by `lead`. -/
def leader? (low : Bool) (lead : Nat) (l : List Nat) : Option Nat :=
  (List.range l.length).find? fun i => (List.range l.length).all fun j => i == j || (let a := l[i]?.getD 0; let b := l[j]?.getD 0; if low then a + lead ≤ b else b + lead ≤ a)

/-- The side for which a rung acts. `count good` gives the goods of each side in the order of the sides. -/
def When.lead? (x : When) (count : String → List Nat) : Option Nat := match x with
  | .race good to lead cap =>
    let l := count good
    (List.range l.length).find? fun i => (List.range l.length).all fun j => i == j || ahead to lead cap (l[i]?.getD 0) (l[j]?.getD 0)
  | .beyond done n key =>
    let d := count done
    let l := count key
    (List.range l.length).find? fun i => (List.range l.length).all fun j => i == j || l[j]?.getD 0 + (n - d[j]?.getD 0) < l[i]?.getD 0
  | .round done n key low lead => let l := count done; if l.all (· == l.headD 0) && n ≤ l.headD 0 then leader? low lead (count key) else none
  | _ => none
/-- The rung acts now. Rungs for persons are not in this answer. -/
def When.holds (x : When) (count : String → List Nat) : Bool := match x with
  | .tied done n key low => let l := count done; l.all (· == l.headD 0) && n ≤ l.headD 0 && 0 < l.length && (leader? low 1 (count key)).isNone
  | .person .. => false
  | _ => (x.lead? count).isSome
/-- One more of a good decides this rung for the side number `i`: a game point, a set point or a match point. -/
def When.close (x : When) (good : String) (i : Nat) (count : String → List Nat) : Bool :=
  (x.lead? count).isNone && x.lead? (fun g => let l := count g; if g == good then l.modify i (· + 1) else l) == some i

/-- The names of the counts of one game, such as love, 15, 30 and 40. From the last name on, two equal sides get `equal`, and a side in front gets `ahead`. -/
structure Calls where
  names : List String := ["0","15","30","40"]
  equal : String := "deuce"
  ahead : String := "advantage"
  deriving Repr, Inhabited
/-- The text for two scores: the own one and that of the rival. -/
def Calls.say (c : Calls) (own other : Nat) : String :=
  let n := c.names.length
  if n ≤ own + 1 && n ≤ other + 1 && own == other then c.equal else
  if n ≤ max own other && n ≤ min own other + 1 then s!"{c.ahead} {if other < own then "server" else "receiver"}" else
  s!"{c.names.getD own (toString own)} : {c.names.getD other (toString other)}"

/-! ## Mistakes in a table -/

private def Verdict.why? : Verdict → Option String | .stop why _ | .later why .. => some why | _ => none
/-- Restarts that no entry explains, rungs that never end, and a contest without an end. -/
def Table.issues (t : Table) : List String :=
  let used := (t.rows.flatMap (·.then_) ++ t.rungs.flatMap (·.then_)).filterMap Verdict.why? ++ [t.start]
  (used.eraseDups.filter fun y => !t.restarts.any (·.why == y)).map (s!"no restart for '{·}'") ++
  (t.rungs.filterMap fun r => match r.when_ with
    | .race g to lead cap => if to == 0 || lead == 0 then some s!"the race of '{g}' has no end" else if cap != 0 && cap < to then some s!"the cap of '{g}' lies below its number" else none
    | .round _ n _ _ lead => if n == 0 || lead == 0 then some "a round needs numbers above zero" else none
    | .tied _ n .. | .beyond _ n _ => if n == 0 then some "a round needs numbers above zero" else none
    | .person g n => if n == 0 then some s!"everybody has none of '{g}'" else none) ++
  if t.seconds ≤ 0 && !(t.rows.flatMap (·.then_) ++ t.rungs.flatMap (·.then_)).any (fun v => v matches .finish _) then ["nothing ends the contest"] else []

end Gamelib.World.Rules.Contest
