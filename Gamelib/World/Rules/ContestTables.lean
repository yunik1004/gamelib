import Gamelib.World.Rules.ContestTable

/-! Ready tables for known contests. Each one is only data, and a caller can change any field. The names of the zones are the kinds of areas in the world, with the side that defends them, such as
`goal:red`.

| table | zones |
|---|---|
| `football` | `goal:side`, `end:side` behind each goal line, `touchline` outside the long sides, `corner:side`, `small:side` for the goal kick, `spot:side` for the penalty, `box:side`, `centre` |
| `hoops` | `hoop:side` below each rim, `out` around the court, `line:side` for free throws, `centre` |
| `court` (tennis and others with one bounce) | `court:side`, `box0:side`, `box1:side` for the service, and `serve0:side`, `serve1:side` for its places |
| `volley` | `court:side`, `serve:side` |
| `links` (golf) | `tee0`, `tee1` and so on, `cup0` and so on, `out`. Each side has its own ball with the fact `leg` at `0`. Add `course {places := ["cup0",…]}` |
| `duel`, `stableford`, `skins` | the same zones as `links`, with the names of the cups: holes won, points for each hole, and prizes that wait after a level hole |
| `diamond` (baseball) | `mound`, `plate`, `strike` over the plate, `back` between batter and catcher, `foul`, `stand`. Add a chased, single `course` of `base1`, `base2`, `base3`, `plate` |

The balls and the nets are things of the world. In `court`, the thing with the kind `net` gives a new try if a service touches it. -/

namespace Gamelib.World.Rules.Contest

/-- Two goals, throw-ins, corners, offside, fouls by blows and hard runs, cards and a penalty. Each `fouls` fouls of a person are a card, and with `cards` cards, or after a blow with at least `red`
harm, the person leaves the field. With `wait` above zero, play goes on for so many seconds after a foul while the side with the ball keeps it. A tackle that gets the ball is no foul. -/
def football (half : Float := 2700) (fouls : Nat := 2) (cards : Nat := 2) (wait : Float := 0) (red : Float := 30) : Table where
  seconds := half
  periods := 2
  swaps := true
  waits := true
  start := "kickoff"
  rows := [
    {on := "enter",what := "goal",then_ := [.give .foes "point",.stop "kickoff" .owner]},
    {on := "enter",what := "touchline",then_ := [.stop "throw" .others]},
    {on := "enter",what := "end",if_ := [.same .last .owner],then_ := [.stop "corner" .foes]},
    {on := "enter",what := "end",then_ := [.stop "goalkick" .owner]},
    {on := "touch",if_ := [.ahead],then_ := [.tell "offside",.stop "free" .others]},
    {on := "touch",if_ := [.twice,.first "throw"],then_ := [.stop "free" .others]},
    {on := "hit",if_ := [.same .actor .victim],then_ := []},
    {on := "hit",if_ := [.hard red],then_ := [.credit .actor "card" cards,.stop "free" .victim]},
    {on := "hit",if_ := [.in_ "box" (some .actor)],then_ := [.credit .actor "foul",.stop "penalty" .victim]}] ++
    (if 0 < wait then [{on := "hit",if_ := [.same .last .victim],then_ := [.credit .actor "foul",.later "free" .victim wait]}] else []) ++ [
    {on := "hit",then_ := [.credit .actor "foul",.stop "free" .victim]},
    {on := "bump",if_ := [.hard 7,.away 2],then_ := [.credit .actor "foul",.stop "free" .victim]}]
  rungs := [{when_ := .person "card" cards,then_ := [.send .lead]},{when_ := .person "foul" fouls,then_ := [.debit .lead ["foul"],.credit .lead "card",.tell "card"]}]
  restarts := [
    {why := "kickoff",place := .own "centre",delay := 2,away := 9.15,home := true},
    {why := "throw",place := .near "line",away := 2,hand := true},
    {why := "corner",place := .foe "corner",away := 9.15},
    {why := "goalkick",place := .own "small",away := 9.15,skill := "keeper"},
    {why := "free",away := 9.15},
    {why := "penalty",place := .foe "spot",delay := 2,away := 9.15,skill := "shot"}]

/-- Shots in turn from one spot after a draw, `n` for each side and then one more for each until one side is ahead. It ends as soon as nobody can catch the leader. Each shot has `time` seconds. Use
it as the last table of a judge. -/
def shootout (n : Nat := 5) (time : Float := 6) : Table where
  start := "penalty"
  rows := [
    {on := "enter",what := "goal",if_ := [.same .last .foes],then_ := [.give .started "hit",.give .started "shot",.stop "penalty" .against]},
    {on := "enter",then_ := []},
    {on := "caught",if_ := [.same .actor .against],then_ := [.give .started "shot",.stop "penalty" .against]},
    {on := "time",then_ := [.give .started "shot",.stop "penalty" .against]}]
  rungs := [{when_ := .beyond "shot" n "hit",then_ := [.finish .lead]},{when_ := .round "shot" n "hit",then_ := [.finish .lead]}]
  restarts := [{why := "penalty",place := .foe "spot",delay := 2,away := 9.15,turns := true}]
  limits := [{name := "shot",seconds := time,over := .play}]
  best := [("hit",false)]

/-- Hoops with baskets of two and three points from `far` meters, a time for each attack that a touch of the `rim` renews, fouls with a free throw of one point, and the last foul of a person. From
the foul number `team` of a side in a period on, each foul gives `free` throws in a row, and play goes on after the last one. Nobody walks more than `steps` meters with the ball in the hands,
and nobody begins a second dribble. -/
def hoops (quarter : Float := 600) (far : Float := 6.75) (shot : Float := 24) (fouls : Nat := 5) (team : Nat := 5) (steps : Float := 2.5) (free : Nat := 1) : Table where
  seconds := quarter
  periods := 4
  stops := true
  waits := true
  start := "tip"
  fresh := ["team"]
  rows := [
    -- The good `line` counts the free throws of both sides, so the last one of a row is known.
    {on := "played",if_ := [.first "line"],then_ := [.give .started "line"]},
    {on := "enter",what := "hoop",if_ := [.falls,.not (.every "line" free 0)],then_ := [.give .foes "point",.stop "line" .started]},
    {on := "bounce",if_ := [.not (.every "line" free 0)],then_ := [.stop "line" .started]},
    {on := "enter",what := "out",if_ := [.not (.every "line" free 0)],then_ := [.stop "line" .started]},
    {on := "touch",if_ := [.same .actor .against,.not (.every "line" free 0)],then_ := [.stop "line" .started]},
    {on := "caught",if_ := [.not (.every "line" free 0)],then_ := [.stop "line" .started]},
    {on := "enter",what := "hoop",if_ := [.falls,.first "line"],then_ := [.give .foes "point",.stop "inbound" .owner]},
    {on := "enter",what := "hoop",if_ := [.falls,.far far],then_ := [.give .foes "point" 3,.stop "inbound" .owner]},
    {on := "enter",what := "hoop",if_ := [.falls],then_ := [.give .foes "point" 2,.stop "inbound" .owner]},
    {on := "enter",what := "out",then_ := [.stop "side" .others]},
    {on := "knock",what := "rim",then_ := [.renew "shot"]},
    {on := "time",then_ := [.stop "side" .others]},
    {on := "played",what := "dribble",if_ := [.kept],then_ := [.stop "side" .others]},
    {on := "hit",if_ := [.same .actor .victim],then_ := []},
    {on := "hit",if_ := [.has .actor "team" (team - 1)],then_ := [.credit .actor "foul",.give .actor "team",.stop "line" .victim]},
    {on := "hit",then_ := [.credit .actor "foul",.give .actor "team",.stop "side" .victim]}]
  rungs := [{when_ := .person "foul" fouls,then_ := [.send .lead]}]
  restarts := [{why := "tip",place := .own "centre",hand := true,home := true},{why := "inbound",place := .own "line",hand := true,away := 2},{why := "side",hand := true,away := 1.5},
    {why := "line",place := .foe "line",hand := true,away := 2,turns := 1 < free,keeps := some ("line",free)}]
  limits := [{name := "shot",seconds := shot},{name := "steps",over := .holder,meters := steps}]

/-- The ball has to bounce once in the court of the other side and not twice. `point`, `game` and `set` are the numbers that win. A service has two tries into the box across. With `game` at one
there are no games, and the service changes after each `turn` points. In doubles, give the number of players of a side as `pair`, so that they serve in turn. With `alternate` they must also hit in
turn, as in table tennis. -/
def court (points : Nat := 4) (games : Nat := 6) (sets : Nat := 2) (turn : Nat := 2) (pair : Nat := 1) (alternate : Bool := false) : Table :=
  let won (x : Who) : List Verdict := [.clear ["fault"],.give x "point",.stop "serve" .server]
  let level : Test := .level "game" games
  let game (v : List Verdict) : List Verdict := [.clear ["point","fault"],.give .lead "game",.turn] ++ v ++ [.stop "serve" .server]
  { start := "serve"
    rows := [
      {on := "bounce",what := "box#",if_ := [.first "serve",.not (.bounces 2),.same .owner .receivers,.seen "net"],then_ := [.stop "serve" .server]},
      {on := "bounce",what := "box#",if_ := [.first "serve",.not (.bounces 2),.same .owner .receivers],then_ := []},
      {on := "bounce",if_ := [.first "serve",.not (.bounces 2),.has .server "fault" 1],then_ := won .others},
      {on := "bounce",if_ := [.first "serve",.not (.bounces 2)],then_ := [.give .server "fault",.stop "serve" .server]},
      {on := "bounce",what := "court",if_ := [.not (.bounces 2),.same .owner .others],then_ := []},
      {on := "bounce",if_ := [.not (.bounces 2)],then_ := won .others},
      {on := "bounce",then_ := won .last},
      {on := "touch",if_ := [.run 2],then_ := won .others}] ++ if alternate then [{on := "touch",if_ := [.again],then_ := won .others}] else []
    rungs := if games ≤ 1 then [{when_ := .race "point" points 2,then_ := [.clear ["point","fault"],.give .lead "set",.turn,.ends,.stop "serve" .server]},
      {when_ := .race "set" sets,then_ := [.finish .lead]}] else [
      {when_ := .race "set" sets,then_ := [.finish .lead]},
      {when_ := .race "game" games 2 (games + 1),then_ := [.clear ["game"],.give .lead "set"]},
      {when_ := .race "point" 7 2,if_ := [level],then_ := game [.ends]},
      {when_ := .race "point" points 2,if_ := [.not level,.every "game" 2 0],then_ := game [.ends]},
      {when_ := .race "point" points 2,if_ := [.not level],then_ := game []}]
    restarts := [{why := "serve",place := .nth "serve" "point" 2,hand := true,turns := true,home := true,keeps :=
      if pair ≤ 1 then none else if games ≤ 1 then some ("point",2*turn) else some ("game",2)}]
    service := if games ≤ 1 then [{every := turn}] else [{if_ := [level],every := 2,plus := 1}]
    best := [("set",false)] }

/-- The ball must not fall to the ground. A side has `touches` touches, nobody touches it two times in a row, and who wins the point serves. The last set goes to `last` points. -/
def volley (points : Nat := 25) (sets : Nat := 3) (touches : Nat := 3) (last : Nat := 15) : Table :=
  let won (x : Who) : List Verdict := [.give x "point",.serve x,.stop "serve" x]
  let final : Test := .level "set" (sets - 1)
  { start := "serve"
    rows := [{on := "touch",if_ := [.run (touches + 1)],then_ := won .others},{on := "touch",if_ := [.twice],then_ := won .others},
      {on := "bounce",what := "court",then_ := won .foes},{on := "bounce",then_ := won .others}]
    rungs := [{when_ := .race "set" sets,then_ := [.finish .lead]},{when_ := .race "point" last 2,if_ := [final],then_ := [.clear ["point"],.give .lead "set"]},
      {when_ := .race "point" points 2,if_ := [.not final],then_ := [.clear ["point"],.give .lead "set",.ends]}]
    restarts := [{why := "serve",place := .own "serve",hand := true,turns := true,home := true}]
    best := [("set",false)] }

/-- Each side brings its own ball into `holes` cups with the fewest strokes. Out of bounds and a wrong ball cost one stroke. All sides play at the same time. -/
def links (holes : Nat := 18) : Table where
  start := "tee"
  rows := [
    {on := "played",if_ := [.not (.same .actor .ball)],then_ := [.give .actor "stroke" 2,.back]},
    {on := "played",then_ := [.give .ball "stroke"]},
    {on := "enter",what := "out",then_ := [.give .ball "stroke",.back]},
    {on := "leg",then_ := [.give .ball "hole",.move "tee"]},
    {on := "home",then_ := [.give .ball "hole"]}]
  rungs := [{when_ := .round "hole" holes "stroke" true,then_ := [.finish .lead]},{when_ := .tied "hole" holes "stroke" true,then_ := [.finish .all]}]
  restarts := [{why := "tee",place := .own "tee0",each := true}]
  best := [("stroke",true)]

/-- Points for each hole: two for its par, one more for each stroke below, one for a stroke above, and nothing for more. `cups` are the places of the `course` with their pars. All sides play at the
same time, and the most points win. -/
def stableford (cups : List (String × Nat)) : Table := {links cups.length with
  rows := (links 1).rows.filter (fun r => r.on != "leg" && r.on != "home" && r.on != "played") ++ [
    {on := "played",if_ := [.not (.same .actor .ball)],then_ := [.give .actor "stroke" 2,.give .actor "in" 2,.back]},
    {on := "played",then_ := [.give .ball "stroke",.give .ball "in"]}] ++
    cups.flatMap fun (cup,par) => ["leg","home"].flatMap fun on =>
      -- The row with the most strokes comes first, and only the first row that fits counts.
      (List.range (par + 2)).map fun k =>
        {on,what := cup,if_ := if k ≤ par then [.has .ball "in" (par + 2 - k)] else [],then_ := (if k == 0 then [] else [.give .ball "point" k]) ++ [.give .ball "hole",.drop .ball ["in"],.move "tee"]}
  rungs := [{when_ := .round "hole" cups.length "point",then_ := [.finish .lead]},{when_ := .tied "hole" cups.length "point",then_ := [.finish .all]}]
  best := [("point",false)] }

/-- Two sides play each hole against each other. Who needs fewer strokes wins the hole, and the contest ends as soon as nobody can catch the leader. The ball that is farthest from its cup plays first,
and a stroke out of turn costs one. `cups` are the places of the `course`. A weaker side can begin with some of the good `won`, if the world already has a thing with the name of the side. -/
def duel (cups : List String) : Table where
  start := "tee"
  farthest := cups
  rows := [
    {on := "played",if_ := [.not (.same .actor .ball)],then_ := [.give .actor "stroke" 2,.back]},
    {on := "played",if_ := [.not (.same .actor .started)],then_ := [.give .ball "stroke" 2]},
    {on := "played",then_ := [.give .ball "stroke"]},
    {on := "enter",what := "out",then_ := [.give .ball "stroke",.back]},
    {on := "leg",then_ := [.give .ball "in"]},
    {on := "home",then_ := [.give .ball "in"]}]
  rungs := [
    {when_ := .beyond "hole" cups.length "won",then_ := [.finish .lead]},
    {when_ := .tied "hole" cups.length "won",then_ := [.finish .all]},
    {when_ := .round "in" 1 "stroke" true,then_ := [.give .lead "won",.give .server "round",.give .all "hole",.clear ["in","stroke"],.stop "tee" .lead]},
    {when_ := .tied "in" 1 "stroke" true,then_ := [.give .server "round",.give .all "hole",.clear ["in","stroke"],.stop "tee" .all]}]
  restarts := [{why := "tee",place := .nth "tee" "round",each := true}]
  best := [("won",false)]

/-- Each hole is worth one skin. The side with the fewest strokes wins it alone, and a hole without a winner adds its skin to the next one. Any number of sides can play, the ball that is farthest from
its cup first. After the last hole the most skins win. -/
def skins (cups : List String) : Table := {duel cups with
  rungs := [
    {when_ := .round "hole" cups.length "skin",then_ := [.finish .lead]},
    {when_ := .tied "hole" cups.length "skin",then_ := [.finish .all]}] ++
    (List.range cups.length).reverse.map (fun k => {when_ := .round "in" 1 "stroke" true,if_ := [.has .server "pot" k],then_ :=
      [.give .lead "skin" (k + 1),.give .server "round",.give .all "hole",.clear ["in","stroke","pot"],.stop "tee" .lead]}) ++
    [{when_ := .tied "in" 1 "stroke" true,then_ := [.give .server "round",.give .server "pot",.give .all "hole",.clear ["in","stroke"],.stop "tee" .all]}]
  best := [("skin",false)] }

/-- One side throws and the other one strikes and runs around the bases. The side that strikes has the goods `strike`, `walk` and `out`. Three outs end its turn, and `innings` turns of each side end
the contest if one is ahead. Play stops after a fielder has held the ball for `hold` seconds. The one who throws may also throw to a fielder in one of the zones `bases`, to surprise a runner. After a
ball that is caught in the air, all runners must touch their last base again. -/
def diamond (innings : Nat := 9) (hold : Float := 2) (bases : List String := ["base1","base2","base3"]) : Table :=
  let next : List Verdict := [.clear ["strike","walk","live"],.stop "pitch" .started]
  let strike : List Verdict := [.give .against "strike",.stop "again" .started]
  let out : List Verdict := [.give .against "out",.learn .rival "leg" ""]
  let ball : List Verdict := [.give .against "walk",.stop "again" .started]
  let throws : List String := ["change","pitch","again"]
  let thrown : Test := .any (throws.map .first)
  let caught : Test := .any (throws.map .taken)
  { start := "change"
    rows := [
      {on := "missed",if_ := [.same .actor .against],then_ := strike},
      {on := "enter",what := "back",if_ := [thrown,.seen "strike"],then_ := strike},
      {on := "enter",what := "back",if_ := [thrown],then_ := ball},
      {on := "caught",if_ := [caught,.any (bases.map (.in_ ·))],then_ := []},
      {on := "caught",if_ := [caught,.seen "strike"],then_ := strike},
      {on := "caught",if_ := [caught],then_ := ball},
      {on := "touch",if_ := [.same .actor .against,.same .last .against],then_ := [.learn .rival "leg" "0",.give .against "live"]},
      {on := "caught",if_ := [.same .actor .started,.fly .against],then_ := out ++ [.learn .against "back" "yes",.clear ["strike","walk"]]},
      {on := "bounce",what := "foul",if_ := [.same .last .against,.not (.bounces 2),.has .against "strike" 2],then_ := [.learn .rival "leg" "",.clear ["live"],.stop "again" .started]},
      {on := "bounce",what := "foul",if_ := [.same .last .against,.not (.bounces 2)],then_ := [.learn .rival "leg" "",.clear ["live"],.give .against "strike",.stop "again" .started]},
      {on := "enter",what := "stand",if_ := [.same .last .against,.not (.bounces 1)],then_ := [.give .against "point",.learn .rival "leg" ""] ++ next},
      {on := "beaten",then_ := [.give .actor "out"]},{on := "tagged",then_ := [.give .actor "out"]},
      {on := "home",then_ := [.give .actor "point"]},
      {on := "time",what := "hold",if_ := [.has .against "live" 1],then_ := next},
      {on := "time",what := "hold",then_ := [.stop "again" .started]}]
    rungs := [
      {when_ := .round "turn" innings "point",then_ := [.finish .lead]},
      {when_ := .race "out" 3,then_ := [.clear ["out","strike","walk","live"],.learn .all "leg" "",.give .lead "turn",.stop "change" .lead]},
      {when_ := .race "strike" 3,then_ := [.clear ["strike","walk"],.learn .rival "leg" "",.give .lead "out",.stop "pitch" .rest]},
      {when_ := .race "walk" 4,then_ := [.clear ["strike","walk"],.learn .rival "leg" "1",.stop "pitch" .rest]}]
    restarts := [
      {why := "change",place := .own "mound",delay := 2,hand := true,skill := "pitch",rival := some (.own "plate"),turns := true,home := true},
      {why := "pitch",place := .own "mound",delay := 2,hand := true,skill := "pitch",rival := some (.own "plate"),turns := true},
      {why := "again",place := .own "mound",hand := true,skill := "pitch",rival := some (.own "plate")}]
    limits := [{name := "hold",seconds := hold,over := .holder}] }

/-- How much usually happens, from general knowledge of such sports, as a target for computer players: the good that counts, and the least and the greatest number in each minute of running play for
all sides together. Full fields of football lie far below the first line, which is for small fields with few players. For `links` the numbers are strokes of one player for one hole, and for `diamond`
the runs for each out. A rough range, and not a statistic. -/
def usual : List (String × String × Float × Float) := [
  ("football","point",0.3,5),("hoops","point",3,14),("court","point",2,12),("volley","point",2,12),("links","stroke",2,6),("diamond","point",0.05,0.8)]

end Gamelib.World.Rules.Contest
