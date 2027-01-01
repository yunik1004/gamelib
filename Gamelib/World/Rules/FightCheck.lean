import Gamelib.Verification.Balance.Lab
import Gamelib.World.Check.Seen
import Gamelib.World.Rules.FightArms
import Gamelib.World.Rules.FightDodge
import Gamelib.World.Rules.FightEffect
import Gamelib.World.Rules.FightGear
import Gamelib.World.Rules.FightShots
import Gamelib.World.Rules.FightWaves
import Gamelib.World.Rules.Strike

/-! Checks for games with a fight. `World/Check` asks whether a game ends, stays open and uses its choices. These checks ask more questions, and look for mistakes in lists.

* `Game.unfair`: which losses could the body not avoid, even if it knew what comes?
* `Game.solo` with `onlyMove` and `uselessMoves`: does one choice, given again and again, win every scene?
* `Game.idle`: which options change nothing in the whole run?
* `counters`: which unit beats which for the same price?
* `Arsenal.faults`: links, shots and effects with a name that nobody has, moves that nothing starts, and births without an end.

Limits: all but the last one hold for the seeds, scenes and choices that they used. The last one reads the lists and no world, so it does not see stats, orders of other rules or the shape of
bodies. -/

namespace Gamelib.World.Rules.Fight
open Check

variable {σ : Type}

/-! ## Losses that nobody can avoid -/

/-- A loss without an answer. `all` tells that the search tried every row of the choices, so more steps do not help. -/
structure Unfair where
  seed : Nat
  seconds : Float
  by_ : String
  cause : String
  amount : Float
  all : Bool
  deriving Repr, BEq, Inhabited

/-- How to look for an answer. The body may choose from `back` seconds before the loss until `after` seconds behind it. Before `late` seconds it cannot react, so it only takes the first choice.
Losses closer together than `back` count as one. `most` limits the tested losses of a run and `nodes` the steps for each one. -/
structure Fairness where
  choices : List Choice := strolls
  back : Float := 1.5
  after : Float := 0.3
  late : Float := 0.25
  most : Nat := 8
  nodes : Nat := 300

/-- Play the seeds. At each loss of the thing `name`, go back and look for orders that avoid it. The answer lists the losses without such orders. A body that could have walked into a better place much
earlier still counts here, so a long `back` is milder. -/
def _root_.Gamelib.World.Check.Game.unfair (g : Game σ) (name : String) (seeds : List Nat) (f : Fairness := {}) : List Unfair :=
  (Lab.parallel seeds fun seed => Id.run do
    let (w₀,s₀) := g.both seed
    let some who := w₀.find? name | return []
    let n := max 1 (w₀.ticks f.back)
    let mut ring : Array (Moment σ) := Array.replicate n (w₀,s₀)
    let mut m : Moment σ := (w₀,s₀)
    let mut out := []
    let mut tested := 0
    let mut next := 0
    for k in [0:w₀.ticks g.limit] do
      if (g.over m.1).isSome || f.most ≤ tested || (m.1.thing? who).isNone then break
      ring := ring.set! (k%n) m
      m := step g.rules m.1 m.2
      if k < next then continue
      if let some h := m.1.hits.find? fun h => h.target == who && 0 < h.amount then
        let (w,s) := if k < n then (w₀,s₀) else ring.getD ((k+1)%n) m
        let t : Trial σ := {rules := g.rules,world := w,who,memory := some s,seconds := m.1.time - w.time + f.after}
        let found := t.weave f.choices f.late f.nodes
        tested := tested+1
        next := k+n
        if found.way.isNone then
          let by_ := ((h.source.bind (m.1.things[·]?)).map (·.name)).getD ""
          out := {seed,seconds := m.1.time,by_,cause := if h.cause == "" then h.kind else h.cause,amount := h.amount,all := found.all} :: out
    return out.reverse).flatten

/-- The same as problems. Each source and cause counts once. -/
def Unfair.faults (l : List Unfair) : List Fault :=
  (l.map fun u => (⟨s!"unfair {u.by_} {u.cause}",s!"'{u.by_}' takes points with '{u.cause}', and no choice avoids it"⟩ : Fault)).eraseDups

/-! ## One best move -/

/-- The thing `name` repeats one choice until the end. The answer is the worth of `side` then, exact to one thousandth. -/
def _root_.Gamelib.World.Check.Game.solo (g : Game σ) (name side : String) (c : Choice) (seed : Nat := 0) : Rat := Id.run do
  let (w₀,s₀) := g.both seed
  let some who := w₀.find? name | return 0
  let mut m : Moment σ := (w₀,s₀)
  let n := max 1 (w₀.ticks c.seconds)
  for k in [0:w₀.ticks g.limit] do
    if (g.over m.1).isSome then break
    let orders := (c.orders ((k%n).real*m.1.tick) m.1).map fun (o : Order) => {o with who}
    m := step g.rules {m.1 with orders := m.1.orders.filter (·.who != who) ++ orders} m.2
  return ((g.worth m.1 side*1000).round.toInt64.toInt : Rat)/1000

/-- The worth of each choice alone in each scene. Scenes are games with other opponents, distances or lands. -/
def solos (scenes : List (Game σ)) (name side : String) (choices : List Choice) (seed : Nat := 0) : Nat → Nat → Rat :=
  let table := (Lab.parallel choices fun c => (scenes.map fun g => g.solo name side c seed).toArray).toArray
  fun i j => (table.getD i #[]).getD j 0

/-- The choices that are better than every other one in all scenes by more than `margin`. With such a choice the others are for show. -/
def onlyMove (scenes : List (Game σ)) (name side : String) (choices : List Choice) (margin : Rat := 0) (seed : Nat := 0) : List String :=
  let value := solos scenes name side choices seed
  (Lab.dominant (List.range choices.length) (List.range scenes.length) value margin).filterMap fun i => (choices[i]?).map (·.name)

/-- Choices that are never better than another one and sometimes worse, with this other one. A move that only helps others, such as a guard, needs a scene that shows its use. -/
def uselessMoves (scenes : List (Game σ)) (name side : String) (choices : List Choice) (seed : Nat := 0) : List (String × String) :=
  let value := solos scenes name side choices seed
  (Lab.outdone (List.range choices.length) (List.range scenes.length) value).filterMap fun (i,j) => do return ((← choices[i]?).name,(← choices[j]?).name)

/-! ## Options without effect -/

/-- Everything that somebody could see of a run: its events and the places and meters of all things at each half of a second. -/
private def trace (g : Game σ) (seed : Nat) : UInt64 := Id.run do
  let (w₀,s₀) := g.both seed
  let mut m : Moment σ := (w₀,s₀)
  let mut h : UInt64 := 7
  let mixed (h : UInt64) (x : Float) : UInt64 := mixHash h (hash x.toBits)
  for k in [0:w₀.ticks g.limit] do
    if (g.over m.1).isSome then break
    m := step g.rules m.1 m.2
    for e in m.1.events do h := mixed (mixHash h (hash (e.kind,e.who,e.whom,e.what))) e.amount
    if (k+1) % m.1.ticks 0.5 == 0 then for t in m.1.things do
      h := mixed (mixed (mixed h t.at_.x) t.at_.y) t.at_.z
      for (_,x) in t.meters do h := mixed h x.value
  return h

/-- Options, such as a good at the start or an entry of a list, each with the game that has it. The answer names those whose runs are the same as without it for all seeds. -/
def _root_.Gamelib.World.Check.Game.idle (g : Game σ) (options : List (String × Game σ)) (seeds : List Nat) : List String :=
  let base := Lab.parallel seeds (trace g)
  (options.filter fun (_,x) => Lab.parallel seeds (trace x) == base).map (·.1)

/-- The game in which a thing has these goods and stats more at the start. -/
def _root_.Gamelib.World.Check.Game.given (g : Game σ) (name : String) (goods : List (String × Nat)) (stats : List (String × Float) := []) : Game σ :=
  {g with start := fun seed => let w := g.start seed; {w with things := w.things.map fun t => if t.name != name then t else
    {t with stats := stats ++ t.stats,goods := goods.foldl (fun l (x,n) => (x,t.count x + n) :: l.filter (·.1 != x)) t.goods}}}

/-! ## Every unit against every other one -/

/-- Two armies in rows, `gap` meters apart, on the axis x. They face each other, get the sides `a` and `b`, and stand `space` meters apart in rows of `row` bodies. The world holds the land, and the
place of a unit gives its height. -/
def lined (w : World) (a b : List Thing) (gap : Float := 8) (row : Nat := 6) (space : Float := 1.5) : World :=
  let place (side : String) (dir : Float) (l : List Thing) : List Thing := l.zipIdx.map fun (t,k) =>
    let (x,y) := (gap/2 + (k/row).real*space,((k%row).real - ((min row l.length).real-1)/2)*space)
    {t with name := s!"{side}{k}",side,frame := Blockout.Frame.turn {t.frame with at_ := ⟨-dir*x,y,t.frame.at_.z⟩} ⟨-dir*x,y,t.frame.at_.z⟩ .up (if dir < 0 then 180 else 0)}
  {w with things := w.things ++ (place "a" 1 a ++ place "b" (-1) b).toArray}

/-- The part of its health that the first army keeps, less the same part of the second one, from -1 to 1. The fight ends when one army is gone, or after `seconds`. -/
def clash (r : Rule σ) (w : World) (a b : List Thing) (seconds : Float := 60) (gap : Float := 8) (seed : Nat := 0) (meter : String := "health") : Rat := Id.run do
  let w := (lined {w with seed} a b gap).ready
  let left (w : World) (side : String) : Float := w.things.foldl (fun n t => if !t.gone && t.side == side then n + t.level meter else n) 0
  let (fullA,fullB) := (left w "a",left w "b")
  let mut m : Moment σ := (w,r.start w)
  for _ in [0:w.ticks seconds] do
    if left m.1 "a" ≤ 0 || left m.1 "b" ≤ 0 then break
    m := step r m.1 m.2
  return ((left m.1 "a"/max 1e-9 fullA - left m.1 "b"/max 1e-9 fullB)*1000).round.toInt64.toInt/1000

/-- Armies of one kind each for about the same price, everybody against everybody. Each unit comes with its price. The answer is a rate from 0 to 1 for `Lab.uncountered`, `Lab.outclassed` and
`Lab.cycles`, and 1/2 is a draw. A unit that costs more than `budget` comes alone, so take a great budget. Each pair fights once, so a close result can be luck. -/
def counters (r : Rule σ) (w : World) (units : List (Thing × Nat)) (budget : Nat) (seconds : Float := 60) (gap : Float := 8) (seed : Nat := 0) : Nat → Nat → Rat :=
  let army (i : Nat) : List Thing := match units[i]? with | some (t,n) => List.replicate (max 1 (budget/max 1 n)) t | none => []
  let pairs := (List.range units.length).flatMap fun i => (List.range units.length).filterMap fun j => if i < j then some (i,j) else none
  let table := Lab.parallel pairs fun (i,j) => ((i,j),clash r w (army i) (army j) seconds gap seed)
  let look (i j : Nat) : Rat := (table.lookup (i,j)).getD 0
  fun i j => (1 + (if i < j then look i j else -look j i))/2

/-! ## Mistakes in lists -/

/-- The lists of a game. `known` names effects, shots and attacks that other lists or orders use. -/
structure Arsenal where
  attacks : List Attack := []
  shots : List Shot := []
  effects : List Effect := []
  weapons : List Weapon := []
  upgrades : List Upgrade := []
  spoils : List Spoil := []
  raids : List Raid := []
  known : List String := []

private def twice (l : List String) : List String := (l.filter fun n => 1 < l.count n).eraseDups

/-- Names that lead back to themselves. -/
private def loops (names : List String) (next : String → List String) : List String := names.filter fun n =>
  let wider (l : List String) : List String := (l ++ l.flatMap next).eraseDups
  ((List.range names.length).foldl (fun l _ => wider l) (next n)).contains n

/-- The mistakes that the lists show without a world. -/
def Arsenal.faults (a : Arsenal) : List Fault :=
  let fault (key text : String) : Fault := ⟨key,text⟩
  let shots := a.shots.map (·.name)
  let effects := a.effects.map (·.name)
  let lost (owner : String) (l names : List String) (sort : String) : List Fault := (l.filter fun n => !names.contains n && !a.known.contains n).map fun n =>
    fault s!"unknown {n}" s!"'{owner}' names the {sort} '{n}', and no list has it"
  let links := a.attacks.flatMap (·.into)
  let attack (x : Attack) (i : Nat) : List Fault :=
    let first := a.attacks.take i
    lost x.label x.sends shots "shot" ++ lost x.label ((x.gives ++ x.guarded ++ x.halts ++ x.against).map (·.1)) effects "effect" ++
    lost x.label (x.into.map (·.to)) (a.attacks.map (·.label)) "attack" ++
    (x.into.filter fun l => x.time ≤ l.first || l.last < l.first || l.last < (if l.hit then x.windup else 0)).map (fun l =>
      fault s!"link {x.label} {l.to}" s!"the link from '{x.label}' to '{l.to}' never opens") ++
    (if !x.opens && !links.any (·.to == x.label) && !a.known.contains x.label then [fault s!"closed {x.label}" s!"nothing leads to '{x.label}'"] else []) ++
    (if x.opens && first.any (fun y => y.opens && y.verb == x.verb && y.needs.isNone && (y.air.isNone || y.air == x.air)) && !links.any (·.to == x.label) then
      [fault s!"hidden {x.label}" s!"an attack before '{x.label}' always takes its order '{x.verb}'"] else []) ++
    (if x.frail && !a.attacks.any (!·.halts.isEmpty) then [fault s!"frail {x.label}" s!"'{x.label}' is frail, but no attack halts it"] else []) ++
    if x.amount ≤ 0 && x.sends.isEmpty && x.gives.isEmpty && x.knock == 0 && x.lift == 0 && x.crush ≤ 0 then [fault s!"harmless {x.label}" s!"a hit of '{x.label}' does nothing"] else []
  let shot (s : Shot) : List Fault :=
    lost s.name ((s.splits.map (·.1)).toList) shots "shot" ++ lost s.name (s.gives.map (·.1)) effects "effect" ++
    (if s.amount ≤ 0 && s.harm ≤ 0 && s.gives.isEmpty && s.splits.isNone && s.knock == 0 && s.lift == 0 &&
        s.crush ≤ 0 then [fault s!"harmless {s.name}" s!"a hit of '{s.name}' does nothing"] else []) ++
    if a.known.contains s.name || a.weapons.any (·.shot == s.name) || a.attacks.any (·.sends.contains s.name) || a.effects.any (·.sends.contains s.name) ||
      a.shots.any (fun x => x.splits.any (·.1 == s.name)) then [] else [fault s!"unused {s.name}" s!"nothing sends the shot '{s.name}'"]
  let births (k : String) : List String := (a.spoils.filter fun p => p.kind == "" || p.kind == k).flatMap fun p => (p.births.filter (0 < ·.2)).map (·.1.kind)
  let goods := a.upgrades.map (·.good)
  (twice shots ++ twice effects ++ twice (a.weapons.map (·.name)) ++ twice goods).map (fun n => fault s!"twice {n}" s!"two entries have the name '{n}', so the second one never counts") ++
  (a.attacks.zipIdx.flatMap fun (x,i) => attack x i) ++ a.shots.flatMap shot ++
  (loops shots fun n => ((a.shots.find? (·.name == n)).bind (·.splits)).toList.map (·.1)).map (fun n => fault s!"endless {n}" s!"the shot '{n}' splits into itself without an end") ++
  (a.effects.flatMap fun e => lost e.name e.sends shots "shot" ++ lost e.name (e.next.toList ++ e.cures) effects "effect") ++
  (a.weapons.flatMap fun x => lost x.name [x.shot] shots "shot") ++
  (loops ((a.spoils.flatMap fun p => p.births.map (·.1.kind)).eraseDups) births).map (fun n => fault s!"births {n}" s!"things of the kind '{n}' leave things of the same kind without an end") ++
  (a.raids.zipIdx.filterMap fun (r,i) => if r.groups.all (·.count == 0) then some (fault s!"empty wave {i+1}" s!"nobody comes in wave {i+1}") else none) ++
  (a.upgrades.flatMap fun u => lost u.good (u.needs.map (·.1)) goods "upgrade") ++
  (closedUpgrades a.upgrades (a.known.map (·,1))).map fun n => fault s!"closed {n}" s!"no order of purchases gives the highest rank of '{n}'"

end Gamelib.World.Rules.Fight
