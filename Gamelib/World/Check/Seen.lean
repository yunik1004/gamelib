import Gamelib.World.Check.Game
import Std.Data.HashMap
import Std.Data.HashSet

/-! Watch real runs and report what is wrong or never used, for any rules and any world.

`Game.look` plays some seeds and keeps what the checks need: the words in use, the rules that acted, all events, the goods and the things that left the world. `Seen.faults` lists the problems in plain
words. Each of them has a key, such as `verb shoot`, so a design can excuse it with a reason.

All answers are about the runs that were played. "Never" means: never in these runs. Play enough seeds and seconds, and let the computer players use everything that a player can use. -/

namespace Gamelib.World.Check

/-- The tables in which rules can find a word. -/
inductive Table where
  | verb | stat | meter | good | fact | tie | event | area
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- The singular name of a table for messages. -/
def Table.name : Table → String
  | .verb => "verb" | .stat => "stat" | .meter => "meter" | .good => "good" | .fact => "fact" | .tie => "tie" | .event => "event" | .area => "area"

/-- A word of the world, such as the stat `walk`. -/
structure Word where
  table : Table
  name : String
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited
instance : ToString Word := ⟨fun w => s!"{w.table.name} {w.name}"⟩

/-- All words that a thing holds. -/
def wordsOf (t : Thing) : List Word :=
  t.stats.map (⟨.stat,·.1⟩) ++ t.meters.map (⟨.meter,·.1⟩) ++ t.goods.map (⟨.good,·.1⟩) ++ t.facts.map (⟨.fact,·.1⟩) ++ t.ties.map (⟨.tie,·.2.1⟩)

/-- A place that somebody should reach: a name, its center and its radius in meters. -/
structure Place where
  name : String
  at_ : Blockout.Vec
  radius : Float := 1
  deriving Repr, BEq, Inhabited

/-- How closely the checks look.
* `every` is the time between two looks at the things, in seconds.
* `room` is the distance in meters that a body can go beyond the bodies of the start before it counts as lost.
* `still` is the number of seconds after which a body with the order `go` must have moved half a meter.
* `tries` is the number of orders of one verb for which the check asks whether some rule hears them.
* `places` must be reached by some body that forces move. Each area of the world is such a place too. -/
structure Look where
  every : Float := 0.25
  room : Float := 100
  still : Float := 10
  tries : Nat := 20
  places : List Place := []
  deriving Repr, Inhabited

/-- What one run showed. -/
structure Tape where
  result : Result
  /-- Each word and how often it stood in the world, in an order or in an event. -/
  words : Std.HashMap Word Nat := {}
  /-- The ticks in which each rule changed something. -/
  acted : Std.HashMap String Nat := {}
  doubles : List String := []
  /-- Verbs for which some rule gave another answer without the order. -/
  heard : List String := []
  events : Array (Float × Event) := #[]
  /-- The names of all places and of those that somebody reached. -/
  places : List String := []
  reached : List String := []
  /-- Things that left the world, and bodies that did not move in spite of their order, with the time. -/
  lost : List (String × Float) := []
  held : List (String × Float) := []
  /-- The names of things with stats, meters or goods, and of those that gave or got an order or an event. -/
  active : List String := []
  met : List String := []
  /-- All meters, and those whose value changed. -/
  meters : List String := []
  changed : List String := []
  /-- Units of each good that changed hands, that came from nowhere and that were used up. -/
  moved : Std.HashMap String Nat := {}
  made : Std.HashMap String Nat := {}
  used : Std.HashMap String Nat := {}
  deriving Inhabited

private def add [BEq K] [Hashable K] (m : Std.HashMap K Nat) (k : K) (n : Nat := 1) : Std.HashMap K Nat := m.insert k (m.getD k 0 + n)

/-- The number of each good in the whole world, by name. -/
def goodsOf (w : World) : List (String × Nat) :=
  let m := w.all.foldl (fun m (_,t) => t.goods.foldl (fun m (g,n) => add m g n) m) ({} : Std.HashMap String Nat)
  m.toList.mergeSort fun a b => a.1 ≤ b.1

private def whole (x : Float) : Nat := x.round.toUInt64.toNat
private def finite (p : Blockout.Vec) : Bool := p.x.isFinite && p.y.isFinite && p.z.isFinite

/-- Play one seed and keep what the checks need. -/
def Game.watch {σ : Type} (g : Game σ) (look : Look) (seed : Nat) : Tape := Id.run do
  let (w₀,s₀) := g.both seed
  let mut w := w₀
  let mut s := s₀
  let mut t : Tape := {result := default}
  let mut words := t.words
  let mut acted := t.acted
  let mut tried : Std.HashMap String Nat := {}
  let mut met : Std.HashSet String := {}
  let mut reached : Std.HashSet String := {}
  let mut levels : Std.HashMap (Id × String) Float := {}
  let mut changed : Std.HashSet String := {}
  let mut course := #[]
  let mut since : Std.HashMap Id (Float × Blockout.Vec) := {}
  -- The box around the bodies of the start, without land that has no limit of its own.
  let solid := w.all.filter fun (_,t) => !t.parts.isEmpty
  let edge (f : Float → Float → Float) (k : Float) (first : Float) (part : Blockout.Vec → Float) : Float :=
    solid.foldl (fun m (_,t) => f m (part t.at_ + k*t.reach)) first
  let low : Blockout.Vec := ⟨edge min (-1) 1e18 (·.x),edge min (-1) 1e18 (·.y),edge min (-1) 1e18 (·.z)⟩
  let high : Blockout.Vec := ⟨edge max 1 (-1e18) (·.x),edge max 1 (-1e18) (·.y),edge max 1 (-1e18) (·.z)⟩
  let second := w.ticks 1
  let each := w.ticks look.every
  let mut won := none
  for k in [0:w.ticks g.limit] do
    won := g.over w
    if won.isSome then break
    if k % second = 0 then course := course.push (g.sides.toArray.map (g.worth w))
    if k % each = 0 then
      for (i,x) in w.all do
        for (m,y) in x.meters do match levels[(i,m)]? with
          | some v => if v != y.value then changed := changed.insert m
          | none => levels := levels.insert (i,m) y.value
        if k = 0 then for y in wordsOf x do words := add words y
        if !x.parts.isEmpty then
          let p := x.at_
          let r := look.room
          if !finite p || p.x < low.x-r || p.y < low.y-r || p.z < low.z-r || high.x+r < p.x || high.y+r < p.y || high.z+r < p.z then
            if !t.lost.any (·.1 == x.name) then t := {t with lost := (x.name,w.time) :: t.lost}
          if 0 < x.mass then
            for a in w.areas do if a.holds w.gravity w.time p || a.holds w.gravity w.time x.foot then reached := reached.insert a.name
            for q in look.places do if (p - q.at_).length ≤ q.radius + x.reach then reached := reached.insert q.name
    for a in w.areas do if k = 0 || k % second = 0 && !words.contains ⟨.area,a.kind⟩ then words := add words ⟨.area,a.kind⟩
    -- Ask the rules once more without the orders of a verb that nobody has heard yet.
    let (changes,s') := g.rules.act w s
    for o in w.orders do
      words := add words ⟨.verb,o.verb⟩
      if let some x := w.thing? o.who then met := met.insert x.name
      if let some x := o.target.bind w.thing? then met := met.insert x.name
      if !t.heard.contains o.verb && tried.getD o.verb 0 < look.tries then
        tried := add tried o.verb
        let (other,_) := g.rules.act {w with orders := w.orders.filter (·.verb != o.verb)} s
        if Rule.gather other != Rule.gather changes then t := {t with heard := o.verb :: t.heard}
    for (i,x) in w.all do
      if 0 < x.mass then
        if w.orders.any fun o => o.who == i && o.verb == "go" && 0.1 < o.aim.length then
          let (from_,p) := since.getD i (w.time,x.at_)
          if 0.5 < (x.at_ - p).length then since := since.insert i (w.time,x.at_) else
            since := since.insert i (from_,p)
            if look.still < w.time - from_ && !t.held.any (·.1 == x.name) then t := {t with held := (x.name,from_) :: t.held}
        else if since.contains i then since := since.erase i
    for (n,c) in changes do if !c.isEmpty then acted := add acted n
    if k = 0 then t := {t with doubles := let l := changes.map (·.1); (l.filter fun n => 1 < l.count n).eraseDups}
    w := w.apply (Rule.gather changes)
    s := s'
    for m in w.marks do if !words.contains ⟨.stat,m.stat⟩ then words := add words ⟨.stat,m.stat⟩
    for e in w.events do
      words := add words ⟨.event,e.kind⟩
      t := {t with events := t.events.push (w.time,e)}
      if e.kind == "empty" || e.kind == "full" then changed := changed.insert e.what
      for i in [e.who,e.whom] do if let some x := i.bind (w.things[·]?) then met := met.insert x.name
      -- One event for each gift. New goods have no source, and used ones have no target. A thing that comes brings its goods, and one that leaves takes them away.
      if e.kind == "dealt" then
        let n := whole e.amount
        if e.whom.isSome then t := {t with moved := add t.moved e.what n}
        if e.who.isNone then t := {t with made := add t.made e.what n}
        if e.whom.isNone then t := {t with used := add t.used e.what n}
      if e.kind == "born" || e.kind == "gone" then
        if let some x := e.who.bind (w.things[·]?) then
          for y in wordsOf x do words := add words y
          for (g,n) in x.goods do if 0 < n then t := if e.kind == "born" then {t with made := add t.made g n} else {t with used := add t.used g n}
    if k % each = 0 then
      -- Facts, ties and goods can be new.
      for (_,x) in w.all do for y in wordsOf x do if !words.contains y then words := add words y
  let active := w.things.filter fun x => !(x.stats.isEmpty && x.meters.isEmpty && x.goods.isEmpty)
  return {t with
    words,acted
    result := {won := won.or (g.over w),seconds := w.time,course,last := w}
    met := met.toList
    active := (active.map (·.name)).toList.eraseDups
    places := ((w₀.areas.map (·.name)).toList ++ look.places.map (·.name)).eraseDups
    reached := reached.toList
    meters := (levels.toList.map (·.1.2)).eraseDups
    changed := changed.toList}

/-- What several runs of one game showed. -/
structure Seen where
  tapes : List Tape
  /-- The start of the first seed. -/
  first : World
  deriving Inhabited

/-- Play these seeds and keep what the checks need. -/
@[inline] def Game.look {σ : Type} (g : Game σ) (seeds : List Nat) (look : Look := {}) (tasks : Nat := 8) : Seen :=
  ⟨Lab.parallel seeds (g.watch look) tasks,g.begin_ (seeds.headD 0)⟩

/-- A problem. `key` names it, for an excuse. -/
structure Fault where
  key : String
  text : String
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Seen
variable (x : Seen)

private def sum {K : Type} [BEq K] [Hashable K] (f : Tape → Std.HashMap K Nat) : Std.HashMap K Nat :=
  x.tapes.foldl (fun m t => (f t).fold (fun m k n => add m k n) m) {}
private def union (f : Tape → List String) : List String := ((x.tapes.flatMap f).eraseDups).mergeSort

/-- All words in use and how often. -/
def words : List (Word × Nat) := (x.sum (·.words)).toList.mergeSort fun a b => toString a.1 ≤ toString b.1
/-- The names of the words of one table, in the order of the alphabet. -/
def of (table : Table) : List String := x.words.filterMap fun (w,_) => if w.table == table then some w.name else none
def has (table : Table) (name : String) : Bool := x.tapes.any (·.words.contains ⟨table,name⟩)
/-- All things of the start and all that came later, by the last state of each run. -/
def things : List Thing := x.first.things.toList ++ x.tapes.flatMap fun t => t.result.last.things.toList.drop x.first.things.size
/-- The names of all rules, and the ticks in which each one changed something. -/
def rules : List (String × Nat) := (x.sum (·.acted)).toList.mergeSort fun a b => a.1 ≤ b.1
/-- The events of a kind in all runs. -/
def events (kind : String) : List Event := x.tapes.flatMap fun t => t.events.toList.filterMap fun (_,e) => if e.kind == kind then some e else none
/-- How often each text `what` occurs in the events of a kind, for example how often somebody began each attack. -/
def what (kind : String) : List (String × Nat) :=
  let m := (x.events kind).foldl (fun m e => add m e.what) ({} : Std.HashMap String Nat)
  m.toList.mergeSort fun a b => b.2 < a.2 || a.2 == b.2 && a.1 ≤ b.1

/-- The problems that need no target. `rules` are the names of all rules, see `Check.names`.
* A rule never acts, two rules have one name, or no rule hears a verb.
* A body leaves the world, or cannot move in spite of its order.
* Nobody reaches a place.
* Nothing ever happens with a thing that has stats, meters or goods, such as a vehicle or a shop.
* A meter never changes.
* A good never changes hands, or it comes from nowhere and nobody uses it up.
* No game comes to its end. -/
def faults (rules : List String := []) : List Fault :=
  let one (kind name text : String) : Fault := ⟨s!"{kind} {name}",text⟩
  let acted := x.rules.map (·.1)
  let heard := x.union (·.heard)
  let reached := x.union (·.reached)
  let met := x.union (·.met)
  let moved := x.sum (·.moved)
  let made := x.sum (·.made)
  let used := x.sum (·.used)
  (if x.tapes.isEmpty then [one "game" "runs" "no game was played"] else []) ++
  (x.union (·.doubles)).map (fun n => one "double" n s!"two rules have the name '{n}', so their order counts") ++
  (rules.eraseDups.filter (!acted.contains ·)).map (fun n => one "rule" n s!"the rule '{n}' never changes anything") ++
  ((x.of .verb).filter (!heard.contains ·)).map (fun v => one "verb" v s!"somebody gives the order '{v}', but no rule answers it") ++
  ((x.tapes.flatMap (·.lost)).map (·.1)).eraseDups.map (fun n => one "lost" n s!"'{n}' leaves the world") ++
  ((x.tapes.flatMap (·.held)).map (·.1)).eraseDups.map (fun n => one "held" n s!"'{n}' has the order to go but does not get away") ++
  ((x.union (·.places)).filter (!reached.contains ·)).map (fun n => one "place" n s!"nobody ever reaches '{n}'") ++
  ((x.union (·.active)).filter (!met.contains ·)).map (fun n => one "thing" n s!"nothing ever happens with '{n}'") ++
  (let changed := x.union (·.changed)
   (x.union (·.meters)).filter (!changed.contains ·)).map (fun m => one "meter" m s!"the meter '{m}' never changes") ++
  (x.of .good).filterMap (fun g => if !moved.contains g && !used.contains g then some (one "good" g s!"nobody ever gives, takes or uses the good '{g}'") else
    if made.contains g && !used.contains g then some (one "endless" g s!"the good '{g}' comes from nowhere {made.getD g 0} times, and nobody uses it up") else none) ++
  if !x.tapes.isEmpty && x.tapes.all (·.result.won.isNone) then [one "game" "end" "no game comes to its end"] else []

end Seen

/-- The names of all rules in a list of rules. A rule whose names change from tick to tick shows only those of the first tick. -/
def names (r : Rule σ) (w : World) : List String := (r.act w (r.start w)).1.map (·.1)

/-- The problems of some runs, with the rules that never act. Leave out those that `excused` names. -/
@[inline] def Game.faults {σ : Type} (g : Game σ) (x : Seen) (excused : List String := []) : List Fault :=
  (x.faults (names g.rules x.first)).filter fun f => !excused.contains f.key

end Gamelib.World.Check
