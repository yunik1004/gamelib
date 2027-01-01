import Gamelib.World.Rules.ContestTable

/-! The judge of a contest. It reads the events of the world, decides by a `Table`, and writes the score into the world. Put the rule `watch` beside it, because the events of zones and bounces come
from there.

What others can read. Each side has a thing without a body with the name of the side. It holds the goods of the score. The thing with the name of the table has these facts:
* `play` is `on`, or the name of the restart while play stops. `side` starts play, `taker` is the number of the player who does it, and `rival` the one opposite. `ready` is `yes` when the ball can
be played.
* `server`, `period`, `number` for the place that `Place.nth` has chosen, and at the end `winner`, which is empty for a draw.
* `last`, `run` and `bounces` belong to the first ball: the number of the last player, the touches of this side in a row, and the bounces since then.

Its meter `clock` holds the seconds that are left. The judge makes these things if the world has none. A person off the field has the fact `off`, which is `out` after a verdict and `bench` for a
reserve player. The marks `act` and `walk` at zero hold these persons.
Events: `whistle` at a stop, with the reason in `what`, `point` for each good that a side gets, with the player in `who`, the side in `whom` and the good in `what`, `assist` for the one who passed
before a point, and `over` for each side at the end, with the side in `who`, the contest in `whom` and the place in `amount`, zero for the first.

Limits: one judge sees all balls of its table but has one state of play. A stop puts players and balls at their places at once, as a game does, and nobody has to carry the ball there. `Test.ahead`
and a change of the ends need two sides with their own goals. -/

namespace Gamelib.World.Rules.Contest
open Blockout (Vec)

/-- What the judge knows about one ball. `side` touched it last with the player `last`, and `prior` is the player of this side before. `from_` is the place of the last play. `before` is the side
before this touch, and `landed` counts the bounces before it. -/
structure Track where
  ball : Id
  last : Option Id := none
  side : String := ""
  prior : Option Id := none
  run : Nat := 0
  bounces : Nat := 0
  seen : List String := []
  from_ : Pin := ⟨none,{}⟩
  first : String := ""
  taken : String := ""
  forward : List Id := []
  partners : List (String × Id) := []
  twice : Bool := false
  again : Bool := false
  before : String := ""
  landed : Nat := 0
  ahead : Bool := false
  hops : Bool := false
  kept : Bool := false
  age : Float := 100
  deriving Repr, Inhabited

/-- The state of a judge. `why` is empty while play is on. `left` are the seconds until the ball is ready. -/
structure Umpire where
  table : Nat := 0
  why : String := ""
  side : String := ""
  starter : String := ""
  first : String := ""
  taker : Option Id := none
  rival : Option Id := none
  spots : List (Id × Pin) := []
  homes : List (Id × Pin) := []
  left : Float := 0
  ready : Bool := false
  opener : Nat := 0
  served : Nat := 0
  clock : Float := 0
  period : Nat := 0
  limits : List (String × Float) := []
  holder : Option Id := none
  owner : String := ""
  hand : Vec := {}
  pending : Option (String × String × Pin × Float) := none
  out : List (Id × Float) := []
  turns : List (String × Nat) := []
  nth : String := ""
  turned : Bool := false
  begun : Bool := false
  over : Bool := false
  tracks : Array Track := #[]
  deriving Repr, Inhabited

/-- The facts of one tick that the parts of the judge share. -/
private structure Case where
  w : World
  t : Table
  sides : List String
  heads : List (Option Id)
  men : Array (Id × Thing)
  balls : Array Id
  zones : Thunk (Array Zone)

private structure Act where
  u : Umpire
  out : Array Change := #[]
private def Act.add (a : Act) (c : Change) : Act := {a with out := a.out.push c}

namespace Case
variable (c : Case)

private def sideOf (i : Id) : String := ((c.w.thing? i).map (·.side)).getD ""
private def next (side : String) (k : Nat := 1) : String := (c.sides[((c.sides.idxOf side) + k) % max 1 c.sides.length]?).getD ""
/-- The goods of each side. -/
private def count (good : String) : List Nat := c.heads.map fun h => ((h.bind c.w.thing?).map (·.count good)).getD 0
private def sum (good : String) : Nat := (c.count good).foldl (· + ·) 0

/-- The event that a test reads, its zones, and what a rung found. -/
private structure Matter where
  e : Event := {kind := ""}
  track : Track := {ball := 0}
  owner : String := ""
  lead : String := ""
  person : Option Id := none

private def who (u : Umpire) (m : Matter) (x : Who) : List String :=
  let one (s : String) : List String := if c.sides.contains s then [s] else []
  let but (s : String) : List String := c.sides.filter (· != s)
  match x with
  | .last => one m.track.side | .others => but m.track.side
  | .owner => one m.owner | .foes => if m.owner == "" then [] else but m.owner
  | .actor => (m.e.who.map c.sideOf).elim [] one | .victim => (m.e.whom.map c.sideOf).elim [] one
  | .server => one ((c.sides[u.served]?).getD "") | .receivers => but ((c.sides[u.served]?).getD "")
  | .ball => one (c.sideOf m.track.ball)
  | .lead => one m.lead | .rest => but m.lead
  | .started => one u.starter | .against => but u.starter
  | .rival => (u.rival.map c.sideOf).elim [] one
  | .all => c.sides
private def person (u : Umpire) (m : Matter) (x : Who) : Option Id := match x with
  | .last => m.track.last | .actor => m.e.who | .victim => m.e.whom | .lead => m.person | .rival => u.rival | .started => u.taker | _ => none

private def holds (u : Umpire) (m : Matter) : Test → Bool
  | .same a b => let l := c.who u m a; !l.isEmpty && l == c.who u m b
  | .first why => m.track.first == why
  | .taken why => m.track.taken == why
  | .bounces n => n ≤ m.track.bounces
  | .run n => n ≤ m.track.run
  | .twice => m.track.twice
  | .again => m.track.again
  | .seen what => m.track.seen.contains what
  | .in_ kind owner => c.zones.get.any fun z => z.kind == kind && owner.all (fun x => (c.who u m x).contains z.side) && z.holds (m.e.at_ + ⟨0,0,0.02⟩)
  | .far x => x ≤ (m.e.at_ - m.track.from_.now c.w).flat.length
  | .hard x => x ≤ m.e.amount
  | .falls => m.e.amount < 0
  | .away x => (c.w.thing? m.track.ball).any fun b => decide (x < (b.at_ - m.e.at_).flat.length)
  | .fly x => m.track.landed == 0 && m.track.before != "" && (c.who u m x).contains m.track.before
  | .every good n k => c.sum good % max 1 n == k
  | .ahead => m.track.ahead
  | .kept => m.track.kept
  | .knows x fact => ((person u m x).bind c.w.thing?).any fun t => (t.fact? fact).any (· != "")
  | .held => (holder? c.w m.track.ball).isSome
  | .has x good n => (c.who u m x).any fun s => n ≤ ((c.count good)[c.sides.idxOf s]?).getD 0
  | .level good n => (c.count good).all (· == n)
  | .own x good n => ((person u m x).bind c.w.thing?).any fun t => n ≤ t.count good
  | .not t => !holds u m t
  | .any l => l.attach.any fun ⟨t,_⟩ => holds u m t

/-! ## Restarts -/

/-- The place on the ground below a point, `more` meters above it. -/
private def ground (p : Vec) (more : Float) : Vec := match (still c.w).ray (p + ⟨0,0,0.5⟩) ⟨0,0,-1⟩ 50 with
  | some s => {p with z := s.at_.z + more}
  | none => p

private def spot (_ : Umpire) (side : String) (here : Vec) (nth : String) (x : Place) : Vec :=
  let l := c.zones.get
  let own (kind : String) := (l.find? fun z => z.kind == kind && z.side == side).orElse fun _ => l.find? fun z => z.kind == kind && z.side == ""
  match x with
  | .here => here
  | .own kind => ((own kind).map (·.at_)).getD here
  | .foe kind => (((l.find? fun z => z.kind == kind && z.side != side && z.side != "").orElse fun _ => own kind).map (·.at_)).getD here
  | .near kind => ((l.filter (·.kind == kind)).foldl (init := (none : Option Vec)) fun b z => let p := z.nearest here;
    if b.all (fun q => (p - here).length < (q - here).length) then some p else b).getD here
  | .nth kind .. => ((own (kind ++ nth)).map (·.at_)).getD here

private def able (i : Id) (t : Thing) : Bool := (c.w.thing? i).isSome && (t.fact? "off").all (· == "")

/-- Stop play. The place of the ball and the players who start are fixed now. `again` corrects a stop whose score has changed since. -/
private def stop (a : Act) (why side : String) (here : Vec) (again : Bool := false) : Act := Id.run do
  let u := a.u
  let r := (c.t.restarts.find? (·.why == why)).getD {why}
  let nth := match r.place with | .nth _ good n => toString (if n == 0 then c.sum good else c.sum good % n) | _ => u.nth
  let place := c.spot u side here nth r.place
  let squad (s : String) := c.men.filter fun (i,t) => t.side == s && c.able i t
  let turn (s : String) : Option Id :=
    let l := squad s
    let n := match r.keeps with | some (good,n) => c.sum good/max 1 n | none => ((u.turns.find? (·.1 == s)).map (·.2)).getD 0
    (l[n % max 1 l.size]?).map (·.1)
  let near (s : String) (p : Vec) : Option Id := ((squad s).foldl (init := (none : Option (Id × Float))) fun b (i,t) => let d := (t.at_ - p).length;
    if b.all (d < ·.2) then some (i,d) else b).map (·.1)
  let most (s : String) : Option Id := ((squad s).foldl (init := (none : Option (Id × Float))) fun b (i,_) => let d := c.w.stat i r.skill; if b.all (·.2 < d) then some (i,d) else b).map (·.1)
  let foe := c.next side
  let taker := if r.each then none else if r.skill != "" then most side else if r.turns && r.rival.isNone then turn side else near side place
  let rival := r.rival.bind fun p => if r.turns then turn foe else
    -- The same one stays until the turn changes, for example a batter from strike to strike.
    (u.rival.filter fun i => c.sideOf i == foe && (c.w.thing? i).any (c.able i)) <|> near foe (c.spot u foe here nth p)
  let spots := if r.each then
      c.balls.mapIdx fun k b => let s := c.sideOf b; let p := c.spot u s here nth r.place; (b,p + ⟨0,(k.real - (c.balls.size.real - 1)/2)*0.8,0⟩)
    else (c.balls.extract 0 1).map (·,place)
  let spots := spots.map fun (b,p) => (b,pin c.w (c.ground p (((c.w.thing? b).map radius).getD 0.1 + 0.005)))
  let first := if u.first == "" then side else u.first
  let u := {u with pending := none,why,side,first,taker,rival,spots := spots.toList,left := r.delay,ready := false,nth,limits := [],owner := "",holder := none}
  return {u,out := if again then a.out else a.out.push (.event {kind := "whistle",who := taker,at_ := here,what := why})}

/-- Where a player stood at the start, or the opposite place after a change of the ends. -/
private def home (u : Umpire) (i : Id) (t : Thing) : Blockout.Frame :=
  -- In a game with a batter the side that throws takes the places of the field.
  let j := if c.t.restarts.any (·.rival.isSome) then seat (c.men.map fun (i,t) => (i,t.side)).toList u.first u.side i else i
  let start := {t.start with at_ := ((u.homes.find? (·.1 == j)).map (·.2.now c.w)).getD t.start.at_}
  if !u.turned then start else
    let l := c.zones.get.filter (·.kind == c.t.goal)
    let mid := (l.foldl (fun s z => s + z.at_) ({} : Vec)).scale (1/max 1 l.size.real)
    {start with at_ := ⟨2*mid.x - start.at_.x,2*mid.y - start.at_.y,start.at_.z⟩,ex := -start.ex,ey := -start.ey}

/-- One tick of a stop: hold the balls, and send the players to their places when the time is over. -/
private def waits (a : Act) : Act := Id.run do
  let mut a := a
  let u := a.u
  let w := c.w
  let r := (c.t.restarts.find? (·.why == u.why)).getD {why := u.why}
  let hand := r.hand && u.taker.isSome
  let first := !u.ready && u.left ≤ w.tick
  -- A ready ball is free, so that a stroke can move it. It comes back if wind or a body takes it away.
  for (b,x) in u.spots do
    let p := x.now w
    if !(hand && (u.ready || first)) && (!u.ready || (w.thing? b).any fun t => decide (0.5 < (t.at_ - p).length)) then a := a.add (.place b {at_ := p})
  let p := ((u.spots.head?).map (·.2.now w)).getD ({} : Vec)
  let stand (i : Id) (p : Vec) (a : Act) : Act := match w.thing? i with
    | some t => a.add (.place i {t.frame with at_ := c.ground p (t.at_.z - t.foot.z)})
    | none => a
  if first then
    if r.home then for (i,t) in c.men do if c.able i t then a := a.add (.place i (c.home u i t))
    if hand then
      for i in u.taker do
        a := stand i p a
        for (b,_) in u.spots.head? do a := (a.add (.place b {at_ := c.ground p 1.1 + ⟨0,0,0⟩})).add (.fix b i)
    for i in u.rival do if let some x := r.rival then a := stand i (c.spot u (c.sideOf i) p u.nth x) a
  if 0 < r.away then
    for (i,t) in c.men do
      let d := (t.at_ - p).flat
      if t.side != u.side && u.rival != some i && d.length < r.away && !(r.home && !u.ready) then a := stand i (p + (d.unitOr ⟨1,0,0⟩).scale (r.away + 0.05)) a
  let s := if r.rival.isSome then c.next u.side else u.side
  let turns := if first && r.turns then (s,((u.turns.find? (·.1 == s)).map (·.2)).getD 0 + 1) :: u.turns.filter (·.1 != s) else u.turns
  return {a with u := {u with left := u.left - w.tick,ready := u.ready || first,turns}}

/-! ## Verdicts -/

private def table? (u : Umpire) (l : List Table) : Option Table := l[u.table]?

/-- The end: each side gets its place by `best`. -/
private def close (a : Act) (winner : String) : Act := Id.run do
  let mut a := {a with u := {a.u with over := true,why := "over",ready := false,spots := []}}
  let better (s o : String) : Bool := if s == winner then true else if o == winner then false else
    match c.t.best.findSome? fun (g,low) => let l := c.count g; let x := (l[c.sides.idxOf s]?).getD 0; let y := (l[c.sides.idxOf o]?).getD 0; if x == y then none else some (decide (x < y) == low) with
    | some b => b | none => false
  for (s,h) in c.sides.zip c.heads do
    a := a.add (.event {kind := "over",who := h,whom := c.w.find? c.t.name,what := c.t.name,amount := (c.sides.countP fun o => o != s && better o s).real})
  for i in c.w.find? c.t.name do a := a.add (.learn i "winner" winner)
  return a

private def verdict (m : Matter) (a : Act) (v : Verdict) : Act := Id.run do
  let u := a.u
  let w := c.w
  let heads (x : Who) : List Id := (c.who u m x).filterMap fun s => (c.heads[c.sides.idxOf s]?).join
  let clear (l : List Id) (goods : List String) (a : Act) : Act := l.foldl (init := a) fun a i => goods.foldl (init := a) fun a g =>
    let n := ((w.thing? i).map (·.count g)).getD 0
    if n == 0 then a else a.add (.deal [⟨some i,none,g,n⟩])
  match v with
  | .give x good n =>
    let mut a := a
    for i in heads x do
      a := (a.add (.deal [⟨none,some i,good,n⟩])).add (.event {kind := "point",who := m.track.last,whom := some i,at_ := m.e.at_,amount := n.real,what := good})
      if let some p := m.track.prior then
        if some (c.sideOf p) == (w.thing? i).map (·.name) && m.lead == "" then a := a.add (.event {kind := "assist",who := some p,whom := some i,at_ := m.e.at_,what := good})
    return a
  | .credit x good n => return (person u m x).elim a fun i => a.add (.deal [⟨none,some i,good,n⟩])
  | .clear goods => return clear (c.heads.filterMap id) goods a
  | .drop x goods => return clear (heads x) goods a
  | .debit x goods => return clear (person u m x).toList goods a
  | .later why x seconds => match u.pending,(c.who u m x).head? with
    | none,some s => return {a with u := {u with pending := some (why,s,pin w m.e.at_,seconds)}}
    | _,_ => return a
  | .stop why x =>
    let l := c.who u m x
    -- With several sides the next one after the last touch starts.
    let order := (List.range c.sides.length).map fun k => c.next m.track.side (k + 1)
    let side := ((order.find? l.contains).orElse fun _ => l.head?).getD (c.next "" 0)
    return c.stop a why side (if m.e.kind == "" then (((w.thing? m.track.ball).map (·.at_)).getD {}) else m.e.at_)
  | .serve x => match (c.who u m x).head? with
    | some s => let k := c.sides.idxOf s; return {a with u := {u with opener := k,served := k}}
    | none => return a
  | .turn => let k := (u.opener + 1) % max 1 c.sides.length; return {a with u := {u with opener := k,served := k}}
  | .send x seconds => match person u m x with
    | none => return a
    | some i =>
      let a := a.add (.learn i "off" "out")
      let a := match c.zones.get.find? fun (z : Zone) => z.kind == "bench" && (z.side == c.sideOf i || z.side == ""), w.thing? i with
        | some z,some t => a.add (.place i {t.frame with at_ := c.ground z.at_ (t.at_.z - t.foot.z)})
        | _,_ => a
      return {a with u := {a.u with out := (i,if seconds ≤ 0 then 1e9 else seconds) :: a.u.out}}
  | .learn x fact value => match person u m x with
    | some i => return a.add (.learn i fact value)
    | none => let l := c.who u m x; return c.men.foldl (init := a) fun a (i,t) => if l.contains t.side then a.add (.learn i fact value) else a
  | .move kind =>
    let name := kind ++ toString m.e.amount.round.toUInt64
    match c.zones.get.find? fun (z : Zone) => z.kind == name with
    | some z => return a.add (.place m.track.ball {at_ := c.ground z.at_ (((w.thing? m.track.ball).map radius).getD 0.1 + 0.005)})
    | none => return a
  | .renew limit => return {a with u := {u with limits := u.limits.filter (·.1 != limit)}}
  | .back => return a.add (.place m.track.ball {at_ := c.ground (m.track.from_.now w) (((w.thing? m.track.ball).map radius).getD 0.1 + 0.005)})
  | .ends =>
    let mut a := {a with u := {u with turned := !u.turned}}
    for h : i in [0:w.things.size] do
      let t := w.things[i]
      if !t.gone && !t.solid && c.sides.contains t.side && !c.heads.contains (some i) then a := a.add (.side i (c.next t.side))
    for z in w.areas do
      let (k,s) := Zone.split z.kind
      if c.sides.contains s then a := a.add (.area {z with kind := s!"{k}:{c.next s}"})
    return a
  | .finish x => return c.close a (match c.who u m x with | [s] => s | _ => "")
  | .tell kind => return a.add (.event {kind,who := m.track.last,at_ := m.e.at_})

/-! ## What happens to the ball -/

/-- The team mates who stand ahead of the last enemies when `i` plays the ball. -/
private def forward (i : Id) (ball : Vec) : List Id := Id.run do
  let side := c.sideOf i
  let l := c.zones.get.filter (·.kind == c.t.goal)
  let some own := l.find? (·.side == side) | return []
  let some foe := l.find? (fun z => z.side != side && z.side != "") | return []
  let way := (foe.at_ - own.at_).flat.unit
  let at_ (p : Vec) : Float := p.dot way
  let foes := ((c.men.filter fun (j,t) => t.side != side && c.able j t).map fun (_,t) => at_ t.at_).qsort (· > ·)
  let line := max (at_ ball) (max (foes.getD (c.t.behind - 1) (-1e9)) ((at_ own.at_ + at_ foe.at_)/2))
  return (c.men.filterMap fun (j,t) => if j != i && t.side == side && line + 0.05 < at_ t.at_ then some j else none).toList

private def touched (x : Track) (i : Id) (ball : Vec) (first : String) : Track :=
  let side := c.sideOf i
  let same := side == x.side
  let fresh := first != ""
  {x with last := some i,side,prior := if x.last == some i then x.prior else if same then x.last else none
          run := if same && !fresh then x.run + 1 else 1,bounces := 0,seen := if same && x.first != "" && !fresh then x.seen else []
          taken := if same && !fresh then x.first else "",from_ := pin c.w ball
          first,before := x.side,landed := x.bounces,twice := !fresh && x.last == some i,again := !fresh &&
            x.partners.any (· == (side,i)),partners := if fresh then [(side,i)] else (side,i) :: x.partners.filter (·.1 != side)
          kept := false,hops := false
          ahead := !fresh && same && x.last != some i && x.forward.contains i,forward := if c.t.rows.any (fun r => r.if_.contains .ahead) then c.forward i ball else [],age := 0}

/-- The words of an event, such as `floor` and `court:a`. -/
private def words (e : Event) : List String := e.what.splitOn ", "

/-- Decide one event by the rows. -/
private def rows (u : Umpire) (e : Event) (x : Track) (a : Act) : Act := Id.run do
  let words := words e
  for r in c.t.rows do
    if r.on != e.kind then continue
    let what := if r.what.contains '#' then r.what.replace "#" u.nth else r.what
    let fits := if what == "" then some "" else words.find? fun p => p == what || (Zone.split p).1 == what
    let some word := fits | continue
    let m : Matter := {e,track := x,owner := (Zone.split word).2}
    if r.if_.all (c.holds u m) then return r.then_.foldl (c.verdict m) a
  return a

/-- One event of the world. -/
private def event (a : Act) (e : Event) : Act := Id.run do
  let u := a.u
  if u.over then return a
  let isBall (i : Option Id) : Option Nat := i.bind fun i => u.tracks.findIdx? (·.ball == i)
  if ["played","caught","touch"].contains e.kind then
    let (some k,some i) := (isBall e.whom,e.who) | return a
    if !c.sides.contains (c.sideOf i) then return a
    let x := u.tracks[k]!
    -- The body often touches a ball that its owner has just played.
    if e.kind == "touch" && x.last == some i && x.age < 0.3 then return a
    let place := ((c.w.thing? x.ball).map (·.at_)).getD e.at_
    let mut first := ""
    let mut a := a
    if u.why != "" then
      let r := (c.t.restarts.find? (·.why == u.why)).getD {why := u.why}
      if !u.ready || -c.w.tick + 1e-9 < u.left || e.kind == "touch" || (!r.each && c.sideOf i != u.side) || ((r.hand || r.skill != "" || r.turns) && u.taker.any (· != i)) || (r.each &&
        e.kind != "played") then return a
      first := u.why
      if !(r.hand && e.kind != "played") then
        let starter := if c.t.farthest.isEmpty then c.sideOf i else u.starter
        a := {a with u := {u with why := "",ready := false,starter,taker := some i,spots := [],limits := []}}
      else return a
    -- A dribble, and then the ball in the hands again.
    let same := first == "" && x.last == some i
    let hops := same && x.hops || e.kind == "played" && c.t.dribble == some e.what
    let kept := same && (x.kept || x.hops && e.kind == "caught")
    let x := {c.touched x i place first with hops,kept}
    a := {a with u := {a.u with tracks := a.u.tracks.set! k x}}
    if let some (why,side,at_,_) := u.pending then if x.side != side && first == "" then return c.stop a why side (at_.now c.w)
    let b := c.rows a.u {e with kind := "touch"} x a
    if b.u.why != "" then return b
    return c.rows b.u (if e.kind == "touch" then {e with kind := ""} else e) x b
  let k := isBall e.who
  let mut a := a
  if let some k := k then
    if u.tracks[k]!.last.isNone then return a
    let see (x : Track) : Track := match e.kind with
      | "knock" => {x with seen := (words e).map (fun p => (Zone.split p).1) ++ x.seen}
      | "bounce" => {x with bounces := x.bounces + 1,seen := (words e).map (fun p => (Zone.split p).1) ++ x.seen}
      | "enter" => {x with seen := (Zone.split e.what).1 :: x.seen}
      | _ => x
    a := {a with u := {u with tracks := u.tracks.modify k see}}
  if u.why != "" then return a
  -- A person in a zone is no ball in a zone.
  let e := if k.isNone && ["enter","leave","bounce","knock","rest"].contains e.kind then {e with kind := "player " ++ e.kind} else e
  return c.rows a.u e (a.u.tracks[k.getD 0]?.getD {ball := 0}) a

/-! ## Clocks and rungs -/

private def begins (a : Act) : Act :=
  let u := a.u
  let side := (c.sides[(u.opener + (if c.t.service.isEmpty && 0 < c.t.seconds then u.period else 0)) % max 1 c.sides.length]?).getD ""
  c.stop {a with u := {u with clock := c.t.seconds,served := c.sides.idxOf side}} c.t.start side (((c.balls[0]?).bind c.w.thing?).map (·.at_) |>.getD {})

/-- Who serves now by the table. -/
private def server (u : Umpire) : Nat := match c.t.service.find? fun s => s.if_.all (c.holds u {}) with
  | none => if c.t.service.isEmpty then u.served else u.opener
  | some s => (u.opener + (c.sum s.good + s.plus)/max 1 s.every) % max 1 c.sides.length

private def clocks (more : Bool) (a : Act) : Act := Id.run do
  let mut a := a
  let u := a.u
  let on := u.why == ""
  let x := (u.tracks[0]?).getD {ball := 0}
  let holder := holder? c.w x.ball
  -- The limits for a side, a holder and the whole play.
  let side := if on then x.side else ""
  let mut limits := u.limits
  let hand := ((holder.bind c.w.thing?).map (·.at_)).getD {}
  if on then
    for l in c.t.limits do
      let again := match l.over with | .side => side != u.owner | .holder => holder != u.holder || holder.isNone | .play => false
      let t := (if again then 0 else ((limits.find? (·.1 == l.name)).map (·.2)).getD 0) + (if l.meters ≤ 0 then c.w.tick else if again || holder.isNone then 0 else (hand - u.hand).flat.length)
      limits := (l.name,t) :: limits.filter (·.1 != l.name)
      let most := if 0 < l.meters then l.meters else l.seconds
      let old := ((u.limits.find? (·.1 == l.name)).map (·.2)).getD 0
      if most ≤ t && (again || old < most) && a.u.why == "" then
        a := c.rows u {kind := "time",who := x.last,at_ := ((c.w.thing? x.ball).map (·.at_)).getD {},amount := t,what := l.name} x a
  a := {a with u := {a.u with limits := if a.u.why == "" then limits else [],owner := side,holder,hand}}
  if 0 < c.t.seconds && !a.u.over && (on || !c.t.stops) then
    a := {a with u := {a.u with clock := a.u.clock - c.w.tick}}
    let flies := c.t.waits && on && x.age < 4 && x.bounces == 0 && holder.isNone
    if a.u.clock ≤ 0 && !flies then
      a := {a with u := {a.u with period := a.u.period + 1}}
      if a.u.period < c.t.periods then
        if c.t.swaps then a := c.verdict {} a .ends
        return c.verdict {} (c.begins a) (.clear c.t.fresh)
      match c.t.best.findSome? fun (g,low) => leader? low 1 (c.count g) with
      | some i => return c.close a ((c.sides[i]?).getD "")
      | none => if more then return {a with u := {a.u with table := a.u.table + 1,period := 0,begun := false}} else return c.close a ""
  return a

private def rungs (a : Act) : Act := Id.run do
  let mut a := a
  for r in c.t.rungs do
    if a.u.over then return a
    if !r.if_.all (c.holds a.u {}) then continue
    match r.when_ with
    | .person good n =>
      for (i,t) in c.men do
        if n ≤ t.count good && (t.fact? "off") != some "out" then a := r.then_.foldl (c.verdict {lead := t.side,person := some i}) a
    | x => if x.holds c.count then
        let lead := ((x.lead? c.count).bind (c.sides[·]?)).getD ""
        return r.then_.foldl (c.verdict {lead,track := (a.u.tracks[0]?).getD {ball := 0}}) a
  return a

/-- The side whose ball is farthest from its next place, as soon as all balls rest. -/
private def farthest (u : Umpire) : String := Id.run do
  let mut best : Option (String × Float) := none
  let leg (b : Id) : Option Nat := ((c.w.thing? b).bind (·.fact? "leg")).bind (·.toNat?)
  let low := (c.balls.filterMap leg).foldl min 1000000
  for b in c.balls do
    let some t := c.w.thing? b | continue
    if u.why == "" && (t.support.isNone || 0.15 < t.velocity.length) then return ""
    let some k := leg b | continue
    if low < k then continue
    let some z := (c.t.farthest[k]?).bind fun s => c.zones.get.find? (·.kind == s) | continue
    let d := (z.at_ - t.at_).flat.length
    if best.all (·.2 < d) then best := some (t.side,d)
  return (best.map (·.1)).getD ""

/-- Write what has changed into the thing of the contest. -/
private def publish (a : Act) : Act := Id.run do
  let some i := c.w.find? c.t.name | return a.add (.spawn {name := c.t.name,kind := "contest"})
  let some t := c.w.thing? i | return a
  let u := a.u
  let x := (u.tracks[0]?).getD {ball := 0}
  let id (i : Option Id) : String := i.elim "" toString
  let mut a := a
  for (k,v) in [("play",if u.why == "" then "on" else u.why),("ready",if u.ready then "yes" else ""),("side",u.side),("first",u.first),
      ("taker",id u.taker),("rival",id u.rival),("server",(c.sides[u.served]?).getD ""),("number",u.nth),
      ("period",toString u.period),("last",id x.last),("run",toString x.run),("bounces",toString x.bounces),
      ("kept",if x.kept then "yes" else ""),("turn",if c.t.farthest.isEmpty then "" else u.starter)] do
    if t.fact? k != some v then a := a.add (.learn i k v)
  if 0 < c.t.seconds then a := a.add (.meter i "clock" (some ⟨max 0 u.clock,c.t.seconds,0⟩))
  for l in c.t.limits do
    let most := if 0 < l.meters then l.meters else l.seconds
    a := a.add (.meter i l.name (some ⟨max 0 (most - ((u.limits.find? (·.1 == l.name)).map (·.2)).getD 0),most,0⟩))
  return a

end Case

/-- The sides of a table in this world. -/
def Table.among (t : Table) (w : World) : List String := if !t.sides.isEmpty then t.sides else
  (w.things.foldl (init := []) fun l x => if x.gone || x.side == "" || l.contains x.side || (x.base "watched" ≤ 0 && (x.fact? "mind").isNone) then l else x.side :: l).reverse

/-- Judge a contest by the first table. If nobody is ahead at the end of its clock, the next table follows with the same score. Give each judge its own name, if several contests run in one world. -/
def judge (tables : List Table) (name : String := "judge") : Rule Umpire := .keep name (fun _ => {}) fun w u => Id.run do
  let some t := tables[u.table]? | return (#[],u)
  let sides := t.among w
  let heads := sides.map w.head?
  let missing := (sides.zip heads).filterMap fun (s,h) => if h.isNone then some s else none
  if !missing.isEmpty then return (missing.toArray.map fun s => .spawn {name := s,side := s,kind := "side"},u)
  let balls := (balls w).filter fun i => t.ball == "" || (w.thing? i).any fun b => b.name == t.ball || b.kind == t.ball
  let men := w.all.filter fun (i,x) => !x.parts.isEmpty && x.solid && sides.contains x.side && !balls.contains i
  let c : Case := {w,t,sides,heads,men,balls,zones := .mk fun _ => zones w}
  let tracks := balls.map fun b => match u.tracks.find? (·.ball == b) with | some x => {x with age := x.age + w.tick} | none => {ball := b}
  let mut a : Act := {u := {u with tracks}}
  if !u.begun then a := c.begins {a with u := {a.u with begun := true,homes := if a.u.homes.isEmpty then (men.map fun (i,x) => (i,pin w x.at_)).toList else a.u.homes}}
  else if !u.over then
    -- What the laws did to a ball lies one tick before the strokes and the catches in this list.
    let late (e : Event) : Bool := e.kind == "played" || e.kind == "caught"
    for e in w.events do if !late e then a := c.event a e
    for e in w.events do if late e then a := c.event a e
    a := c.rungs a
    if let some (why,side,at_,left) := a.u.pending then
      a := if a.u.why != "" then {a with u := {a.u with pending := none}} else if left ≤ w.tick then {a with u := {a.u with pending := none}}.add (.event {kind := "advantage",what := why})
        else {a with u := {a.u with pending := some (why,side,at_,left - w.tick)}}
    if !t.farthest.isEmpty then
      let s := c.farthest a.u
      if s != "" then a := {a with u := {a.u with starter := s}}
    if !a.u.over then a := c.clocks (u.table + 1 < tables.length) a
    let serves := c.server a.u
    if serves != a.u.served then
      let old := a.u.served
      a := {a with u := {a.u with served := serves}}
      -- A stop for the service goes to the new server.
      if a.u.why == t.start && !a.u.ready && c.sides[old]? == some a.u.side then a := c.stop a a.u.why ((c.sides[serves]?).getD "") (((a.u.spots.head?).map (·.2.now w)).getD ({} : Vec)) true
    if let some (Place.nth _ good n) := (t.restarts.find? (·.why == a.u.why)).map (·.place) then
      if !a.u.ready && !a.u.over && a.u.nth != toString (if n == 0 then c.sum good else c.sum good % n) then a := c.stop a a.u.why a.u.side (((a.u.spots.head?).map (·.2.now w)).getD ({} : Vec)) true
    if a.u.why != "" && !a.u.over then a := c.waits a
  -- Persons off the field.
  let mut left := []
  for (i,s) in a.u.out do
    if s ≤ w.tick then
      a := a.add (.learn i "off" "")
      if let some x := w.thing? i then a := a.add (.place i (c.home a.u i x))
    else left := (i,s - w.tick) :: left
  a := {a with u := {a.u with out := left}}
  for (i,x) in men do if !c.able i x then a := (a.add (.mark {who := i,stat := "act",times := 0})).add (.mark {who := i,stat := "walk",times := 0})
  a := c.publish a
  return (a.out,a.u)

/-- Change players. The order `swap` of anybody on a side names a reserve player in `target`, who has the fact `off` with `bench`, and the number of the player who leaves in `what`. Without a number
the one who orders leaves. Both change places. It works while play stops in the contest `contest`. If the thing of the side has the good `change`, each change takes one, and without any left nobody
changes. -/
def swaps (contest : String := "match") (limited : Bool := false) : Rule Unit := .of "swaps" fun w => w.orders.flatMap fun o => Id.run do
  if o.verb != "swap" then return #[]
  let some j := o.target | return #[]
  let i := (o.what.toNat?).getD o.who
  let (some a,some b,some who) := (w.thing? i,w.thing? j,w.thing? o.who) | return #[]
  let playing := ((w.find? contest).bind w.thing?).any fun t => t.fact? "play" == some "on"
  if playing || a.side != b.side || who.side != a.side || b.fact? "off" != some "bench" || (a.fact? "off").any (· != "") then return #[]
  let head := w.head? a.side
  if limited && ((head.bind w.thing?).map (·.count "change")).getD 0 == 0 then return #[.event {kind := "refused",who := some i,whom := some j,what := "swap"}]
  return (if limited then #[.deal [⟨head,none,"change",1⟩]] else #[]) ++
    #[.place i b.frame,.place j a.frame,.learn i "off" "bench",.learn j "off" "",.event {kind := "swapped",who := some j,whom := some i,at_ := a.at_}]

end Gamelib.World.Rules.Contest
