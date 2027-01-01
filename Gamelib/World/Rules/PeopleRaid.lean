import Gamelib.World.Rules.PeopleBase

/-! Battles of a group against strong enemies: moves that the enemy warns of, and computer players who leave bad ground, share a hit, heal, protect, take an enemy over and stop a move.

The warnings are public. They stand as text in the fact `omens` of the enemy, so a screen, a person's helper and each computer player read the same. The skills of the players are orders, and other
rules carry them out. The feeling `hate` of an enemy and its usual attacks belong to other rules too.

Limits: a computer player saves a skill only for a moment that its data names, and it plans nothing else ahead. It walks straight and around corners. Circles and slices lie on the ground, so their
height does not count, but a body more than `tall` meters above or below is safe. -/

namespace Gamelib.World.Rules.People
open Blockout (Vec)

/-! ## Warnings -/

/-- What a move does at the end of its warning.
* `blow` hits the target with the most `hate`. `all` hits every enemy within `radius`.
* `mark` is a circle on the ground below some enemies, and it stays. `around` is a circle around the one who moves, and `front` a slice before it.
* `share` and `carry` are circles that follow somebody. In the first one all inside share the harm, and in the second one each one takes all of it.
* `call` brings new things, and `self` only gives effects to the one who moves, for example rage. -/
inductive Sign where | blow | all | mark | around | front | share | carry | call | self deriving Repr, BEq, Inhabited, DecidableEq
def Sign.names : List (String × Sign) := [("blow",.blow),("all",.all),("mark",.mark),("around",.around),("front",.front),("share",.share),("carry",.carry),("call",.call),("self",.self)]
def Sign.name (s : Sign) : String := ((Sign.names.find? (·.2 == s)).map (·.1)).getD ""

/-- A move. The first warning comes `first` seconds after the move is open, and then one each `every` seconds. The harm follows `warn` seconds after it. The move is open while the health lies
between the parts of `health`, so an enemy has phases. `width` is the whole angle of a slice in degrees, and `count` the number of circles. `gives` lists effects for the event `inflict`. `pool`
leaves an area of this kind for some seconds, and a rule about areas says what it does. `stops` lets others end the move: it then stands in the fact `casting`, and whoever clears this fact stops it.
-/
structure Omen where
  name : String
  sign : Sign
  first : Float
  every : Float := 1e9
  warn : Float := 1
  harm : Float := 0
  kind : String := "omen"
  radius : Float := 0
  width : Float := 90
  count : Nat := 1
  gives : List String := []
  pool : Option (String × Float) := none
  stops : Bool := false
  health : Float × Float := (0,1)
  calls : List (Thing × Nat) := []

/-- A warning that runs. `from_` is the one who moves, `on` the one whom a circle follows, `face` the heading of a slice, and `ends` the second of the harm. `no` is different for each one. -/
structure Warned where
  no : Nat
  name : String
  sign : Sign
  from_ : Id
  at_ : Vec
  radius : Float := 0
  width : Float := 0
  face : Float := 0
  on : Option Id := none
  starts : Float
  ends : Float
  stops : Bool := false
  deriving Repr, BEq, Inhabited

private def cents (x : Float) : String := toString (x*100).round.toInt64.toInt
def Warned.text (z : Warned) : String :=
  "/".intercalate ([toString z.no,z.name,z.sign.name,if z.stops then "stops" else "",((z.on.map toString).getD "")] ++ [z.at_.x,z.at_.y,z.at_.z,z.radius,z.width,z.face,z.starts,z.ends].map cents)
def Warned.read? (from_ : Id) (s : String) : Option Warned := match s.splitOn "/" with
  | no :: name :: sign :: stops :: on :: rest => do
    let [x,y,z,radius,width,face,starts,ends] ← rest.mapM fun s => s.toInt?.map fun n => n.toFloat/100 | none
    return {no := ← no.toNat?,name,sign := ← Sign.names.lookup sign,from_,at_ := ⟨x,y,z⟩,radius,width,face,on := on.toNat?,starts,ends,stops := stops == "stops"}
  | _ => none
/-- All warnings of a thing. -/
def omensOf (i : Id) (t : Thing) : List Warned := match t.fact? "omens" with | none | some "" => [] | some s => (s.splitOn ";").filterMap (Warned.read? i)

/-- The middle of a warning now. -/
def Warned.middle (w : World) (z : Warned) : Vec := ((z.on.bind w.thing?).map (·.at_)).getD z.at_
/-- How many meters a place lies inside of a warning with its middle at `mid`, or zero outside of it. For a shared one it is the way that is missing to come inside. -/
def Warned.depth (w : World) (z : Warned) (mid p : Vec) (margin : Float := 0.4) (tall : Float := 3) : Float :=
  let up := w.up mid
  let d := World.level up (p - mid)
  let far := d.length
  if tall < ((p - mid).dot up).abs then 0 else match z.sign with
  | .share => max 0 (far - 0.6*z.radius)
  | .mark | .around | .carry => max 0 (z.radius + margin - far)
  | .front =>
    let off := Float.abs (let a := World.heading up d - z.face; a - 360*((a + 180)/360).floor)
    if z.width/2 < off || z.radius + margin < far then 0 else min (z.radius + margin - far) ((Angle.radians (z.width/2 - off))*far + margin)
  | _ => 0
/-- The harm reaches a body at this place. -/
def Warned.hits (w : World) (z : Warned) (mid p : Vec) : Bool := match z.sign with
  | .share => (World.level (w.up mid) (p - mid)).length ≤ z.radius
  | .front => 0 < z.depth w mid p 0.001 || (p - mid).length < 0.01
  | _ => 0 < z.depth w mid p 0

/-- The seconds of the next warning for each move, for each thing that has moves. -/
abbrev Omens := List (Id × List Float)

/-- Each thing whose fact `moves` names an entry of `book` makes these moves, as long as a living enemy is within `far` meters. While it warns of a slice or of a circle around it, it stands still
and does nothing else. Events: `warned` at the start, `burst` at the end, and `stopped`. The circles of `mark`, `around` and `carry` are rows of `World.threats` too. The harm is a hit from the one
who moves, so an effect on its stat `power` or on `take` of the target counts. -/
def omens (book : List (String × List Omen)) (far : Float := 60) : Rule Omens := .keep "omens" (fun _ => []) fun w s => Id.run do
  let mut out := #[]
  let mut next : Omens := []
  let mut dice := w.dice "omens"
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty then continue
    let some list := (t.fact? "moves").bind (book.lookup ·) | continue
    let foes := (w.near t.at_ far fun j u => j != i && !u.gone && 0 < u.level "health" && w.stat j "downed" ≤ 0 && w.hostile i j).map (·.1)
    let old := omensOf i t
    if foes.isEmpty || t.level "health" ≤ 0 then
      if !old.isEmpty then out := out ++ #[.learn i "omens" "",.learn i "casting" ""]
      continue
    let share := match t.meter? "health" with | some m => m.value/max 1e-9 m.most | none => 1
    let mut times := ((s.find? (·.1 == i)).map (·.2)).getD (list.map fun _ => -1)
    let mut run := old
    -- Somebody has stopped a move.
    let cast := (t.fact? "casting").getD ""
    for z in old do if z.stops && z.starts + 1.5*w.tick < w.time && cast != z.name then
      run := run.filter (·.no != z.no)
      out := out.push (.event {kind := "stopped",who := some i,at_ := t.at_,what := z.name})
    let able := 0 < w.stat i "act" 1 || old.any fun z => z.sign == .front || z.sign == .around
    for (m,k) in list.zipIdx do
      let time := times.getD k (-1)
      if share < m.health.1 || m.health.2 < share then times := times.set k (-1); continue
      if time < 0 then times := times.set k (w.time + m.first); continue
      if w.time < time || !able then continue
      times := times.set k (w.time + m.every)
      let base := Warned.mk (w.steps*64 + 8*k) m.name m.sign i t.at_ m.radius m.width (World.heading (w.up t.at_) t.frame.ex) none w.time (w.time + m.warn) m.stops
      let mut new : List Warned := [base]
      if m.sign == .blow then
        let hated := foes.foldl (init := (none : Option (Float × Id))) fun b j => let x := t.tie j "hate"; if b.all (·.1 < x) then some (x,j) else b
        new := [{base with on := hated.map (·.2)}]
      if [Sign.mark,.share,.carry].contains m.sign then
        new := []
        let mut left := foes
        for n in [0:min m.count foes.size] do
          let (j?,d) := pick dice left
          dice := d
          let some j := j? | break
          left := left.filter (· != j)
          new := {base with no := base.no + n,at_ := ((w.thing? j).map (·.at_)).getD {},on := if m.sign == .mark then none else some j} :: new
      run := run ++ new
      out := out.push (.event {kind := "warned",who := some i,whom := (new.head?).bind (·.on),at_ := t.at_,what := m.name,amount := m.warn})
      if m.stops then out := out.push (.learn i "casting" m.name)
    let (ends,rest) := run.partition (·.ends ≤ w.time)
    for z in ends do
      let some m := list.find? (·.name == z.name) | continue
      let mid := z.middle w
      let inside : Array Id := match z.sign with
        | .blow => z.on.toArray
        | .all => if m.radius ≤ 0 then foes else foes.filter fun j => (w.thing? j).any fun u => (u.at_ - t.at_).length ≤ m.radius
        | .call => #[]
        | .self => #[i]
        | _ => foes.filter fun j => (w.thing? j).any fun u => z.hits w mid u.at_
      let harm := m.harm*w.stat i "power" 1/(if z.sign == .share then max 1 inside.size.real else 1)
      for j in inside do
        if 0 < harm then out := out.push (.hit {source := some i,target := j,amount := harm,kind := m.kind,at_ := ((w.thing? j).map (·.at_)).getD {},cause := m.name})
        for g in m.gives do out := out.push (.event {kind := "inflict",who := some i,whom := some j,what := g})
      for (u,n) in m.calls do
        for q in [0:n] do
          let v := (Vec.heading (360*q.real/n.real + 45)).scale (2 + t.reach + u.reach)
          out := out.push (.spawn {u with side := t.side,frame := {u.frame with at_ := t.at_ + v}})
      if let some (kind,time) := m.pool then
        let name := s!"{kind} {z.no}"
        out := out ++ #[.area {name,kind,at_ := mid,size := ⟨1.6*m.radius,1.6*m.radius,2⟩},.later time (.dry name)]
      out := out.push (.event {kind := "burst",who := some i,whom := z.on,at_ := mid,what := z.name})
      if z.stops then out := out.push (.learn i "casting" "")
    if run != old || !ends.isEmpty then out := out.push (.learn i "omens" (";".intercalate (rest.map Warned.text)))
    -- Others who know no warnings see the danger in the table of threats.
    for z in rest do if [Sign.mark,.around,.carry].contains z.sign then
      out := out.push (.threat {at_ := z.middle w,radius := z.radius,due := max 0 (z.ends - w.time),source := some i,kind := z.name,amount := ((list.find? (·.name == z.name)).map (·.harm)).getD 0})
    if rest.any fun z => z.sign == .front || z.sign == .around then
      out := out ++ #[.mark {who := i,stat := "act",times := 0},.mark {who := i,stat := "walk",times := 0}]
    next := (i,times) :: next
  return (out,next)

/-! ## Computer players for a group -/

/-- For what a player uses a skill. `harm` works on an enemy and `heal` on a friend. `taunt` takes over an enemy that attacks somebody weaker. `stop` ends a move that others can stop. `shield`
protects a friend, or all friends with `wide`, from a warned blow. `raise` helps somebody who is down. -/
inductive Purpose where | harm | heal | taunt | stop | shield | raise deriving Repr, BEq, Inhabited

/-- When a strong skill is worth its use. `weak` waits until the target has the mark `has:EFFECT`, and `rally` until the player has it. `low` waits until the target has at most this part of its
health. `warned` saves the skill for the moves with these names, so a small move does not draw it out. -/
inductive Moment where | any | weak (effect : String) | rally (effect : String) | low (part : Float) | warned (moves : List String) deriving Repr, BEq, Inhabited

/-- A skill as the player knows it. The order has the verb `verb` and the `target`. `reach` is from body to body in meters. `below` is the part of the health under which a friend gets it, and
`crowd` the least number of enemies within `radius` of the target. `every` are the seconds until the same skill is ready, and `cast` the seconds that the player must stand still. `price` is an
amount of a meter. A friend or an enemy with the mark `has:EFFECT` does not get it again. The player saves the skill for its `moment`, but when it has been ready for `spare` seconds, it uses it at
any time. -/
structure Talent where
  verb : String
  use : Purpose := .harm
  reach : Float := 2
  below : Float := 1
  crowd : Nat := 1
  radius : Float := 0
  every : Float := 1
  cast : Float := 0
  price : Option (String × Float) := none
  effect : String := ""
  wide : Bool := false
  moment : Moment := .any
  spare : Float := 1e9
  deriving Repr, BEq, Inhabited

/-- A player. `defends` lets it stand before the enemy and use `taunt`, and the others stand behind it, `near` meters away. The player sees a warning after `react` seconds, and misses the part
`misses` of them. After a skill it waits a second for nothing with the chance `idles`. It uses the part `knows` of the chances to stop, to shield and to take over.
With `splits` the players of a side share the tasks: one stops a move or shields from it, another one takes the next, and each defender goes to another loose enemy. They tell each other which skills
are ready. If a move still goes on a second after somebody took it, or if that one does nothing, the next one helps. -/
structure Partner where
  name : String
  talents : List Talent
  defends : Bool := false
  near : Float := 2
  react : Float := 0.6
  misses : Float := 0.02
  idles : Float := 0.02
  knows : Float := 0.95
  hold : Float := 1
  splits : Bool := true
  view : Float := 40
  /-- Kinds of areas that hurt. -/
  fears : List String := []
  deriving Repr, Inhabited

/-- What a player remembers: when its hands are free, until when it casts, when each skill is ready, and which warnings it has taken at what time. -/
structure Hands where
  who : Id
  busy : Float := 0
  casts : Float := 0
  ready : List (String × Float) := []
  took : List (Nat × Purpose × Float) := []
  deriving Repr, Inhabited

/-- The same number from 0 to 1 for the same warning and player. -/
private def chanceFor (no i salt : Nat) : Float := ((Lab.scramble (.ofNat (no*1009 + i*31 + salt)) >>> 17).toNat % 1000).toFloat/1000

/-- Computer players for all things whose fact `mind` is the name of a partner. They know their friends in the same side, the enemies within `view` meters, and the public warnings. -/
def partners (list : List Partner) : Rule (List Hands) := .keep "partners" (fun _ => []) fun w s => Id.run do
  let mut out := #[]
  let mut next := []
  let mut dice := w.dice "partners"
  let warned := w.things.zipIdx.toList.flatMap fun (t,i) => if t.gone || t.facts.isEmpty then [] else omensOf i t
  let part (t : Thing) : Float := match t.meter? "health" with | some m => m.value/max 1e-9 m.most | none => 1
  let down (j : Id) : Bool := 0 < w.stat j "downed"
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty then continue
    let some p := (t.fact? "mind").bind fun n => list.find? (·.name == n) | continue
    let mut me := (s.find? (·.who == i)).getD {who := i}
    if down i || w.stat i "act" 1 ≤ 0 then next := {me with casts := 0} :: next; continue
    let foes := (w.near t.at_ p.view fun j u => j != i && !u.gone && 0 < u.level "health" && w.hostile i j)
    let friends := w.things.zipIdx.filter fun (u,_) => !u.gone && u.side == t.side && !u.parts.isEmpty && (u.meter? "health").isSome
    let seen := warned.filter fun z => w.hostile i z.from_ && z.starts + p.react ≤ w.time && p.misses ≤ chanceFor z.no i 1
    let known (no : Nat) : Bool := chanceFor no i 2 < p.knows
    -- Bad ground: how deep a place lies in all warnings and areas.
    let bad := w.areas.filter fun a => p.fears.contains a.kind
    let risk (q : Vec) : Float :=
      let n := seen.foldl (init := (0 : Float)) fun n z =>
        if z.sign == .carry && z.on == some i then friends.foldl (init := n) fun n (u,j) => if j == i then n else n + max 0 (z.radius + 0.4 - (u.at_ - q).length)
        else n + z.depth w (if z.on == some i then q else z.middle w) q
      bad.foldl (init := n) fun n a => let d := q - a.at_; n + max 0 (min (a.size.x/2 + 0.4 - d.x.abs) (a.size.y/2 + 0.4 - d.y.abs))
    let now := risk t.at_
    let speed := max 0.1 (w.stat i "walk" 5)
    let up := w.up t.at_
    let mut go : Option Vec := none
    if 0 < now then
      let mut best := (now,(none : Option Vec))
      for long in [0.3*speed,speed,2*speed] do
        for k in [0:12] do
          let v := World.level up ((Vec.heading (30*k.real + 15*(i%2).real)).scale long)
          let n := risk (t.at_ + v) + 0.01*long
          if n < best.1 then best := (n,some v)
      go := best.2
      -- Finish a cast if there is time for both.
      if w.time < me.casts && seen.all fun z => me.casts + z.depth w (z.middle w) t.at_/speed + 0.3 < z.ends then go := none
    -- Who of the group can use a skill of this kind now. All know it from each other.
    let crew (use : Purpose) (fit : Id → Talent → Bool) : List Id := friends.toList.filterMap fun (u,j) =>
      let free := j == i || !down j && 0 < w.stat j "act" 1
      let can := ((u.fact? "mind").bind fun n => list.find? (·.name == n)).any fun q => q.talents.any fun k =>
        k.use == use && fit j k && !((s.find? (·.who == j)).any fun x => (x.ready.lookup k.verb).any (w.time < ·))
      if free && can then some j else none
    let away (a b : Id) : Float := match w.thing? a,w.thing? b with | some a,some b => max 0 ((a.at_ - b.at_).length - a.reach - b.reach) | _,_ => 1e9
    -- The warnings of one kind that this player answers. Free hands come first. Who has done nothing with free hands for half a second has not seen the warning, and the next one takes it.
    let free (j : Id) (sec : Float) : Bool := (s.find? (·.who == j)).all fun x => x.busy + sec ≤ w.time && x.casts + sec ≤ w.time
    let duties (use : Purpose) (l : List Warned) (wide : Bool) (goal : Warned → Option Id) : List Warned :=
      if !p.splits then l else
      let open_ := l.filter fun z => !s.any fun x => x.took.any fun (no,u,at_) => no == z.no && u == use && w.time < at_ + 1
      let fits (j : Id) (z : Warned) (k : Talent) : Bool := k.wide == wide && match k.moment with
        | .warned names => names.contains z.name || k.spare ≤ w.time - (((s.find? (·.who == j)).bind (·.ready.lookup k.verb)).getD 0)
        | _ => true
      (open_.foldl (init := (([] : List Warned),([] : List Id))) fun (mine,busy) z =>
        let all := (crew use fun j k => fits j z k && (goal z).all fun g => away j g ≤ k.reach).filter (!busy.contains ·)
        let fresh := all.filter fun j => !(free j 0.5 && z.starts + p.react + 0.5 ≤ w.time)
        match (fresh.find? (free · 0)).orElse fun _ => fresh.head? with
        | some j => (if j == i then mine ++ [z] else mine,j :: busy)
        | none => (if all.contains i then mine ++ [z] else mine,busy)).1
    -- The enemy of this player: a loose one for a defender, a called one for the others, and then the weakest one.
    let target (j : Id) : Option Id := (w.thing? j).bind fun u => (u.ties.foldl (init := (none : Option (Float × Id))) fun b (k,a,x) =>
      if a == "hate" && 0 < x && b.all (·.1 < x) then some (x,k) else b).map (·.2)
    let guards (j : Id) : Bool := (w.thing? j).any fun u => ((u.fact? "mind").bind fun n => list.find? (·.name == n)).any (·.defends)
    let main (u : Thing) : Bool := (u.fact? "moves").isSome
    -- Each defender takes another loose enemy. The ones who can take over now come first.
    let loose := (foes.qsort fun a b => a.1 < b.1).toList.filterMap fun (j,_) => match target j with | some q => if guards q then none else some j | none => none
    let able := crew .taunt fun _ _ => true
    let posts := able.filter guards ++ (friends.toList.map (·.2)).filter fun j => !down j && guards j && !able.contains j
    let share : Option Id := if p.splits then (posts.idxOf? i).bind (loose[·]?) else none
    let mine (j : Id) : Bool := !p.splits || !p.defends || share == some j
    let mut prey : Option (Float × Id × Thing) := none
    for (j,_) in foes do
      let some u := w.thing? j | continue
      let n : Float := if p.defends then match target j with
          | none => 2
          | some k => if k == i then 3 else if guards k then 4 else if !mine j then 3.5 else if main u then 0 else 1
        else if main u then 1 else 0
      let score := n*1e9 + u.level "health"
      if prey.all (score < ·.1) then prey := some (score,j,u)
    if let (none,some (_,j,u)) := (go,prey) then
      if me.casts ≤ w.time then
        let d := World.level up (t.at_ - u.at_)
        let gap := d.length - t.reach - u.reach
        let front := Float.abs (let a := World.heading up d - World.heading up u.frame.ex; a - 360*((a + 180)/360).floor)
        if p.defends || target j == some i then
          if p.near < gap then go := some (-d)
        else if p.near < gap || gap < 0.4*p.near || front < 70 && main u && gap < 6 then
          -- Walk around the enemy and not through it.
          let here := World.heading up d
          let turn := let a := World.heading up u.frame.ex + 180 + ((i*79)%150).real - 75 - here; a - 360*((a + 180)/360).floor
          let v := (Vec.heading (here + max (-50) (min 50 turn))).scale (t.reach + u.reach + 0.8*p.near)
          let q := u.at_ + World.level up v
          let way := World.level up (q - t.at_)
          if risk q == 0 && risk (t.at_ + way.unit.scale (min way.length (0.4*speed))) == 0 then go := some way
    if let some v := go then
      if 0.1 < v.length then
        out := out.push (.order {who := i,verb := "go",aim := if now ≤ 0 then steer w i (t.at_ + v) (prey.map (·.2.1)) else v.unit})
        if w.time < me.casts then
          me := {me with casts := 0}
          out := out.push (.order {who := i,verb := "cancel"})
    let still := (go.all fun v => v.length ≤ 0.1)
    if w.time < me.busy || w.time < me.casts then next := me :: next; continue
    -- The healers of a group do not all help the same friend.
    let turn := friends.countP fun (u,j) => j < i && !down j && u.fact? "mind" == t.fact? "mind"
    let gap (j : Id) : Float := match w.thing? j with | some u => max 0 ((u.at_ - t.at_).length - t.reach - u.reach) | none => 1e9
    let mut done : Option (Talent × Option Id) := none
    let mut took : Option Nat := none
    for k in p.talents do
      if done.isSome then break
      if (me.ready.lookup k.verb).any (w.time < ·) || 0 < k.cast && !still || k.price.any (fun (m,x) => t.level m < x) then continue
      let free (j : Id) : Bool := k.effect == "" || w.stat j s!"has:{k.effect}" ≤ 0
      let late := k.spare ≤ w.time - (me.ready.lookup k.verb).getD 0
      -- The moment for a skill that the player saves.
      let apt (j : Option Id) (z : Option Warned := none) : Bool := late || match k.moment with
        | .any => true
        | .weak e => j.any fun j => 0 < w.stat j s!"has:{e}"
        | .rally e => 0 < w.stat i s!"has:{e}"
        | .low x => (j.bind w.thing?).any fun u => part u ≤ x
        | .warned names => match z with | some z => names.contains z.name | none => seen.any fun z => names.contains z.name
      match k.use with
      | .stop =>
        if let some z := (duties .stop (seen.filter (·.stops)) k.wide fun z => some z.from_).find? fun z => known z.no && gap z.from_ ≤ k.reach && apt (some z.from_) (some z) then
          done := some (k,some z.from_)
          took := some z.no
      | .taunt =>
        let strays (j : Id) : Bool := match target j with | some q => q != i && !guards q | none => false
        if let some (j,_) := foes.find? fun (j,_) => gap j ≤ k.reach && strays j && mine j && apt (some j) && known (w.time.floor.toUInt64.toNat) then done := some (k,some j)
      | .raise => if let some (_,j) := friends.find? fun (_,j) => j != i && down j && gap j ≤ k.reach then done := some (k,some j)
      | .shield =>
        if k.wide then if let some z := (duties .shield (seen.filter (·.sign == .all)) true fun _ => none).find? fun z => known z.no && apt none (some z) then
          done := some (k,none)
          took := some z.no
        else if let some z := (duties .shield (seen.filter (·.sign == .blow)) false (·.on)).find? fun z => known z.no && z.on.any fun j => gap j ≤ k.reach && free j && apt z.on (some z) then
          done := some (k,z.on)
          took := some z.no
      | .heal =>
        let low := ((friends.filter fun (u,j) => !down j && part u < k.below && free j && gap j ≤ k.reach && apt (some j)).map fun (u,j) => (part u,
          j)).qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 < b.2
        if k.wide then if min 3 ((friends.size + 1)/2) ≤ low.size then done := some (k,none)
        else if let some (x,j) := low[0]? then
          let other := (low[turn]?).filter fun (y,_) => y < x + 0.3
          done := some (k,some ((other.map (·.2)).getD j))
      | .harm => if let some (_,j,u) := prey then
          if gap j ≤ k.reach && free j && apt (some j) && (k.crowd ≤ 1 || k.crowd ≤ foes.countP fun (q,_) => (w.thing? q).any fun v => (v.at_ - u.at_).length ≤ k.radius) then done := some (k,some j)
    if let some (k,j) := done then
      let (idle,d) := odds dice p.idles
      dice := d
      let aim := ((j.bind w.thing?).map fun u => u.at_ - t.at_).getD {}
      out := out.push (.order {who := i,verb := k.verb,target := j,aim})
      me := {me with busy := w.time + k.cast + p.hold + if idle then 1 else 0,casts := if 0 < k.cast then w.time + k.cast else 0,ready := (k.verb,
        w.time + max k.every k.cast) :: me.ready.filter (·.1 != k.verb),took := match took with | some n => (n,k.use,w.time) :: me.took.take 7 | none => me.took}
    next := me :: next
  return (out,next)

end Gamelib.World.Rules.People
