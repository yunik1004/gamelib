import Gamelib.Space.Blockout.Crew.Bound

/-! The bound of a crew: what it proves, what it leaves open and what it does not know. The last part compares it with random plays and with the search in random rooms.
A state that a play reaches and the bound does not have is a mistake in the bound. -/
namespace GamelibTest.BlockoutCrewBound
open Gamelib Blockout Blockout.Crew

private def toy : Runner := {height := 1, speed := 5}
private def block (name : String) (x0 x1 z0 z1 : Float) : Solid := .box name ⟨(x0+x1)/2,0,(z0+z1)/2⟩ ⟨x1-x0,3,z1-z0⟩
/-- A side view from -3 to 20 meters with walls at both ends. The players start on the left. -/
private def level (count : Nat) (solids : List Solid) (goal : Float := 18) (high : Float := 0) : Crew := {
  level := {solids := (block "west" (-4) (-3) (-6) 14 :: block "east" 20 21 (-6) 14 :: solids).toArray, floor := -5}
  finish := ⟨⟨goal,0,high+1⟩,⟨3,3,2.2⟩⟩, side := true, firm := true
  mates := (["A","B","C"].take count).zipIdx.map fun (name,i) => {name, start := ⟨-1.5+0.9*i.toFloat,0,0⟩, body := toy}}
private def right : Act := {input := {move := ⟨1,0,0⟩}}
private def flat (count : Nat) (more : List Solid) : Crew := level count (block "ground" (-3) 20 (-1) 0 :: more)

/-! ## Heights. A jump lifts a toy 1.275 meters, and a friend adds the height of one meter. -/

/-- A ledge with a key on it. All players come back to the start. -/
private def ledge (count : Nat) (high : Float) : Crew :=
  {level count [block "ground" (-3) 10 (-1) 0,block "ledge" 10 20 (-1) high,{Solid.box "key" ⟨15,0,high+0.5⟩ ⟨0.5,0.5,1⟩ with kind := .item}] 0 with takes := ["key"]}
#guard [(1,1.2),(1,1.6),(2,2.2),(2,2.6)].all fun (n,h) => (ledge n h).bound == .open_
#guard [(1,2),(2,3),(3,4)].all fun (n,h) => (ledge n h).bound == .impossible
-- A friend in the air is no step. Two toys who jump at the same time do not get higher than from a friend who stands.
private def leap (count wait : Nat) : Float := Id.run do
  let c := {flat count [] with mates := (List.range count).map fun (i : Nat) => {name := s!"p{i}", start := ⟨0,0,i.toFloat⟩, body := toy}}
  let s := c.stage 4
  let mut x := s.begin_
  let mut top := 0
  for t in [0:70] do
    x := s.step x fun i => {input := {jump := t == 20 + (if i = 0 then 0 else wait) || (i = count-1 && t > 21 + wait && t % 2 = 0)}}
    top := max top (x.players.getD (count-1) default).at_.z
  return top
#guard (List.range 12).all fun w => leap 2 w < 2.3

/-! ## Gaps -/

private def gap (long : Float) : Crew := level 1 [block "ground" (-3) 4 (-3) 0,block "far" (4+long) 20 (-3) 0]
#guard (gap 3).bound == .open_ && (gap 7).bound == .impossible

/-! ## Doors with plates -/

private def door (x : Float) (pressed needs : List String := []) : Solid := {block "door" x (x+0.4) 0 9 with pressed, needs}
private def gate (count : Nat) (needs : List String := []) (more : List Solid := []) : Crew := level count ([block "ground" (-3) 4 (-1) 0,block "plate" 4 6 (-1) 0,
  block "floor" 6 20 (-1) 0,door 10 ["plate"] needs] ++ more)
private def key (x : Float) : Solid := {Solid.box "key" ⟨x,0,0.5⟩ ⟨0.5,0.5,1⟩ with kind := .item}
#guard (gate 1).bound == .impossible && (gate 2).bound == .open_
-- With a key behind the door two toys still pass, and a key in front of it is enough for one.
#guard (gate 1 ["key"] [key 13]).bound == .impossible && (gate 2 ["key"] [key 13]).bound == .open_ && (gate 1 ["key"] [key 8]).bound == .open_
-- A toy who stands in the doorway holds the door open for the next one. So two plates and three toys are enough, and two toys are not.
private def pair (count : Nat) : Crew := level count [block "ground" (-3) 3 (-1) 0,block "plate A" 3 4.4 (-1) 0,block "middle" 4.4 6 (-1) 0,block "plate B" 6 7.4 (-1) 0,
  block "floor" 7.4 20 (-1) 0,door 10 ["plate A","plate B"]]
#guard (pair 2).bound == .impossible && (pair 3).bound == .open_
-- A light crate can lie on the plate. A crate that nobody can move stays where it is.
private def crate (kilos : Float) : Solid := {Solid.box "crate" ⟨1.5,0,0.5⟩ ⟨1,1,1⟩ with drive := .free kilos 1000}
#guard (gate 1 [] [crate 80]).bound == .open_ && (gate 1 [] [crate 2000]).bound == .impossible

-- A toy who runs from a plate straight into the doorway next to it needs no friend.
#guard (level 1 [block "ground" (-3) 8 (-1) 0,block "plate" 8 9.8 (-1) 0,block "floor" 9.8 20 (-1) 0,door 10 ["plate"]]).bound == .open_
-- A heavy crate in the doorway keeps the door open after the first time.
#guard (gate 1 [] [{Solid.box "crate" ⟨10.2,0,0.5⟩ ⟨1.2,1,1⟩ with drive := .free 2000 1000}]).bound == .open_

/-! ## Presses. A toy crosses five meters in one second. A press falls and rises in each loop. -/

private def press (long loop : Float) (powers : List Power := []) (lift : Float := 1.5) : Crew :=
  let c := flat 1 [{block "press" 4 (4+long) 0 6 with drive := .path #[{},⟨0,0,lift⟩] loop, hurts := true}]
  {c with mates := c.mates.map fun m => {m with powers}}
#guard (press 1.5 4).bound == .open_ && (press 10 1).bound == .impossible
-- A power that ends when its owner walks away helps nobody who is alone. A power that lasts can help.
#guard (press 10 1 [{solid := "press", effect := .pin, reach := 6}]).bound == .impossible
#guard (press 10 1 [{solid := "press", effect := .pin, reach := 6, lasts := 3}]).bound == .open_
-- Under a press that rises higher than two toys, the rule for the pause does not hold.
#guard (press 10 1 [] 2.6).bound == .open_

/-! ## Three answers. `undecided` is never the same as `impossible`. -/

private def quest : Quest := {states := 200, spots := [.near "start" ⟨-0.5,0,0⟩ 2.3,.near "plate" ⟨5,0,0⟩ 0.6]}
#guard ((gate 1).verdict quest) matches .impossible
#guard match (gate 1 ["key"] [key 8]).verdict quest with | .possible legs => !legs.isEmpty | _ => false
-- The bound allows a way for two toys, but a search with one state finds none.
#guard ((gate 2).verdict {quest with states := 1, nodes := 1}) matches .undecided none
-- The bound has no rule for a turned solid.
private def tilted : Crew := flat 1 [{block "ramp" 5 8 0 1 with turns := [(⟨0,1,0⟩,20)]}]
#guard (tilted.bound matches .unknown _) && !((tilted.verdict {quest with states := 1, nodes := 1}) matches .impossible)
-- A limit on the number of places gives no proof.
#guard ((gate 2).chart (most := 1)) matches .error _

example {c : Crew} {q : Quest} (h : c.verdict q = .impossible) :
    ∃ m, c.chart = .ok m ∧ ∀ p, (m.map.system m.start).Reachable p → m.won p = false := bound_impossible (verdict_impossible h)

/-! ## Random rooms -/

private abbrev Dice := StateM UInt64
private def roll (n : Nat) : Dice Nat := do
  let s := draw (← get)
  set s
  return (s >>> 33).toNat % n
private def toss (n of_ : Nat) : Dice Bool := do return (← roll of_) < n
private def pick {A : Type} [Inhabited A] (l : List A) : Dice A := do return l.getD (← roll l.length) default
private def slab (name : String) (x0 x1 y0 y1 z0 z1 : Float) : Solid := .box name ⟨(x0+x1)/2,(y0+y1)/2,(z0+z1)/2⟩ ⟨x1-x0,y1-y0,z1-z0⟩
private def f (n : Nat) : Float := n.toFloat

/-- A random side view room of tiles. Each tile is ground at a height, a pit, a plate, a step, a shelf or a crate. -/
private def room (side : Bool) : Dice Crew := do
  let w : Float := if side then 1.5 else 2.5
  let tall ← pick [1,1.6]
  let count := 1 + (← roll 3)
  let mut x : Float := 3
  let mut out : List Solid := []
  let mut plates := 0
  let mut base : Float := 0
  let start := slab "start" (-3) 3 (-w) w (-3) 0
  let mut powers : List Power := []
  let mut hidden : List String := []
  let tiles := 3 + (← roll 4)
  -- Some rooms have mostly bridges and presses.
  let magic ← toss 1 3
  let doorAt ← roll tiles
  let keyAt ← roll tiles
  for i in List.range tiles do
    let long := (← pick [1.5,2,3,4]) + (if ← toss 1 4 then 0.3 else 0)
    let n := s!"{i}"
    let kind ← if magic then pick [0,0,6,7] else roll 10
    if kind = 0 && i + 1 < tiles then
      -- A gap, sometimes with a bridge for a power
      let gap ← pick [2,3,3.6,4,4.5,5,6]
      if magic || (← toss 1 3) then
        out := slab s!"bridge{n}" x (x+gap) (-w) w (base-0.4) base :: out
        hidden := s!"bridge{n}" :: hidden
        powers := {solid := s!"bridge{n}", effect := .show_, reach := 4, lasts := ← pick [0,0,1.5], walks := ← toss 1 6} :: powers
      x := x+gap
    else
      if kind = 1 then base := max 0 (base + (← pick [-1.5,-0.5,0.5,1,1.4,1.7,2,2.3,2.6]))
      let name := if kind = 2 || kind = 3 then s!"plate{plates}" else s!"ground{n}"
      if kind = 2 || kind = 3 then plates := plates+1
      out := slab name x (x+long) (-w) w (-3) base :: out
      let up := base + (← pick [1,1.5,1.8,2,2.2,2.6,3,3.3])
      if kind = 4 then out := {slab s!"shelf{n}" (x+0.2) (x+long-0.2) (-w) (if side then w else 0) (up-0.4) up with kind := if ← toss 1 2 then .cloud else .block} :: out
      if kind = 5 then
        let size ← pick [0.8,1,1.2]
        out := {Solid.box s!"crate{n}" ⟨x+long/2,0,base+size/2⟩ ⟨size,size,size⟩ with drive := .free (← pick [30,80,150,300,2000]) 1000} :: out
      if kind = 6 && 2.5 < long then
        out := {slab s!"press{n}" (x+0.3) (x+long-0.3) (-w) w base (base+9) with drive := .path #[{},⟨0,0,← pick [1.8,2.2,2.6]⟩] (← pick [1,1.5,2,3]), hurts := true} :: out
        if magic || (← toss 1 2) then powers := {solid := s!"press{n}", effect := .pin, reach := 4, lasts := ← pick [0,1]} :: powers
      if i = doorAt then
        let needs := if ← toss 1 2 then ["key"] else []
        let pressed := (List.range 3).map (s!"plate{·}")
        out := {slab "door" (x+long/2-0.2) (x+long/2+0.2) (-w) w base (base+9) with needs, pressed} :: out
        if ← toss 1 6 then powers := {solid := "door", effect := .hide, reach := 3, lasts := ← pick [0,0,1]} :: powers
      if i = keyAt then
        let lift ← pick [0,0,1,1.8,2.2,2.6]
        out := {Solid.box "key" ⟨x+long*0.7,0,base+0.5+lift⟩ ⟨0.5,0.5,0.5⟩ with kind := .item} :: out
      x := x+long
  let names := out.map (·.name)
  -- The door can name plates that the room does not have.
  let solids := out.map fun s => {s with needs := s.needs.filter names.contains,pressed := s.pressed.filter names.contains}
  let walls := [slab "west" (-4) (-3) (-w-1) (w+1) (-6) 12,slab "east" x (x+1) (-w-1) (w+1) (-6) 12] ++
    if side then [] else [slab "north" (-4) (x+1) w (w+1) (-6) 12,slab "south" (-4) (x+1) (-w-1) (-w) (-6) 12]
  let mut mates : List Mate := []
  for i in List.range count do
    mates := mates ++ [{name := s!"p{i}", start := ⟨f i*0.9-1.5,0,0⟩, body := {height := tall, speed := 5}, powers := ← powers.filterM fun _ => toss 2 3}]
  return {level := {solids := (start :: walls ++ solids).toArray, floor := -5}, mates, finish := ⟨⟨x-1,0,base+1⟩,⟨2.4,2*w,2.4⟩⟩
          takes := if names.contains "key" && (← toss 1 2) then ["key"] else [], hidden, side, firm := ← toss 1 2}

/-- What a random player wants. -/
private structure Wish where
  at_ : Nat := 0
  friend : Bool := false
  until_ : Nat := 0
  hop : Nat := 0
  /-- Use a power never, always, in the air, or in the first half of each beat of this length. -/
  beat : Nat := 0
  stay : Bool := false
  deriving Inhabited

/-- What happened in a run: somebody stood on a friend, a crate moved, and somebody passed a door that had no key. -/
private def events (s : Stage) (first x : State) : Bool × Bool × Bool :=
  let l := x.players.toList.zipIdx
  let solids := s.crew.level.solids.toList.zipIdx
  (l.any fun (p,i) => p.ground.isSome && l.any fun (q,j) => i != j && q.ground.isSome && (q.at_.z + (s.body j).height - p.at_.z).abs < 0.05 && (q.at_-p.at_).flat.length < 0.5,
   solids.any fun (d,k) => (d.drive matches .free ..) && 0.3 < ((s.place x k).at_ - (s.place first k).at_).length,
   solids.any fun (d,k) => !d.pressed.isEmpty && x.world.open_.contains k && !x.world.removed.contains k && l.any fun (p,_) => (p.at_.x - d.at_.x).abs < 0.5)
/-- Play with random wishes. Each player walks to a solid or a friend, waits there or uses a power. -/
private def play (c : Crew) (m : Bound.Chart) (r : Bound.Chart.Reach) (seconds : Float) (seed : Nat) : Option Nat × Nat × Nat × Bool × Bool × Bool := Id.run do
  let s := c.stage seconds
  let steps := s.beats.size
  let mut x := s.begin_
  let mut n : UInt64 := .ofNat (seed*7919+13)
  let mut wishes : Array Wish := (c.mates.map fun _ => ({} : Wish)).toArray
  let mut ev := (false,false,false)
  let begin_ := x
  let mut views : Std.HashSet (List (List Nat)) := ∅
  let all := c.level.solids
  for t in [0:steps] do
    let mut acts : Array Act := #[]
    for i in [0:x.players.size] do
      let p := x.players.getD i default
      let mut w := wishes.getD i default
      if w.until_ ≤ t then
        let (a,n1) := (roll all.size).run n
        let (b,n2) := (roll 100).run n1
        let (d,n3) := (roll 60).run n2
        n := n3
        w := {at_ := if b < 25 then a % x.players.size else a,friend := b < 25,until_ := t + 10 + 2*d,hop := if b % 3 = 0 then 0 else 4 + b % 30,beat := (b % 5 - 1)*(1 + d % 9),stay := b % 7 = 0}
        wishes := wishes.set! i w
      let goal : Vec := if w.friend then (x.players.getD (w.at_ % x.players.size) default).at_ else s.place x w.at_ |>.at_
      let to := (goal - p.at_).flat
      let to := if c.side then {to with y := 0} else to
      -- Somebody who wants to stand on a friend keeps the speed while the friend is higher.
      let move : Vec := if w.stay || to.length < 0.05 then {} else to.unit.scale (min 1 (to.length*2))
      let blocked := p.velocity.flat.length < 0.5 && 0.6 < to.length
      let jump := p.ground.isSome && !w.stay && (blocked && 0 < w.hop || (0 < w.hop && t % w.hop = 0) || (w.friend && to.length < 1.4 && t % 7 = 0))
      acts := acts.push {input := {move,jump},use := 0 < w.beat && (if w.beat = 1 then p.ground.isNone else w.beat % 3 = 0 || t % w.beat < (w.beat+1)/2)}
    let y := s.step x (acts.getD · {})
    if s.fallen y || x.hits < y.hits then
      return (none,t,views.size,ev)
    x := y
    views := views.insert (x.players.toList.map fun p => m.under p.at_)
    let e := events s begin_ x
    ev := (ev.1 || e.1,ev.2.1 || e.2.1,ev.2.2 || e.2.2)
    if t % 4 = 0 && !m.allows r s x then return (some t,t,views.size,ev)
  return (none,steps,views.size,ev)

/-- The search also visits only states of the bound. -/
private def searched (c : Crew) (m : Bound.Chart) (r : Bound.Chart.Reach) : Bool × Nat :=
  let spots := c.level.solids.toList.filterMap fun s => if s.name == "west" || s.name == "east" || s.kind != .block || s.hurts then none else
    some (Spot.near s.name {s.at_ with z := s.at_.z + s.shape.reach} 1 6)
  let q : Quest := {spots, states := 25, nodes := 8, depth := 3, seconds := 60}
  let s := c.stage q.seconds
  let a := s.explore q
  (a.nodes.all fun n => m.allows r s n.state,a.nodes.size)

private structure Sum where
  bad : List (Nat × Nat) := []
  rooms : Nat := 0
  shut : Nat := 0
  stack : Nat := 0
  push : Nat := 0
  held : Nat := 0
  nodes : Nat := 0
  deriving Repr
/-- Compare some rooms. `weak` changes the crew that the bound sees. The seeds of the players are 1000 times the seed of the room, plus the number of the run. -/
private def compare (from_ count runs : Nat) (side : Bool) (weak : Crew → Crew := id) : Sum := Id.run do
  let mut out : Sum := {}
  for seed in List.range' from_ count do
    let c := ((room side).run (.ofNat (seed*104729+7))).1
    if let .ok m := (weak c).chart then
      let r := m.reach 5000
      if r.complete then
        let tasks := (List.range runs).map fun k => Task.spawn fun _ => play c m r 30 (seed*1000+k)
        let (fine,nodes) := searched c m r
        out := {out with rooms := out.rooms+1,shut := out.shut + (if (weak c).bound == .impossible then 1 else 0),nodes := out.nodes+nodes, bad := if fine then out.bad else (seed,1000) :: out.bad}
        for (t,k) in tasks.zipIdx do
          let (o,_,_,a,b,d) := t.get
          out := {out with bad := if o.isSome then (seed,k) :: out.bad else out.bad,stack := out.stack+a.toNat,push := out.push+b.toNat,held := out.held+d.toNat}
  return out

/-- The comparison found no state outside the bound, and it saw enough of what the bound must cover. -/
private def Sum.fine (s : Sum) (rooms stack push held : Nat) : Bool :=
  s.bad.isEmpty && rooms ≤ s.rooms && stack ≤ s.stack && push ≤ s.push && held ≤ s.held && 8 ≤ s.shut && 20 ≤ s.nodes
#guard (compare 0 40 4 true).fine 25 25 10 5
#guard (compare 0 30 4 false).fine 18 15 8 5
-- The comparison can fail. It finds the mistake in a bound for a weaker jump and in a bound whose plates never open a door.
#guard (compare 7 1 4 true fun c => {c with mates := c.mates.map fun m => {m with body := {m.body with jump := 3}}}).bad != []
#guard (compare 4 1 4 true fun c => {c with level := {c.level with solids := c.level.solids.map fun s => {s with pressed := if s.pressed.isEmpty then [] else ["west"]}}}).bad != []

/-! ## Plays at the limits. Random players rarely run at full speed to an edge or push together, so these rooms have a script. -/

/-- A gap that needs almost the full run. The gap is up to 3.9 meters long, and a test player reaches four meters. -/
private def stretch (seed : Nat) : Crew × Float := (·.1) <| StateT.run (s := UInt64.ofNat (seed*7907+3)) do
  let edge := 2 + 0.25*f (← roll 9)
  let long := 3.3 + 0.1*f (← roll 7)
  let tall ← pick [1,1.6]
  let c := level 1 [block "ground" (-3) edge (-3) 0,block "far" (edge+long) 20 (-3) 0]
  return ({c with mates := c.mates.map fun m => {m with body := {m.body with height := tall}}},edge)
/-- A door with two plates and a crate for one of them. Two toys can push the crate and one cannot. Without the crate two toys never get through, because
both must stand on plates. -/
private def haul (seed : Nat) : Crew := (·.1) <| StateT.run (s := UInt64.ofNat (seed*7919+5)) do
  let limit := (flat 2 []).pushLimit ["A","B"]
  let part := 0.6 + 0.05*f (← roll 7)
  let size ← pick [0.8,0.9,1]
  let plate := 3.5 + 0.25*f (← roll 5)
  let at_ := 1 + 0.25*f (← roll 5)
  return level 2 [block "plate A" (-3) (-2.2) (-1) 0,block "ground" (-2.2) plate (-1) 0,block "plate B" plate (plate+2) (-1) 0,block "floor" (plate+2) 20 (-1) 0,
    door (plate+4) ["plate A","plate B"],{Solid.box "crate" ⟨at_,0,size/2⟩ ⟨size,size,size⟩ with drive := .free (limit*part) 1000}]
/-- Whether a script leaves the bound of the changed crew. `none` tells that the bound has no complete answer. -/
private def leaves (c : Crew) (weak : Crew → Crew) (seconds : Float) (act : State → Nat → Act) : Option Bool := do
  let m ← (weak c).chart.toOption
  let r := m.reach 20000
  guard r.complete
  let s := c.stage seconds
  return Id.run do
    let mut x := s.begin_
    for _ in [0:s.beats.size] do
      x := s.step x (act x)
      if s.fallen x then return false
      if !m.allows r s x then return true
    return false
/-- The player runs and jumps at four places close to the edge. -/
private def leapt (weak : Crew → Crew) (seed : Nat) : List (Option Bool) :=
  let (c,edge) := stretch seed
  [-0.2,-0.12,-0.04,0.04].map fun late => leaves c weak 3 fun x i =>
    let p := x.players.getD i default
    {input := {move := ⟨1,0,0⟩, jump := p.ground.isSome && edge + late ≤ p.at_.x}}
/-- Both toys push the crate onto its plate. Then the first one stands on the other plate, and the second one jumps over the crate and goes through the door. -/
private def hauled (weak : Crew → Crew) (seed : Nat) : List (Option Bool) :=
  let c := haul seed
  let s := c.stage 1
  let place (n : String) : Nat := (c.level.index? n).getD 0
  let plate := (c.level.solids.getD (place "plate B") default).at_.x
  [leaves c weak 12 fun x i =>
    let p := x.players.getD i default
    if (s.place x (place "crate")).at_.x < plate - 0.8 then right else
    if i = 0 then {input := {move := if p.at_.x < -2.5 then {} else ⟨-1,0,0⟩}} else
    -- Wait in front of the door until it is open.
    {input := {move := if p.at_.x < plate + 2 || x.world.open_.contains (place "door") then ⟨1,0,0⟩ else {}, jump := p.at_.x < plate + 1 && p.velocity.x < 1}}]
/-- A set of six rooms finds a mistake. -/
private def finds (plays : (Crew → Crew) → Nat → List (Option Bool)) (weak : Crew → Crew) (set_ : Nat) : Bool :=
  (List.range' (6*set_) 6).any fun seed => (plays weak seed).contains (some true)
/-- Each room of a set has a complete bound, and no play leaves it. -/
private def clean (plays : (Crew → Crew) → Nat → List (Option Bool)) (set_ : Nat) : Bool :=
  (List.range' (6*set_) 6).all fun seed => (plays id seed).all (· == some false)
private def slower (speed : Float) (c : Crew) : Crew := {c with mates := c.mates.map fun m => {m with body := {m.body with speed}}}
private def fixed (c : Crew) : Crew := {c with level := {c.level with solids := c.level.solids.map fun s => match s.drive with
  | .free _ e => {s with drive := .free 2000 e}
  | _ => s}}

#guard (List.range 3).all (clean leapt) && (List.range 3).all (clean hauled)
-- Each set finds a bound for a run that is 40 percent slower, and a bound that takes the crate as fixed.
#guard (List.range 10).all (finds leapt (slower 3)) && (List.range 10).all (finds hauled fixed)
-- The bound allows more than the engine, so these plays do not find a run that is only 20 percent slower.
#guard !(finds leapt (slower 4) 0)

end GamelibTest.BlockoutCrewBound
