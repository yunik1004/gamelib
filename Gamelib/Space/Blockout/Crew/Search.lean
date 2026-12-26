import Gamelib.Core.Spawn
import Gamelib.Space.Blockout.Crew

/-! Search for the walks of a crew between named places. Each walk runs through the physics of the level. -/

namespace Gamelib.Blockout.Crew

/-- A place that a walk can end at. The feet of each walker must be in `zone` and stand there. With `solid` the walk ends when this
solid is in the zone, for example a crate that several players push onto a plate. With `item` the place counts only until this solid is
gone, for example a key. Give a place around the start too, so the search does not tell the start places of equal players apart. -/
structure Spot where
  name : String
  zone : Zone
  solid : String := ""
  item : String := ""
  deriving Repr, BEq, Inhabited

/-- A place around a point of the ground, up to `near` meters to each side and `high` meters above it. -/
def Spot.near (name : String) (at_ : Vec) (near : Float := 0.5) (high : Float := 0.6) (solid item : String := "") : Spot :=
  {name, zone := ⟨at_ + ⟨0,0,high/2 - 0.1⟩,⟨2*near,2*near,high + 0.2⟩⟩, solid, item}

/-- The places and the limits of a search. `finish` is always a place too. In a walk one player moves, or a group of `groups` with the same input.
Everybody else keeps still or keeps using a power. A decision holds for `hold` steps. A walk explores at most `states` states.

Two states of a walk count as the same if all players are in the same cells of `cell` meters and all loose solids in the same quarters of a cell.
A small cell makes the search slow. A player can start to use a power after a wait of each time in `waits`, in steps. Take several times for a
power that stops a moving solid. `nodes` and `depth` limit the search over the orders of walks. -/
structure Quest where
  spots : List Spot
  groups : List (List String) := []
  hold : Nat := 8
  states : Nat := 1500
  cell : Float := 1
  waits : List Nat := [0]
  nodes : Nat := 300
  depth : Nat := 24
  /-- Directions of the walks in degrees. A side view uses only 0 and 180. -/
  angles : List Float := [0,45,90,135,180,225,270,315]
  /-- Seconds of play that one run can last. -/
  seconds : Float := 90
  deriving Repr, Inhabited

/-- A mistake in the data of a search.
* `unknown` is a name of a solid, an item or a player that the level does not have.
* `shared` names two places of players that overlap. In the common part only the first one counts, so the search can lose a walk to the second one.
  A place inside a later place of the list is no mistake, for example the back of the finish.
* `limits` tells that a limit or a list is zero or empty. -/
inductive Quest.Issue where
  | unknown (name : String)
  | shared (first second : String)
  | limits
  deriving Repr, BEq, Inhabited

/-- Whether two places share a volume. -/
def Spot.meets (a b : Spot) : Bool :=
  let d := a.zone.at_ - b.zone.at_
  let s := a.zone.size + b.zone.size
  2*d.x.abs < s.x && 2*d.y.abs < s.y && 2*d.z.abs < s.z

private def Spot.within (a b : Spot) : Bool :=
  let d := a.zone.at_ - b.zone.at_
  let s := b.zone.size - a.zone.size
  2*d.x.abs ≤ s.x && 2*d.y.abs ≤ s.y && 2*d.z.abs ≤ s.z

/-- The mistakes in the data of a search. Read them before you believe that a search finds no way. -/
def Quest.issues (q : Quest) (c : Crew) : List Quest.Issue :=
  let known (n : String) := n == "" || (c.level.index? n).isSome
  let own : List Spot := (q.spots ++ [({name := "finish",zone := c.finish} : Spot)]).filter (·.solid == "")
  ((q.spots.flatMap fun p => [p.solid,p.item]).filter (!known ·) ++
    q.groups.flatten.filter fun n => !c.mates.any (·.name == n)).eraseDups.map .unknown ++
  own.zipIdx.flatMap (fun (a,i) => (own.drop (i+1)).filterMap fun b => if a.meets b && !a.within b then some (.shared a.name b.name) else none) ++
  if q.hold = 0 || q.states = 0 || q.nodes = 0 || q.depth = 0 || q.waits.isEmpty || !(0 < q.cell) || !(0 < q.seconds) then [.limits] else []

/-- The same search without the groups that need a missing player. -/
def Quest.over (q : Quest) (c : Crew) : Quest := {q with groups := q.groups.filter (·.all fun n => c.mates.any (·.name == n))}

/-- One order of a plan.
* `go` lets the named players walk to a place together. The other players keep still.
* `use` lets a player hold the button of the powers from now on, after a wait in steps.
* `free` ends the use. A walk ends it too, unless the power has `walks`. -/
inductive Order where
  | go (who : List String) (spot : String)
  | use (who : String) (wait : Nat := 0)
  | free (who : String)
  deriving Repr, BEq, Inhabited

/-- The inputs of some players from the step `from_` on. All of them get the same input. `after` is their input until their next leg. -/
structure Leg where
  who : List Nat
  order : Order
  from_ : Nat
  holds : List (Act × Nat)
  after : Act := {}
  deriving Repr, Inhabited

def Leg.steps (l : Leg) : Nat := l.holds.foldl (fun n h => n + h.2) 0

/-- A state at rest between two walks. `legs` holds the latest leg first. -/
structure Node where
  state : State
  using_ : List Nat := []
  legs : List Leg := []
  deriving Inhabited

private def whole (x : Float) : Int := x.round.toInt64.toInt
private def cellOf (cell : Float) (p : Vec) (out : Array Int) : Array Int :=
  ((out.push (whole (p.x/cell))).push (whole (p.y/cell))).push (whole (p.z/cell))

/-- The orders that lead to a node. -/
def Node.orders (n : Node) : List Order := (n.legs.map (·.order)).reverse

/-- One piece of work of the search. -/
private inductive Job where
  | walk (who : List Nat)
  | press (who : Nat) (on : Bool) (wait : Nat)
  deriving Inhabited

namespace Stage
variable (s : Stage)

private def solids (x : State) (cell : Float) (out : Array Int) : Array Int :=
  let out := s.loose.foldl (fun out k => if x.world.removed.contains k then out else cellOf cell (s.place x k).at_ out) out
  let gone := (x.world.removed ++ x.world.open_).eraseDups.mergeSort (· ≤ ·)
  gone.foldl (fun (out : Array Int) (k : Nat) => out.push k) (out.push (-7))

/-- States with equal keys count as the same in a walk. -/
private def walkKey (x : State) (who : List Nat) (cell : Float) : Array Int := Id.run do
  -- A heavy solid starts slowly, so small movements and its speed count.
  let mut out := s.solids x (cell/4) #[]
  for k in s.loose do
    if let some b := (x.world.bodies[k]?).join then out := cellOf 0.5 b.velocity out
  for h : i in [0:x.players.size] do
    let p := x.players[i]
    if who.contains i then
      out := cellOf cell p.at_ out
      -- A player on the ground soon stops, so only the speed in the air counts.
      out := if p.ground.isSome then out.push 99 else ((out.push (whole (p.velocity.x/4))).push (whole (p.velocity.y/4))).push (whole (p.velocity.z/5))
    else out := cellOf cell p.at_ out
  -- The places of moving solids now and half a second later replace the time. Only solids within three meters of a walker count.
  let late := {x with world := {x.world with steps := x.world.steps + parts (0.5/s.crew.level.tick)}}
  for k in s.guided do
    let near := who.any fun i => ((s.crew.level.solids.getD k default).shape.gap ((s.place x k).toLocal (x.players.getD i default).at_)).1 < 3
    if near && !x.world.removed.contains k && !x.away.contains k then
      out := cellOf cell (s.place x k).at_ out
      out := cellOf cell (s.place late k).at_ out
  return out

/-- What makes a player different from others between two walks: the first player with the same body and the same powers, the use of a power and the
place. All positions in one spot count as the same place. -/
private def lotOf (places : Array (Spot × Option Nat)) (n : Node) (cell : Float) (i : Nat) : List Int :=
  let mates := s.crew.mates.toArray
  let m := mates.getD i default
  let kind := (mates.findIdx? fun o => o.body == m.body && o.powers == m.powers && o.statue == m.statue).getD i
  let p := (n.state.players.getD i default).at_
  let on : Int := if n.using_.contains i then 1 else 0
  kind :: on :: match places.findIdx? fun q => q.1.solid == "" && q.1.zone.holds p with
    | some k => [(k : Int)]
    | none => (cellOf cell p #[]).toList

/-- States with equal keys count as the same between the walks. The time of moving solids does not count, because a walk can wait for them. Two
players with the same lot can change places. -/
private def nodeKey (places : Array (Spot × Option Nat)) (n : Node) (cell : Float) : Array Int := Id.run do
  let x := n.state
  let mut out := s.solids x cell #[]
  for l in ((List.range x.players.size).map (s.lotOf places n cell)).mergeSort fun a b => !decide (b < a) do out := l.foldl (·.push ·) (out.push (-8))
  for (k,e,_) in x.live do
    if e == .pin then out := cellOf cell (s.place x k).at_ (out.push k)
  return out

/-- All places of the search with the numbers of their solids. A place with an unknown solid is never reached. -/
def spots (q : Quest) : Array (Spot × Option Nat) :=
  let finish : Spot := {name := "finish",zone := s.crew.finish}
  ((q.spots ++ [finish]).map fun p => (p,s.crew.level.index? p.solid)).toArray

private def reached (x : State) (who : List Nat) (spot : Spot × Option Nat) : Bool :=
  if spot.1.solid == "" then who.all fun i => (x.players[i]?).any fun p => p.ground.isSome && spot.1.zone.holds p.at_
  else spot.2.any fun k => !x.world.removed.contains k && spot.1.zone.holds (s.place x k).at_

/-- The item of the place is still in the level. -/
private def counts (x : State) (spot : Spot) : Bool :=
  spot.item == "" || (s.crew.level.index? spot.item).any fun k => !x.world.removed.contains k

/-- The input of a player who has no part in a walk. -/
private def rest (using_ : List Nat) (i : Nat) : Act := {use := using_.contains i}

/-- The powers of a player let the player walk while using them. -/
private def walks (i : Nat) : Bool := ((s.powers[i]?).getD #[]).any (·.2.walks)

/-- All places that some players reach together with one walk, each with the first state at rest that the search finds there. `only` stops the walk
at one place. The second result tells that the walk was cut by a limit. -/
def flood (q : Quest) (n : Node) (who : List Nat) (only : Option String := none) : Array (String × Node) × Bool := Id.run do
  let spots := s.spots q
  let using_ := n.using_.filter fun i => !who.contains i || s.walks i
  let base := rest using_
  let act (i : Input) (k : Nat) : Act := if who.contains k then {input := i,use := (base k).use} else base k
  let names := who.filterMap fun i => (s.crew.mates[i]?).map (·.name)
  let turns : List Input := (if s.crew.side then [0,180] else q.angles).map fun a => {move := Frame.spin Vec.up a ⟨1,0,0⟩}
  let turns := if s.crew.side then turns.map fun i => {i with move := {i.move with y := 0}} else turns
  let mut out : Array (String × Node) := #[]
  -- A walk that ends where it begins is no walk.
  let mut open_ := (spots.toList.filter fun p => !s.reached n.state who p && s.counts n.state p.1 && only.all (· == p.1.name))
  let mut seen : Std.HashSet (Array Int) := .ofList [s.walkKey n.state who q.cell]
  -- The states to go on with. The number is the guess of the whole length of the walk, and the least one goes first.
  let lead := who.headD 0
  let far (x : State) (open_ : List (Spot × Option Nat)) : Float :=
    let p := (x.players.getD lead default).at_
    let long := max 0.1 ((s.body lead).speed*q.hold.toFloat*s.crew.level.tick)
    open_.foldl (fun m o => min m ((o.1.zone.at_ - p).flat.length/long)) 1e6
  let mut queue : Array (Float × Nat × State × List (Act × Nat)) := #[(0,0,n.state,[])]
  -- Straight walks to each place go first. They jump when something is in the way. A push of a heavy solid needs one input for a long time.
  -- The number counts the holds without a change. Such a walk ends after five of them, or after more than twice the time of the direct way.
  let mut straight : List (State × List (Act × Nat) × Input × Option Vec × Nat) :=
    (open_.map fun p => (n.state,[],{},some p.1.zone.at_,0)) ++ if s.loose.isEmpty then [] else turns.map fun input => (n.state,[],input,none,0)
  let mut i := 0
  let mut cut := false
  while !straight.isEmpty || !queue.isEmpty do
    if open_.isEmpty then break
    if q.states ≤ i then
      cut := true
      break
    let run := straight.head?
    let mut next : Float × Nat × State × List (Act × Nat) := default
    if let some (x,path,_) := run then
      next := (0,path.length,x,path)
      straight := straight.drop 1
    else
      let best := (List.range queue.size).foldl (fun b k => if (queue.getD k default).1 < (queue.getD b default).1 then k else b) 0
      next := queue.getD best default
      queue := (queue.set! best (queue.getD (queue.size-1) default)).pop
      i := i+1
    let (_,deep,x,path) := next
    if s.beats.size ≤ x.world.steps + 2*q.hold then
      cut := true
      continue
    let hops := who.any fun k => (x.players[k]?).any fun p => p.ground.isSome || p.floats || 0 < p.flight
    let inputs : List Input := match run with
      | some (_,_,input,none,_) => [input]
      | some (_,_,_,some aim,_) =>
        let p := x.players.getD lead default
        let to := (aim - p.at_).flat
        let to := if s.crew.side then {to with y := 0} else to
        let move := if to.length < 1e-6 then {} else to.unit
        [{move,jump := hops && 1 < deep && p.velocity.flat.length < 0.5}]
      | none => ({} : Input) :: turns ++ (if hops then ({jump := true} : Input) :: turns.map ({· with jump := true}) else [])
    for input in inputs do
      let mut y := x
      let mut lost := false
      let mut used := 0
      for _ in [0:q.hold] do
        y := s.step y (act input)
        used := used+1
        lost := s.fallen y || x.hits < y.hits
        if lost then break
        if open_.any (s.reached y who ·) then
          -- Stop and test that everybody still stands there.
          let mut z := y
          for _ in [0:q.hold] do z := s.step z (act {})
          if s.fallen z || y.hits < z.hits then continue
          let (hit,left) := open_.partition (s.reached z who ·)
          open_ := left
          for p in hit do
            let holds := ((act {} lead,q.hold) :: (act input lead,used) :: path).reverse
            out := out.push (p.1.name,⟨z,using_,{who,order := .go names p.1.name,from_ := n.state.world.steps,holds,after := act {} lead} :: n.legs⟩)
      if lost then continue
      let key := s.walkKey y who q.cell
      let path := (act input lead,q.hold) :: path
      if let some (_,_,_,aim,same) := run then
        let same := if key == s.walkKey x who q.cell then same+1 else 0
        let most := match aim with
          | some aim => let l := open_.filter (·.1.zone.at_ == aim); if l.isEmpty then 0 else 10 + 2*far n.state l
          | none => 60
        if same < 5 && deep.toFloat < most then straight := (y,path,input,aim,same) :: straight
      if seen.contains key then continue
      seen := seen.insert key
      queue := queue.push (deep.toFloat + 1 + far y open_,deep+1,y,path)
  return (out,cut)

/-- A player starts or ends the use of a power after a wait. The result is `none` if no solid is within reach. -/
def press (n : Node) (i : Nat) (on : Bool) (wait : Nat := 0) (hold : Nat := 8) : Option Node := Id.run do
  let using_ := if on then i :: n.using_.filter (· != i) else n.using_.filter (· != i)
  if s.beats.size ≤ n.state.world.steps + wait + hold then return none
  let mut x := n.state
  for _ in [0:wait] do x := s.step x (rest n.using_)
  if on && (s.target? x i).isNone then return none
  for _ in [0:hold] do x := s.step x (rest using_)
  if s.fallen x || n.state.hits < x.hits then return none
  let name := ((s.crew.mates[i]?).map (·.name)).getD ""
  let leg : Leg := {who := [i],order := if on then .use name wait else .free name,from_ := n.state.world.steps
                    holds := (if wait = 0 then [] else [(rest n.using_ i,wait)]) ++ [(rest using_ i,hold)],after := rest using_ i}
  return some ⟨x,using_,leg :: n.legs⟩

/-- Carry out one order. A walk explores until it finds its place. -/
def obey (q : Quest) (n : Node) (o : Order) : Option Node :=
  let index (n : String) := s.crew.mates.findIdx? (·.name == n)
  match o with
  | .go who spot =>
    let ids := who.filterMap index
    if ids.length < who.length || ids.isEmpty then none else ((s.flood q n ids (some spot)).1[0]?).map (·.2)
  | .use who wait => (index who).bind fun i => s.press n i true wait q.hold
  | .free who => (index who).bind fun i => s.press n i false 0 q.hold

/-- Follow a plan of the designer. The answer is the last node, or the number of the first order that the search cannot follow with the node before it. -/
def follow (q : Quest) (plan : List Order) : Except (Nat × Node) Node := Id.run do
  let mut n : Node := {state := s.begin_}
  let mut k := 0
  for o in plan do
    match s.obey q n o with
    | some m => n := m
    | none => return .error (k,n)
    k := k+1
  return .ok n

private def fitFrom (q : Quest) (n : Node) : List Order → Option Node
  | [] => if s.won n.state then some n else none
  | .use who _ :: rest => q.waits.findSome? fun w => (s.obey q n (.use who w)).bind fun m => fitFrom q m rest
  | o :: rest => (s.obey q n o).bind fun m => fitFrom q m rest

/-- Follow a plan with the first times of `Quest.waits` that let everybody finish. The waits of the plan do not count. Read the found plan with
`Node.orders`. The time grows with each use of a power that has to wait for a moving solid. -/
def fit (q : Quest) (plan : List Order) : Option Node := s.fitFrom q {state := s.begin_} plan

/-- How exact the start of each power must be. The earlier waits of the plan stay as they are, and the later ones are fitted again. The answer
holds for each use the waits of `Quest.waits` with which everybody still finishes. -/
def windows (q : Quest) (plan : List Order) : List (Order × List Nat) := Id.run do
  let mut out := #[]
  let mut n : Node := {state := s.begin_}
  let mut rest := plan
  for o in plan do
    rest := rest.drop 1
    if let .use who _ := o then
      let left := rest
      let now := n
      out := out.push (o,q.waits.filter fun w => ((s.obey q now (.use who w)).bind fun m => s.fitFrom q m left).isSome)
    match s.obey q n o with
    | some m => n := m
    | none => return out.toList
  return out.toList

/-- The nodes and links that a search over the orders of walks has found. `wins` lists the nodes at which everybody has finished. `cut` tells that `nodes` or `depth`
stopped the search. `short` counts the walks that `states` or `seconds` stopped, so they can miss places. -/
structure Atlas where
  nodes : Array Node
  links : Array (Nat × Nat)
  wins : List Nat
  cut : Bool := false
  short : Nat := 0
  deriving Inhabited

/-- Try all orders of walks between the places, with the shortest orders first. With `first` the search stops at the first solution. The search tests
a finite set of inputs, so an empty list of `wins` does not prove that no solution exists. -/
def explore (q : Quest) (first : Bool := false) : Atlas := Id.run do
  let crew := s.crew
  let index (n : String) := crew.mates.findIdx? (·.name == n)
  let able (i : Nat) : Bool := (crew.mates[i]?).any fun m => !m.statue
  let singles := (List.range crew.mates.length).filter able
  let groups := q.groups.filterMap fun g =>
    let ids := g.filterMap index
    if ids.length = g.length && ids.all able then some ids else none
  let start : Node := {state := s.begin_}
  let places := s.spots q
  let mut out : Atlas := {nodes := #[start],links := #[],wins := if s.won start.state then [0] else []}
  let mut seen : Std.HashMap (Array Int) Nat := .ofList [(s.nodeKey places start q.cell,0)]
  let mut layer : List Nat := [0]
  for _ in [0:q.depth] do
    if layer.isEmpty || (first && !out.wins.isEmpty) then return out
    let nodes := out.nodes
    let jobs : List (Nat × Job) := layer.flatMap fun k =>
      let n := nodes.getD k default
      -- One of several equal players at one place is enough.
      let singles := (singles.foldl (init := (([] : List (List Int)),([] : List Nat))) fun (lots,out) i =>
        let l := s.lotOf places n q.cell i
        if lots.contains l then (lots,out) else (l :: lots,out ++ [i])).2
      let presses := singles.flatMap fun i => if (s.powers.getD i #[]).isEmpty then [] else
        if n.using_.contains i then [Job.press i false 0] else q.waits.map (Job.press i true ·)
      (singles.map (fun i => Job.walk [i]) ++ groups.map Job.walk ++ presses).map (k,·)
    let work (job : Nat × Job) : List Node × Bool :=
      let n := nodes.getD job.1 default
      match job.2 with
      | .walk who => let (l,cut) := s.flood q n who; ((l.map (·.2)).toList,cut)
      | .press i on wait => ((s.press n i on wait q.hold).toList,false)
    -- Eight tasks share the walks. The order of the results does not depend on the tasks.
    let all := jobs.toArray
    let shares := (List.range 8).map fun r => spawn fun _ =>
      ((List.range all.size).filter (· % 8 = r)).map fun j => work (all.getD j default)
    let done := (shares.map fun t => t.get.toArray).toArray
    let mut next := #[]
    for h : j in [0:all.size] do
      let (found,cut) := (done.getD (j % 8) #[]).getD (j/8) default
      if cut then out := {out with short := out.short+1}
      for m in found do
        let key := s.nodeKey places m q.cell
        match seen[key]? with
        | some k => out := {out with links := out.links.push (all[j].1,k)}
        | none =>
          if q.nodes ≤ out.nodes.size then out := {out with cut := true}
          else
            let k := out.nodes.size
            seen := seen.insert key k
            let won := s.won m.state
            out := {out with nodes := out.nodes.push m,links := out.links.push (all[j].1,k),wins := if won then k :: out.wins else out.wins}
            if !won then next := next.push k
    layer := next.toList
  return {out with cut := out.cut || !layer.isEmpty}

/-- Nodes from which no found way leads to a finish. Look at each of them: a player may be locked in, or the search may miss a walk. Without a finish
the list holds all nodes. -/
def Atlas.dead (a : Atlas) : List Nat := Id.run do
  let mut alive : Std.HashSet Nat := .ofList a.wins
  for _ in a.nodes do
    let more := a.links.filter fun (x,y) => alive.contains y && !alive.contains x
    if more.isEmpty then break
    alive := more.foldl (fun l e => l.insert e.1) alive
  return (List.range a.nodes.size).filter (!alive.contains ·)

/-- The orders that lead to a node of the atlas. -/
def Atlas.orders (a : Atlas) (k : Nat) : List Order := ((a.nodes[k]?).map (·.orders)).getD []

end Stage

/-- Follow a plan, and give its legs if everybody finishes. -/
def solve? (c : Crew) (q : Quest) (plan : List Order) : Option (List Leg) :=
  let s := c.stage q.seconds
  match s.follow q plan with
  | .ok n => if s.won n.state then some n.legs.reverse else none
  | .error _ => none

/-- The search finds a solution. -/
def solvable (c : Crew) (q : Quest) : Bool := !((c.stage q.seconds).explore q true).wins.isEmpty

/-- The players that the crew can spare: without them the others still find a solution. An empty list tells that the search finds no way
without any of them. It does not prove that no way exists. -/
def spare (c : Crew) (q : Quest) : List String :=
  (c.mates.map (·.name)).filter fun n => 1 < c.mates.length && solvable (c.without n) (q.over (c.without n))

/-- The powers that the crew can spare, each with its player and its solid. An empty list tells that the search finds no way without any of them. -/
def unused (c : Crew) (q : Quest) : List (String × String) :=
  (c.mates.flatMap fun m => m.powers.map fun p => (m.name,p.solid)).filter fun (n,k) => solvable (c.unable n k) q

end Gamelib.Blockout.Crew
