import Gamelib.Core.Decimal
import Std.Data.HashSet
import Gamelib.Core.Spawn
import Gamelib.Space.Blockout.Rig.Act

/-! Search a level with `Rig` for ways that nobody planned. The search tries random moves of the body and the hands from every new place that it has
reached, so it finds ways around the planned one. It is a sample. If it finds nothing, there can still
be a way. Run the same search in a room that has a way, and count how many seeds find it. `Rig.leak` and `Rig.traps` visit each place of a grid instead. -/

namespace Gamelib.Blockout.Rig

/-- What the search may do. `hands` is the number of hands that can hold, and `climb` allows the pull. Each round continues `brood` times from known places.
Two states are the same place if the torso is in the same cell with edges of `cell` meters, the same hands hold and each solid in `watch` is in
the same cell of `coarse` meters. -/
structure Probe where
  hands : Nat := 2
  climb : Bool := true
  rounds : Nat := 60
  brood : Nat := 64
  seed : Nat := 0
  cell : Float := 0.5
  coarse : Float := 1
  watch : List String := []
  deriving Repr, Inhabited

/-- A place that the search has reached, with the place before it and the inputs between them. -/
structure Node where
  state : State
  parent : Nat
  script : Array Effort
  key : UInt64
  visits : Nat := 0
  deriving Inhabited

variable (r : Rig)

/-- One random move of 0.2 to 0.8 seconds. It walks one way, and the hands stretch, hold, pull or let go. -/
def fidget (p : Probe) (g : Ground) (s : State) (dice : Lab.Dice) (goal : Option Vec := none) : State × Array Effort := Id.run do
  let (way,d) := dice.roll 12
  let (mode,d) := d.roll 10
  let (long,d) := d.roll 4
  let (leap,d) := d.roll 4
  let (keep,_) := d.roll 4
  let ahead : Vec := match goal with
    | some q => (q - s.part r.torso).flat.unitOr ⟨1,0,0⟩ 0.1
    | none => ⟨1,0,0⟩
  -- More than a third of the moves lead straight to the goal.
  let move : Vec := if way < 8 then Frame.spin Vec.up (45*way.real) ahead else if way < 11 then ahead else {}
  let face := if 0.1 < move.length then move else s.facing
  let holds := s.left.isSome || s.right.isSome
  let stretch (v : Vec) : Hand := {aim := some (face.scale v.x + ⟨0,0,v.z⟩),grip := true}
  let hand : Hand :=
    if holds && 0 < keep then (if mode < 6 && p.climb then {aim := some ⟨0,0,-1⟩,grip := true} else if mode < 8 then stretch ⟨0.7,0,0.2⟩ else stretch ⟨0,0,1⟩)
    else if mode < 3 then stretch ⟨0.8,0,0.6⟩ else if mode < 5 then stretch ⟨0.3,0,0.95⟩ else if mode < 7 then stretch ⟨0.9,0,-0.2⟩ else {}
  let mut s := s
  let mut script := #[]
  for i in [0:10*(long+1)] do
    let up := match hand.aim with | some a => a.z < -0.9 | none => false
    let high := (s.part r.leftHand).z + 0.6*r.puppet.reach < (r.shoulder s 0).z
    let aim : Hand := if up && high then {hand with aim := some (face.scale (-0.6) + ⟨0,0,-0.8⟩)} else hand
    let e : Effort := {move,face := some face,left := if p.hands < 2 then {} else aim,right := if p.hands < 1 then {} else aim
                       jump := (leap = 0 && i = 0) || (up && high && !s.grounded)}
    s := r.step g s e
    script := script.push e
  return (s,script)

private def cellOf (p : Probe) (watch : List Nat) (s : State) : UInt64 :=
  let snap (v : Vec) (k : Float) := hash ((v.x/k).floor.toInt64,(v.y/k).floor.toInt64,(v.z/k).floor.toInt64)
  mixHash (mixHash (snap (s.part r.torso) p.cell) (hash (s.left.map (·.solid),s.right.map (·.solid)))) (hash (watch.map fun i => snap (s.part i) p.coarse))

/-- What a search has reached. `found` is the first place where the goal holds. -/
structure Survey where
  nodes : Array Node
  found : Option Nat
  deriving Inhabited

/-- The inputs that lead to a place. -/
def Survey.script (v : Survey) (at_ : Nat) : Array Effort := Id.run do
  let mut out : List (Array Effort) := []
  let mut i := at_
  for _ in v.nodes do
    let n := v.nodes.getD i default
    out := n.script :: out
    if i = 0 then break
    i := n.parent
  return out.foldl (· ++ ·) #[]

/-- Search until `goal` holds, or until all rounds are done. The moves prefer the direction to `toward`. Falls below the floor of the level end a branch.
The search starts at `from_`, or else at the start of the level. The answer depends only on the arguments. -/
def explore (p : Probe) (goal : State → Bool) (toward : Option Vec := none) (from_ : Option State := none) : Survey := Id.run do
  let g := r.ground
  let watch := p.watch.filterMap r.level.index?
  let s := from_.getD r.begin_
  let mut nodes : Array Node := #[{state := s,parent := 0,script := #[],key := r.cellOf p watch s}]
  let mut known : Std.HashSet UInt64 := {(nodes[0]!).key}
  let mut dice := Lab.Dice.ofSeed p.seed
  if goal s then return ⟨nodes,some 0⟩
  for _ in [0:p.rounds] do
    -- Prefer places near the goal and places with few visits.
    let mut picks : Array Nat := #[]
    for k in [0:p.brood] do
      let mut best := 0
      let mut least : Float := 1e30
      for _ in [0:4] do
        let (i,d) := dice.roll nodes.size
        dice := d
        let n := nodes[i]!
        let way := (toward.map fun q => (q - n.state.part r.torso).length).getD 0
        let cost := n.visits.real*0.7 + (if k % 2 = 0 then way else 0)
        if cost < least then
          best := i
          least := cost
      picks := picks.push best
      nodes := nodes.modify best fun n => {n with visits := n.visits+1}
    let (base,d) := dice.roll 1000000000
    dice := d
    let now := nodes
    let chosen := picks
    let tasks := (List.range 8).map fun t => spawn fun _ => (List.range ((p.brood+7)/8)).filterMap fun k =>
      chosen[8*k+t]?.map fun i => (8*k+t,i,r.fidget p g (now[i]!).state (.ofSeed (base+8*k+t)) toward)
    let results := (tasks.flatMap Task.get).toArray.qsort fun a b => a.1 < b.1
    for (_,i,s,script) in results do
      if (s.part r.torso).z < r.level.floor then continue
      let key := r.cellOf p watch s
      if goal s then
        return ⟨nodes.push {state := s,parent := i,script,key},some nodes.size⟩
      if !known.contains key then
        known := known.insert key
        nodes := nodes.push {state := s,parent := i,script,key}
  return ⟨nodes,none⟩

/-- The inputs of the first way to the goal. A replay from the start must reach the goal too. -/
def Survey.way? (v : Survey) (r : Rig) (goal : State → Bool) : Option (Array Effort) := do
  let i ← v.found
  let script := v.script i
  guard (goal (r.replay r.ground script))
  return script

/-- Search with up to `seeds` seeds, from the seed of `p` on, and give the inputs of the first way that a replay confirms. `none` means that the search
found no way. It does not prove that there is none. -/
def way? (p : Probe) (goal : State → Bool) (toward : Option Vec := none) (seeds : Nat := 1) : Option (Array Effort) :=
  (List.range seeds).findSome? fun k => (r.explore {p with seed := p.seed+k} goal toward).way? r goal

/-- Solids of `needed` that the search moved out of all zones, with the first such place. The body cannot use them there, so give them a `pen` or
another zone. Each state first gets two seconds to come to rest. -/
def Survey.lost (v : Survey) (r : Rig) (needed : List (String × List Zone)) : List (String × Vec) :=
  let g := r.ground
  let rests := Lab.sweep v.nodes.size fun i => (List.range 100).foldl (fun s _ => r.step g s {}) (v.nodes[i]!).state
  needed.filterMap fun (n,zones) => rests.findSome? fun s => let q := r.place s n; if zones.any (·.holds q) then none else some (n,q)

/-! ## Systematic checks

A random search reaches a rare fault only by luck. The next two checks visit each place of a grid instead. -/

/-- What `Rig.leak` finds. -/
inductive Leak where
  /-- The thing stays in the zones. -/
  | closed
  /-- A thing that something could carry anywhere gets out of the zones, to this place. -/
  | open_ (at_ : Vec)
  /-- The name fits no free solid, or the grid has too many places. -/
  | undecided
  deriving Repr, BEq, Inhabited

/-- Whether a free solid can get out of all `zones`, even if a hand could carry it anywhere. The check moves the ball inside the solid over a grid from its
start, but not above the height `high`, if you know how high the player can bring it. Only solids with `Drive.still` and without `pressed` stop it, so each door counts as open. Outside of its `pen` the solid returns, so it does not go on there.
The check allows for the distance between two grid places. It thus makes the ball, the zones and the space outside of the pen smaller by half the diagonal
of a cell, up to 0.13 meters. Leave twice this space between the pen and the edge of the zones, and let two zones overlap by as much. `closed` holds for every
way of the center apart from rounding errors, but not for a solid that the solver presses into a wall. `open_` can be a false alarm. -/
def leak (name : String) (zones : List Zone) (high : Option Float := none) (cell : Float := 0.15)
    (most : Nat := 2000000) : Leak := Id.run do
  let some i := r.level.index? name | return .undecided
  let some s := r.level.solids[i]? | return .undecided
  unless s.drive matches .free .. do return .undecided
  let small := match s.shape with
    | .box v => min v.x (min v.y v.z)/2
    | .ball k => k
    | .capsule k _ => k
    | .cylinder k h => min k (h/2)
    | _ => 0
  if !(0 < small) || !(0 < cell) then return .undecided
  let c := min cell (0.9*small)
  let half := c*0.8661
  let ball := small - half
  let walls := (Scene.fixed r.level).filter fun x => (x.solid.drive matches .still) && x.solid.pressed.isEmpty
  let key (x y z : Int) : UInt64 := hash (x.toInt64,y.toInt64,z.toInt64)
  let resize (z : Zone) (d : Float) : Zone := {z with size := z.size + ⟨2*d,2*d,2*d⟩}
  let inner := zones.map (resize · (-half))
  let pen := s.pen.map (resize · half)
  let mut known : Std.HashSet UInt64 := {key 0 0 0}
  let mut open_ : Array (Int × Int × Int) := #[(0,0,0)]
  let mut k := 0
  while k < open_.size do
    if most < open_.size then return .undecided
    let (x,y,z) := open_[k]!
    k := k+1
    let q := s.at_ + (Vec.mk (.ofInt x) (.ofInt y) (.ofInt z)).scale c
    unless inner.any (·.holds q) do return .open_ q
    for dx in [-1,0,1] do for dy in [-1,0,1] do for dz in [-1,0,1] do
      let (x,y,z) := (x+dx,y+dy,z+dz)
      if known.contains (key x y z) then continue
      known := known.insert (key x y z)
      let q := s.at_ + (Vec.mk (.ofInt x) (.ofInt y) (.ofInt z)).scale c
      if pen.any (!·.holds q) || high.any (· < q.z) || walls.any (fun w => (w.touch w.now q ball).isSome) then continue
      open_ := open_.push (x,y,z)
  return .closed

/-- The state with the body moved to another place and turned around the center of the torso. The hands let go. -/
def drop (s : State) (at_ : Vec) (axis : Vec := {}) (degrees : Float := 0) : State := Id.run do
  let first := r.begin_
  let c := first.part r.torso
  let mut bodies := s.bodies
  for i in [r.torso,r.foot,r.leftHand,r.rightHand] do
    let f := (first.bodies.getD i default).frame
    let f := if degrees == 0 then f else f.turn c axis degrees
    bodies := bodies.set! i {frame := {f with at_ := f.at_ + at_ - c}}
  return {s with bodies,left := none,right := none,memory := #[],grounded := false,stands := false}

/-- The places that `Rig.traps` tested, and those from which the search found no way out. -/
structure Traps where
  tested : List Vec
  stuck : List Vec
  deriving Repr, Inhabited

/-- Drop the body at each place of a grid with edges of `cell` in the zone where it fits: upright, along both level axes and upside down. Let it come to rest for a second.
Then search from each new place of rest for a way out of the zone, with up to `tries` seeds from the seed of `p` on. `s` gives the places of the solids, for example the end
of a run. A body that slides out at once does not count. The check stops at the first place without a way unless `all` is set. A place in `stuck` is a suspicion, because
the search can miss a way. Compare the zone with one that surely holds the body, and check that `tested` is not empty. -/
def traps (p : Probe) (s : State) (zone : Zone) (cell : Float := 0.4) (tries : Nat := 6) (all : Bool := false) : Traps := Id.run do
  let g := r.ground
  let count (x : Float) : Nat := (x/cell).floor.toUInt64.toNat + 1
  let (nx,ny,nz) := (count zone.size.x,count zone.size.y,count zone.size.z)
  let poses : List (Vec × Float) := [({},0),(⟨1,0,0⟩,90),(⟨0,1,0⟩,90),(⟨1,0,0⟩,180)]
  let free (t : State) : Bool := (g.free ++ g.guided ++ (Array.range r.torso)).all fun i =>
    let c := g.scenes[i]!
    let f := (t.bodies.getD i default).frame
    t.open_.contains i || [r.torso,r.foot].all fun j => (g.scenes[j]!).solid.shape.probes.all fun (q,k) =>
      (c.touch f ((t.bodies.getD j default).frame.toWorld q) (k-0.05)).isNone
  let rests := (Lab.sweep (nx*ny*nz*poses.length) fun i =>
    let (axis,degrees) := poses.getD (i%4) default
    let i := i/4
    let spread (i n : Nat) (size : Float) := ((i.real+0.5)/n.real - 0.5)*size
    let at_ := zone.at_ + ⟨spread (i%nx) nx zone.size.x,spread (i/nx%ny) ny zone.size.y,spread (i/nx/ny) nz zone.size.z⟩
    let t := r.drop s at_ axis degrees
    if !free t then none else
      let t := (List.range (1/r.level.tick).ceil.toUInt64.toNat).foldl (fun t _ => r.step g t {}) t
      if zone.holds (t.part r.torso) then some t else none).filterMap id
  let mut known : Std.HashSet UInt64 := {}
  let mut out : Traps := ⟨[],[]⟩
  for t in rests do
    let at_ := t.part r.torso
    let key := r.cellOf {p with cell := cell/2} [] t
    if known.contains key then continue
    known := known.insert key
    out := {out with tested := at_ :: out.tested}
    let free := (List.range tries).any fun k =>
      (r.explore {p with seed := p.seed+k} (fun s => !zone.holds (s.part r.torso)) (some (zone.at_ + ⟨0,0,zone.size.z⟩)) (some t)).found.isSome
    if !free then
      out := {out with stuck := at_ :: out.stuck}
      if !all then break
  return out

end Gamelib.Blockout.Rig
