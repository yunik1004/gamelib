import Gamelib.World.Rule
import Std.Data.HashMap

/-! A search for a way on the real solids of the world: around walls, over stairs, decks and bridges, up to a ledge by a jump, down a drop and through water. It is a tool that any rule can use, and
it changes nothing.

The search asks the world for the ground under each place on a grid of `cell` meters, so it needs no map and sees doors, crates and ships where they are now. Walking bodies do not close a way.

Limits: a gap is free if four lines at the sides of the body are free, so a thin pole in the middle of a cell can be missed. A jump goes up, and not over a pit. The grid lies in the first
two axes, so on a planet of `World.wells` there is no search, and a fighter goes straight. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- The body that looks for a way. `low` is the height of its middle over the ground. Lengths are meters. `jump` is the height of a jump, and `drop` the deepest step down. -/
structure Legs where
  who : Id
  radius : Float
  low : Float
  step : Float
  jump : Float
  drop : Float := 3
  swims : Bool := false
  slope : Float := 50
  deriving Repr, Inhabited

/-- Read the legs from the body and its stats. -/
def legs (w : World) (i : Id) (drop : Float := 3) : Legs :=
  let t := w.things.getD i default
  let wide := t.parts.foldl (fun m p => max m (match p.shape with | .capsule r _ | .cylinder r _ | .ball r => r | .box s => max s.x s.y/2 | .hills .. => 0)) 0
  let v := w.stat i "jump"
  {who := i,radius := wide,low := t.stand,step := max 0.1 t.legs,jump := if v ≤ 0 then 0 else 0.85*v*v/(2*max 0.1 ((w.pull t.at_).length*w.stat i "weight" 1)),drop,
   swims := 0 < w.stat i "swim",slope := w.stat i "slope" 50}

/-- An adult who is not in the world, for questions about a map. Give `jump` in meters if the person can jump. -/
def Legs.person (jump : Float := 0) : Legs := {who := 1000000000,radius := 0.35,low := 0.9,step := 0.35,jump}

private def Legs.skip (l : Legs) (w : World) (k : Id) : Bool := k == l.who || root w.things k == l.who || (w.things[k]?).any fun t => 0 < t.legs

/-- The place under the feet at `x`, `y` for a body that comes from the height `z`. The flag tells that the body swims there. -/
def Legs.ground? (l : Legs) (w : World) (x y z : Float) : Option (Vec × Bool) :=
  let rise := max l.step l.jump + 0.05
  -- A line exactly between two solids can miss both, so it goes a little beside the place.
  let from_ : Vec := ⟨x + 0.0131,y + 0.0073,z + rise⟩
  let wet : Option Float := if !l.swims then none else
    w.areas.foldl (init := (none : Option Float)) fun m a =>
      let inside : Vec := {from_ with z := min from_.z (a.at_.z + a.size.z/2 - 0.01)}
      if a.density ≤ 0 || !a.holds w.gravity w.time inside then m else some (a.surface w.gravity w.time from_ - l.low)
  let solid := (w.ray from_ ⟨0,0,-1⟩ (rise + l.drop) (l.skip w)).filter fun s => 1e-6 < s.way && (Angle.radians l.slope).cos ≤ s.normal.z
  match solid,wet with
  | some s,some h => if h ≤ s.at_.z then some (⟨x,y,s.at_.z⟩,false) else if h ≤ z + rise then some (⟨x,y,h⟩,true) else none
  | some s,none => some (⟨x,y,s.at_.z⟩,false)
  | none,some h => if h ≤ z + rise && z - l.drop ≤ h then some (⟨x,y,h⟩,true) else none
  | none,none => none

/-- The next place for a step from `p`, which is under the feet, to `x`, `y`. The number is the cost. -/
def Legs.step? (l : Legs) (w : World) (p : Vec) (x y : Float) : Option (Vec × Float) := do
  let (q,swims) ← l.ground? w x y p.z
  let way := (q - p).flat
  let n := way.length
  guard (1e-6 < n)
  let e := way.scale (1/n)
  let side : Vec := ⟨-e.y*l.radius,e.x*l.radius,0⟩
  let z := max p.z q.z + l.step
  let high := 2*(l.low - l.step)
  -- After a drop the body touches the ledge behind it, so the lines begin a little before the body.
  let free (z : Float) (o : Vec) : Bool := (w.ray ({p with z} + o + e.scale 0.02) e (n + l.radius - 0.02) (l.skip w)).isNone
  guard (free (z + 0.1) side && free (z + 0.1) (-side) && free (z + max 0.1 (high - 0.15)) side && free (z + max 0.1 (high - 0.15)) (-side))
  some (q,(if swims then 3*n else n) + (if l.step < q.z - p.z then 1 else 0) + max 0 (p.z - q.z - l.step))

/-- The straight way from `p` to `q` is free and has ground all the way. Both are under the feet. -/
def Legs.straight (l : Legs) (w : World) (p q : Vec) (cell : Float := 1) (most : Nat := 24) : Bool :=
  let n := Blockout.parts ((q - p).flat.length/cell)
  if most < n then false else go n p
where
  go : Nat → Vec → Bool
    | 0,a => (a.z - q.z).abs ≤ max 1.2 l.step
    | k+1,a =>
      let b := a + (q - a).flat.scale (1/(k+1).real)
      match l.step? w a b.x b.y with
      | some (b,c) => c ≤ 4*cell && go k b
      | none => false

private structure Node where
  at_ : Vec
  cost : Float
  from_ : Int × Int × Int
  done : Bool := false
  deriving Inhabited

/-- The places under the feet from `from_` to `to`, without the first one. The search looks at up to `most` places. If it does not reach the goal, it leads to the place that came nearest to it, and
the flag is false. -/
def Legs.way (l : Legs) (w : World) (from_ to : Vec) (cell : Float := 1) (most : Nat := 1500) (shun : Vec → Bool := fun _ => false) : Array Vec × Bool := Id.run do
  let key (p : Vec) : Int × Int × Int := (((p.x - from_.x)/cell).round.toInt64.toInt,((p.y - from_.y)/cell).round.toInt64.toInt,(p.z/1.5).round.toInt64.toInt)
  let guess (p : Vec) : Float := (to - p).length
  let start := key from_
  let mut map : Std.HashMap (Int × Int × Int) Node := .ofList [(start,{at_ := from_,cost := 0,from_ := start})]
  -- Places wait in a row of buckets of half a meter by the least length of a way through them.
  let least := guess from_
  let mut queue : Array (Array (Int × Int × Int)) := #[#[start]]
  let mut b := 0
  let mut best := (start,least)
  let mut count := 0
  let mut found := false
  while b < queue.size && count < most && !found do
    let row := queue.getD b #[]
    if row.isEmpty then b := b+1; continue
    let k := row.back!
    queue := queue.set! b row.pop
    let some node := map[k]? | continue
    if node.done then continue
    map := map.insert k {node with done := true}
    count := count+1
    let p := node.at_
    let d := guess p
    if d < best.2 then best := (k,d)
    if (to - p).flat.length ≤ cell*0.75 && (to.z - p.z).abs ≤ 1.2 then
      best := (k,0)
      found := true
      break
    for (x,y) in ([(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] : List (Int × Int)) do
      let qx := from_.x + (k.1+x).real*cell
      let qy := from_.y + (k.2.1+y).real*cell
      if ([-1,0,1] : List Int).any fun z => (map[(k.1+x,k.2.1+y,k.2.2+z)]?).any fun o => o.done && (o.at_.z - p.z).abs ≤ l.step then continue
      let some (q,c) := l.step? w p qx qy | continue
      if shun q then continue
      let to_ := key q
      let cost := node.cost + c
      if (map[to_]?).all fun o => !o.done && cost < o.cost - 1e-9 then
        map := map.insert to_ {at_ := q,cost,from_ := k}
        let f := max b (min 20000 ((cost + guess q - least)*2).toUInt64.toNat)
        if queue.size ≤ f then queue := queue ++ Array.replicate (f + 1 - queue.size) #[]
        queue := queue.modify f (·.push to_)
  let mut out := #[]
  let mut k := best.1
  for _ in [0:most+1] do
    if k == start then break
    let some node := map[k]? | break
    out := out.push node.at_
    k := node.from_
  return (out.reverse,found)

end Gamelib.World.Rules.Fight
