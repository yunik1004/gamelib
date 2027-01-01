import Gamelib.World.Rules.MatterGoods

/-! Ropes, nets and cloth of points, and pipes between tanks. A point is an ordinary thing: a small ball with ties to its neighbors. The rule `joints` holds the ties.
So a rope can hang a load, a net can catch
somebody, a fire can burn a sail, and a blow can cut a rope, because each knot is a body like any other.

The functions here only list things for a level. Give them the number that the first new thing will have, so the knots can name each other. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- One knot. It is a ball of `radius` meters. -/
def knot (at_ : Vec) (mass radius : Float) (ties : List (Id × String × Float)) (name : String := "knot") : Thing :=
  {name,mass,ties,frame := {at_},parts := #[{shape := .ball radius}]}

/-- A rope between the things `a` and `b`, which stand at the places `p` and `q`, with `parts` pieces. `slack` is its length over the distance. `mass` counts for one meter.
The first knot gets the number `first`.
The last piece needs a tie of its end, so add the second result to the ties of `b`. With `wide` in meters the wind takes hold of the rope, see `billow`. -/
def rope (first a : Id) (p q : Vec) (parts : Nat) (mass : Float := 0.1) (slack : Float := 1) (axis : String := "rope") (radius : Float := 0.02)
    (wide : Float := 0) : Array Thing × (Id × String × Float) :=
  let n := max 1 parts
  let long := (q - p).length*slack/n.real
  ((Array.range (n-1)).map fun k =>
    {knot (p + (q-p).scale ((k.real+1)/n.real)) (mass*long) radius [(if k = 0 then a else first+k-1,axis,long)] with stats := if 0 < wide then [("cloth",wide*long)] else []},(if n = 1
        then a else first+n-2,axis,long))

/-- A sheet of `across+1` times `down+1` knots from a corner along two sides. Knot `i` of row `j` has the number `first + i + j*(across+1)`. `mass` is for a square meter.
Each knot has the stat `cloth`, its area.
`hooks` gives for some knots a thing that holds them. With `brace` the squares also have both diagonals, so they keep their form. -/
def sheet (first : Id) (corner right below : Vec) (across down : Nat) (mass : Float := 0.2) (hooks : List (Nat × Id) := []) (axis : String := "rope") (radius : Float := 0.02)
    (brace : Bool := false) : Array Thing :=
  let (a,d) := (max 1 across,max 1 down)
  let (u,v) := (right.length/a.real,below.length/d.real)
  let area := (right.cross below).length/((a+1)*(d+1)).real
  (Array.range ((a+1)*(d+1))).map fun k =>
    let (i,j) := (k%(a+1),k/(a+1))
    let ties := (if 0 < i then [(first+k-1,axis,u)] else []) ++ (if 0 < j then [(first+k-a-1,axis,v)] else []) ++
      (if brace && 0 < j then (if 0 < i then [(first+k-a-2,axis,(u*u+v*v).sqrt)] else []) ++ (if i < a then [(first+k-a,axis,(u*u+v*v).sqrt)] else []) else []) ++
          hooks.filterMap fun (h,o) => if h == k then some (o,axis,0.05) else none
    {knot (corner + right.scale (i.real/a.real) + below.scale (j.real/d.real)) (mass*area) radius ties with stats := [("cloth",area)]}

/-- Wind and water press on knots of cloth with the stat `cloth`, in square meters, at a right angle to the surface between the knot and its neighbors.
The force is `1.2` times half of the density times the area times
the square of the speed across it. Every area with a density and a flow counts. No cloth takes the wind from another one, and there is no lift. -/
def billow : Rule Unit := .each "billow" (fun t => 0 < t.base "cloth") fun w i t => w.areas.filterMap fun a => do
  guard (0 < a.density && a.holds w.gravity w.time t.at_)
  let slip := a.flow - t.velocity
  let ways := t.ties.filterMap fun (j,_,v) => if 0 < v then (w.thing? j).map fun u => (u.at_ - t.at_).unit else none
  let n := match ways with
    | x :: rest => match rest.find? fun y => 0.1 < (x.cross y).length with
      | some y => (x.cross y).unit
      | none => (slip - x.scale (slip.dot x)).unit
    | [] => slip.unit
  let speed := slip.dot n
  let k := 0.6*a.density*w.stat i "cloth"*speed.abs
  guard (0 < t.mass && 1e-9 < k)
  -- The speed at the end of the tick counts, so a light cloth does not shake.
  return .push i (n.scale (k*speed/(1 + k*w.tick/t.mass)))

/-- Fuel, charge, air and water go through pipes. A tie with the axis `pipe:METER` above zero brings up to so many units in a second from this meter of the first thing to that of the second one.
Nothing gets lost, and the
pipe works also through a wall. With the fact `on` equal to `no` at the first thing the pipe is closed. -/
def pipes : Rule Unit := .of "pipes" fun w => Id.run do
  let mut out : Array Change := #[]
  -- What has moved in this tick, so that two pipes do not take the same liter.
  let mut moved : List (Id × String × Float) := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.ties.isEmpty || t.fact? "on" == some "no" then continue
    for (j,axis,rate) in t.ties do
      if rate ≤ 0 || !axis.startsWith "pipe:" then continue
      let meter := (axis.drop 5).toString
      let (some a,some b) := (t.meter? meter,(w.thing? j).bind (·.meter? meter)) | continue
      let sum (k : Id) : Float := moved.foldl (fun s (l,m,x) => if l == k && m == meter then s + x else s) 0
      let n := min (rate*w.tick*w.pace i) (min (a.value - a.least + min 0 (sum i)) (b.most - b.value - max 0 (sum j)))
      if 1e-12 < n then
        moved := (i,meter,-n) :: (j,meter,n) :: moved
        out := out ++ #[.fill i meter (-n),.fill j meter n]
  return out

end Gamelib.World.Matter
