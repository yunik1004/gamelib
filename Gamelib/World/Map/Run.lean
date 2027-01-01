import Gamelib.World.Check.Reach
import Gamelib.World.Map.Ground

/-! Runs through a map with the real rules: whether somebody can get from the start to a goal, how fast, whether unseen, and who of a crew is needed for it.

`Run.best?` looks for a fast run of one body. It follows the net of `ground`, with leaps, and tries other directions and jumps around it. It finds ways over things that move, because the real
rules play every try. `Crew` puts the choices of several bodies together for a `Check.Search`. `need` takes one of them, or one of their powers, away and asks if the goal is still possible.

Limits: a found run is certain. If there is none, a person can still find one, unless the search of a small crew has tried all its situations. For a proof that nobody gets past something, see
`Map.Limits`. -/

namespace Gamelib.World.Map
open Blockout (Vec)
open Gamelib.World.Check

namespace Ground
variable (g : Ground)

/-- The places of a net by their cell, each with its number, for quick questions. -/
private def table : Std.HashMap (Int × Int) (Array Nat) := g.places.zipIdx.foldl (init := {}) fun m (p,i) =>
  let k := (((p.x/g.cell).round.toInt64.toInt,(p.y/g.cell).round.toInt64.toInt) : Int × Int)
  m.insert k ((m.getD k #[]).push i)

/-- The way to one goal from everywhere. -/
structure Guide where
  net : Ground
  world : World
  to : Vec
  field : Array Float
  table : Std.HashMap (Int × Int) (Array Nat)

def guide (w : World) (to : Vec) : Guide := ⟨g,w,to,g.far [to] true,g.table⟩

/-- Meters that are left from a point to the goal along the net, and the place to go to next. A point in the air counts from the best place near it that no wall hides. Without a way the meters are the
distance through the air plus a million. -/
def Guide.at_ (h : Guide) (p : Vec) : Float × Vec := Id.run do
  let g := h.net
  let (w,to,field,table) := (h.world,h.to,h.field,h.table)
  let up : Vec := ⟨0,0,g.legs.low⟩
  let (a,b) := ((p.x/g.cell).round.toInt64.toInt,(p.y/g.cell).round.toInt64.toInt)
  let mut best : Float × Nat := (1e18,0)
  -- The own cell first, and then wider ones for a body at a wall or over a gap.
  for n in ([0,2,5] : List Nat) do
    if best.1 < 1e17 then break
    let mut l : Array (Float × Nat) := #[]
    for x in [0:2*n+1] do
      for y in [0:2*n+1] do
        for i in table.getD (a + x - n,b + y - n) #[] do
          let q := g.places.getD i {}
          if !(p.z < q.z - 0.6 || q.z + 4 < p.z) then l := l.push (field.getD i 1e18 + (q - p).length,i)
    if n == 0 then best := l.foldl (fun b x => if x.1 < b.1 then x else b) best
    else if let some x := (l.qsort fun a b => a.1 < b.1).find? fun (_,i) => Viewpoint.clear w (p + up) (g.places.getD i {} + up) then best := x
  if 1e17 < best.1 then return (1e6 + (to - p).length,to)
  let mut i := best.2
  for _ in [0:2] do
    let (j,_) := (g.links.getD i #[]).foldl (init := (i,field.getD i 1e18)) fun (b : Nat × Float) (j,_) => if field.getD j 1e18 < b.2 then (j,field.getD j 1e18) else b
    i := j
    if 0.9*g.cell < (g.places.getD i {} - p).flat.length then break
  return (best.1,if field.getD i 1 ≤ 0 then to else g.places.getD i to)
end Ground

/-- A run of one body to a goal: its feet come within `near` meters of `goal`. The start is the world with the body in it.
* A choice lasts `seconds`. `width` situations stay in each round, and there are at most `rounds` rounds.
* `more` lists other orders that the body can give, such as `climb` or `dodge`. The search puts the number of the body into `who`.
* `over` ends a try, for example a body that is out.
* `cell` is the distance of the places of the net. Use half a meter for narrow shelves. -/
structure Run (σ : Type) where
  rules : Rule σ
  start : World
  who : Id
  goal : Vec
  near : Float := 1
  seconds : Float := 0.25
  width : Nat := 16
  rounds : Nat := 120
  more : Array (String × Array Order) := #[]
  over : World → Bool := fun _ => false
  cell : Float := 1
  /-- Meters that the body can fall below the start and below the goal. -/
  depth : Float := 20

/-- A run that reached the goal: its time in seconds and the choices. -/
structure Tour where
  seconds : Float
  way : List Nat
  choices : List String
  deriving Repr, Inhabited

namespace Run
variable {σ : Type} (r : Run σ)

private def feet (w : World) : Vec := match w.thing? r.who with | some t => t.foot | none => ⟨0,0,-1e9⟩

/-- The search for `Check`. Its situation is the place of the body within 40 centimeters and its speed within 2 meters per second. -/
def search : Search σ :=
  let w := ready r.start
  let legs := Rules.Fight.legs w r.who
  let pull := max 0.1 (w.pull (r.feet w)).length
  let leap := 2*w.stat r.who "jump"*w.stat r.who "walk"/pull
  let net := ground w legs [r.feet w] r.cell leap
  let guide := net.guide w r.goal
  let o (verb : String) (aim : Vec) : Order := {who := r.who,verb,aim}
  let hops (name : String) (go : World → Vec) : Array Choice := #[⟨name,r.seconds,fun _ w => #[o "go" (go w)]⟩,⟨s!"{name}, jump",r.seconds,fun _ w => #[o "go" (go w),o "jump" {}]⟩]
  let choices := hops "on" (fun w => let p := r.feet w; (((guide.at_ p).2 - p).flat).unitOr {}) ++
    (Array.range 8).flatMap (fun k => hops s!"{45*k}°" fun _ => .heading (45*k.real)) ++ hops "stay" (fun _ => {}) ++
    r.more.map fun (n,l) => .hold n r.seconds (l.map ({· with who := r.who}))
  let low := min (r.feet w).z r.goal.z - r.depth
  let key (x size : Float) : String := toString (x/size).round.toInt64.toInt
  { rules := r.rules,start := r.start,choices
    key := fun w => match w.thing? r.who with
      | none => "gone"
      | some t => " ".intercalate [key t.at_.x 0.4,key t.at_.y 0.4,key t.at_.z 0.4,key t.velocity.x 2,key t.velocity.y 2,key t.velocity.z 2]
    goal := fun w => (r.feet w - r.goal).length ≤ r.near
    over := fun w => (w.thing? r.who).isNone || (r.feet w).z < low || r.over w
    rank := fun w => (guide.at_ (r.feet w)).1
    width := max 1 r.width, most := r.rounds*max 1 r.width*choices.size }

/-- A fast run to the goal. Play it again with `search.replay`. -/
def best? : Option Tour :=
  let x := r.search
  let f := x.explore
  -- Of the runs that end in the same round take the fastest one.
  let goals := (f.nodes.filter (·.goal)).qsort fun a b => a.time < b.time
  goals.findSome? fun n => if x.goal (x.replay n.way).1 then some ⟨n.time - r.start.time,n.way,x.names n.way⟩ else none

end Run

/-! ## Crews -/

/-- Put the choices of two bodies or groups together: each choice of the first with each one of the second. -/
def together (a b : Array Choice) : Array Choice := a.flatMap fun x => b.map fun y =>
  ⟨s!"{x.name} + {y.name}",max x.seconds y.seconds,fun t w => (if t < x.seconds then x.orders t w else #[]) ++ if t < y.seconds then y.orders t w else #[]⟩

/-- Walk straight to a place and stay there. -/
def goes (who : Id) (name : String) (to : Vec) (seconds : Float) (more : Array Order := #[]) : Choice := ⟨name,seconds,fun _ w => match w.thing? who with
  | none => #[]
  | some t => let d := World.level (w.up t.at_) (to - t.foot); (if 0.1 < d.length then #[{who,verb := "go",aim := d.scale (min 1 (2*d.length)/d.length)}] else #[]) ++ more.map ({· with who})⟩

/-- Whether the goal needs something. `unknown` means that the search stopped at its limit. -/
inductive Need where
  | needed | spare | unknown
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Ask a search from which something was taken away. `spare` is certain. `needed` holds for the choices of the search, and for one world for each situation. -/
def need {σ : Type} (x : Search σ) : Need :=
  let f := x.explore
  if (x.reach? f).isSome then .spare else if f.cut then .unknown else .needed

/-- Who of the crew is needed: the goal is out of reach if this body gets no orders. If all are spare, the map is no map for a crew. -/
def crewNeeds {σ : Type} (x : Search σ) (crew : List Id) : List (Id × Need) := crew.map fun i => (i,need (x.still i))
/-- Which powers are needed: the goal is out of reach if the body loses this stat. -/
def powerNeeds {σ : Type} (x : Search σ) (powers : List (Id × String)) : List (Id × String × Need) := powers.map fun (i,stat) =>
  (i,stat,need {x with start := {x.start with things := x.start.things.modify i fun t => {t with stats := t.stats.filter (·.1 != stat)}}})

/-- Nobody of another side is sure that `who` is there, by the tie `notice` of the rule `senses`. -/
def hidden (w : World) (who : Id) : Bool := w.things.all fun t => t.gone || t.tie who "notice" < 1

/-- The same search for a way on which nobody notices `who`. -/
def unseen {σ : Type} (x : Search σ) (who : Id) : Search σ := {x with over := fun w => x.over w || !hidden w who,goal := fun w => x.goal w && hidden w who}

end Gamelib.World.Map
