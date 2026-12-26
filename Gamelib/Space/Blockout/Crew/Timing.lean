import Gamelib.Core.Spawn
import Gamelib.Space.Blockout.Crew.Search

/-! Replay the solution of a crew. Let the players act at the same time where the level allows it. Measure how long each of them waits and how
exact their timing must be. -/

namespace Gamelib.Blockout.Crew

/-- What one player does in a run, in seconds. `acts` counts a move, a jump or the use of a power. `helps` counts the time in which the player acts not but
stands on a plate of a door or carries another player. `waits` is the rest, and `longest` is the longest wait without an act or a help. -/
structure Share where
  name : String
  acts : Float := 0
  helps : Float := 0
  waits : Float := 0
  longest : Float := 0
  deriving Repr, Inhabited

/-- A run with its result. `seconds` is the time until everybody finished or until the end of the legs. -/
structure Take where
  won : Bool
  seconds : Float
  hits : Nat
  shares : List Share
  deriving Repr, Inhabited

/-- The inputs of each player in each step, and the input after the last one. A leg of a player that begins before the end of the last leg of the
same player begins later. -/
def tracks (count : Nat) (legs : List Leg) : Array (Array Act × Act) :=
  legs.foldl (init := Array.replicate count (#[],{})) fun all l =>
    l.who.foldl (init := all) fun all i => all.modify i fun (acts,after) =>
      let wait := Array.replicate (l.from_ - acts.size) after
      (l.holds.foldl (fun out (a,n) => out ++ Array.replicate n a) (acts ++ wait),l.after)

/-- One rhythm of runs against a solid, in seconds. The players step `back`, run `forth` and `pause`. With `jump` each run begins with a jump. -/
structure Ram where
  back : Float
  forth : Float
  pause : Float := 0
  jump : Bool := false
  deriving Repr, BEq, Inhabited

/-- Short and long runs, with and without a pause and a jump. The first one is a steady push. -/
def rams : List Ram := {back := 0,forth := 1} ::
  [0.1,0.25,0.4,0.7].flatMap fun back => [0.3,0.7,1.3].flatMap fun forth => [0,0.3].flatMap fun pause => [false,true].map fun jump => {back,forth,pause,jump}

namespace Stage
variable (s : Stage)

/-- The player stands on a plate of a door or carries another player. -/
private def helps (x : State) (i : Nat) : Bool := (x.players[i]?).any fun p =>
  let r := s.body i
  p.ground.isSome && (s.plates.any fun k =>
    let solid := s.crew.level.solids.getD k default
    let c : Scene := ⟨solid,{},{},solid.shape.reach,k,false⟩
    !x.world.absent k && (c.touch (s.place x k) (p.at_ + ⟨0,0,r.radius⟩) (r.radius+0.03)).any fun (_,n) => 0.7 < n.z) ||
  x.players.toList.zipIdx.any fun (q,j) => j != i && q.ground.isSome && (q.at_.z - p.at_.z - r.height).abs < 0.1 && (q.at_ - p.at_).flat.length < r.radius + (s.body j).radius

/-- Play the legs from the start. The run stops when everybody has finished, after a fall, or two seconds after the last leg. -/
def replay (legs : List Leg) : Take := Id.run do
  let g := s.crew.level
  let all := tracks s.crew.mates.length legs
  let last := min s.beats.size (all.foldl (fun n t => max n t.1.size) 0 + parts (2/g.tick))
  let mut x := s.begin_
  let mut done := none
  -- For each player the steps with an act, the steps with a help, the present wait and the longest one.
  let mut counts : Array (Nat × Nat × Nat × Nat) := all.map fun _ => (0,0,0,0)
  for t in [0:last] do
    if s.won x || s.fallen x then
      done := some t
      break
    let act (i : Nat) : Act := let (l,after) := all.getD i default; l.getD t after
    for i in [0:all.size] do
      let (a,h,now,most) := counts.getD i default
      counts := counts.set! i (if act i != {} then (a+1,h,0,most) else if s.helps x i then (a,h+1,0,most) else (a,h,now+1,max most (now+1)))
    x := s.step x act
  let steps := done.getD last
  let time (n : Nat) : Float := n.toFloat*g.tick
  return ⟨s.won x && !s.fallen x,time steps,x.hits,s.crew.mates.zipIdx.map fun (m,i) =>
    let (a,h,_,most) := counts.getD i default
    ⟨m.name,time a,time h,time (steps-a-h),time most⟩⟩

/-- The run ends well and nobody is hit. -/
def wins (legs : List Leg) : Bool := let r := s.replay legs; r.won && r.hits = 0

/-- Begin all legs from number `k` on earlier by `by_` steps. -/
private def sooner (legs : List Leg) (k by_ : Nat) : List Leg := legs.mapIdx fun j l => if k ≤ j then {l with from_ := l.from_ - by_} else l

/-- The step at which the players of leg `k` have ended their earlier legs. -/
private def ready (legs : List Leg) (k : Nat) : Nat :=
  let who := ((legs[k]?).map (·.who)).getD []
  (legs.take k).foldl (fun n l => if l.who.any who.contains then max n (l.from_ + l.steps) else n) 0

/-- Leg `k` and the later legs of its players begin `steps` later. The other players do not wait. -/
private def later (legs : List Leg) (k steps : Nat) : List Leg :=
  let who := ((legs[k]?).map (·.who)).getD []
  legs.mapIdx fun j l => if k ≤ j && l.who.any who.contains then {l with from_ := l.from_ + steps} else l

/-- Let each leg begin early, as long as the whole run still ends well. A search moves one walk at a time, so its solution has long
waits that no real crew needs. Each single leg can begin `spare` seconds late in the result, if the legs with pauses of this length allow it at all. `slack` shows
the times of the result. Eight begins are tried for each leg, so shorter runs can exist. A replay of the engine confirms each change. -/
def tighten (legs : List Leg) (spare : Float := 0.2) : List Leg :=
  let more := parts (spare/s.crew.level.tick).round
  let good (legs : List Leg) : Bool := s.wins legs && (more = 0 || (List.range legs.length).all fun k => s.wins (later legs k more))
  let wide := legs.mapIdx fun k l => {l with from_ := l.from_ + k*more}
  let (legs,good) := if more = 0 || !good wide then (legs,s.wins) else (wide,good)
  (List.range' 1 (legs.length-1)).foldl (init := legs) fun legs k =>
    let now := ((legs[k]?).map (·.from_)).getD 0
    -- The leg before begins first, so the list keeps its order.
    let most := now - min now (max (ready legs k) (((legs[k-1]?).map (·.from_)).getD 0))
    let tries := ((List.range 8).map fun i => most*(8-i)/8).eraseDups.filter (0 < ·)
    let done := (tries.map fun by_ => spawn fun _ => let l := sooner legs k by_; if good l then some l else none).map Task.get
    (done.findSome? id).getD legs

/-- How late each leg can begin, in seconds, while the other players do not wait. The later legs of the same players begin later too. A leg without a
limit gets `most` seconds. A small number means that two players need exact timing at this place. The players of the replay do not see each other, so
real players who wait for each other have more time. -/
def slack (legs : List Leg) (part : Float := 0.1) (most : Float := 1) : List (Order × Float) :=
  let steps := max 1 (parts (part/s.crew.level.tick).round)
  let count := parts (most/part).round
  let task (k : Nat) := spawn fun _ =>
    ((List.range' 1 count).find? fun n => !s.wins (later legs k (n*steps))).getD (count+1) - 1
  -- At most eight legs run at the same time.
  let ids := List.range legs.length
  let rec go (fuel : Nat) (ids : List Nat) : List Nat := match fuel with
    | 0 => []
    | fuel+1 => if ids.isEmpty then [] else ((ids.take 8).map task).map Task.get ++ go fuel (ids.drop 8)
  (legs.zip (go legs.length ids)).map fun (l,n) => (l.order,n.toFloat*part)

/-- How far some players move a solid along `toward` with one rhythm. The players begin at their starts and run in the direction `toward` in each cycle. The
others stand still. The result is the greatest way of the center at any moment, in meters, and zero for a solid that is not in the level. -/
def rammed (who : List String) (solid : String) (toward : Vec) (seconds : Float) (r : Ram) : Float := Id.run do
  let some k := s.crew.level.index? solid | return 0
  let time (x : Float) : Nat := parts (x/s.crew.level.tick).round
  let (back,forth) := (if 0 < r.back then time r.back else 0,time r.forth)
  let cycle := max 1 (back + forth + if 0 < r.pause then time r.pause else 0)
  let names := (s.crew.mates.map (·.name)).toArray
  let e := toward.flat.unit
  let mut x := s.begin_
  let from_ := (s.place x k).at_
  let mut most : Float := 0
  for t in [0:min s.beats.size (time seconds)] do
    let u := t % cycle
    -- The first run goes without a step back, so the players reach the solid.
    let input : Input := if t < cycle && u < back then {} else if u < back then {move := -e}
      else if u < back + forth then {move := e,jump := r.jump && u < back+3} else {}
    x := s.step x fun i => if (names[i]?).any who.contains then {input} else {}
    if x.world.removed.contains k then break
    most := max most (((s.place x k).at_ - from_).dot e)
  return most

/-- The greatest way that some players move a solid when they run against it again and again for `seconds`, with the rhythm. A solid that is too heavy for a steady push
still moves a little at each impact. `explore` does not try such long runs, so use this test for each solid whose weight must need more players. Give the
stage at least this time. A small result is no proof, because only the listed rhythms count. -/
def creep (who : List String) (solid : String) (toward : Vec := ⟨1,0,0⟩) (seconds : Float := 300) (tries : List Ram := rams) : Float × Ram := Id.run do
  let all := tries.toArray
  -- Eight tasks share the rhythms.
  let shares := (List.range 8).map fun i => spawn fun _ =>
    ((List.range all.size).filter (· % 8 = i)).map fun j => let r := all.getD j default; (s.rammed who solid toward seconds r,r)
  return (shares.flatMap Task.get).foldl (fun best r => if best.1 < r.1 then r else best) (0,all.getD 0 default)

end Stage
end Gamelib.Blockout.Crew
