import Gamelib.Core.LeastPath
import Gamelib.Interaction.LaneChart.Chart

/-! Give each note of a chart to a finger on a real screen.

Lengths are tenths of a millimeter, times are milliseconds and speeds are millimeters per second. `x` runs from the left edge of the screen. `y` runs upward from the judgment line.
`plan?` searches all assignments that the rules of the hands allow and returns one with the least load. `plan?_none` proves that a chart without a plan has no allowed assignment, and `plan?_least` proves that no
assignment has less load. Both hold for the model below and not for real hands. The model knows no palm, no fatigue and no tilt of the screen, and its speeds and loads are numbers of the caller. -/

namespace Gamelib.LaneChart

/-- A screen with its lanes. `first` is the middle of the left lane, `pitch` the distance between two lanes, and `fall` the visible height above the judgment line. The lanes are parallel in this model. A picture
with perspective shows the notes at the top nearer together. -/
structure Screen where
  name : String
  first : Int
  pitch : Nat
  fall : Nat
  deriving Repr, DecidableEq, Inhabited

def Screen.x (s : Screen) (lane : Nat) : Int := s.first + s.pitch*lane

/-- A finger from its root to its tip. The tip reaches the places from `low` to `high`. `half` is half of its width. -/
structure Finger where
  name : String
  root : Int × Int
  low : Int
  high : Int
  half : Nat := 90
  deriving Repr, DecidableEq, Inhabited

/-- The load of one note. `rush` and `travel` count more if the time since the last note of this finger is short: `rush/gap` for the repeat and `travel*distance/gap` for the way. `busy` counts
for each other finger that holds a note at this time and `crossed` for hands that lie over each other. -/
structure Effort where
  press : Nat := 10
  flick : Nat := 6
  body : Nat := 4
  busy : Nat := 6
  crossed : Nat := 12
  rush : Nat := 1200
  travel : Nat := 8
  deriving Repr, DecidableEq, Inhabited

/-- The fingers from left to right and their limits. `speed` limits the way between two notes and `glide` the way along a slide. `again` is the shortest time from the end of a note to the next one with the same
finger, and `flick` the time that a flick adds. After `rest` milliseconds a finger can be anywhere. Two tips keep the distance `apart`. `cross` is the farthest place that a finger may pass its neighbor. Zero allows no crossing. -/
structure Hands where
  name : String
  fingers : List Finger
  speed : Nat
  glide : Nat
  again : Nat
  flick : Nat
  rest : Nat := 600
  apart : Nat := 100
  cross : Nat := 0
  effort : Effort := {}
  deriving Repr, DecidableEq, Inhabited

/-- What a finger does or did last: its points in milliseconds and tenths of a millimeter, and the time at which it is free. -/
structure Grip where
  points : List (Nat × Int)
  free : Nat
  deriving Repr, DecidableEq, Inhabited

def Grip.stop (g : Grip) : Nat := ((g.points.getLast?).map (·.1)).getD 0
/-- The place of the tip at a time, rounded down to a tenth of a millimeter. -/
def Grip.at (g : Grip) (t : Nat) : Int := go g.points
where
  go : List (Nat × Int) → Int
    | (a,x) :: (b,y) :: l => if t ≤ a then x else if t < b then x + (y-x)*(t-a : Nat)/((b-a : Nat) : Int) else go ((b,y) :: l)
    | [(_,x)] => x
    | [] => 0

/-- One entry for each finger. `none` is a rested finger. -/
abbrev Posture := List (Option Grip)

namespace Hands
variable (h : Hands) (s : Screen)

/-- The points of a note on this screen. -/
def grip (n : Hit) : Grip :=
  let points := (n.start,s.x n.lane) :: n.path.map fun (t,l) => (t,s.x l)
  {points,free := n.stop + if n.flick then h.flick else 0}

/-- Forget what cannot matter any more: a rested finger and the points of a slide that lie behind it. -/
def relax (now : Nat) (g : Grip) : Option Grip :=
  if g.free + h.rest ≤ now then none else some {g with points := trim g.points}
where
  trim : List (Nat × Int) → List (Nat × Int)
    | a :: b :: l => if b.1 ≤ now then trim (b :: l) else a :: b :: l
    | l => l

/-- The new grip `a` and an older grip `b` fit beside each other. `left` tells whether `a` belongs to the finger further left. `none` means that they collide, and `some true` that they cross. -/
def beside (left : Bool) (a b : Grip) : Option Bool :=
  let now := ((a.points.head?).map (·.1)).getD 0
  if b.stop + h.again ≤ now then some false else
  let last := max now (min a.stop b.stop)
  let times := now :: last :: ((a.points ++ b.points).map (·.1)).filter fun t => now < t && t < last
  let d := times.map fun t => if left then b.at t - a.at t else a.at t - b.at t
  if d.all ((h.apart : Int) ≤ ·) then some false
  else if 0 < h.cross && d.all (fun x => (h.apart : Int) ≤ -x && -x ≤ h.cross) then some true else none

/-- The allowed fingers for one note: the finger and its load, the next posture and the load again as the cost. -/
def moves (n : Hit) (p : Posture) : List ((Nat × Nat) × Posture × Nat) :=
  let g := h.grip s n
  let p := p.map (·.bind (h.relax n.start))
  let e := h.effort
  if !(g.points.zip g.points.tail).all (fun (a,b) => (b.2-a.2).natAbs*100 ≤ h.glide*(b.1-a.1)) then [] else
  h.fingers.zipIdx.filterMap fun (f,i) => do
    if !g.points.all (fun q => f.low ≤ q.2 && q.2 ≤ f.high) then none
    let own ← match (p[i]?).join with
      | none => some 0
      | some b =>
        let way := (s.x n.lane - b.at b.stop).natAbs
        let gap := n.start - b.free
        if b.free ≤ n.start && h.again ≤ gap && 0 < gap && way*100 ≤ h.speed*gap then some (e.rush/gap + e.travel*way/gap) else none
    let others := p.zipIdx.filterMap fun (b,j) => if j = i then none else b.map (·,j)
    let crossings ← others.mapM fun (b,j) => h.beside (decide (i < j)) g b
    let held := others.countP fun (b,_) => n.start < b.stop
    let load := e.press + own + (if n.flick then e.flick else 0) + (if n.path.isEmpty then 0 else e.body) + e.busy*held + e.crossed*crossings.count true
    some ((i,load),p.set i (some g),load)

/-- All fingers are rested. -/
def ready : Posture := h.fingers.map fun _ => none
end Hands

/-- A finger and a load for each note, in the order of the chart. -/
structure Plan where
  fingers : List Nat
  loads : List Nat
  deriving Repr, DecidableEq, Inhabited

def Plan.total (p : Plan) : Nat := p.loads.sum

/-- An assignment that the rules allow. The list holds the finger and the load of each note. -/
def Hands.Allows (h : Hands) (s : Screen) (hits : List Hit) (l : List (Nat × Nat)) (total : Nat) : Prop :=
  ∃ p, LeastPath.Way (h.moves s) h.ready hits l p total

/-- Find an assignment with the least load. Give the notes in the order of time. -/
def plan? (h : Hands) (s : Screen) (hits : List Hit) : Option Plan :=
  (LeastPath.best? (h.moves s) h.ready hits).map fun r => ⟨r.1.map (·.1),r.1.map (·.2)⟩

/-- The first note that no assignment reaches. -/
def stuck? (h : Hands) (s : Screen) (hits : List Hit) : Option Nat := LeastPath.blocked (h.moves s) h.ready hits

/-- A found plan follows the rules, and no other assignment has less load. -/
theorem plan?_least {h : Hands} {s : Screen} {hits : List Hit} {p : Plan} (found : plan? h s hits = some p) :
    ∃ l total, h.Allows s hits l total ∧ p = ⟨l.map (·.1),l.map (·.2)⟩ ∧ ∀ l' t, h.Allows s hits l' t → total ≤ t := by
  obtain ⟨⟨l,c⟩,e,rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨l,c,LeastPath.best?_sound e,rfl,fun _ _ ⟨_,w⟩ => LeastPath.best?_least e w⟩

/-- Without a plan, the rules allow no assignment at all. -/
theorem plan?_none {h : Hands} {s : Screen} {hits : List Hit} (none_ : plan? h s hits = none) (l : List (Nat × Nat)) (t : Nat) : ¬ h.Allows s hits l t :=
  fun ⟨_,w⟩ => LeastPath.best?_none (Option.map_eq_none_iff.mp none_) _ _ _ w

/-- No assignment passes the notes up to the reported one. -/
theorem stuck?_sound {h : Hands} {s : Screen} {hits : List Hit} {i : Nat} (found : stuck? h s hits = some i) :
    i < hits.length ∧ ∀ l t, ¬ h.Allows s (hits.take (i+1)) l t :=
  ⟨(LeastPath.blocked_sound found).1,fun _ _ ⟨_,w⟩ => (LeastPath.blocked_sound found).2 _ _ _ w⟩

/-! ## The hardest moment -/

/-- The greatest sum of `amount` in a span that starts at a note: the start and the sum. The rows must be in the order of time. The span includes its start and not its end. -/
def peak (rows : List (Nat × Nat)) (span : Nat := 1000) : Nat × Nat := Id.run do
  let rows := rows.toArray
  let mut best := (0,0)
  let mut last := 0
  let mut sum := 0
  for (t,x) in rows do
    while last < rows.size && (rows[last]!).1 < t+span do
      sum := sum + (rows[last]!).2
      last := last+1
    if best.2 < sum then best := (t,sum)
    sum := sum - x
  return best

/-- The load of each note with its time. -/
def Plan.rows (p : Plan) (hits : List Hit) : List (Nat × Nat) := (hits.zip p.loads).map fun (n,l) => (n.start,l)

/-! ## Notes under a hand -/

/-- The point `q` lies under a finger that reaches from `root` to `tip`. The finger is a band with round ends. -/
def under (root tip q : Int × Int) (half : Nat) : Bool :=
  let v := (tip.1-root.1,tip.2-root.2)
  let w := (q.1-root.1,q.2-root.2)
  let sq (p : Int × Int) := p.1*p.1+p.2*p.2
  let c := w.1*v.1+w.2*v.2
  let l := sq v
  let r : Int := half*half
  if c ≤ 0 then sq w ≤ r else if l ≤ c then sq (q.1-tip.1,q.2-tip.2) ≤ r else sq w*l - c*c ≤ r*l

/-- Notes that the player sees for less than `need` milliseconds, with the visible time. A note needs `sight` milliseconds from the top to the line. The check looks each 20 milliseconds. A finger covers the screen
from `early` milliseconds before its note to `early` milliseconds after it, and its own finger counts too. A finger between two notes counts as lifted. -/
def Plan.hidden (p : Plan) (h : Hands) (s : Screen) (hits : List Hit) (sight need : Nat) (early : Nat := 60) : List (Nat × Nat) :=
  let grips := ((hits.zip p.fingers).filterMap fun (n,f) => (h.fingers[f]?).map fun f => (n,f,h.grip s n)).toArray
  hits.filterMap fun n =>
    let from_ := n.start-sight
    let near := grips.filter fun (m,_) => m.row ≠ n.row && from_ < m.stop+early && m.start ≤ n.start+early
    let seen := (List.range (sight/20)).countP fun k =>
      let t := from_+k*20
      let q := (s.x n.lane,((s.fall*(n.start-t)/max 1 sight : Nat) : Int))
      !near.any fun (m,f,g) => m.start ≤ t+early && t ≤ m.stop+early && under f.root (g.at t,0) q f.half
    if seen*20 < need then some (n.row,seen*20) else none
end Gamelib.LaneChart
