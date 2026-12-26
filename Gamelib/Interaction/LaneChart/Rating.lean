import Gamelib.Interaction.LaneChart.Hands

/-! Give each chart a number for its difficulty and compare the numbers with the shown levels.

The number is a model: it adds the load of the hands from `plan?` and the load of reading from the rhythm. It orders charts, and it does not say how many players clear one. Compare it with real clear rates
through `Lab.agree` before you trust it. -/

namespace Gamelib.LaneChart

/-- Something that a player must learn. -/
inductive Pattern where
  | flick | hold | slide
  /-- Two notes at once. -/
  | chord
  /-- A note on the half of a beat. -/
  | eighth
  | sixteenth
  | triplet
  /-- A lane repeats within half a beat. -/
  | repeated
  /-- Four notes in a row walk through the lanes in one direction with at most half a beat between them. -/
  | stairs
  /-- A note starts while another finger holds one. -/
  | busy
  deriving Repr, DecidableEq, Inhabited

/-- All patterns of a chart with their beats, in the order of the notes. The chart must be sorted. -/
def Chart.patterns (c : Chart) : List (Rat × Pattern) := Id.run do
  let notes := c.notes.toArray
  let mut out := #[]
  let mut held : List Note := []
  for h : i in [0:notes.size] do
    let n := notes[i]
    let old (k : Nat) : Option Note := if k ≤ i then notes[i-k]? else none
    held := held.filter fun a => n.beat < a.stop
    let add (l : List (Bool × Pattern)) := (l.filter (·.1)).map fun (_,p) => (n.beat,p)
    let near (a b : Note) : Bool := a.beat < b.beat && b.beat - a.beat ≤ 1/2
    let walk (step : Int) : Bool := match old 3,old 2,old 1 with
      | some a,some b,some d => near a b && near b d && near d n && (b.lane : Int)-a.lane = step && (d.lane : Int)-b.lane = step && (n.lane : Int)-d.lane = step
      | _,_,_ => false
    out := out ++ add [
      (n.flick,.flick),(n.kind = .hold,.hold),(n.kind = .slide,.slide),(1 ≤ i && (old 1).any (·.beat = n.beat),.chord),
      (n.beat.den = 2,.eighth),(n.beat.den % 4 = 0,.sixteenth),(n.beat.den % 3 = 0,.triplet),
      ([1,2].any fun k => k ≤ i && (old k).any fun a => a.lane = n.lane && near a n,.repeated),(walk 1 || walk (-1),.stairs),
      (held.any (·.beat < n.beat),.busy)]
    unless n.path.isEmpty do held := n :: held
  return out.toList

/-- Patterns that appear for the first time together with another new pattern: the chart and both patterns. Give the charts in the order in which players meet them. Two first appearances
less than `quiet` beats apart count as together. A pattern that is missing in all charts gives no answer. -/
def tangled (charts : List Chart) (quiet : Rat := 4) : List (String × Pattern × Pattern) :=
  (charts.foldl (fun (known,out) c =>
    let first := c.patterns.foldl (fun (l : List (Rat × Pattern)) p => if known.contains p.2 || l.any (·.2 = p.2) then l else l ++ [p]) []
    let bad := first.zipIdx.flatMap fun (p,i) => (first.drop (i+1)).filterMap fun q => if q.1 - p.1 < quiet then some (s!"{c.song.name} {c.name}",p.2,q.2) else none
    (known ++ first.map (·.2),out ++ bad)) (([] : List Pattern),[])).2

/-- The load of reading one note. `turn` counts if the time to the last note differs from the time before that. -/
structure Reading where
  eighth : Nat := 2
  sixteenth : Nat := 4
  triplet : Nat := 5
  chord : Nat := 3
  turn : Nat := 2
  deriving Repr, DecidableEq, Inhabited

def Chart.reading (c : Chart) (r : Reading := {}) : List Nat :=
  (c.notes.foldl (fun ((out,last,gap) : List Nat × Rat × Rat) n =>
    let d := n.beat - last
    if d = 0 && !out.isEmpty then (r.chord :: out,last,gap) else
    let place := if n.beat.den = 1 then 0 else if n.beat.den = 2 then r.eighth else if n.beat.den % 3 = 0 then r.triplet else r.sixteenth
    ((place + if d = gap || out.length < 2 then 0 else r.turn) :: out,n.beat,d)) ([],0,0)).1.reverse

/-- The parts of a difficulty number. `density` counts the notes in the busiest second. `movement` is the mean way of all tips in millimeters per second, `rhythm` the mean load of reading per note and
`pattern` the share of notes that start while another finger works. `total` puts the loads together. -/
structure Rating where
  total : Rat
  density : Nat
  movement : Rat
  rhythm : Rat
  pattern : Rat
  deriving Repr, DecidableEq, Inhabited

/-- The number for a list of loads: three parts of the mean of the hardest quarter of all seconds and one part of the mean of all seconds. A short hard place counts, and an easy verse does not hide it. -/
def climbOf (rows : List (Nat × Nat)) : Rat :=
  match rows.head?,rows.getLast? with
  | some a,some z =>
    let seconds := (z.1-a.1)/1000+1
    let sums := rows.foldl (fun (t : Array Nat) (at_,x) => t.modify ((at_-a.1)/1000) (· + x)) (Array.replicate seconds 0)
    let sorted := sums.toList.mergeSort (fun x y => y ≤ x)
    let mean (l : List Nat) : Rat := (l.sum : Nat)/(max 1 l.length : Nat)
    (3*mean (sorted.take ((seconds+3)/4)) + mean sorted)/4
  | _,_ => 0

/-- Rests in a chart: stretches of at least `least` seconds in which no second has more load than `most`, as the first second after the first note and the length. A held note with an easy hand counts as rest here, and
`Chart.pauses` finds times without any note. -/
def calm (rows : List (Nat × Nat)) (most least : Nat) : List (Nat × Nat) :=
  match rows.head?,rows.getLast? with
  | some a,some z =>
    let sums := rows.foldl (fun (t : Array Nat) (at_,x) => t.modify ((at_-a.1)/1000) (· + x)) (Array.replicate ((z.1-a.1)/1000+1) 0)
    let (out,from_,stop) := sums.toList.foldl (fun ((out,from_,i) : List (Nat × Nat) × Nat × Nat) x =>
      if x ≤ most then (out,from_,i+1) else (if 0 < least && from_+least ≤ i then (from_,i-from_) :: out else out,i+1,i+1)) ([],0,0)
    (if 0 < least && from_+least ≤ stop then (from_,stop-from_) :: out else out).reverse
  | _,_ => []

/-- The way of all tips on the screen, in tenths of a millimeter. A rested finger moves too. -/
def Plan.way (p : Plan) (h : Hands) (s : Screen) (hits : List Hit) : Nat :=
  let rows := (hits.zip p.fingers).map fun (n,f) => (f,h.grip s n)
  let steps (l : List (Nat × Int)) : Nat := ((l.zip l.tail).map fun (a,b) => (b.2-a.2).natAbs).sum
  ((List.range h.fingers.length).map fun i => steps ((rows.filter (·.1 = i)).flatMap (·.2.points))).sum

/-- The loads of hands and reading together, with their times. -/
def Chart.loads (c : Chart) (p : Plan) (r : Reading := {}) : List (Nat × Nat) := (p.rows c.hits).zipWith (fun (t,x) y => (t,x+y)) (c.reading r)

def Chart.rate (c : Chart) (p : Plan) (h : Hands) (s : Screen) (r : Reading := {}) : Rating :=
  let hits := c.hits
  let n : Rat := (max 1 hits.length : Nat)
  let time : Rat := (max 1 (((hits.getLast?).map (·.stop)).getD 0 - ((hits.head?).map (·.start)).getD 0) : Nat)
  let patterns := c.patterns
  let work := c.notes.countP fun n => patterns.any fun (b,q) => b = n.beat && (q = .chord || q = .busy)
  {total := climbOf (c.loads p r),density := (peak (hits.map fun n => (n.start,1))).2,movement := (p.way h s hits : Rat)*100/time,rhythm := ((c.reading r).sum : Nat)/n,pattern := (work : Rat)/n}

/-- What each level promises: level `n` stands for the difficulty `base + step*n`. -/
structure Scale where
  base : Rat
  step : Rat
  deriving Repr, DecidableEq, Inhabited

/-- One chart in a list of levels. -/
structure Entry where
  name : String
  level : Nat
  total : Rat
  deriving Repr, DecidableEq, Inhabited

/-- Charts whose difficulty is more than `slack` levels away from the shown level, with the level that fits. -/
def Scale.mislabeled (s : Scale) (l : List Entry) (slack : Rat := 1) : List (String × Rat) :=
  l.filterMap fun e => let fit := (e.total-s.base)/s.step; if slack < (fit-e.level).abs then some (e.name,fit) else none

/-- Pairs in which the chart with the lower level is the harder one by more than the factor `slack`. -/
def inverted (l : List Entry) (slack : Rat := 1) : List (String × String) :=
  l.flatMap fun a => l.filterMap fun b => if a.level < b.level && b.total*slack < a.total then some (a.name,b.name) else none

/-- Neighbors in the order of difficulty with a step above the factor `most`. A player who masters the first one finds no chart in between. -/
def gaps (l : List Entry) (most : Rat) : List (String × String) :=
  let l := l.mergeSort fun a b => a.total ≤ b.total
  (l.zip l.tail).filterMap fun (a,b) => if a.total*most < b.total then some (a.name,b.name) else none

theorem inverted_nil {l : List Entry} {slack : Rat} (h : inverted l slack = []) {a b : Entry} (ha : a ∈ l) (hb : b ∈ l) (lower : a.level < b.level) :
    a.total ≤ b.total*slack := by
  have := List.filterMap_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h a ha) b hb
  simp only [lower,decide_true,Bool.true_and,decide_eq_true_eq,ite_eq_right_iff,reduceCtorEq,imp_false] at this
  exact Rat.not_lt.mp this
end Gamelib.LaneChart
