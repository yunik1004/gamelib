
/-! Write the notes of a lane game as data and compare them with the music.

Notes come down in `lanes` lanes, counted from zero on the left. Positions are exact beats from the start of the song. `Song.ms` turns them into whole milliseconds and rounds up.
The music is data too: each section states its strain and the places in the bar that the music stresses. The checks compare the notes with these statements. They hear nothing, so ears must judge whether the
statements are right and whether the chart feels like the song. -/

namespace Gamelib.LaneChart

/-- One note. `path` holds the later points of a held note as beats after `beat` and lanes. The finger moves in a straight line between two points. `flick` asks for a flick at the
end of the note. -/
structure Note where
  beat : Rat
  lane : Nat
  path : List (Rat × Nat) := []
  flick : Bool := false
  deriving Repr, DecidableEq, Inhabited

inductive Kind where | tap | flick | hold | slide
  deriving Repr, DecidableEq, Inhabited

namespace Note
/-- A held note that stays in its lane is a hold, and any other held note is a slide. -/
def kind (n : Note) : Kind := if n.path.isEmpty then (if n.flick then .flick else .tap) else if n.path.all (·.2 = n.lane) then .hold else .slide
/-- The beat of the last point. -/
def stop (n : Note) : Rat := n.beat + ((n.path.getLast?).map (·.1)).getD 0
/-- All points as beats of the song and lanes. -/
def knots (n : Note) : List (Rat × Nat) := (n.beat,n.lane) :: n.path.map fun (b,l) => (n.beat+b,l)
/-- The place of the finger at a beat, in lanes. Before the note and after it the finger stays at the first or last point. -/
def laneAt (n : Note) (b : Rat) : Rat := go n.lane n.knots
where
  go (x : Rat) : List (Rat × Nat) → Rat
    | (s,x₀) :: (t,x₁) :: l => if b < s then x else if b < t then x₀ + (x₁-x₀ : Rat)*(b-s)/(t-s) else go x₁ ((t,x₁) :: l)
    | [(_,x₁)] => if b < n.beat then n.lane else x₁
    | [] => x
def shift (n : Note) (by_ : Rat) : Note := {n with beat := n.beat+by_}
/-- The same note for swapped hands. -/
def mirror (lanes : Nat) (n : Note) : Note := {n with lane := lanes-1-n.lane, path := n.path.map fun (b,l) => (b,lanes-1-l)}

theorem mirror_mirror {lanes : Nat} {n : Note} (h : n.lane < lanes) (hp : ∀ p ∈ n.path, p.2 < lanes) : (n.mirror lanes).mirror lanes = n := by
  obtain ⟨b,l,p,f⟩ := n
  simp only [mirror,List.map_map,Note.mk.injEq,true_and,and_true]
  refine ⟨by simp only at h; omega,?_⟩
  conv => rhs; rw [← List.map_id p]
  refine List.map_congr_left fun x m => ?_
  have := hp x m
  simp only [Function.comp,id]
  exact Prod.ext rfl (by simp only; omega)
end Note

/-- A part of the song. `strain` runs from zero to ten and says how much the music pushes. `accents` holds the stressed places of each bar as beats from its start. -/
structure Section where
  name : String
  beats : Nat
  strain : Nat
  accents : List Rat := [0]
  deriving Repr, DecidableEq, Inhabited

/-- `lead` is the time before the first beat in milliseconds. `changes` lists later tempos as pairs of a beat and beats per minute. `preview` is a span of beats that the song menu repeats. -/
structure Song where
  name : String
  bpm : Rat
  changes : List (Rat × Rat) := []
  bar : Nat := 4
  lead : Nat := 2000
  sections : List Section
  preview : Rat × Rat
  deriving Repr, DecidableEq, Inhabited

namespace Song
variable (s : Song)

/-- The milliseconds from the start of the lead to a beat. A tempo that is not positive does not count, and `Chart.issues` reports it. The changes must rise. -/
def timeAt (beat : Rat) : Rat :=
  let bpm : Rat := if 0 < s.bpm then s.bpm else 60
  let (b,t,bpm) := s.changes.foldl (init := ((0 : Rat),(s.lead : Rat),bpm)) fun (b,t,bpm) (c,next) =>
    if 0 < next && c < beat then (c,t+(c-b)*60000/bpm,next) else (b,t,bpm)
  t+(beat-b)*60000/bpm
/-- The first whole millisecond at or after a beat. -/
def due (beat : Rat) : Nat := (s.timeAt beat).ceil.toNat
def beats : Nat := (s.sections.map (·.beats)).sum
/-- Length in milliseconds from the start of the lead to the last beat. -/
def length : Nat := s.due s.beats
/-- Each section with its first beat. -/
def starts : List (Section × Nat) := (s.sections.foldl (fun (out,b) x => ((x,b) :: out,b+x.beats)) (([] : List (Section × Nat)),0)).1.reverse
def sectionAt? (beat : Rat) : Option (Section × Nat) := s.starts.find? fun (x,b) => (b : Rat) ≤ beat && beat < ((b+x.beats : Nat) : Rat)
/-- The place in the bar. Bars are counted from the start of the section. -/
def inBar (start : Nat) (beat : Rat) : Rat := let b := beat-start; if s.bar = 0 then b else b - s.bar*((b/s.bar).floor : Rat)

/-- Put bars of notes into the sections. `parts` holds one list of bars for each section. Beats count from the start of the bar, and a short list of bars starts again until the section is full. -/
def fill (parts : List (List (List Note))) : List Note :=
  (s.starts.zip parts).flatMap fun ((x,start),bars) =>
    (List.range (x.beats/max 1 s.bar)).flatMap fun k => ((bars[k % max 1 bars.length]?).getD []).map (·.shift ((start+k*s.bar : Nat) : Rat))

inductive PreviewIssue where
  | outside
  /-- The loop is not a whole number of bars, so the beat jumps at the seam. -/
  | bars
  /-- The loop does not start with a section. -/
  | start
  /-- The loop is no whole number of samples, so the player must insert or drop a part of a sample. -/
  | samples
  /-- The tempo changes in the loop. -/
  | tempo
  | length (milliseconds : Nat)
  deriving Repr, DecidableEq

/-- Check the loop of the song menu. `low` and `high` limit its length in milliseconds and `rate` is the sample rate. The check cannot hear a tail of reverb that the seam cuts. -/
def previewIssues (low high : Nat) (rate : Nat := 48000) : List PreviewIssue :=
  let (a,b) := s.preview
  let bpm := ((s.changes.filter (·.1 ≤ a)).getLast?.map (·.2)).getD s.bpm
  let long : Rat := (b-a)*60000/bpm
  (if a < 0 || b ≤ a || (s.beats : Rat) < b then [.outside] else []) ++
  (if ((b-a)/(max 1 s.bar : Nat)).den ≠ 1 then [.bars] else []) ++
  (if s.starts.any fun (_,x) => (x : Rat) = a then [] else [.start]) ++
  (if (long*rate/1000).den ≠ 1 then [.samples] else []) ++
  (if s.changes.any fun (x,_) => a < x && x < b then [.tempo] else []) ++
  if long < low || (high : Rat) < long then [.length long.floor.toNat] else []
end Song

/-- One chart of a song. `level` is the number that the player sees. -/
structure Chart where
  song : Song
  name : String
  level : Nat
  notes : List Note
  deriving Repr, Inhabited

/-- A note in milliseconds. `row` is its position in the chart. `path` holds the later points. -/
structure Hit where
  row : Nat
  start : Nat
  lane : Nat
  path : List (Nat × Nat) := []
  flick : Bool := false
  deriving Repr, DecidableEq, Inhabited

def Hit.stop (h : Hit) : Nat := ((h.path.getLast?).map (·.1)).getD h.start

inductive Issue where
  | empty
  /-- A tempo must be positive, and the changes must rise. -/
  | tempo
  | lane (row : Nat)
  /-- The points of a held note must move forward in time. -/
  | path (row : Nat)
  /-- The note starts, turns or ends between the allowed parts of a beat. -/
  | offGrid (row : Nat)
  /-- The note is before the one above it in the list. -/
  | order (row : Nat)
  | outside (row : Nat)
  /-- Two notes need the same place at the same time. -/
  | crowded (first second : Nat)
  deriving Repr, DecidableEq

/-- Two notes come nearer than one lane while both are active, or their paths cross. -/
def Note.meets (a b : Note) : Bool :=
  let lo := max a.beat b.beat
  let hi := min a.stop b.stop
  if hi < lo then false else
  let times := (lo :: hi :: (a.knots ++ b.knots).map (·.1)).filter fun t => lo ≤ t && t ≤ hi
  let d := times.map fun t => a.laneAt t - b.laneAt t
  d.any (fun x => -1 < x && x < 1) || (d.any (· < 0) && d.any (0 < ·))

namespace Chart
variable (c : Chart)

/-- The notes in milliseconds, in the order of the chart. -/
def hits : List Hit :=
  let m := c.song
  c.notes.zipIdx.map fun (n,row) => {row,start := m.due n.beat,lane := n.lane,path := n.path.map fun (b,l) => (m.due (n.beat+b),l),flick := n.flick}

/-- Find errors in the data. `parts` lists the allowed divisions of a beat, for example 4 for sixteenth notes and 3 for triplets. -/
def issues (lanes : Nat) (parts : List Nat := [4]) : List Issue :=
  let onGrid (b : Rat) : Bool := parts.any fun p => (b*p).den = 1
  let rows := c.notes.zipIdx
  (if c.notes.isEmpty then [.empty] else []) ++
  (if c.song.bpm ≤ 0 || c.song.changes.any (·.2 ≤ 0) || !(c.song.changes.map (·.1)).Pairwise (· < ·) then [.tempo] else []) ++
  (rows.flatMap fun (n,i) =>
    (if n.knots.any (lanes ≤ ·.2) then [.lane i] else []) ++
    (if (n.knots.zip n.knots.tail).any fun (a,b) => b.1 ≤ a.1 then [.path i] else []) ++
    (if n.knots.all (onGrid ·.1) then [] else [.offGrid i]) ++
    (if n.beat < 0 || (c.song.beats : Rat) < n.stop then [.outside i] else [])) ++
  ((rows.zip rows.tail).filterMap fun ((a,_),(b,j)) => if b.beat < a.beat then some (.order j) else none) ++
  crowds rows
where
  crowds : List (Note × Nat) → List Issue
    | [] => []
    | (a,i) :: l => ((l.takeWhile fun (b,_) => b.beat ≤ a.stop).filterMap fun (b,j) => if a.meets b then some (.crowded i j) else none) ++ crowds l

/-! ## Music -/

/-- The share of notes that start on an accent of their section. -/
def onAccent : Rat :=
  let good := c.notes.countP fun n => (c.song.sectionAt? n.beat).any fun (x,start) => x.accents.contains (c.song.inBar start n.beat)
  (good : Rat)/c.notes.length

/-- The share of the accents that have a note, for each section. A section without accents gives zero. -/
def covered : List (String × Rat) :=
  c.song.starts.map fun (x,start) =>
    let places := (List.range (x.beats/max 1 c.song.bar)).flatMap fun k => x.accents.map (· + ((start+k*c.song.bar : Nat) : Rat))
    let beats := (c.notes.map (·.beat)).filter fun b => (start : Rat) ≤ b && b < ((start+x.beats : Nat) : Rat)
    (x.name,(places.countP beats.contains : Rat)/places.length)

/-- Notes in a second for each section. -/
def density : List (Section × Rat) :=
  let m := c.song
  c.song.starts.map fun (x,start) =>
    let stop := start+x.beats
    let n := c.notes.countP fun n => (start : Rat) ≤ n.beat && n.beat < (stop : Rat)
    (x,(n*1000 : Nat)/(m.timeAt stop - m.timeAt start))

/-- Pairs of sections whose strain rises while the density falls. The second section must reach `share` of the density of the first one. -/
def against (share : Rat := 1) : List (String × String) :=
  let l := c.density
  l.flatMap fun (x,a) => l.filterMap fun (y,b) => if x.strain < y.strain && b < a*share then some (x.name,y.name) else none

/-- Times without any note, as first and last millisecond. A held note counts as a note. -/
def pauses (least : Nat) : List (Nat × Nat) :=
  let first := (c.hits.head?.map (·.start)).getD 0
  ((c.hits.foldl (fun (out,busy) h => (if busy+least ≤ h.start then (busy,h.start) :: out else out,max busy h.stop)) (([] : List (Nat × Nat)),first)).1).reverse

/-- The longest time in milliseconds between two pauses. -/
def push (least : Nat) : Nat :=
  let first := (c.hits.head?.map (·.start)).getD 0
  let last := c.hits.foldl (fun m h => max m h.stop) first
  let p := c.pauses least
  ((((first,first) :: p).zip (p ++ [(last,last)])).map fun (a,b) => b.1-a.2).foldl max 0

/-! ## Other versions of a chart -/

/-- The chart for swapped hands. -/
def mirror (lanes : Nat) : Chart := {c with name := c.name ++ " mirrored",notes := c.notes.map (·.mirror lanes)}

/-- An easier version for one finger. It keeps a note only if the last kept one ended at least `gap` beats before, and it moves each note to a lane at most `step` lanes away from the
last one. -/
def single (gap : Rat) (step : Nat) : Chart :=
  let near (x l : Nat) : Nat := max (x-step) (min (x+step) l)
  -- A slide keeps its shape, as far as the steps allow.
  let put (n : Note) (l : Nat) : Note :=
    {n with lane := l,path := (n.path.foldl (fun (out,y) (b,k) => ((b,near y k) :: out,near y k)) (([] : List (Rat × Nat)),l)).1.reverse}
  let out := c.notes.foldl (fun (out : List Note) n => match out with
    | [] => [put n n.lane]
    | p :: _ => if n.beat < p.stop+gap then out else put n (near (((p.path.getLast?).map (·.2)).getD p.lane) n.lane) :: out) []
  {c with name := c.name ++ " with one finger",notes := out.reverse}
end Chart
end Gamelib.LaneChart
