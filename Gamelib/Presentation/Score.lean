/-! Write a piece of music as text and check it. A tone is a degree of the key, so one line gives the same melody in each key. The checks read the length of each bar,
the range, tones outside the key and the step from the end of a loop to its start. No check can tell whether a melody is good. Play it. -/

namespace Gamelib.Score

/-- A tone with its length in steps. A pitch counts half tones, and 60 is the middle C. A tone without a pitch is a rest. -/
structure Tone where
  pitch : Option Int
  steps : Nat
  deriving Repr, DecidableEq, Inhabited
abbrev Bar := List Tone

/-- A key: the pitch of degree 1 and the half tones of the seven degrees above it. -/
structure Key where
  root : Int
  scale : List Nat
  deriving Repr, DecidableEq, Inhabited
def major : List Nat := [0,2,4,5,7,9,11]
def minor : List Nat := [0,2,3,5,7,8,10]
def dorian : List Nat := [0,2,3,5,7,9,10]
/-- Degree 8 lies one octave above degree 1, and degree 0 is the last degree below it. -/
def Key.pitch (k : Key) (degree : Int) : Int := k.root + 12*((degree-1)/7) + (k.scale.getD ((degree-1)%7).toNat 0 : Nat)
/-- The three tones of the chord on a degree. -/
def Key.chord (k : Key) (degree : Int) : List Int := [degree,degree+2,degree+4].map k.pitch
def Key.holds (k : Key) (pitch : Int) : Bool := k.scale.contains ((pitch-k.root)%12).toNat

private def cut (s : String) (c : Char) : List String := (s.split (· == c)).toList.map (·.toString)

/-- A sign with its length: `5.4` lasts four steps, and `5` lasts two. -/
def sign? (s : String) : Option (String × Nat) := match cut s '.' with
  | [a] => some (a,2)
  | [a,n] => n.toNat?.map (a,·)
  | _ => none
/-- Bars stand between `|`, and signs stand between spaces. -/
def signs? (s : String) : Option (List (List (String × Nat))) := (cut s '|').mapM fun b => ((cut b ' ').filter (· != "")).mapM sign?

/-- One tone: `5` is degree 5, `#4` and `b7` are half a tone beside the degree, and `_` is a rest. -/
def Key.tone? (k : Key) (s : String × Nat) : Option Tone :=
  if s.1 == "_" then some ⟨none,s.2⟩ else
  let (move,rest) : Int × String := if s.1.startsWith "#" then (1,(s.1.drop 1).toString) else if s.1.startsWith "b" then (-1,(s.1.drop 1).toString) else (0,s.1)
  rest.toInt?.map fun d => ⟨some (k.pitch d + move),s.2⟩
/-- Read a melody. A sign with an error gives nothing. -/
def read? (k : Key) (s : String) : Option (List Bar) := do (← signs? s).mapM fun b => b.mapM k.tone?

/-- Repeat a figure on the chord of each bar. In the figure, 1, 2 and 3 are the three tones of the chord, 4 is the first one an octave above, and so on. -/
def figure? (k : Key) (chords : List Int) (figure : String) : Option (List Bar) := do
  let bars ← signs? figure
  if bars.isEmpty then none else
  chords.zipIdx.mapM fun (d,i) => (bars.getD (i % bars.length) []).mapM fun (s,n) =>
    if s == "_" then some ⟨none,n⟩ else s.toNat?.map fun t => ⟨some (k.pitch (d + 2*((t-1)%3 : Nat) + 7*((t-1)/3 : Nat))),n⟩

def lengthOf (b : Bar) : Nat := (b.map (·.steps)).sum
def pitches (l : List Bar) : List Int := l.flatten.filterMap (·.pitch)
/-- The numbers of the bars with another length than `steps`. -/
def uneven (steps : Nat) (l : List Bar) : List Nat := (l.zipIdx.filter fun (b,_) => lengthOf b != steps).map (·.2)
/-- The lowest and the highest pitch. -/
def span (l : List Bar) : Option (Int × Int) := match pitches l with
  | [] => none
  | p :: ps => some (ps.foldl min p,ps.foldl max p)
def within (low high : Int) (l : List Bar) : Bool := (span l).all fun (a,b) => low ≤ a && b ≤ high
/-- The number of tones outside the key in each bar. -/
def foreign (k : Key) (l : List Bar) : List Nat := l.map fun b => (b.filterMap (·.pitch)).countP (!k.holds ·)
/-- The bars whose first tone does not belong to the chord of the bar. -/
def rough (k : Key) (chords : List Int) (l : List Bar) : List Nat := ((l.zip chords).zipIdx.filter fun ((b,d),_) => match b.filterMap (·.pitch) with
  | [] => false | p :: _ => !(k.chord d).any fun q => (p-q)%12 == 0).map (·.2)
/-- The distances between neighbors. -/
def leaps (l : List Bar) : List Int := let p := pitches l; (p.zip p.tail).map fun (a,b) => b-a
/-- The distance from the last tone to the first one of the next round. -/
def seam (l : List Bar) : Nat := match pitches l with | [] => 0 | p :: ps => (p-ps.getLastD p).natAbs
/-- The melody without its height: the distances and the lengths. Two equal shapes sound alike in any key. -/
def shape (l : List Bar) : List (Int × Nat) := match l.flatten with
  | [] => []
  | t :: ts => (ts.foldl (fun (acc,last) x => match x.pitch with
    | none => ((100,x.steps) :: acc,last)
    | some p => ((p-last,x.steps) :: acc,p)) ([(0,t.steps)],t.pitch.getD 0)).1.reverse
/-- The seconds of one round. `steps` is the number of steps in one beat. -/
def seconds (tempo steps : Nat) (l : List Bar) : Rat := (60*(l.map lengthOf).sum : Nat)/(tempo*steps : Nat)
end Gamelib.Score
