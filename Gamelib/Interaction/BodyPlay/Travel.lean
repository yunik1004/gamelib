import Gamelib.Core.Angle
import Gamelib.Interaction.BodyPlay.Basic

/-! Ways to move through a world with a headset, an estimate of the discomfort, and the distance and the size of things for the eyes.

**What the estimate says.** The theory of sensory conflict (Reason and Brand, "Motion Sickness", 1975) says that people feel sick if the eyes report a motion that the body does not feel.
`Unease.add` counts this conflict
in points. All weights and all limits are estimates of this library. No study confirms the points. Use them to compare two ways to move, and to find the worst scene before a test. **A low number
never shows that people
feel well.** Only a test with people can tell, with many people, with breaks and with a way to stop at any moment. The same is true for `Optics`: the eyes focus at one distance in most headsets
while they turn to another one (Hoffman and
others, 2008), but the limits here are estimates. -/

namespace Gamelib.BodyPlay

/-! ## Motion that the player sees and motion that the player feels -/

/-- A stretch of time with one motion. Speeds are millimeters in a second, and turns are degrees in a second. `jolt` is a change of the seen speed at the start that the body does not feel.
`hidden` is the share of the view that
is dark at the edge while the picture moves. -/
structure Moment where
  ms : Nat
  seen : Nat := 0
  felt : Nat := 0
  turnSeen : Nat := 0
  turnFelt : Nat := 0
  jolt : Nat := 0
  hidden : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Points for the conflict. `slide` counts for one meter in a second during one second, `spin` for 90 degrees in a second during one second, and `jerk` for a jolt of one meter in a second.
`ease` goes away in each second without a conflict.
A frame rate below `frames` makes each point larger by its missing share, four times. -/
structure Unease where
  slide : Nat := 5
  spin : Nat := 24
  jerk : Nat := 4
  ease : Nat := 2
  frames : Nat := 90
  /-- The share of the points that a completely dark edge takes away. -/
  shade : Nat := 600
  limit : Nat := 100
  deriving Repr, DecidableEq, Inhabited

/-- The points of one moment, in thousandths. `frames` is the frame rate of the game. -/
def Unease.points (u : Unease) (frames : Nat) (m : Moment) : Nat :=
  let gap (a b : Nat) := max a b-min a b
  let raw := u.slide*gap m.seen m.felt*m.ms/1000+u.spin*gap m.turnSeen m.turnFelt*m.ms/90+u.jerk*m.jolt
  raw*(1000-m.hidden*u.shade/1000)/1000*(1000+4000*(u.frames-frames)/max 1 u.frames)/1000
/-- The sum after one moment for a person who is `tender` thousandths as sensitive as the middle one. -/
def Unease.add (u : Unease) (frames tender : Nat) (sum : Nat) (m : Moment) : Nat :=
  let p := u.points frames m*tender/1000
  if p = 0 then sum-u.ease*m.ms else sum+p

/-- Motion that the body feels in full gives no points. -/
theorem Unease.points_felt (u : Unease) (frames ms speed turn hidden : Nat) : u.points frames {ms,seen := speed,felt := speed,turnSeen := turn,turnFelt := turn,hidden} = 0 := by simp [points]

/-- How the player goes through the world. -/
inductive Way where
  /-- Real steps in the room. -/
  | steps (speed : Nat := 900)
  /-- Jumps without a motion between them. -/
  | blink (hop pause : Nat)
  /-- A smooth motion by a stick, with a dark edge. -/
  | drive (speed : Nat) (hidden : Nat := 0)
  deriving Repr, DecidableEq, Inhabited
/-- How the player turns. -/
inductive Spin where
  | body | snap (degrees pause : Nat) | smooth (rate : Nat) (hidden : Nat := 0)
  deriving Repr, DecidableEq, Inhabited

/-- A straight part of a route, after a turn on the spot. -/
structure Leg where
  long : Nat
  turn : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The moments of one leg. -/
def Leg.moments (l : Leg) (w : Way) (s : Spin) : List Moment :=
  (if l.turn = 0 then [] else match s with
    | .body => [{ms := l.turn*1000/120,turnSeen := 120,turnFelt := 120}]
    | .snap d p => [{ms := (l.turn+d-1)/max 1 d*p}]
    | .smooth r h => [{ms := l.turn*1000/max 1 r,turnSeen := r,hidden := h}]) ++
  if l.long = 0 then [] else match w with
    | .steps v => [{ms := l.long*1000/max 1 v,seen := v,felt := v}]
    | .blink h p => [{ms := (l.long+h-1)/max 1 h*p}]
    | .drive v h => [{ms := l.long*1000/max 1 v,seen := v,jolt := 2*v,hidden := h}]
/-- The time of a route, and the highest and the last sum of points in thousandths. -/
def journey (u : Unease) (frames tender : Nat) (l : List Moment) (start : Nat := 0) : Nat × Nat × Nat :=
  l.foldl (fun (t,top,sum) m => let sum := u.add frames tender sum m; (t+m.ms,max top sum,sum)) (0,start,start)

/-! ## The eyes -/

/-- The lenses of a headset. `focus` is the distance at which the picture is sharp. `strain` is the greatest difference between the focus and the distance of a thing, in thousandths of a diopter,
for a thing that the player
reads or aims at. `letter` is the least height of a letter in minutes of arc. `low` and `high` limit the angle of a sign to the level of the eyes, in degrees. -/
structure Optics where
  focus : Nat := 1500
  strain : Nat := 700
  letter : Nat := 50
  low : Nat := 35
  high : Nat := 20
  deriving Repr, DecidableEq, Inhabited

/-- A text or a thing that the player looks at. `at_` counts from the eyes. A thing without letters has the letter zero. -/
structure Sign where
  name : String
  at_ : Vec3
  letter : Nat := 0
  deriving Repr, DecidableEq, Inhabited

inductive Sign.Issue where
  | near (sign : String) (strain : Nat)
  | small (sign : String) (minutes : Nat)
  | neck (sign : String)
  deriving Repr, DecidableEq, Inhabited

/-- The difference between the focus and the distance, in thousandths of a diopter. -/
def Optics.clash (o : Optics) (distance : Nat) : Nat := let (a,b) := (1000000/max 1 distance,1000000/max 1 o.focus); max a b-min a b
/-- The height of a letter in minutes of arc. -/
def arc (letter distance : Nat) : Nat := (120*Angle.degrees (letter.toFloat/(2*(max 1 distance).toFloat)).atan).round.toUInt64.toNat
/-- Things that are too near for the eyes, letters that are too small, and signs that bend the neck. A sign far away is a problem only if its letters are small, because the eyes turn little more
after a few meters. -/
def Optics.issues (o : Optics) (l : List Sign) : List Sign.Issue := l.flatMap fun s =>
  let d := size s.at_
  let tilt := Angle.degrees (Float.atan2 s.at_.y.toInt64.toFloat (FlatGround.length s.at_.x s.at_.z).toFloat)
  (if d < o.focus && o.strain < o.clash d then [.near s.name (o.clash d)] else []) ++
  (if s.letter != 0 && arc s.letter d < o.letter then [.small s.name (arc s.letter d)] else []) ++
  if o.high.toFloat < tilt || tilt < -o.low.toFloat then [.neck s.name] else []

end Gamelib.BodyPlay
