import Gamelib.Space.FlatGround
import Gamelib.Space.Space3
import Gamelib.Verification.Balance.Sample

/-! The body of a player with a headset: where the shoulders, the eyes and the hands are, how far and how fast they move, and how an aimed movement errs.

Lengths are millimeters, times are milliseconds, speeds are millimeters in a second, and shares are thousandths. `x` points to the right of the player, `y` up from the floor and `z` ahead.

**Facts and estimates.** The default shares of `Shape` for the eyes, the shoulders and the arm are the segment lengths of Drillis and Contini (1966), as Winter prints them in "Biomechanics and
Motor Control of Human
Movement". They describe a mean adult. Children and many adults differ, so measure the player if you can. `Skill.spread` uses the law of Fitts (1954) in the form of MacKenzie, with 4.133 standard
deviations for the
width of the target. All other numbers of this folder are estimates: speeds, pushes, ranges, `Skill`, `Toil` and the whole share for a seated body. -/

namespace Gamelib.BodyPlay
open FlatGround (root)

/-! ## Vectors -/

/-- The length of a vector, rounded down. -/
@[inline] def size (v : Vec3) : Nat := root (v.x.natAbs*v.x.natAbs+v.y.natAbs*v.y.natAbs+v.z.natAbs*v.z.natAbs)
@[inline] def far (a b : Vec3) : Nat := size (a-b)
/-- A part `n/d` of a vector, rounded toward zero. -/
@[inline] def part (v : Vec3) (n d : Int) : Vec3 := ⟨(v.x*n).tdiv d,(v.y*n).tdiv d,(v.z*n).tdiv d⟩
/-- A vector with the direction of `v` and this length. Zero stays zero. -/
@[inline] def sized (v : Vec3) (long : Nat) : Vec3 := let n := size v; if n = 0 then ⟨0,0,0⟩ else part v long n
@[inline] def capped (v : Vec3) (long : Nat) : Vec3 := if size v ≤ long then v else sized v long
@[inline] def dot (a b : Vec3) : Int := a.x*b.x+a.y*b.y+a.z*b.z
/-- The angle between two vectors is at most the angle with this cosine in thousandths. The zero vector has no direction. -/
def along (a b : Vec3) (cosine : Int) : Bool := let n := size a*size b; n != 0 && cosine*(n : Int) ≤ 1000*dot a b
/-- The distance from `p` to the line from `a` to `b` is at most `r`. -/
def near (p a b : Vec3) (r : Nat) : Bool :=
  let f (n : Int) : Float := n.toInt64.toFloat
  let (d,q) := (b-a,p-a)
  let (dd,dq) := (f (dot d d),f (dot d q))
  let t := if dd == 0 then 0 else max 0 (min 1 (dq/dd))
  let (x,y,z) := (f q.x-t*f d.x,f q.y-t*f d.y,f q.z-t*f d.z)
  x*x+y*y+z*z ≤ f (r*r : Nat)

/-! ## The body -/

inductive Side where | left | right deriving Repr, DecidableEq, Inhabited
def Side.other : Side → Side | .left => .right | .right => .left
/-- Minus one for the left side, and one for the right side. -/
def Side.sign : Side → Int | .left => -1 | .right => 1

/-- The hands that an action needs. -/
inductive Which where | left | right | both deriving Repr, DecidableEq, Inhabited
def Which.uses : Which → Side → Bool | .both,_ | .left,.left | .right,.right => true | _,_ => false
def Side.which : Side → Which | .left => .left | .right => .right

/-- The parts of a body as shares of its height. See the head of this file for the source. `sit` is the place of the seat in a standing body, and it is an estimate. `arm` goes from the shoulder
to the grip. -/
structure Shape where
  eye : Nat := 936
  shoulder : Nat := 818
  wide : Nat := 129
  arm : Nat := 386
  sit : Nat := 480
  deriving Repr, DecidableEq, Inhabited

/-- A player as the game can measure or ask for them. -/
structure Body where
  name : String
  height : Nat := 1700
  shape : Shape := {}
  /-- The height of the seat, or nothing for a standing player. -/
  seat : Option Nat := none
  /-- The hands that can hold a tool. -/
  hands : List Side := [.left,.right]
  main : Side := .right
  /-- The highest place of the hand above the shoulder, as a share of the arm. Zero stops at the shoulder. -/
  raise : Nat := 1000
  /-- How far a hand goes past the middle of the body to the other side, as a share of the arm. -/
  cross : Nat := 450
  /-- How far the head goes down, and to each side. -/
  duck : Nat := 500
  lean : Nat := 400
  /-- The highest speed of a hand and the most that it changes in a second. -/
  speed : Nat := 4500
  push : Nat := 40000
  /-- The same two numbers for the head. -/
  headSpeed : Nat := 1400
  headPush : Nat := 7000
  /-- How slowly the arms get tired. A share of 500 gets tired two times as fast. -/
  stamina : Nat := 1000
  deriving Repr, DecidableEq, Inhabited

namespace Body
def level (b : Body) (share : Nat) : Nat := match b.seat with
  | none => b.height*share/1000
  | some s => s+b.height*(share-b.shape.sit)/1000
def eye (b : Body) : Nat := b.level b.shape.eye
def shoulder (b : Body) : Nat := b.level b.shape.shoulder
def arm (b : Body) : Nat := b.height*b.shape.arm/1000
/-- The shoulder of one side above the feet or the seat. -/
def joint (b : Body) (s : Side) : Vec3 := ⟨s.sign*(b.height*b.shape.wide/1000 : Nat),b.shoulder,0⟩
end Body

/-- A place for each body: shares of the arm from the point between the shoulders. A place above the shoulders shrinks with `Body.raise`, so a player who cannot lift the arms gets it lower. -/
structure Place where
  side : Int := 0
  up : Int := 0
  ahead : Int := 700
  deriving Repr, DecidableEq, Inhabited

def Body.spot (b : Body) (p : Place) : Vec3 :=
  let up := if 0 < p.up then p.up*min 1000 b.raise/1000 else p.up
  ⟨p.side*b.arm/1000,b.shoulder+up*b.arm/1000,p.ahead*b.arm/1000⟩

/-- How a hand gets to a place without a step. `easy` is not above the shoulder and within three quarters of the arm. -/
inductive Zone where | easy | stretched | out deriving Repr, DecidableEq, Inhabited
/-- The zone of a place for the grip of one hand, if the head has moved by `head`. -/
def Body.zone (b : Body) (s : Side) (p : Vec3) (head : Vec3 := ⟨0,0,0⟩) : Zone :=
  let d := p-(b.joint s+head)
  if !b.hands.contains s || b.arm < size d || (b.raise*b.arm/1000 : Nat) < d.y || s.sign*(p.x-head.x) < -((b.cross*b.arm/1000 : Nat) : Int) then .out
  else if d.y ≤ 0 && 1000*size d ≤ 750*b.arm then .easy else .stretched
/-- Pull a hand back to the nearest simple place that the arm allows. -/
def Body.hold (b : Body) (s : Side) (p head : Vec3) : Vec3 :=
  let least := -((b.cross*b.arm/1000 : Nat) : Int)
  let x := if s.sign*(p.x-head.x) < least then head.x+s.sign*least else p.x
  let j := b.joint s+head
  j+capped (⟨x,min p.y (j.y+(b.raise*b.arm/1000 : Nat)),p.z⟩-j) b.arm

/-! ## Motion -/

/-- One tick of a hand or a head that wants to stop at `goal`. The speed stays below `speed`, and it changes by at most `push` in a second. The answer is the new place and the new speed. -/
def glide (speed push ms : Nat) (p v goal : Vec3) : Vec3 × Vec3 :=
  if p == goal && v == ⟨0,0,0⟩ then (p,v) else
  let d := goal-p
  let n := size d
  let want := min (min speed (root (2*push*n))) (n*1000/max 1 ms)
  let v := v+capped (sized d want-v) (push*ms/1000)
  (p+part v ms 1000,v)
/-- The least time from rest to rest over a distance, in milliseconds. -/
def needs (speed push long : Nat) : Nat :=
  if push = 0 || speed = 0 then 1000000 else
  if long*push ≤ speed*speed then 2*root (long*1000000/push) else long*1000/speed+speed*1000/push
/-- From rest to the middle of the way. -/
def half (speed push long : Nat) : Nat := needs speed push long/2

/-! ## The player -/

/-- What the player does with the calls. `flails` waves both hands without a look, and `still` holds the arms straight ahead.
`keeps` plays well but never lets go of a thing to throw. -/
inductive Style where | plays | flails | still | keeps deriving Repr, DecidableEq, Inhabited

/-- How well a player moves. All numbers are estimates for a trial and no measurement. -/
structure Skill where
  name : String
  /-- The standard deviation of the time of a strike. -/
  beat : Nat
  /-- The habit of the player: the tool touches so many milliseconds after the call, or before it if the number is negative. A calibrated player has zero. -/
  offset : Int := 0
  /-- The share of a constant delay that the player sees and takes into account. Nobody can learn a delay that changes. -/
  adapts : Nat := 800
  /-- The law of Fitts: the time without distance, and the time for each doubling of distance against width. -/
  base : Nat := 60
  slope : Nat := 90
  /-- The error that stays with much time. -/
  steady : Nat := 15
  /-- The share of the speed and of the push of the body that this player uses. -/
  vigor : Nat := 700
  /-- The time from the first sight of a call to the first movement. -/
  wait : Nat := 280
  /-- In so many of 1000 calls the player strikes the wrong way: the side and the height of the way change places. -/
  slips : Nat := 0
  /-- The way of the hand in one strike as a share of the arm, and the bend of the wrist as a share of the tool. -/
  stroke : Nat := 700
  wrist : Nat := 250
  /-- The error of a throw as a share of its speed, in each direction. -/
  throws : Nat := 40
  /-- The most that the feet slip at one call along each axis. The feet also creep ahead by a third of it. -/
  drift : Nat := 6
  style : Style := .plays
  deriving Repr, DecidableEq, Inhabited

/-- The standard deviation of the end of a movement over `long` in `ms`. More time gives a smaller error, down to `steady`. -/
def Skill.spread (s : Skill) (long ms : Nat) : Nat :=
  let bits := (ms-s.base).toFloat/(max 1 s.slope).toFloat
  let width := long.toFloat/((2 : Float).pow (min 20 bits)-1+0.05)
  s.steady+min long (width/4.133).toUInt64.toNat

/-- A number near zero with this standard deviation: the sum of six dice. It never passes 4.3 standard deviations. -/
def bell (dice : Lab.Dice) (deviation : Nat) : Int × Lab.Dice := Id.run do
  let mut dice := dice
  let mut sum : Int := 0
  for _ in [0:6] do
    let (n,d) := dice.roll 2001
    sum := sum+n
    dice := d
  return (((sum-6000)*deviation).tdiv 1415,dice)

/-- A tool that goes straight ahead from the grip. A share `heavy` above one thousand makes the hand slower and tires it more. -/
structure Tool where
  name : String
  long : Nat
  radius : Nat := 20
  heavy : Nat := 1000
  deriving Repr, DecidableEq, Inhabited

/-- How an arm gets tired, in points of 1000 for each second. `hold` counts for an arm that is straight ahead, `over` is the share for an arm above the shoulder, and `move` counts for a hand with
a speed of one meter in a
second and grows with the square of the speed. `rest` goes away in each second. At 1000 points the arm has half of its push. This is an own simple model and no measured law. -/
structure Toil where
  hold : Nat := 14
  over : Nat := 1700
  move : Nat := 6
  rest : Nat := 7
  deriving Repr, DecidableEq, Inhabited

/-- The points of one second for a hand at `d` from the shoulder with this speed. -/
def Toil.gain (t : Toil) (b : Body) (w : Tool) (d : Vec3) (speed : Nat) : Nat :=
  let out := min 1000 (1000*root (d.x.natAbs*d.x.natAbs+d.z.natAbs*d.z.natAbs)/max 1 b.arm)
  let held := t.hold*out*(if 0 < d.y then t.over else 1000)/1000000
  (held+t.move*(speed*speed/1000)/1000)*w.heavy/max 1 b.stamina

/-! ## The headset and the room -/

/-- The headset. The game sees a hand `lag` later than it was there. This part of the delay is always the same. `jitter` is the standard deviation of a part that
changes from call to call. In `drops` of 1000 calls a hand is lost for `gone`, and a hand behind the eyes by more than `behind`
is always lost. -/
structure Rig where
  tick : Nat := 20
  lag : Nat := 30
  jitter : Nat := 5
  drops : Nat := 4
  gone : Nat := 400
  behind : Nat := 150
  frames : Nat := 90
  deriving Repr, DecidableEq, Inhabited

/-- Somebody who stands in the room between two times. -/
structure Guest where
  at_ : FlatGround.Point
  radius : Nat := 300
  from_ : Nat := 0
  to : Nat := 1000000000
  deriving Repr, DecidableEq, Inhabited

/-- The room of the player. The player begins at `spot` and looks along the second axis. `mat` is a ring that the player feels or sees: the player steps back to its middle after a step out of it.
While a guest is nearer
than `watch` to the player, the game waits. -/
structure Room where
  ground : FlatGround
  spot : FlatGround.Point := (0,0)
  guests : Array Guest := #[]
  mat : Option Nat := some 250
  watch : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A thing of this radius at a place of the player has room at this time. -/
def Room.clear (r : Room) (p : Vec3) (radius : Nat) (time : Option Nat := none) : Bool :=
  let (x,y) := (r.spot.1+p.x,r.spot.2+p.z)
  r.ground.free x y radius && !r.guests.any fun g => (time.all fun t => g.from_ ≤ t && t ≤ g.to) && FlatGround.square (x-g.at_.1) (y-g.at_.2) < (radius+g.radius)*(radius+g.radius)

/-- Without a guest, only the walls decide. -/
theorem Room.clear_empty (r : Room) (p : Vec3) (radius : Nat) (time : Option Nat) (empty : r.guests = #[]) :
    r.clear p radius time = r.ground.free (r.spot.1+p.x) (r.spot.2+p.z) radius := by simp [Room.clear,empty]

end Gamelib.BodyPlay
