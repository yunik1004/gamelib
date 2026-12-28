import Gamelib.Core.Decimal
/-! Balls and bodies with momentum on a flat field: a ball that rolls, flies and bounces off walls, a body that needs time to turn, and two bodies that crash by their masses. `Pitch` uses these parts, and so can a game of billiards, bumper cars or air hockey.

Lengths are millimeters in `Pitch`, but any whole unit works. Shares are thousandths. The middle of the field is the place zero. All numbers stay below the limits of 64 bits as long as lengths and speeds stay below one million. -/

namespace Gamelib.Momentum

/-! ## Places -/

structure Spot where
  x : Int := 0
  y : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- The root, rounded down. The root of a `Float` is the same on each machine. -/
@[inline] def root (n : Nat) : Nat := n.real.sqrt.toUInt64.toNat
/-- A share of a number in thousandths, rounded toward zero. The products use 64 bits, because larger whole numbers are slow. -/
@[inline] def part (n : Int) (share : Int) : Int := (n.toInt64*share.toInt64/1000).toInt
@[inline] def between (low high x : Int) : Int := if x < low then low else if high < x then high else x
/-- A chance or a share between zero and one thousand. -/
@[inline] def permille (x : Int) : Nat := (between 0 1000 x).toNat
theorem permille_le (x : Int) : permille x ≤ 1000 := by unfold permille between; split <;> (try split) <;> omega

namespace Spot
@[inline] def add (a b : Spot) : Spot := ⟨a.x+b.x,a.y+b.y⟩
@[inline] def sub (a b : Spot) : Spot := ⟨a.x-b.x,a.y-b.y⟩
@[inline] def scale (a : Spot) (s : Int) : Spot := ⟨part a.x s,part a.y s⟩
@[inline] def size (a : Spot) : Nat := let x := a.x.toInt64; let y := a.y.toInt64; (x*x+y*y).toFloat.sqrt.toUInt64.toNat
@[inline] def far (a b : Spot) : Nat := (a.sub b).size
/-- The same place in the eyes of a side. The second side sees a half turn. -/
@[inline] def seen (a : Spot) (first : Bool) : Spot := if first then a else ⟨-a.x,-a.y⟩
theorem seen_twice (a : Spot) (first : Bool) : (a.seen first).seen first = a := by cases first <;> simp [seen]
/-- A vector with the direction of `a` and this length. A zero vector stays zero. -/
def sized (a : Spot) (length : Int) : Spot :=
  let n := a.size.toInt64
  if n = 0 then {} else ⟨(a.x.toInt64*length.toInt64/n).toInt,(a.y.toInt64*length.toInt64/n).toInt⟩
/-- A vector that is at most this long. -/
@[inline] def capped (a : Spot) (length : Nat) : Spot := if a.size ≤ length then a else a.sized length
@[inline] def mix (a b : Spot) (s : Int) : Spot := a.add ((b.sub a).scale s)
/-- The least distance from `p` to the line from `a` to `b`, and the place of the nearest point on this line in thousandths. -/
def off (p a b : Spot) : Nat × Nat :=
  let x := b.x.toInt64-a.x.toInt64
  let y := b.y.toInt64-a.y.toInt64
  let u := p.x.toInt64-a.x.toInt64
  let v := p.y.toInt64-a.y.toInt64
  let n := x*x+y*y
  let t : Int64 := if n = 0 then 0 else let t := 1000*(u*x+v*y)/n; if t < 0 then 0 else if 1000 < t then 1000 else t
  let u := u-x*t/1000
  let v := v-y*t/1000
  ((u*u+v*v).toFloat.sqrt.toUInt64.toNat,t.toNatClampNeg)
end Spot

/-! ## The field -/

/-- `out` stops play, and `wall` sends the ball back with this share of its speed. -/
inductive Edge where | out | wall (keeps : Nat) deriving Repr, DecidableEq, Inhabited
/-- `long` and `wide` are half of the length and half of the width. -/
structure Court where
  long : Nat
  wide : Nat
  sides : Edge := .out
  ends : Edge := .out
  deriving Repr, DecidableEq, Inhabited
def Court.holds (f : Court) (p : Spot) : Bool := p.x.natAbs ≤ f.long && p.y.natAbs ≤ f.wide
def Court.clamp (f : Court) (p : Spot) : Spot := ⟨between (-f.long) f.long p.x,between (-f.wide) f.wide p.y⟩
theorem Court.clamp_holds (f : Court) (p : Spot) : f.holds (f.clamp p) = true := by
  have (n : Nat) (x : Int) : (between (-n) n x).natAbs ≤ n := by unfold between; split <;> (try split) <;> omega
  simp [holds,clamp,this]
/-- A place from thousandths of half of the length and half of the width. -/
def Court.of (f : Court) (p : Spot) : Spot := ⟨part f.long p.x,part f.wide p.y⟩

/-! ## The ball -/

structure Ball where
  at_ : Spot := {}
  vel : Spot := {}
  z : Int := 0
  up : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- How the ball moves. `fall` is the change of its vertical speed in one tick and `drag` the change of its speed on the ground. After a bounce it keeps `bounce` thousandths of its vertical and `slide` thousandths of its other speed. -/
structure Motion where
  fall : Nat := 98
  drag : Nat := 25
  bounce : Nat := 600
  slide : Nat := 800
  deriving Repr, DecidableEq, Inhabited

/-- Turn a speed at the walls `-limit` and `limit` of one axis and keep a share of it. -/
def turn (x v limit : Int) (e : Edge) : Int × Int := match e with
  | .out => (x,v)
  | .wall keeps => if limit < x then (max (-limit) (2*limit-x),-(part v.natAbs keeps)) else if x < -limit then (min limit (-2*limit-x),part v.natAbs keeps) else (x,v)

/-- One tick of a free ball. `gap place height` tells where an end wall is open, for example between the posts of a goal. -/
@[inline] def Motion.roll (m : Motion) (c : Court) (gap : Spot → Int → Bool) (b : Ball) : Ball :=
  let at_ := b.at_.add b.vel
  let z := b.z+b.up-m.fall/2
  let (z,up,vel) : Int × Int × Spot :=
    if b.z ≤ 0 && b.up ≤ 0 then
      -- The ball rolls.
      let n := b.vel.size
      (0,0,if n ≤ m.drag then {} else b.vel.sized (n-m.drag))
    else if z ≤ 0 then
      let up := part (m.fall-b.up) m.bounce
      (0,if up ≤ 2*m.fall then 0 else up,b.vel.scale m.slide)
    else (z,b.up-m.fall,b.vel)
  let (y,vy) := turn at_.y vel.y c.wide c.sides
  let (x,vx) := if gap at_ z then (at_.x,vel.x) else turn at_.x vel.x c.long c.ends
  {at_ := ⟨x,y⟩,vel := ⟨vx,vy⟩,z,up}
/-- The next `n` places of a free ball. The list ends when the ball rests or leaves the field. -/
@[specialize] def Motion.course (m : Motion) (c : Court) (gap : Spot → Int → Bool) (b : Ball) (n : Nat) : Array Ball := Id.run do
  let mut b := b
  let mut out := Array.mkEmpty (n+1) |>.push b
  for _ in [0:n] do
    if b.vel == {} && b.z = 0 && b.up ≤ 0 then break
    if !c.holds b.at_ then break
    b := m.roll c gap b
    out := out.push b
  return out
/-- The speed of a ball that rolls to a place and arrives there with this speed. -/
def Motion.rollTo (m : Motion) (a b : Spot) (arrive : Nat) : Spot :=
  let d := a.far b
  (b.sub a).sized (root (arrive*arrive+2*m.drag*d))
/-- The speed, also the vertical one, of a ball that flies from height `z` to a place at height `to` in `time` ticks. -/
def Motion.flyTo (m : Motion) (a : Spot) (z : Int) (b : Spot) (to : Int) (time : Nat) : Spot × Int :=
  let t : Int := max 1 time
  -- Rounding toward zero treats both sides alike.
  (⟨(b.x-a.x).tdiv t,(b.y-a.y).tdiv t⟩,(to-z)/t + (m.fall : Int)*t/2)
/-- The place and the height at which a ball crosses the middle line on its way from `a` at height `z` to `b` on the ground in `time` ticks. -/
def Motion.crossing (m : Motion) (a : Spot) (z : Int) (b : Spot) (time : Nat) : Int × Int :=
  let c : Int := permille (1000*a.x.natAbs/max 1 (a.x-b.x).natAbs)
  (a.y+(b.y-a.y)*c/1000,z*(1000-c)/1000+(m.fall*time*time : Nat)*c*(1000-c)/2000000)

/-! ## Bodies -/

/-- The new speed of a body that goes to `aim` and brakes before it, or that slides to a stop without an aim. It is at most `pace` fast and changes its speed by at most `burst` in a tick. -/
@[inline] def steer (at_ vel : Spot) (aim : Option Spot) (pace burst : Nat) : Spot :=
  let wish : Spot := match aim with
    | some aim => let d := aim.sub at_; let n := d.size; d.capped (min pace (root (2*burst*n)))
    | none => {}
  vel.add ((wish.sub vel).capped burst)

/-- A disk with a radius `girth`. -/
structure Body where
  at_ : Spot
  vel : Spot := {}
  mass : Nat := 1
  girth : Nat
  deriving Repr, DecidableEq, Inhabited
/-- Two bodies stay apart along one axis in the whole tick. `p` and `u` are the differences of their places before and after it. This cheap test rules out most pairs. -/
@[inline] def apart (size p u : Int) : Bool := (size ≤ p && size ≤ u) || (p ≤ -size && u ≤ -size)
/-- Two bodies that meet on their ways from `a0` and `b0` to their present places. They exchange speed by their masses, and `bounce` thousandths of the speed come back. The answer holds both bodies after the push and the change of speed of each one.
If both stand in the same place, `left` pushes the first one to the left. -/
def collide (bounce : Nat) (a0 b0 : Spot) (a b : Body) (left : Bool := true) : Option (Body × Body × Nat × Nat) :=
  let size := a.girth+b.girth
  let p := b0.sub a0
  let u := b.at_.sub a.at_
  let (d,t) := ({} : Spot).off p u
  if size ≤ d then none else
  let apart := size ≤ p.size
  if !apart && size ≤ u.size then none else
  -- Fast bodies stop where they touch, and not where the tick ends.
  let t : Int := if apart then max 0 ((t : Int)-1000*root (size*size-d*d)/max 1 (p.far u)) else 1000
  let pa := if apart then a0.mix a.at_ t else a.at_
  let pb := if apart then b0.mix b.at_ t else b.at_
  let n := pb.sub pa
  let n := if n == {} then (if left then ⟨1,0⟩ else ⟨-1,0⟩) else n
  let long := pb.far pa
  let all := max 1 (a.mass+b.mass)
  let gap := size-long
  let w := a.vel.sub b.vel
  let closing := ((w.x*n.x+w.y*n.y)/(max 1 n.size : Nat)).toNat
  let force := closing*(1000+bounce)/1000
  let da := force*b.mass/all
  let db := force*a.mass/all
  some ({a with at_ := pa.sub (n.sized (gap*b.mass/all : Nat)),vel := a.vel.sub (n.sized da)},{b with at_ := pb.add (n.sized (gap*a.mass/all : Nat)),vel := b.vel.add (n.sized db)},da,db)
end Gamelib.Momentum
