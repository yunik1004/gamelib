import Gamelib.Simulation.Condition
import Gamelib.Space.FlatGround
import Gamelib.Verification.Balance.Lab

/-! Shots on a `FlatGround`: bullets, blades, auras, beams, mines, burning floors and all that comes out of them. A shot is data. `Horde` uses these shots, and a game with a step function of its own plays all of them with `Ball.tick`.

`Ball.tick` moves the shots of one tick and lists the hits. The game decides what a hit does. Shots do not meet each other. -/

namespace Gamelib.Projectile
export FlatGround (Point square length angle heading scaled swing veer touches part)

/-! ## The data of a shot -/

inductive Motion where
  /-- The shot keeps its direction, apart from `curve`. -/
  | free
  /-- It turns to the nearest body by up to this angle in a tick. -/
  | homing (turn : Nat)
  /-- It goes around its owner at this distance and turns by `spin` in a tick. -/
  | orbit (distance : Nat) (spin : Int)
  /-- It stays with its owner, such as an aura or the swing of a blade. -/
  | carried
  /-- It flies back to its owner after half of its life. -/
  | returns
  deriving Repr, DecidableEq, Inhabited

/-- Everything that can hurt a body: a bullet, a blade, an aura, a beam, a mine or a burning floor. In `Horde`, an `orbit` and a `carried` shot of an enemy stay at the place at which the enemy made them. -/
structure Shard where
  damage : Nat := 0
  /-- Units in a tick, and the change of this speed in a tick. The speed does not fall below zero. -/
  speed : Nat := 0
  accel : Int := 0
  /-- The turn in a tick. -/
  curve : Int := 0
  life : Nat := 60
  radius : Nat := 0
  /-- A beam reaches this far from its place along its direction. -/
  length : Nat := 0
  /-- Only bodies in this angle around the direction are hit. A full turn hits all of them. -/
  arc : Nat := 3600
  motion : Motion := .free
  /-- The number of bodies that it passes before it ends. Each body is hit once. -/
  pierce : Nat := 0
  /-- With a number above zero, the shot hits all bodies that it touches each so many ticks and does not end by a hit. -/
  pulse : Nat := 0
  /-- The number of times that it comes back from a wall. -/
  bounce : Nat := 0
  /-- After a hit it turns to another body within `leap`, this number of times. -/
  chain : Nat := 0
  leap : Nat := 0
  /-- Walls do not stop it. -/
  ghost : Bool := false
  /-- Ticks before it can hurt. The player sees it during this time. -/
  arms : Nat := 0
  /-- At its end it hurts all bodies within this distance. -/
  blast : Nat := 0
  blastDamage : Nat := 0
  /-- A free word such as "fire". An enemy can take more or less of it. -/
  kind : String := ""
  status : Option Condition := none
  /-- It pushes a body away by this length. -/
  shove : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The shot can do something to a body: damage, a condition or a push. -/
def Shard.hurts (s : Shard) : Bool := s.arms < s.life && (0 < s.damage || s.status.isSome || 0 < s.shove) || 0 < s.blast && (0 < s.blastDamage || s.status.isSome)

/-- `count` new shots at the end of a shot, with `spread` between two directions. A burning floor is one shard without speed. -/
structure Split where
  count : Nat := 1
  spread : Nat := 0
  shard : Shard
  deriving Repr, DecidableEq, Inhabited

structure Shot extends Shard where
  splits : Option Split := none
  deriving Repr, DecidableEq, Inhabited

/-! ## Shots in flight -/

/-- One shot in flight. `owner` and `source` tell a report who sent it and with which weapon. -/
structure Ball where
  shot : Shot
  owner : Nat := 0
  source : Nat := 0
  x : Int
  y : Int
  vx : Int := 0
  vy : Int := 0
  angle : Int := 0
  speed : Nat := 0
  age : Nat := 0
  life : Nat
  radius : Nat
  damage : Nat
  /-- Percents for the blast and the shots at its end. -/
  might : Nat := 100
  size : Nat := 100
  pierce : Nat := 0
  bounce : Nat := 0
  chain : Nat := 0
  /-- The numbers of the bodies that it hit. -/
  hits : List Nat := []
  /-- The direction to its prey. -/
  want : Option Int := none
  grazed : Bool := false
  ended : Bool := false
  deriving Repr, Inhabited

/-- What the owner of a weapon adds to a shot. -/
structure Lift where
  owner : Nat := 0
  source : Nat := 0
  might : Nat := 100
  size : Nat := 100
  lasts : Nat := 100
  pierce : Nat := 0
  deriving Repr, Inhabited

def Shot.ball (s : Shot) (l : Lift) (x y a : Int) : Ball :=
  let v := if s.speed = 0 then (0,0) else heading a s.speed
  {shot := s, owner := l.owner, source := l.source, x, y, vx := v.1, vy := v.2, angle := a, speed := s.speed, life := max 1 (part s.life l.lasts), radius := part s.radius l.size, damage := part s.damage l.might
   might := l.might, size := l.size, pierce := s.pierce+l.pierce, bounce := s.bounce, chain := s.chain}

/-- The place of a ball after one tick, before walls. `home` is the place of its owner. The way of this tick is `vx vy`. -/
def Ball.fly (b : Ball) (home : Point) : Ball :=
  let s := b.shot
  match s.motion with
  | .free =>
    if s.curve = 0 && s.accel = 0 then {b with x := b.x+b.vx, y := b.y+b.vy, age := b.age+1} else
    let speed := ((b.speed : Int)+s.accel).toNat
    let angle := if s.curve = 0 then b.angle else (b.angle+s.curve)%3600
    let v := heading angle speed
    {b with x := b.x+v.1, y := b.y+v.2, vx := v.1, vy := v.2, speed, angle, age := b.age+1}
  | .homing turn =>
    let speed := ((b.speed : Int)+s.accel).toNat
    let angle := match b.want with | some a => veer b.angle a turn | none => (b.angle+s.curve)%3600
    let v := heading angle speed
    {b with x := b.x+v.1, y := b.y+v.2, vx := v.1, vy := v.2, speed, angle, age := b.age+1}
  | .orbit distance spin =>
    let angle := (b.angle+spin)%3600
    let v := heading angle distance
    let (x,y) := (home.1+v.1,home.2+v.2)
    {b with x, y, vx := x-b.x, vy := y-b.y, angle, age := b.age+1}
  | .carried => {b with x := home.1, y := home.2, vx := 0, vy := 0, age := b.age+1}
  | .returns =>
    if 2*b.age < b.life then {b with x := b.x+b.vx, y := b.y+b.vy, age := b.age+1} else
    let (dx,dy) := (home.1-b.x,home.2-b.y)
    if length dx dy ≤ b.speed then {b with x := home.1, y := home.2, age := b.age+1, ended := true} else
    let v := scaled dx dy b.speed
    {b with x := b.x+v.1, y := b.y+v.2, vx := v.1, vy := v.2, age := b.age+1}

/-- The shot can hurt in this tick. -/
@[inline] def Ball.live (b : Ball) : Bool := b.shot.arms < b.age && (b.shot.pulse = 0 || (b.age-b.shot.arms-1)%b.shot.pulse = 0)

/-- The way of the last tick, or the whole beam, touches a disk. -/
@[inline] def Ball.meets (b : Ball) (x y : Int) (r : Nat) : Bool :=
  let r := r+b.radius
  (if b.shot.length = 0 then (match b.shot.motion with | .carried => square (x-b.x) (y-b.y) ≤ r*r | _ => touches (x-b.x+b.vx) (y-b.y+b.vy) b.vx b.vy r)
    else let d := heading b.angle b.shot.length; touches (x-b.x) (y-b.y) d.1 d.2 r) &&
  (3600 ≤ b.shot.arc || 2*(swing b.angle (FlatGround.angle (x-b.x) (y-b.y))).natAbs ≤ b.shot.arc)

/-- Walls and the end of the arena turn a ball or end it. The whole way of the tick counts, so a fast ball passes no thin wall. -/
def _root_.Gamelib.FlatGround.stop (s : FlatGround) (b : Ball) : Ball :=
  if b.shot.ghost || b.shot.speed = 0 then b else
  let out := match s.arena with
    | some a => if b.bounce = 0 then !a.holds b.x b.y b.radius else !a.holds b.x b.y 0
    | none => false
  let (x,y) := (b.x-b.vx,b.y-b.vy)
  let hit := !s.sees (x,y) (b.x,b.y)
  if !out && !hit then b else
  if b.bounce = 0 then {b with ended := true} else
    -- Take the step back and turn the part of the speed that leads into the wall.
    let inside (u v : Int) := (match s.arena with | some a => a.holds u v 0 | none => true) && s.sees (x,y) (u,v)
    let (vx,vy) := if inside (x-b.vx) b.y then (-b.vx,b.vy) else if inside b.x (y-b.vy) then (b.vx,-b.vy) else (-b.vx,-b.vy)
    {b with x, y, vx, vy, angle := angle vx vy, bounce := b.bounce-1}

/-- One tick of a shot without a home, so an orbit and a swing stay at the place of their start. -/
def Ball.pass (b : Ball) (s : FlatGround) : Ball := s.stop (b.fly (b.x,b.y))
/-- The shots that come out of the end of a shot. -/
def Ball.children (b : Ball) (out : Array Ball) : Array Ball := match b.shot.splits with
  | none => out
  | some p =>
    let first := b.angle-(p.spread*(p.count-1)/2 : Nat)
    p.count.fold (init := out) fun k _ out => out.push (({p.shard with} : Shot).ball {owner := b.owner, source := b.source, might := b.might, size := b.size} b.x b.y ((first+(p.spread*k : Nat))%3600))

/-- What a shot does after a hit on the body `id` at `at_`: it passes, turns to `next`, or ends. A shot with a pulse goes on. -/
def Ball.after (b : Ball) (id : Nat) (at_ : Point) (next : Unit → Option Point) : Ball :=
  if b.shot.pulse != 0 then b else
  let b := {b with hits := id :: b.hits}
  if 0 < b.pierce then {b with pierce := b.pierce-1}
  else if 0 < b.chain then match next () with
    | none => {b with ended := true}
    | some q =>
      let a := FlatGround.angle (q.1-at_.1) (q.2-at_.2)
      let v := heading a b.speed
      {b with chain := b.chain-1, x := at_.1, y := at_.2, angle := a, vx := v.1, vy := v.2}
  else {b with ended := true}

/-- A volley of `count` shots with `spread` between two of them. The middle of the volley has the direction `a`. -/
def fan (s : Shot) (l : Lift) (at_ : Point) (a : Int) (count : Nat := 1) (spread : Nat := 0) : Array Ball :=
  (Array.range count).map fun i => s.ball l at_.1 at_.2 ((a-(spread*(count-1)/2 : Nat)+(spread*i : Nat))%3600)

/-! ## All shots of a small game -/

/-- A body that a shot can hit. `id` is its number for the game. -/
structure Target where
  id : Nat
  at_ : Point
  radius : Nat
  deriving Repr, Inhabited, DecidableEq
/-- A shot, or its blast, reached a body. `push` is the direction of the hit. -/
structure Hit where
  id : Nat
  owner : Nat
  source : Nat
  damage : Nat
  kind : String
  condition : Option Condition
  push : Point
  deriving Repr, Inhabited

/-- One tick of all shots. `home` is the place of the owner of a shot, `targets` holds the bodies, and `allows owner id` tells whether a shot of this owner can hurt this body. The answer holds the shots that go on and all hits in their order.
The damage counts at the end of the tick, so two shots can both hit a body that the first one kills. -/
def Ball.tick (g : FlatGround) (balls : Array Ball) (home : Nat → Option Point) (targets : Array Target) (allows : Nat → Nat → Bool) : Array Ball × Array Hit := Id.run do
  let mut out := #[]
  let mut hits := #[]
  for old in balls do
    let mut b := old
    let open_ (b : Ball) (t : Target) := allows b.owner t.id && !b.hits.contains t.id
    let nearest (b : Ball) (p : Point) (most : Nat) : Option Point := (targets.foldl (init := (none : Option (Point × Nat))) fun best t =>
      let d := square (t.at_.1-p.1) (t.at_.2-p.2)
      if open_ b t && d ≤ most*most && best.all (d < ·.2) then some (t.at_,d) else best).map (·.1)
    if b.shot.motion matches .homing _ then
      b := {b with want := (nearest b (b.x,b.y) 1000000).map fun q => FlatGround.angle (q.1-b.x) (q.2-b.y)}
    b := g.stop (b.fly ((home b.owner).getD (b.x,b.y)))
    let hit (b : Ball) (t : Target) (damage : Nat) (push : Point) : Hit := {id := t.id, owner := b.owner, source := b.source, damage, kind := b.shot.kind, condition := b.shot.status, push}
    if b.live && !(b.ended && !(b.shot.motion matches .returns)) then
      for t in targets do
        if b.ended && !(b.shot.motion matches .returns) then break
        if open_ b t && b.meets t.at_.1 t.at_.2 t.radius then
          hits := hits.push (hit b t b.damage (if b.vx = 0 && b.vy = 0 then (t.at_.1-b.x,t.at_.2-b.y) else (b.vx,b.vy)))
          let was := b.chain
          b := b.after t.id t.at_ fun _ => nearest {b with hits := t.id :: b.hits} t.at_ b.shot.leap
          if b.chain < was then break
    if b.ended || b.life ≤ b.age then
      if 0 < b.shot.blast then
        for t in targets do
          let q := part b.shot.blast b.size+t.radius
          if allows b.owner t.id && square (t.at_.1-b.x) (t.at_.2-b.y) ≤ q*q then hits := hits.push (hit b t (part b.shot.blastDamage b.might) (t.at_.1-b.x,t.at_.2-b.y))
      out := b.children out
    else out := out.push b
  return (out,hits)

end Gamelib.Projectile
