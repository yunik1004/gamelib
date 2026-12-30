import Gamelib.Physics.Jump
import Gamelib.Simulation.Combat

/-! Two fighters on one line, seen from the side, one tick at a time: a fighting game with frame data, a platform fighter or a duel with one button. Moves, bodies and rules are data.

Lengths are whole numbers in your unit, and all times are ticks. The middle of the stage is `x = 0`, and the ground is `y = 0`. Areas are measured from the middle of the feet, forward in the
direction in which the fighter looks. Both fighters act on the same state. `step_swap` proves that the order of the two sides has no effect, and `step_mirror` that left and right have none.

Limits: each move has one blow and hits once. Each fighter has at most one projectile in the air. A push on the ground happens at once. The hit stop would hold both fighters for the same time, so the
engine leaves it out. There are no platforms above the ground. -/

namespace Gamelib.Bout

/-- A move with these ticks. With `cancel` its cancel window goes from the first active tick to so many ticks after the last one. -/
def act (startup active recovery : Nat) (cancel : Option Nat := none) : Combat.Action :=
  ⟨startup,active,recovery,match cancel with | some n => [⟨startup,startup + max 1 (active+n),by omega⟩] | none => []⟩

/-- An area from `back` to `front` and from `low` to `high`. The upper ends do not belong to it. -/
structure Zone where
  back : Int
  front : Int
  low : Int
  high : Int
  deriving Repr, DecidableEq, Inhabited, Hashable

def Zone.meets (a b : Zone) : Bool := max a.back b.back < min a.front b.front && max a.low b.low < min a.high b.high
def Zone.up (z : Zone) (y : Int) : Zone := {z with low := z.low+y,high := z.high+y}

/-- The effect of a contact. A guard in the stance `stand` or `crouch` stops the blow if the field is true. A `grab` ignores each guard, but it needs a target on the ground outside of a stun. -/
structure Blow where
  stand : Bool := true
  crouch : Bool := true
  grab : Bool := false
  damage : Nat := 0
  /-- Damage that goes through a guard. It never takes the last point. -/
  chip : Nat := 0
  /-- Ticks of stun after a hit and after a guard. -/
  hit : Nat := 0
  guard : Nat := 0
  /-- The way over the ground after a contact. -/
  push : Nat := 0
  /-- Speed forward and up. With a speed up, the target flies. -/
  send : Nat × Nat := (0,0)
  /-- Ticks on the ground after the hit or after the flight. Nobody can hit a fighter who lies there. -/
  down : Nat := 0
  /-- Meter for the attacker after each contact. -/
  gain : Nat := 0
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- A projectile starts `ahead` units before the fighter at the end of the startup. `area` is measured from the projectile, with `low` and `high` from the ground. -/
structure Missile where
  speed : Nat
  ahead : Nat := 0
  area : Zone
  life : Nat := 600
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- `area` hits during the active ticks. A move with a missile hits only with the missile. -/
structure Move where
  name : String
  act : Combat.Action
  area : Zone
  blow : Blow
  /-- Moves that can follow in the cancel windows after a contact, or also without one if `early` is true. -/
  into : List Nat := []
  early : Bool := false
  cost : Nat := 0
  /-- Ticks in which nothing can hit the fighter. -/
  safe : Nat × Nat := (0,0)
  /-- The way forward during the startup. -/
  step : Nat := 0
  /-- Speed up at the end of the startup. -/
  rise : Nat := 0
  missile : Option Missile := none
  /-- The move starts in the air and ends with the landing. Other moves start on the ground. -/
  air : Bool := false
  /-- An additional part of the body that others can hit from the first active tick on. -/
  limb : Option Zone := none
  deriving Repr

instance : Inhabited Move := ⟨{name := "",act := ⟨0,0,0,[]⟩,area := default,blow := {}}⟩

/-- A fighter as data. `width` belongs to the body, and `low` is the height in a crouch. -/
structure Profile where
  name : String
  width : Nat
  tall : Nat
  low : Nat
  walk : Nat
  back : Nat
  jump : Motion.Jump := ⟨0,1⟩
  /-- Speed over the ground in a jump. With `steers` the fighter can change it in the air. -/
  fly : Nat := 0
  steers : Bool := false
  /-- Jumps before the next landing. -/
  leaps : Nat := 1
  /-- Ticks after a landing. -/
  land : Nat := 0
  /-- Percent of the listed damage, and percent of the listed flight after a hit. -/
  power : Nat := 100
  light : Nat := 100
  moves : Array Move
  deriving Repr

instance : Inhabited Profile := ⟨{name := "",width := 0,tall := 0,low := 0,walk := 0,back := 0,moves := #[]}⟩

structure Rules where
  cast : Array Profile
  /-- Damage that ends the round. Zero means that only a fall ends it. -/
  health : Nat := 0
  /-- A wall at this distance from the middle on both sides. -/
  wall : Option Nat := none
  /-- The ground ends at this distance from the middle. A fighter below `-pit` loses. -/
  ground : Option Nat := none
  pit : Nat := 0
  /-- The picture holds both fighters: they cannot walk or jump farther apart than this. Each fighter leaves room for an equal step of the other one. A push can go beyond it. -/
  span : Option Nat := none
  clock : Nat := 6000
  meter : Nat := 0
  /-- Meter for 100 points of own damage, and meter after a guard. -/
  pain : Nat := 0
  brace : Nat := 0
  /-- Percent of the damage for each hit of a combo. The last entry holds for all later hits. -/
  scale : Array Nat := #[100]
  /-- From the third hit on, each hit has this much less stun than the one before. -/
  decay : Nat := 0
  /-- Percent more flight for each 100 points of damage that the target already has. -/
  growth : Nat := 0
  /-- At the wall the attacker moves back by this percent of the push that the wall stops. -/
  recoil : Nat := 0
  /-- Ticks on the ground after a hit in the air that sends nobody up. Over solid ground the target lies down at once. Beside or below the ground it goes on falling. -/
  drop : Nat := 30
  deriving Repr, Inhabited

inductive Mode where | free | act | stun | guard | down | land deriving Repr, DecidableEq, Inhabited, Hashable

/-- A projectile in flight. `v` has a sign: positive to the right. -/
structure Shot where
  x : Int
  v : Int
  move : Nat
  t : Nat := 0
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- `t` counts up while the fighter is free or acts, and down in all other modes. A jump starts it again. -/
structure Fighter where
  who : Nat
  x : Int
  y : Int := 0
  vx : Int := 0
  vy : Int := 0
  /-- `1` looks to the right, and `-1` to the left. -/
  face : Int := 1
  harm : Nat := 0
  meter : Nat := 0
  mode : Mode := .free
  t : Nat := 0
  move : Nat := 0
  /-- The move of this fighter has had its contact. -/
  touched : Bool := false
  low : Bool := false
  guards : Bool := false
  leaps : Nat := 0
  /-- Ticks on the ground after the present flight. -/
  fall : Nat := 0
  shot : Option Shot := none
  /-- Hits and damage of the running combo against this fighter, the number of combos and the greatest damage of one. -/
  taken : Nat := 0
  run : Nat := 0
  opened : Nat := 0
  worst : Nat := 0
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- The order of a player for one tick. `go` is forward for a positive number and back for a negative one. -/
structure Order where
  go : Int := 0
  crouch : Bool := false
  guard : Bool := false
  leap : Bool := false
  use : Option Nat := none
  deriving Repr, DecidableEq, Inhabited, Hashable

variable (r : Rules)

def Rules.profile (f : Fighter) : Profile := r.cast.getD f.who default
def Rules.move (f : Fighter) (i : Nat) : Move := (r.profile f).moves.getD i default
def Fighter.flies (f : Fighter) : Bool := 0 < f.y || f.y < 0
/-- The way forward from `f` to `g`. It is negative behind the back. -/
def ahead (f g : Fighter) : Int := f.face*(g.x-f.x)
/-- The distance between the two middles. -/
def gap (f g : Fighter) : Nat := (g.x-f.x).natAbs
def Rules.held (x : Int) : Int := match r.wall with | some w => max (-(w : Int)) (min w x) | none => x

/-- The move can start now: a free fighter, or a cancel. -/
def Rules.ready (f : Fighter) (i : Nat) : Bool :=
  i < (r.profile f).moves.size && (r.move f i).cost ≤ f.meter && (r.move f i).air == f.flies && !((r.move f i).missile.isSome && f.shot.isSome) &&
  (f.mode == .free || (f.mode == .act && (f.touched || (r.move f f.move).early) && (r.move f f.move).act.canCancel f.t && (r.move f f.move).into.contains i))

/-! ## The parts of one tick -/

/-- Look at the other fighter. Two fighters at one place keep their directions. -/
def look (f g : Fighter) : Int := if f.x < g.x then 1 else if g.x < f.x then -1 else f.face

def Rules.begin_ (f g : Fighter) (o : Order) : Fighter :=
  let use := o.use.filter (r.ready f)
  match use with
  | some i => {f with
      mode := .act,t := 0,move := i,touched := false,low := false,guards := false
      vx := if f.flies then f.vx else 0
      face := if f.flies then f.face else look f g
      meter := f.meter - (r.move f i).cost}
  | none =>
    if f.mode = .guard then {f with low := o.crouch}
    else if f.mode = .free then
      let b := r.profile f
      let face := if f.flies then f.face else look f g
      let go : Int := if 0 < o.go then 1 else if o.go < 0 then -1 else 0
      if o.leap && f.leaps < b.leaps then {f with t := 0,face,vx := face*(go*b.fly),vy := b.jump.launch,leaps := f.leaps+1,low := false,guards := false}
      else if f.flies then {f with vx := if b.steers then face*(go*b.fly) else f.vx}
      else {f with face,low := o.crouch,guards := o.guard && o.go ≤ 0,vx := if o.crouch then 0 else face*(if 0 < o.go then (b.walk : Int) else if o.go < 0 then -(b.back : Int) else 0)}
    else f

/-- The ground is under this place. -/
def Rules.solid (x : Int) : Bool := match r.ground with | some w => x.natAbs ≤ w | none => true

/-- The way that the fighter wants to go in this tick. -/
def Rules.wants (f : Fighter) : Int :=
  let m := r.move f f.move
  if f.mode == .act && !f.flies && f.t < m.act.startup then f.face*((m.step*(f.t+1)/m.act.startup : Nat) - (m.step*f.t/m.act.startup : Nat) : Int) else f.vx
/-- The next place: not through a wall, not out of the picture, and on the ground not through the other fighter. -/
def Rules.place (f g : Fighter) : Int :=
  let x := r.held (f.x + r.wants f)
  let near := gap f g
  let next := (g.x-x).natAbs
  if (match r.span with | some s => near < next && s + near < 2*next | none => false) || (!f.flies && !g.flies && next < near && 2*next < (r.profile f).width + (r.profile g).width) then f.x else x
/-- The missile that starts in this tick. -/
def Rules.fires (f : Fighter) : Option Missile := let m := r.move f f.move; if f.mode == .act && f.t == m.act.startup then m.missile else none
/-- The projectile at the end of the tick. It ends at a wall and after its life. -/
def Rules.fly (f : Fighter) : Option Shot :=
  match r.fires f with
  | some k => some ⟨f.x + f.face*k.ahead,f.face*k.speed,f.move,0⟩
  | none => f.shot.bind fun s => if ((r.move f s.move).missile.map (·.life)).getD 0 ≤ s.t || r.held (s.x+s.v) != s.x+s.v then none else some {s with x := s.x+s.v,t := s.t+1}

def Rules.shift (f g : Fighter) : Fighter :=
  let m := r.move f f.move
  let acts := f.mode == .act
  let x := r.place f g
  let vy := if acts && f.t == m.act.startup && 0 < m.rise then (m.rise : Int) else f.vy
  let up := f.flies || 0 < vy || !r.solid x
  let y := if up then f.y+vy else f.y
  let shot := r.fly f
  if up && y ≤ 0 && 0 ≤ f.y && vy ≤ 0 && r.solid x then
    let (mode,t) : Mode × Nat := if f.mode = .stun then (if 0 < f.fall then (.down,f.fall) else (.stun,f.t))
      else if acts && !m.air then (.act,f.t) else if (r.profile f).land = 0 then (.free,0) else (.land,(r.profile f).land)
    {f with x,y := 0,vx := 0,vy := 0,leaps := 0,fall := 0,mode,t,shot}
  else {f with x,y,vy := if up then vy - (r.profile f).jump.gravity else 0,shot}

/-- Nothing can hit a fighter who lies on the ground or is in the safe ticks of a move. -/
def Rules.open_ (f : Fighter) : Bool := f.mode != .down && !(f.mode == .act && (r.move f f.move).safe.1 ≤ f.t && f.t < (r.move f f.move).safe.2)
/-- The body of `g` as seen from `f`, and the additional part of its move. -/
def Rules.body (f g : Fighter) : List Zone :=
  let b := r.profile g
  let d := ahead f g
  let main : Zone := ⟨d - b.width/2,d - b.width/2 + b.width,g.y,g.y + (if g.low then b.low else b.tall)⟩
  let m := r.move g g.move
  match (if g.mode == .act && m.act.startup ≤ g.t then m.limb else none) with
  | some z => let s := f.face*g.face; [main,if 0 < s then ⟨d+z.back,d+z.front,z.low+g.y,z.high+g.y⟩ else ⟨d-z.front,d-z.back,z.low+g.y,z.high+g.y⟩]
  | none => [main]

/-- The blow of `f` that touches `g` in this tick. The number is the move. -/
def Rules.strike (f g : Fighter) : Option Nat :=
  let m := r.move f f.move
  if f.mode == .act && !f.touched && m.missile.isNone && m.act.phase f.t == .active && r.open_ g &&
    (!m.blow.grab || (!g.flies && (g.mode == .free || g.mode == .act || g.mode == .land))) && (r.body f g).any (m.area.up f.y).meets then some f.move else none

/-- The projectile of `f` touches `g`. Grabs do not fly. -/
def Rules.lands (f g : Fighter) : Option Nat := f.shot.bind fun s =>
  ((r.move f s.move).missile).bind fun k =>
    let b := r.profile g
    let d : Int := (if 0 < s.v then 1 else if s.v < 0 then -1 else f.face)*(g.x-s.x)
    if r.open_ g && k.area.meets ⟨d - b.width/2,d - b.width/2 + b.width,g.y,g.y + (if g.low then b.low else b.tall)⟩ then some s.move else none
/-- Two projectiles that meet disappear. -/
def crossed (f g : Fighter) : Bool := match f.shot,g.shot with | some s,some k => (s.x-k.x).natAbs ≤ s.v.natAbs + k.v.natAbs && s.v ≠ k.v | _,_ => false

def Fighter.stops (g : Fighter) (b : Blow) : Bool := !b.grab && !g.flies && (g.mode == .guard || (g.mode == .free && g.guards)) && (if g.low then b.crouch else b.stand)
def Rules.scaled (f : Fighter) (b : Blow) (taken : Nat) : Nat := b.damage*(r.profile f).power*r.scale.getD taken (r.scale.back?.getD 100)/10000

/-- What the move `i` of `f` does to `g`. `way` is the direction of the push. -/
def Rules.suffer (g f : Fighter) (i : Nat) (way : Int) : Fighter :=
  let b := (r.move f i).blow
  let x := r.held (g.x + way*b.push)
  if g.stops b then {g with mode := .guard,t := b.guard,x,vx := 0,harm := if r.health = 0 then g.harm+b.chip else max g.harm (min (r.health-1) (g.harm+b.chip)),meter := min r.meter (g.meter+r.brace)}
  else
    let taken := if g.mode == .stun then g.taken else 0
    let damage := r.scaled f b taken
    let run := if taken = 0 then damage else g.run+damage
    let far := (r.profile g).light*(100 + r.growth*g.harm/100)
    let up : Int := (b.send.2*far/10000 : Nat)
    let floats := 0 < b.send.2
    let down := if g.flies && !floats then max r.drop b.down else b.down
    -- Only the ground can hold a fighter who lies. Beyond it, or below it, the hit fighter goes on falling.
    let lies := !floats && 0 < down && (!g.flies || (0 < g.y && r.solid x))
    {g with mode := if lies then .down else .stun,t := if lies then down else b.hit - r.decay*(taken-1),
            x,y := if lies then 0 else if floats && g.y = 0 then 1 else g.y,vx := if floats then way*(b.send.1*far/10000 : Nat) else 0,vy := if floats then up else 0,
            fall := if lies then 0 else down,harm := g.harm+damage,meter := min r.meter (g.meter+damage*r.pain/100),taken := taken+1,run,opened := if taken = 0 then g.opened+1 else g.opened,
            worst := max g.worst run,low := false,guards := false,leaps := if lies then 0 else g.leaps}

def sign (v other : Int) : Int := if 0 < v then 1 else if v < 0 then -1 else other
/-- The move of `f` that counts in this tick. A strike beats a grab of the same tick, and two grabs cancel each other. -/
def Rules.touch (f g : Fighter) : Option Nat := (r.strike f g).filter fun i => !((r.move f i).blow.grab && (r.strike g f).isSome)
/-- The projectile of `f` that counts in this tick. -/
def Rules.flown (f g : Fighter) : Option Nat := if crossed f g then none else r.lands f g
/-- The fighter `f` after its own contacts: a used move, a used projectile and more meter. -/
def Rules.spent (f g : Fighter) : Fighter :=
  let gain (i : Option Nat) : Nat := (i.map fun i => (r.move f i).blow.gain).getD 0
  {f with touched := f.touched || (r.touch f g).isSome,shot := if crossed f g || (r.flown f g).isSome then none else f.shot,meter := min r.meter (f.meter + gain (r.touch f g) + gain (r.flown f g))}
/-- At a wall the attacker moves back. -/
def Rules.kick (f g : Fighter) (i : Nat) : Fighter :=
  let push := (r.move f i).blow.push
  let rest := push - (r.held (g.x + f.face*push) - g.x).natAbs
  {f with x := r.held (f.x - f.face*(rest*r.recoil/100 : Nat))}
/-- All contacts of the tick for one side. A strike counts before a projectile. -/
def Rules.settle (f g : Fighter) : Fighter :=
  let after := r.spent f g
  match r.touch g f,r.flown g f with
  | some i,_ => r.suffer after g i g.face
  | none,some i => r.suffer after g i (sign ((g.shot.map (·.v)).getD 0) g.face)
  | none,none => match r.touch f g with
    | some i => r.kick after g i
    | none => after

def Rules.tock (f : Fighter) : Fighter := match f.mode with
  | .free => {f with t := f.t+1,taken := 0,run := 0}
  | .act => if (r.move f f.move).act.duration ≤ f.t+1 && !((r.move f f.move).air && f.flies) then {f with mode := .free,t := 0} else {f with t := f.t+1}
  | .stun => if f.t ≤ 1 && (f.fall = 0 || !f.flies) then {f with mode := .free,t := 0,fall := 0,taken := 0,run := 0} else {f with t := f.t-1}
  | _ => if f.t ≤ 1 then {f with mode := .free,t := 0,taken := 0,run := 0} else {f with t := f.t-1}

/-- Both fighters and the clock. -/
structure Scene where
  a : Fighter
  b : Fighter
  tick : Nat := 0
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- One tick. Both fighters begin, move and touch at the same time. -/
def Rules.step (s : Scene) (oa ob : Order) : Scene :=
  let a := r.begin_ s.a s.b oa
  let b := r.begin_ s.b s.a ob
  let a' := r.shift a b
  let b' := r.shift b a
  ⟨r.tock (r.settle a' b'),r.tock (r.settle b' a'),s.tick+1⟩

def Rules.fallen (f : Fighter) : Bool := (0 < r.health && r.health ≤ f.harm) || f.y < -(r.pit : Int)
def Rules.over (s : Scene) : Bool := r.fallen s.a || r.fallen s.b || r.clock ≤ s.tick
/-- `none` is a draw: both fall in one tick, or both have the same damage at the end of the time. -/
def Rules.winner (s : Scene) : Option Bool := match r.fallen s.a,r.fallen s.b with
  | true,true => none
  | true,false => some false
  | false,true => some true
  | false,false => if s.a.harm < s.b.harm then some true else if s.b.harm < s.a.harm then some false else none

/-- Two fighters `gap` units apart around the middle. -/
def opening (i j : Nat) (gap : Nat) (ma mb : Nat := 0) : Scene := ⟨{who := i,x := -(gap/2 : Nat),meter := ma},{who := j,x := (gap - gap/2 : Nat),face := -1,meter := mb},0⟩

/-! ## Both sides are alike -/

def Scene.swap (s : Scene) : Scene := ⟨s.b,s.a,s.tick⟩
def Shot.mirror (s : Shot) : Shot := {s with x := -s.x,v := -s.v}
def Fighter.mirror (f : Fighter) : Fighter := {f with x := -f.x,vx := -f.vx,face := -f.face,shot := f.shot.map Shot.mirror}
/-- The same scene in a mirror. -/
def Scene.mirror (s : Scene) : Scene := ⟨s.a.mirror,s.b.mirror,s.tick⟩

/-- The first side has no advantage: exchanged fighters with exchanged orders give the exchanged result. -/
theorem step_swap (s : Scene) (oa ob : Order) : r.step s.swap ob oa = (r.step s oa ob).swap := rfl

section Mirror
variable {r}
@[simp] private theorem mirror_who (f : Fighter) : f.mirror.who = f.who := rfl
@[simp] private theorem mirror_x (f : Fighter) : f.mirror.x = -f.x := rfl
@[simp] private theorem mirror_y (f : Fighter) : f.mirror.y = f.y := rfl
@[simp] private theorem mirror_vx (f : Fighter) : f.mirror.vx = -f.vx := rfl
@[simp] private theorem mirror_vy (f : Fighter) : f.mirror.vy = f.vy := rfl
@[simp] private theorem mirror_face (f : Fighter) : f.mirror.face = -f.face := rfl
@[simp] private theorem mirror_harm (f : Fighter) : f.mirror.harm = f.harm := rfl
@[simp] private theorem mirror_meter (f : Fighter) : f.mirror.meter = f.meter := rfl
@[simp] private theorem mirror_mode (f : Fighter) : f.mirror.mode = f.mode := rfl
@[simp] private theorem mirror_t (f : Fighter) : f.mirror.t = f.t := rfl
@[simp] private theorem mirror_move (f : Fighter) : f.mirror.move = f.move := rfl
@[simp] private theorem mirror_touched (f : Fighter) : f.mirror.touched = f.touched := rfl
@[simp] private theorem mirror_low (f : Fighter) : f.mirror.low = f.low := rfl
@[simp] private theorem mirror_leaps (f : Fighter) : f.mirror.leaps = f.leaps := rfl
@[simp] private theorem mirror_fall (f : Fighter) : f.mirror.fall = f.fall := rfl
@[simp] private theorem mirror_shot (f : Fighter) : f.mirror.shot = f.shot.map Shot.mirror := rfl
@[simp] private theorem mirror_flies (f : Fighter) : f.mirror.flies = f.flies := rfl
@[simp] private theorem mirror_profile (f : Fighter) : r.profile f.mirror = r.profile f := rfl
@[simp] private theorem mirror_moves (f : Fighter) (i : Nat) : r.move f.mirror i = r.move f i := rfl
@[simp] private theorem mirror_open (f : Fighter) : r.open_ f.mirror = r.open_ f := rfl
private theorem neg_ite (c : Prop) [Decidable c] (a b : Int) : -(if c then a else b) = if c then -a else -b := by split <;> rfl
private theorem mirror_ite (c : Prop) [Decidable c] (a b : Fighter) : (if c then a else b).mirror = if c then a.mirror else b.mirror := by split <;> rfl
private theorem mirror_held (x : Int) : r.held (-x) = -r.held x := by unfold Rules.held; split <;> omega
private theorem mirror_solid (x : Int) : r.solid (-x) = r.solid x := by simp [Rules.solid]
private theorem mirror_look (f g : Fighter) : look f.mirror g.mirror = -look f g := by
  simp only [look,mirror_x,mirror_face]; repeat' split
  all_goals omega
private theorem mirror_ahead (f g : Fighter) : ahead f.mirror g.mirror = ahead f g := by
  simp only [ahead,mirror_x,mirror_face,Int.neg_mul,← Int.mul_neg]; congr 1; omega
private theorem mirror_gap (f g : Fighter) : gap f.mirror g.mirror = gap f g := by simp only [gap,mirror_x]; omega
private theorem mirror_sign (v o : Int) : sign (-v) (-o) = -sign v o := by
  simp only [sign]; repeat' split
  all_goals omega
private theorem mirror_ready (f : Fighter) (i : Nat) : r.ready f.mirror i = r.ready f i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,shot,_,_,_,_⟩ := f; cases shot <;> rfl
private theorem mirror_begin (f g : Fighter) (o : Order) : r.begin_ f.mirror g.mirror o = (r.begin_ f g o).mirror := by
  have h : r.ready f.mirror = r.ready f := funext (mirror_ready f)
  simp only [Rules.begin_,h,mirror_look,mirror_mode,mirror_flies,mirror_profile,mirror_vx,mirror_face,mirror_leaps]
  cases o.use.filter (r.ready f) with
  | some i =>
    simp only [mirror_moves,mirror_meter]
    by_cases hf : f.flies = true <;> simp [hf,Fighter.mirror]
  | none =>
    simp only
    repeat' split
    all_goals first | contradiction | (simp only [Fighter.mirror,Int.neg_mul,Int.neg_zero,Int.neg_neg,Int.mul_neg] <;> rfl)
private theorem mirror_body (f g : Fighter) : r.body f.mirror g.mirror = r.body f g := by
  have h : -f.face*(-g.face) = f.face*g.face := Int.neg_mul_neg ..
  simp only [Rules.body,mirror_ahead,mirror_profile,mirror_moves,mirror_move,mirror_mode,mirror_t,mirror_y,mirror_low,mirror_face,h]
  rfl
private theorem mirror_strike (f g : Fighter) : r.strike f.mirror g.mirror = r.strike f g := by simp [Rules.strike,mirror_body]
private theorem mirror_crossed (f g : Fighter) : crossed f.mirror g.mirror = crossed f g := by
  simp only [crossed,mirror_shot]
  cases f.shot <;> cases g.shot <;> simp only [Option.map,Shot.mirror]
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true,decide_eq_true_eq]; omega
private theorem mirror_lands (f g : Fighter) : r.lands f.mirror g.mirror = r.lands f g := by
  simp only [Rules.lands,mirror_shot]
  cases f.shot with
  | none => rfl
  | some s =>
    have h : ((if 0 < -s.v then 1 else if -s.v < 0 then -1 else -f.face)*(-g.x - -s.x) : Int) = (if 0 < s.v then 1 else if s.v < 0 then -1 else f.face)*(g.x-s.x) := by
      have e : (if 0 < -s.v then 1 else if -s.v < 0 then -1 else -f.face : Int) = -(if 0 < s.v then 1 else if s.v < 0 then -1 else f.face) := mirror_sign s.v f.face
      rw [e,Int.neg_mul,← Int.mul_neg]; congr 1; omega
    simp only [Option.map,Option.bind,Shot.mirror,mirror_moves,mirror_profile,mirror_open,mirror_x,mirror_y,mirror_low,mirror_face,h]
    rfl
private theorem mirror_suffer (g f : Fighter) (i : Nat) (way : Int) : r.suffer g.mirror f.mirror i (-way) = (r.suffer g f i way).mirror := by
  have h (n : Nat) : r.held (-g.x + -way*n) = -r.held (g.x + way*n) := by rw [← mirror_held]; congr 1; rw [Int.neg_mul]; omega
  have k : g.mirror.stops (r.move f i).blow = g.stops (r.move f i).blow := rfl
  simp only [Rules.suffer,mirror_moves,mirror_x,h,k,mirror_solid]
  split
  · simp [Fighter.mirror]
  · simp only [Fighter.mirror,Int.neg_mul]
    congr 1
    split <;> simp <;> rfl
private theorem mirror_tock (f : Fighter) : r.tock f.mirror = (r.tock f).mirror := by
  simp only [Rules.tock,mirror_mode,mirror_moves,mirror_t,mirror_flies,mirror_move]
  cases f.mode <;> simp only <;> first | rfl | (rw [apply_ite Fighter.mirror]; rfl)
private theorem mirror_wants (f : Fighter) : r.wants f.mirror = -r.wants f := by
  simp only [Rules.wants,mirror_moves,mirror_mode,mirror_flies,mirror_t,mirror_move,mirror_face,mirror_vx,Int.neg_mul,neg_ite]
  rfl
private theorem mirror_place (f g : Fighter) : r.place f.mirror g.mirror = -r.place f g := by
  have h : r.held (-f.x + -r.wants f) = -r.held (f.x + r.wants f) := by rw [← mirror_held]; congr 1; omega
  have k (x : Int) : (-g.x - -x).natAbs = (g.x-x).natAbs := by omega
  simp only [Rules.place,mirror_x,mirror_wants,h,k,mirror_gap,mirror_flies,mirror_profile,neg_ite]
private theorem mirror_fly (f : Fighter) : r.fly f.mirror = (r.fly f).map Shot.mirror := by
  have e : r.fires f.mirror = r.fires f := rfl
  simp only [Rules.fly,e,mirror_moves,mirror_move,mirror_shot]
  cases r.fires f with
  | some k => simp only [Option.map_some,Shot.mirror,mirror_x,mirror_face,Int.neg_mul,Int.neg_add]
  | none =>
    cases f.shot with
    | none => rfl
    | some s =>
      have h : -s.x + -s.v = -(s.x+s.v) := by omega
      have k : (r.held (-(s.x+s.v)) != -(s.x+s.v)) = (r.held (s.x+s.v) != s.x+s.v) := by
        rw [mirror_held,Bool.eq_iff_iff]; simp only [bne_iff_ne]; omega
      simp only [Option.map_some,Option.bind_some,Shot.mirror,h,k]
      rw [apply_ite (Option.map Shot.mirror)]; rfl
private theorem mirror_shift (f g : Fighter) : r.shift f.mirror g.mirror = (r.shift f g).mirror := by
  simp only [Rules.shift,mirror_place,mirror_solid,mirror_fly,mirror_moves,mirror_mode,mirror_t,mirror_move,mirror_flies,mirror_y,mirror_vy,mirror_profile,mirror_fall,mirror_ite]
  rfl
private theorem mirror_touch (f g : Fighter) : r.touch f.mirror g.mirror = r.touch f g := by simp only [Rules.touch,mirror_strike,mirror_moves]
private theorem mirror_flown (f g : Fighter) : r.flown f.mirror g.mirror = r.flown f g := by simp only [Rules.flown,mirror_crossed,mirror_lands]
private theorem mirror_spent (f g : Fighter) : r.spent f.mirror g.mirror = (r.spent f g).mirror := by
  simp only [Rules.spent,mirror_touch,mirror_flown,mirror_crossed,mirror_moves,mirror_touched,mirror_meter,mirror_shot]
  cases crossed f g || (r.flown f g).isSome <;> rfl
private theorem mirror_kick (f g : Fighter) (i : Nat) : r.kick f.mirror g.mirror i = (r.kick f g i).mirror := by
  have p (n : Nat) : r.held (-g.x + -f.face*n) = -r.held (g.x + f.face*n) := by rw [← mirror_held]; congr 1; rw [Int.neg_mul]; omega
  have q (n : Nat) : r.held (-f.x - -f.face*n) = -r.held (f.x - f.face*n) := by rw [← mirror_held]; congr 1; rw [Int.neg_mul]; omega
  have k (x : Int) : (-x - -g.x).natAbs = (x-g.x).natAbs := by omega
  simp only [Rules.kick,mirror_moves,mirror_x,mirror_face,p,q,k]
  rfl
private theorem mirror_settle (f g : Fighter) : r.settle f.mirror g.mirror = (r.settle f g).mirror := by
  have w : sign (((g.shot.map Shot.mirror).map (·.v)).getD 0) (-g.face) = -sign ((g.shot.map (·.v)).getD 0) g.face := by
    rw [← mirror_sign]; cases g.shot <;> simp [Shot.mirror]
  simp only [Rules.settle,mirror_touch,mirror_flown,mirror_spent,mirror_shot,mirror_face,w]
  cases r.touch g f with
  | some i => exact mirror_suffer ..
  | none => cases r.flown g f with
    | some i => exact mirror_suffer ..
    | none => cases r.touch f g with
      | some i => exact mirror_kick ..
      | none => rfl

/-- Left and right are alike: a tick in the mirror gives the mirrored result. -/
theorem step_mirror (s : Scene) (oa ob : Order) : r.step s.mirror oa ob = (r.step s oa ob).mirror := by
  simp only [Rules.step,Scene.mirror,mirror_begin,mirror_shift,mirror_settle,mirror_tock]
end Mirror

end Gamelib.Bout
