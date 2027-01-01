import Gamelib.Core.Decimal
import Gamelib.Space.Sectors.Fight.Parts
import Gamelib.Verification.Balance.Lab

/-! The state of a fight on a level of `Sectors`, the damage and the enemies. All bodies have one row of numbers: first the enemies and things, then the heroes. -/

namespace Gamelib.Sectors.Fight
open Gamelib.Lab (Dice)

/-! ## The state -/

namespace Internal
inductive Mode where | sleep | chase | strike | pain | dead deriving DecidableEq, Inhabited
structure Unit_ where
  /-- The tick of the next shot of the gun on it. -/
  cools : Nat := 0
  at_ : Spot
  z : Float
  health : Int
  layers : Array Layer := #[]
  effects : List Active := []
  /-- The tick after the last damage. -/
  hurtAt : Nat := 0
  mode : Mode := .sleep
  clock : Nat := 0
  dir : Nat := 8
  steps : Nat := 0
  close : Bool := false
  frame : Nat := 0
  just : Bool := false
  react : Nat := 8
  /-- The number of the target. The heroes have the numbers after all units. -/
  target : Nat
  grudge : Nat := 0
  dash : Option Spot := none
  fell : Nat := 0
  /-- The hero that built it, and the tick at which it leaves. -/
  side : Option Nat := none
  ends : Option Nat := none
  /-- The speed of a thing that a hero drives. -/
  v : Spot := ⟨0,0⟩
  deriving Inhabited
structure Ball where
  at_ : Spot
  z : Float
  v : Spot
  vz : Float
  times : Nat
  sides : Nat
  blast : Nat
  owner : Nat
  born : Nat
  aim : Nat := 0
  follows : Float := 0
  rays : Nat := 0
  rayDamage : Nat := 0
  /-- The number of the gun, or of the power after all guns, for the count of the hits. -/
  gun : Nat := 0
  deals : Float := 1
  inflicts : Option (Effect × Nat) := none
  push : Float × Float := (0,0)
  arc : Float := 0
  deriving Inhabited
/-- One hero with its hands, its eyes and its plan. -/
structure Hero where
  at_ : Spot
  z : Float
  v : Spot := ⟨0,0⟩
  face : Spot := ⟨1,0⟩
  pack : Pack
  alive : Bool := true
  /-- The source of the damage that took the last health on this tick. -/
  fell : Option Nat := none
  gun : Nat := 0
  busy : Nat := 0
  /-- The ticks of the shots that the trigger has started. -/
  shots : Array Nat := #[]
  fresh : Bool := true
  loud : Bool := false
  /-- The tick after the last own shot. -/
  noise : Nat := 0
  /-- The tick after the last damage. -/
  hurtAt : Nat := 0
  /-- The tick at which the reload ends. -/
  reload : Option Nat := none
  /-- The uses of each power that are left, and the tick at which the next one comes back. -/
  stock : Array (Nat × Nat) := #[]
  /-- The tick at which the hero has used an item of its bag, and the name of the item. -/
  using_ : Option (Nat × String) := none
  used : Array Nat := #[]
  reloads : Nat := 0
  treats : Nat := 0
  /-- The hero bends down until this tick. -/
  hide : Nat := 0
  low : Bool := false
  crouched : Nat := 0
  /-- A dash until a tick. -/
  rush : Nat × Spot := (0,⟨0,0⟩)
  way : Array Nat := #[]
  leg : Nat := 0
  plan : Nat := 0
  stall : Nat := 0
  move : Spot := ⟨0,0⟩
  target : Option Nat := none
  /-- No way leads on. -/
  stuck : Bool := false
  /-- The way of the hero goes down an edge. -/
  leap : Bool := false
  /-- A place that the hero visits while it looks for others. -/
  roam : Option Spot := none
  /-- The ticks for which another body stops the hero, and a step aside until a tick. -/
  halted : Nat := 0
  aside : Nat × Spot := (0,⟨0,0⟩)
  /-- The first tick of the present sight of each unit and hero, and the last one. -/
  first : Array Nat
  last : Array Nat
  /-- The items that stay on the floor and that this life has taken. -/
  got : List String := []
  born : Nat := 0
  start : Nat := 0
  hurts : Array Nat
  wounds : Array Nat
  fired : Array Nat
  hits : Array Nat
  fought : Nat := 0
  kills : Nat := 0
  frags : Int := 0
  falls : List Fall := []
  dealt : Nat := 0
  healed : Nat := 0
  helped : Nat := 0
  /-- The points for the powers with a charge. -/
  energy : Nat := 0
  /-- The shots in a row and the tick after the last one. -/
  heat : Nat := 0
  hot : Nat := 0
  /-- The hero lies on the floor, the hero that brought it down, and the ticks of the present help. -/
  down : Bool := false
  downer : Option Nat := none
  help : Nat := 0
  /-- The ticks at the present place of a call. -/
  calls : Nat := 0
  /-- The speed upwards, the jumps that are left, and the wish to jump on this tick. -/
  vz : Float := 0
  jumps : Nat := 0
  hop : Bool := false
  /-- The height of the place in `roam`. -/
  level : Option Float := none
  /-- The tick at which the hero jumps out of the plane, one more than zero, and the place to which it flies. -/
  aboard : Nat := 0
  chute : Option (Spot × Float) := none
  landed : Nat := 0
  /-- The thing in which the hero sits, whether it drives, and the ticks without progress. -/
  rides : Option Nat := none
  drives : Bool := false
  /-- The turn in which the hero got into the thing. A later one has a higher number. -/
  seat : Nat := 0
  jam : Nat := 0
  /-- Until this tick the hero goes up to a better place, also in a fight. -/
  climbs : Nat := 0
  rode : Nat := 0
  total : Nat := 0
  /-- The rope on which the hero hangs, whether it goes from `a` to `b`, and the way that it has made. -/
  rope : Option (Nat × Bool × Float) := none
  roped : Nat := 0
  swam : Nat := 0
  /-- The hero is under water, and the ticks of breath that it has used. -/
  under : Bool := false
  spent : Nat := 0
  /-- The hero does not get into a thing before this tick. -/
  tired : Nat := 0
  /-- The middle of the way of the others, around which this hero goes, and the ticks for which it has waited for friends. -/
  round_ : Option Spot := none
  waited : Nat := 0
  deriving Inhabited
/-- `thing` tells that an enemy or a thing burst. -/
structure Blast where
  at_ : Spot
  z : Float
  damage : Nat
  source : Nat
  thing : Bool := false
  inflicts : Option (Effect × Nat) := none
  push : Float × Float := (0,0)
  deriving Inhabited
/-- The present state of a zone: the team that holds it, the team that takes it, and how far it is. -/
structure Hold where
  owner : Nat := 0
  by_ : Nat := 0
  done : Nat := 0
  deriving Inhabited
structure Flag where
  at_ : Spot
  carrier : Option Nat := none
  /-- The tick at which it fell. Nothing means that it is at home or with a carrier. -/
  lies : Option Nat := none
  deriving Inhabited
/-- The present circle, the next one, and the time in which one becomes the other. -/
structure Circle where
  at_ : Spot := ⟨0,0⟩
  radius : Float := 1e18
  to : Spot := ⟨0,0⟩
  size : Float := 1e18
  from_ : Spot := ⟨0,0⟩
  old : Float := 1e18
  begins : Nat := 0
  step : Nat := 0
  deriving Inhabited
structure World where
  dice : Dice
  now : Nat := 0
  heroes : Array Hero
  units : Array Unit_
  /-- The numbers of all things that can carry a hero. -/
  crates : Array Nat := #[]
  balls : Array Ball := #[]
  blasts : Array Blast := #[]
  caught : Nat := 0
  opens : Array Nat
  shuts : Array Nat
  loot : Array (Drop × Spot)
  taken : Array Bool
  /-- The tick at which somebody took an item of the stage. -/
  gone : Array Nat := #[]
  over : Option End := none
  victor : Nat := 0
  points : Array Nat := #[]
  holds : Array Hold := #[]
  flags : Array Flag := #[]
  /-- The zones or gates that team 1 has taken, the way of the load, and the end of the time. -/
  stage : Nat := 0
  load : Float := 0
  ends : Nat := 0
  /-- With `assault`, the ticks at which team 1 took its zones, and the greatest part of the next one that it had, in ticks. -/
  steps : Array Nat := #[]
  near : Nat := 0
  circle : Circle := {}
  called : Array Bool := #[]
  /-- The way of the plane: its first point and its direction. -/
  plane : Spot × Spot := (⟨0,0⟩,⟨1,0⟩)

abbrev M := StateM World
def roll (n : Nat) : M Nat := modifyGet fun w => let (k,d) := w.dice.roll n; (k,{w with dice := d})
/-- The difference of two random numbers, from -1 to 1. -/
def error : M Float := do return ((← roll 256).real - (← roll 256).real)/255
def damage (times sides : Nat) : M Nat := do return times*(1 + (← roll sides))
def turned (a : Spot) (angle : Float) : Spot := let (c,s) := (angle.cos,angle.sin); ⟨a.x*c-a.y*s,a.x*s+a.y*c⟩
@[inline] def wide (a b : Spot) : Float := max (a.x-b.x).abs (a.y-b.y).abs
def shut (s : Site) (w : World) (i : Nat) : Bool := s.rooms[i]!.door && !(w.opens[i]! ≤ w.now && w.now < w.shuts[i]!)

variable (g : Game)

/-- The number of the first hero among all bodies, and the number of all bodies. -/
@[inline] def lead : Nat := g.posts.size
@[inline] def bodies : Nat := g.posts.size + g.players.size
def radiusOf (i : Nat) : Float := if lead g ≤ i then g.site.radius else g.posts[i]!.foe.radius
/-- The hero swims in deep water. -/
def wet (w : World) (h : Nat) : Bool := g.site.pools && (let m := w.heroes[h]!; m.rides.isNone && m.rope.isNone && (g.site.roomAt m.at_).any fun r => let r := g.site.rooms[r]!; r.swims && m.z ≤ r.floor + 1)
/-- The hero cannot use its hands. -/
def bound_ (w : World) (h : Nat) : Bool := (!g.swim.armed && wet g w h) || w.heroes[h]!.under || w.heroes[h]!.rope.any fun (k,_) => !g.site.ropes[k]!.free
def heightOf (w : World) (i : Nat) : Float := if lead g ≤ i then if wet g w (i-lead g) then g.swim.head else (match g.crouch with | some c => if w.heroes[i-lead g]!.low then c.height else g.site.size | none => g.site.size) else g.posts[i]!.foe.height
def place (w : World) (i : Nat) : Spot × Float := if lead g ≤ i then let m := w.heroes[i-lead g]!; (m.at_,m.z) else let u := w.units[i]!; (u.at_,u.z)
/-- The place and the height of a body without a pair for both. -/
@[inline] def spotAt (w : World) (i : Nat) : Spot := if lead g ≤ i then w.heroes[i-lead g]!.at_ else w.units[i]!.at_
@[inline] def feetAt (w : World) (i : Nat) : Float := if lead g ≤ i then w.heroes[i-lead g]!.z else w.units[i]!.z
def living (w : World) (i : Nat) : Bool := if lead g ≤ i then (let m := w.heroes[i-lead g]!; m.alive && m.aboard = 0) else w.units[i]!.mode != .dead
/-- The height of the gun of a body over its feet, and the height of its eyes for a hero. -/
def muzzleOf (w : World) (i : Nat) : Float := if lead g ≤ i && wet g w (i-lead g) then min g.muzzle g.swim.head else g.muzzle
def eyeOf (w : World) (h : Nat) : Float := if wet g w h then min (toFloat g.site.body.eye) g.swim.head else toFloat g.site.body.eye
def effects (w : World) (i : Nat) : List Active := if lead g ≤ i then w.heroes[i-lead g]!.pack.effects else w.units[i]!.effects
def scaled (n : Nat) (k : Float) : Nat := (n.real*k).floor.toUInt64.toNat
def mine (h : Nat) (f : Hero → Hero) : M Unit := modify fun w => {w with heroes := w.heroes.modify h f}
/-- A new enemy with an old number is new for all eyes. -/
def forget (k : Nat) : M Unit := modify fun w => {w with heroes := w.heroes.map fun m => {m with first := m.first.set! k 0, last := m.last.set! k 0}}

/-- The hero behind a body: the hero itself, or the one that built it. -/
def owner (w : World) (i : Nat) : Option Nat := if lead g ≤ i then some (i-lead g) else w.units[i]!.side
/-- Two bodies are on the same side. Enemies of the level are on no side. -/
def allied (w : World) (i k : Nat) : Bool := match owner g w i,owner g w k with | some a,some b => g.rules.mates a b | _,_ => false
def breadth (w : World) (i : Nat) : Float := if lead g ≤ i then let k := w.heroes[i-lead g]!.pack.width; if k == 1 then g.site.radius else k*g.site.radius else g.posts[i]!.foe.radius
/-- A shot goes through this body. -/
def through (w : World) (src i : Nat) : Bool := if i < lead g then g.posts[i]!.foe.thin && allied g w src i else g.rules.passes && allied g w src i

/-- Heights count: bodies jump, or the level has decks. -/
def tall : Bool := g.air.isSome || g.site.layered
/-- One body is over the other one. -/
def apart (w : World) (i k : Nat) : Bool := tall g && (let (a,b) := ((feetAt g w i),(feetAt g w k)); b + heightOf g w k ≤ a || a + heightOf g w i ≤ b)
/-- The highest floor under a body: `top`, or a thing of `crates` that carries it and on which it can stand. -/
private def raised (w : World) (p : Spot) (radius z : Float) : Nat → Nat → Float → Float
  | 0,_,top => top
  | n+1,k,top =>
    let i := w.crates[k]!
    let u := w.units[i]!
    let f := g.posts[i]!.foe
    raised w p radius z n (k+1) (if u.mode != .dead && wide u.at_ p < f.radius + 0.7*radius && u.z + f.height ≤ z + 0.01 then max top (u.z+f.height) else top)
/-- The floor, the ceiling and the lowest floor for a body with its feet at the height `z`. -/
def touch (w : World) (p : Spot) (radius z height : Float) : Option Site.Gap := match g.site.touchAt p radius z height (shut g.site w) with
  | none => none
  | some x => if w.crates.isEmpty then some x else some {x with top := raised g w p radius z w.crates.size 0 x.top}
/-- `touch` with three numbers. -/
def feel (w : World) (p : Spot) (radius z height : Float) : Option (Float × Float × Float) := (touch g w p radius z height).map fun x => (x.top,x.roof,x.low)
/-- The top of the thing on which a hero stands. -/
def crate? (w : World) (h : Nat) : Option Nat :=
  let m := w.heroes[h]!
  w.crates.find? fun i => let u := w.units[i]!; let f := g.posts[i]!.foe; u.mode != .dead && wide u.at_ m.at_ < f.radius + 0.7*g.site.radius && (u.z + f.height - m.z).abs < 1
/-- The height of a place: the given one, or the floor of its room. -/
def floorAt (p : Spot) (high : Option Float := none) : Float := high.getD (((g.site.roomAt p).map fun i => g.site.rooms[i]!.floor).getD 0)
/-- The slope from one height to the middle of a body at a distance. -/
def slope (w : World) (z : Float) (i : Nat) (d : Float) : Float := ((feetAt g w i) + 0.55*heightOf g w i - z)/max 1 d

/-- The body is under water. -/
def sunk (w : World) (i : Nat) : Bool := lead g ≤ i && w.heroes[i-lead g]!.under
def look (w : World) (a : Spot) (eye : Float) (i : Nat) : Bool :=
  let (b,z) := place g w i
  !sunk g w i && (lead g ≤ i || g.posts[i]!.foe.veiled.all (a.far b < ·)) &&
  g.site.sees a eye b z (z+heightOf g w i) (shut g.site w)
/-- Like `look`, but the body can hide from the eye. -/
def spots (w : World) (a : Spot) (eye : Float) (i : Nat) : Bool := !Active.hidden (effects g w i) ((spotAt g w i).far a) && look g w a eye i

/-! ## Damage -/

/-- A hero gets the points for damage to a body that is no friend. -/
def credit (src i n : Nat) : M Unit := do
  let w ← get
  if let some k := owner g w src then if src != i && 0 < n && !allied g w src i then mine k fun m => {m with dealt := m.dealt+n, energy := m.energy+n}

/-- Give health to a hero that stands. -/
def mend (h n by_ : Nat) : M Unit := do
  let m := (← get).heroes[h]!
  if m.alive && !m.down && m.fell.isNone && m.pack.health < m.pack.most then
    let k := min n (m.pack.most-m.pack.health)
    mine h fun m => {m with pack := {m.pack with health := m.pack.health+k}}
    if by_ != h then mine by_ fun m => {m with healed := m.healed+k, energy := m.energy+k}

/-- `bare` damage goes past the layers. -/
def hurtHero (h n src : Nat) (bare : Bool := false) : M Unit := modify fun w =>
  let m := w.heroes[h]!
  -- The thing around a hero takes the damage.
  if !m.alive || (m.rides.isSome && !bare) then w else
  let takes := Active.over m.pack.effects (·.takes)
  if takes ≤ 0 then w else
  let part := if src = lead g + h || !allied g w src (lead g + h) then 1 else g.rules.friendly
  let n := (n.real*g.hurt*part*takes).floor.toUInt64.toNat
  let (layers,rest) := if bare then (m.pack.layers,n) else Layer.absorb m.pack.layers n
  let left := m.pack.health - rest
  let wounds := match g.site.roomAt m.at_ with | some r => m.wounds.modify r (· + n) | none => m.wounds
  {w with heroes := w.heroes.set! h {m with
    hurts := m.hurts.modify src (· + n), wounds, pack := {m.pack with layers, health := left}, fell := if left = 0 then m.fell.or (some src) else m.fell
    hurtAt := if 0 < n then w.now+1 else m.hurtAt, hide := if 0 < n then 0 else m.hide}}

def hurtUnit (i n src : Nat) (bare : Bool := false) : M Unit := do
  let f := g.posts[i]!.foe
  let u := (← get).units[i]!
  if u.mode == .dead then return
  let takes := Active.over u.effects (·.takes)
  if takes ≤ 0 then return
  let n := if takes == 1 then n else scaled n takes
  if u.side.isSome && src != i && allied g (← get) src i then return
  let whole := n
  let (layers,n) := if bare then (u.layers,n) else Layer.absorb u.layers n
  let now := (← get).now
  let u := {u with layers, hurtAt := if 0 < whole then now+1 else u.hurtAt}
  if u.health ≤ (n : Int) then
    modify fun w => {w with units := w.units.set! i {u with health := 0, mode := .dead, effects := [], dash := none, fell := w.now}}
    if f.ride.isSome then modify fun w => {w with heroes := w.heroes.map fun m => if m.rides == some i then {m with rides := none, drives := false, plan := 0} else m}
    if lead g ≤ src then mine (src-lead g) fun m => {m with kills := m.kills + if f.fights then 1 else 0}
    if 0 < f.burst then modify fun w => {w with blasts := w.blasts.push {at_ := u.at_, z := u.z+16, damage := f.burst, source := src, thing := true}}
    if let some d := f.drop then modify fun w => {w with loot := w.loot.push (if tall g then {d with high := some u.z} else d,u.at_), taken := w.taken.push false}
  else
    -- A layer that takes the whole damage also stops the pain.
    let hit := (← roll 256) < f.pain && f.fights && (0 < n || u.layers.isEmpty)
    let turn := src != i && (lead g ≤ src || !g.posts[src]!.foe.raises) && (u.grudge = 0 || u.mode == .sleep)
    modify fun w => {w with units := w.units.set! i {u with
      health := u.health - n
      mode := if hit then .pain else if u.mode == .sleep && f.fights then .chase else u.mode
      clock := if hit then f.flinch else u.clock
      dash := if hit then none else u.dash
      react := if hit then 0 else u.react
      target := if turn then src else u.target, grudge := if turn then 100 else u.grudge}}

def hurt (i n src : Nat) (bare : Bool := false) : M Unit := do
  if living g (← get) i then credit g src i n
  if lead g ≤ i then hurtHero g (i-lead g) n src bare else hurtUnit g i n src bare

/-- Give an effect to a living body. A friend whose shots do nothing gives nothing. A stunned enemy forgets its attack. -/
def inflict (i src : Nat) (e : Option (Effect × Nat)) : M Unit := do
  let some (effect,n) := e | return
  let w ← get
  if !living g w i then return
  if lead g ≤ i then
    if lead g ≤ src && src != i && allied g w src i && g.rules.friendly ≤ 0 then return
    mine (i-lead g) fun m => {m with pack := {m.pack with effects := Active.add m.pack.effects {effect, left := some n, by_ := some src}}}
  else if g.posts[i]!.foe.fights then
    modify fun w => {w with units := w.units.modify i fun u => {u with effects := Active.add u.effects {effect, left := some n, by_ := some src}, mode := if effect.holds && u.mode == .strike then .chase else u.mode, dash := if effect.holds then none else u.dash}}

/-- Push a hero away along a direction and up. -/
def shove (i : Nat) (dir : Spot) (push : Float × Float) : M Unit := do
  if g.air.isSome && lead g ≤ i && !(push.1 == 0 && push.2 == 0) then
    mine (i-lead g) fun m => if m.pack.effects.any (·.effect.takes == 0) then m else {m with rope := if (g.site.feel m.at_ g.site.radius fun _ => false).isSome then none else m.rope, v := m.v.add (dir.scale push.1), vz := max m.vz push.2, z := if 0 < push.2 then m.z+0.1 else m.z}

/-- Count a hit of a hero. A hit of a friend does not count. -/
def score (src i gun : Nat) : M Unit := do if lead g ≤ src && !allied g (← get) src i then mine (src-lead g) fun m => {m with hits := m.hits.modify gun (· + 1)}

/-- A straight shot hits the first body near its line. `rise` is its slope. Without a slope the shot finds the height by itself. -/
def shoot (src : Nat) (dir : Spot) (n : Nat) (length : Float := g.range) (gun : Option Nat := none) (inflicts : Option (Effect × Nat) := none) (strike : Option Strike := none) (rise : Option Float := none) : M Unit := do
  let w ← get
  let (a,z) := place g w src
  let muzzle := muzzleOf g w src
  let mut best : Option (Float × Nat) := none
  for i in [0:bodies g] do
    if i != src && living g w i && !sunk g w i then
      let d := (spotAt g w i).sub a
      let t := dir.dot d
      let r := breadth g w i
      if 0 < t && t < length + r && (dir.cross d).abs < r && !through g w src i && best.all (t < ·.1) then
        let meets := match rise with
          | none => look g w a (z+muzzle) i
          | some k =>
            let y := z+muzzle+k*t
            let low := (feetAt g w i)
            low ≤ y && y ≤ low + heightOf g w i && t*t*(1+k*k) < (length+r)*(length+r) && g.site.sees a (z+muzzle) (a.add (dir.scale t)) (y-0.5) (y+0.5) (shut g.site w)
        if meets then best := some (t,i)
  if let some (t,i) := best then
    let mut n := n
    if let some s := strike then
      let mut k := s.fade t
      if s.crit != 1 && lead g ≤ src && (i < lead g → g.posts[i]!.foe.fights) then
        if (← roll 100) < g.players[src-lead g]!.heads then k := k*s.crit
      if s.behind != 1 && lead g ≤ i && 0.5 < w.heroes[i-lead g]!.face.dot dir then k := k*s.behind
      if k != 1 then n := scaled n k
    score g src i (gun.getD (((← get).heroes[src-lead g]?.map (·.gun)).getD 0))
    hurt g i n src
    inflict g i src inflicts
    if let some s := strike then if !allied g w src i then shove g i dir s.push

def launch (src : Nat) (dir : Spot) (s : Strike) (speed : Float) (blast : Nat) (aim : Nat) (deals : Float := 1) (gun : Option Nat := none) : M Unit := modify fun w =>
  let (a,z) := place g w src
  let (b,h) := if aim < bodies g then place g w aim else (a,z)
  let t := max 1 (a.far b/speed)
  {w with balls := w.balls.push {at_ := a, z := z+muzzleOf g w src-4, v := dir.scale speed, vz := (if aim < bodies g then (h-z)/t else 0) + s.arc*t/2, push := s.push, arc := s.arc, times := s.times, sides := s.sides, blast, owner := src, born := w.now, aim, follows := s.follows, rays := s.rays, rayDamage := s.rayDamage, deals, inflicts := s.inflicts, gun := gun.getD (if lead g ≤ src then w.heroes[src-lead g]!.gun else 0)}}

def explode : M Unit := do
  -- A blast can start another one, and each thing bursts once.
  for _ in [0:g.posts.size+4] do
    let w ← get
    if w.blasts.isEmpty then return
    set {w with blasts := #[]}
    for {at_ := p, z, damage := n, source := src, thing, inflicts, push} in w.blasts do
      for i in [0:bodies g] do
        let w ← get
        if living g w i && (lead g ≤ i || !g.posts[i]!.foe.firm) then
          let (q,h) := place g w i
          let gap := wide q p - radiusOf g i
          let gap := if tall g then max gap (max (z - h - heightOf g w i) (h - z)) else gap
          let d := (max 0 gap).toUInt64.toNat
          if d < n && look g w p z i then
            if thing && i < lead g && 0 < g.posts[i]!.foe.stride then modify fun w => {w with caught := w.caught+1}
            hurt g i (n-d) src
            inflict g i src inflicts
            if src = i || !allied g w src i then
              let part := (n-d).real/(max 1 n).real
              shove g i (q.sub p).unit (push.1*part,push.2*part)

def flyBalls : M Unit := do
  let l := (← get).balls
  modify fun w => {w with balls := #[]}
  for b in l do
    let w ← get
    let b := if 0 < b.follows && b.aim < bodies g && living g w b.aim then
        let (to,h) := place g w b.aim
        let d := to.sub b.at_
        let v := turned b.v (max (-b.follows) (min b.follows (Float.atan2 (b.v.cross d) (b.v.dot d))))
        {b with v, vz := (h+24-b.z)/max 1 (d.size/max 1 v.size)}
      else b
    let b := if b.arc == 0 then b else {b with vz := b.vz-b.arc}
    let p := b.at_.add b.v
    let z := b.z + b.vz
    let mut hit := none
    for i in [0:bodies g] do
      if i != b.owner && hit.isNone && living g w i && !sunk g w i && wide (spotAt g w i) p < breadth g w i + 6 && !through g w b.owner i then
        let h := (feetAt g w i)
        if h - 8 ≤ z && z ≤ h + heightOf g w i + 8 then hit := some i
    let wall := match g.site.roomAt p with
      | none => true
      | some r => shut g.site w r || z < g.site.rooms[r]!.floor || g.site.rooms[r]!.ceiling < z || !g.site.free b.at_ b.z p z true
    if hit.isNone && !wall then modify fun w => {w with balls := w.balls.push {b with at_ := p, z}} else
      if let some i := hit then
        let friend := i < lead g && b.owner < lead g && g.posts[i]!.foe.kin == g.posts[b.owner]!.foe.kin
        score g b.owner i b.gun
        if !friend then
          let n ← damage b.times b.sides
          hurt g i (if b.deals == 1 then n else scaled n b.deals) b.owner
          inflict g i b.owner b.inflicts
          if b.blast = 0 && !allied g w b.owner i then shove g i b.v.unit b.push
      if 0 < b.blast then modify fun w => {w with blasts := w.blasts.push {at_ := if hit.isSome then p else b.at_, z, damage := b.blast, source := b.owner, inflicts := b.inflicts, push := b.push}}
      for k in [0:b.rays] do
        shoot g b.owner (turned b.v.unit (1.5708*((k.real+0.5)/b.rays.real - 0.5))) b.rayDamage 1024 (some b.gun)

/-! ## Enemies -/

def compass : Array Spot := #[⟨1,0⟩,⟨0.72,0.72⟩,⟨0,1⟩,⟨-0.72,0.72⟩,⟨-1,0⟩,⟨-0.72,-0.72⟩,⟨0,-1⟩,⟨0.72,-0.72⟩]

@[inline] private def closer (from_ to q : Spot) (reach : Float) : Bool := let d := wide q to; d < reach && d < wide q from_
/-- Another body stands at a place and the move leads nearer to it. -/
def crowded (w : World) (self : Nat) (from_ to : Spot) : Bool :=
  let r := radiusOf g self
  -- Most bodies are far away, so the distance comes first.
  let rec units : Nat → Bool
    | 0 => false
    | i+1 => (closer from_ to w.units[i]!.at_ (r+g.posts[i]!.foe.radius) && i != self && living g w i && !g.posts[i]!.foe.thin && !apart g w self i && !(lead g ≤ self && w.heroes[self-lead g]!.rides == some i)) || units i
  let rec heroes : Nat → Bool
    | 0 => false
    | i+1 => (closer from_ to w.heroes[i]!.at_ (r+g.site.radius) && lead g + i != self && living g w (lead g + i) && !apart g w self (lead g + i)) || heroes i
  heroes g.players.size || units g.posts.size

/-- Some living body, `self` excepted, stands so near to a place that `crowded` can meet it on a move of at most the length `far` from there. Without such a body `crowded` is false. -/
def meets (w : World) (self : Nat) (from_ : Spot) (far : Float) : Bool :=
  let r := radiusOf g self + far + 1
  let rec units : Nat → Bool
    | 0 => false
    | i+1 => (wide w.units[i]!.at_ from_ < r+g.posts[i]!.foe.radius && i != self && living g w i && !g.posts[i]!.foe.thin) || units i
  let rec heroes : Nat → Bool
    | 0 => false
    | i+1 => (wide w.heroes[i]!.at_ from_ < r+g.site.radius && lead g + i != self && living g w (lead g + i)) || heroes i
  heroes g.players.size || units g.posts.size

def stepUnit (i dir : Nat) : M Bool := do
  if 8 ≤ dir then return false
  let w ← get
  let u := w.units[i]!
  let f := g.posts[i]!.foe
  let p := u.at_.add (compass[dir]!.scale f.stride)
  match feel g w p f.radius u.z f.height with
  | none => return false
  | some (top,roof,low) =>
    let step := g.site.step
    if roof - top < f.height || (!f.flies && (step < top - u.z || step < top - low)) || crowded g w i u.at_ p || (g.site.pools && !f.flies && (g.site.roomAt p).any (g.site.rooms[·]!.swims)) then return false
    set {w with units := w.units.set! i {u with at_ := p, z := if f.flies then max top (min (roof-f.height) (u.z + max (-12) (min 12 ((feetAt g w u.target) - u.z)))) else top}}
    return true

/-- Look for a way toward the target: straight, then along one axis, then the old direction, then any other one, and back at last. -/
def turnUnit (i : Nat) : M Unit := do
  let w ← get
  let u := w.units[i]!
  let d := (spotAt g w u.target).sub u.at_
  let f := g.posts[i]!.foe
  let h := if 10 < d.x then 0 else if d.x < -10 then 4 else 8
  let v := if 10 < d.y then 2 else if d.y < -10 then 6 else 8
  let diagonal := match h,v with | 0,2 => 1 | 4,2 => 3 | 4,6 => 5 | 0,6 => 7 | _,_ => 8
  -- An enemy that takes cover tries the steps out of the view of its target first.
  let hides : Bool ← if f.covers then (do return (← roll 2) == 0) else pure false
  let hidden (dir : Nat) : Bool := dir < 8 && let p := u.at_.add (compass[dir]!.scale (3*f.stride)); (g.site.roomAt p).isSome && !look g w p (u.z+f.height*3/4) u.target
  let back := if u.dir < 8 then (u.dir+4)%8 else 9
  let swap := 200 < (← roll 256) || d.x.abs < d.y.abs
  let other := if (← roll 2) = 0 then [0,1,2,3,4,5,6,7] else [7,6,5,4,3,2,1,0]
  for dir in (if hides then ((List.range 8).filter hidden) else []) ++ ([diagonal] ++ (if swap then [v,h] else [h,v]) ++ [u.dir] ++ other).filter (· != back) ++ [back%8] do
    if ← stepUnit g i dir then
      let n ← roll 16
      modify fun w => {w with units := w.units.modify i ({· with dir, steps := n})}
      return
  modify fun w => {w with units := w.units.modify i ({· with dir := 8})}

/-- The living hero next to a place for whom `ok` holds. -/
def closest (w : World) (p : Spot) (ok : Nat → Bool := fun _ => true) : Option Nat := Id.run do
  let mut best : Option (Float × Nat) := none
  for i in [lead g:bodies g] do
    if living g w i then
      let d := (spotAt g w i).far p
      if best.all (d < ·.1) && ok i then best := some (d,i)
  return best.map (·.2)

/-- The ticks of a step or a pause of an enemy. -/
def paced (u : Unit_) (n : Nat) : Nat := let k := Active.over u.effects (·.speed); if k == 1 then n else (n.real/max 0.05 k).ceil.toUInt64.toNat

def attack (i : Nat) (s : Strike) : M Unit := do
  let w ← get
  let u := w.units[i]!
  let f := g.posts[i]!.foe
  let (b,z) := place g w u.target
  let d := (b.sub u.at_).unit
  -- A target that is hard to see draws the shots away, and a dizzy enemy shoots past it.
  let blur := Active.astray u.effects (effects g w u.target)
  let d ← if 0 < blur then pure (turned d (blur*(← error))) else pure d
  let deals := Active.over u.effects (·.deals)
  let hits : M Nat := do let n ← damage s.times s.sides; return if deals == 1 then n else scaled n deals
  match s.reach with
  | .sight blast =>
    if look g w u.at_ (u.z+g.muzzle) u.target then
      hurt g u.target (← hits) i
      inflict g u.target i s.inflicts
      modify fun w => {w with blasts := w.blasts.push {at_ := b.add (d.scale (-24)), z := z+16, damage := blast, source := i, inflicts := s.inflicts}}
  | .birth kin =>
    -- The new enemy flies at once at the target.
    let free := (List.range g.posts.size).find? fun k => g.posts[k]!.reserve && g.posts[k]!.foe.kin == kin && w.units[k]!.mode == .dead
    if let some k := free then
      let e := g.posts[k]!.foe
      let p := u.at_.add (d.scale (f.radius + e.radius + 8))
      if (feel g w p e.radius u.z e.height).any fun (top,roof,_) => e.height ≤ roof - top then
        let speed := match e.far.map (·.reach) with | some (.flight v _) => v | _ => 0
        forget k
        modify fun w => {w with units := w.units.set! k {at_ := p, z := u.z, health := e.health, layers := e.layers, mode := .chase, clock := 1, target := u.target, dash := if 0 < speed then some (d.scale speed) else none}}
  | .touch length =>
    if u.at_.far b < length - 16 + radiusOf g u.target && (z-u.z).abs < f.height + 16 && look g w u.at_ (u.z+g.muzzle) u.target then
      hurt g u.target (← hits) i
      inflict g u.target i s.inflicts
  | .line spread => for _ in [0:s.count] do
      let dir := turned d (spread*(← error))
      let rise ← if tall g then (do return some (slope g w (u.z+g.muzzle) u.target (b.far u.at_) + spread*(← error))) else pure none
      shoot g i dir (← hits) (inflicts := s.inflicts) (strike := some s) (rise := rise)
  | .flight speed blast =>
    if f.charges then modify fun w => {w with units := w.units.modify i ({· with dash := some (d.scale speed)})}
    else for k in [0:s.count] do launch g i (turned d (0.1*k.real)) s speed blast u.target deals

def begin_ (i : Nat) (s : Strike) (close : Bool) : M Unit := do
  let (n,shots) := s.frames[0]?.getD (1,0)
  modify fun w => {w with units := w.units.modify i ({· with mode := .strike, close, frame := 0, clock := n, just := !close})}
  for _ in [0:shots] do attack g i s

def think (i : Nat) : M Unit := do
  let w ← get
  let u := w.units[i]!
  let f := g.posts[i]!.foe
  let u := {u with react := u.react-1, grudge := u.grudge-1, clock := paced u f.beat}
  let some u := (if living g w u.target then some u else (closest g w u.at_ (!allied g w i ·)).map fun k => {u with target := k, grudge := 0}) | modify fun w => {w with units := w.units.set! i u}
  set {w with units := w.units.set! i u}
  if u.just && !g.fierce then
    modify fun w => {w with units := w.units.modify i ({· with just := false})}
    turnUnit g i
    return
  let sees := spots g w u.at_ (u.z+f.height*3/4) u.target
  -- An enemy without a grudge leaves a hero whom it does not see for one whom it sees.
  let other := if sees || 0 < u.grudge || g.players.size ≤ 1 || u.target < lead g then none else closest g w u.at_ (fun k => !allied g w i k && spots g w u.at_ (u.z+f.height*3/4) k)
  let (u,sees) := match other with | some k => ({u with target := k},true) | none => (u,sees)
  if other.isSome then modify fun w => {w with units := w.units.set! i u}
  let d := u.at_.far (spotAt g w u.target)
  if let some s := f.near then
    if d < f.claw + radiusOf g u.target && sees then
      begin_ g i s true
      return
  if let some s := f.far then
    if (g.fierce || u.steps = 0) && sees && u.react = 0 then
      if (← roll 256) < f.urge d then
        begin_ g i s false
        return
  if f.raises then
    let body := (List.range g.posts.size).find? fun k => let v := w.units[k]!; let e := g.posts[k]!
      k != i && v.mode == .dead && !e.reserve && e.foe.rises && 0 < e.foe.stride && v.fell + 30 < w.now && wide v.at_ u.at_ < f.radius + e.foe.radius + f.stride && !crowded g w i u.at_ v.at_
    if let some k := body then
      modify fun w => {w with units := (w.units.modify i ({· with clock := 30})).modify k fun v => {v with health := g.posts[k]!.foe.health, layers := g.posts[k]!.foe.layers, mode := .pain, clock := 30, target := u.target, grudge := 0, dash := none}}
      return
  let moved ← if u.steps = 0 then pure false else stepUnit g i u.dir
  if moved then modify fun w => {w with units := w.units.modify i ({· with steps := u.steps-1})} else turnUnit g i

def unitTick (i : Nat) : M Unit := do
  let w ← get
  let u := w.units[i]!
  let f := g.posts[i]!.foe
  if u.mode == .dead && 0 < f.stride && !g.posts[i]!.reserve then
    if let some n := g.back then
      if u.fell + n ≤ w.now && w.now%32 = i%32 then
        if (← roll 256) < 5 then
          let p := g.posts[i]!.at_
          let free := (List.range (bodies g)).all fun k => k = i || !living g w k || radiusOf g k + f.radius ≤ wide (spotAt g w k) p
          if free then
            forget i
            modify fun w => {w with units := w.units.set! i {at_ := p, z := ((g.site.roomAt p).map fun r => g.site.rooms[r]!.floor).getD 0, health := f.health, layers := f.layers, target := ((closest g w p).getD (lead g))}}
  if let some n := f.trips then
    if u.mode != .dead && (closest g w u.at_ fun k => (u.side.isNone || !allied g w i k) && (spotAt g w k).far u.at_ < n && ((feetAt g w k)-u.z).abs < g.site.size).isSome then
      hurtUnit g i u.health.toNat i true
      return
  if u.mode == .dead || !f.fights || Active.held u.effects then return
  if let some v := u.dash then
    let p := u.at_.add v
    let mut hit := none
    for k in [0:bodies g] do
      if k != i && living g w k && wide (spotAt g w k) p < f.radius + radiusOf g k then hit := some k
    let stop : Unit_ → Unit_ := ({· with dash := none, mode := .chase, clock := f.beat})
    if let some k := hit then
      modify fun w => {w with units := w.units.modify i stop}
      if let some s := f.far then
        let n ← damage s.times s.sides
        let deals := Active.over u.effects (·.deals)
        hurt g k (if deals == 1 then n else scaled n deals) i
        inflict g k i s.inflicts
    else match feel g w p f.radius u.z f.height with
      | some (top,roof,_) =>
        if roof - top < f.height then modify fun w => {w with units := w.units.modify i stop}
        else modify fun w => {w with units := w.units.modify i ({· with at_ := p, z := max top (min (roof-f.height) u.z)})}
      | none => modify fun w => {w with units := w.units.modify i stop}
    return
  match u.mode with
  | .sleep =>
    if (w.now+i)%10 = 0 then
      if let some k := closest g w u.at_ (fun k => !allied g w i k && spots g w u.at_ (u.z+f.height*3/4) k) then
        modify fun w => {w with units := w.units.modify i ({· with mode := .chase, clock := 1, target := k})}
  | _ =>
    if 1 < u.clock then set {w with units := w.units.set! i {u with clock := u.clock-1}} else
    match u.mode with
    | .strike =>
      let some s := (if u.close then f.near else f.far) | return
      let next := u.frame+1
      let next := if next < s.frames.size then some next else s.held.bind fun k => if look g w u.at_ (u.z+g.muzzle) u.target then some k else none
      match next with
      | some k =>
        let (n,shots) := s.frames[k]!
        set {w with units := w.units.set! i {u with frame := k, clock := n}}
        for _ in [0:shots] do attack g i s
      | none =>
        set {w with units := w.units.set! i {u with mode := .chase}}
        think g i
    | _ =>
      set {w with units := w.units.set! i {u with mode := .chase}}
      think g i

/-- The clock of the effects and the layers of all bodies. -/
def effectTick : M Unit := do
  let w ← get
  let beats (l : List Active) : List (Int × Option Nat) := if l.isEmpty then [] else l.filterMap fun a => a.effect.pulse.bind fun (every,n) => if (a.left.getD w.now)%(max 1 every) = 0 then some (n,a.by_) else none
  for i in [0:bodies g] do
    for (n,by_) in beats (effects g w i) do
      if n < 0 then hurt g i n.natAbs (by_.getD i) true else
      if lead g ≤ i then mine (i-lead g) fun m => if m.alive && !m.down && m.fell.isNone && m.pack.health < m.pack.most then {m with pack := {m.pack with health := min m.pack.most (m.pack.health+n.toNat)}} else m
      else modify fun w => {w with units := w.units.modify i fun u => if u.mode == .dead then u else {u with health := min (g.posts[i]!.foe.health : Int) (u.health+n)}}
  modify fun w => {w with
    units := if w.units.any fun u => !(u.effects.isEmpty && u.layers.isEmpty) then w.units.map fun u => if u.mode == .dead then u else {u with effects := Active.next u.effects, layers := Layer.grow u.layers w.now u.hurtAt} else w.units
    -- Most heroes have no effect and get nothing back on this tick, and they stay the same objects.
    heroes := w.heroes.map fun m =>
      let health := match m.pack.heals with | some r => if m.alive && !m.down && m.fell.isNone && m.pack.health < m.pack.most && r.due w.now m.hurtAt then min m.pack.most (m.pack.health+r.gain) else m.pack.health | none => m.pack.health
      if m.pack.effects.isEmpty && health = m.pack.health && (m.down || m.pack.layers.all (·.heals.isNone)) then m else
      {m with pack := {m.pack with health, effects := Active.next m.pack.effects, layers := if m.down then m.pack.layers else Layer.grow m.pack.layers w.now m.hurtAt}}}

end Internal
end Gamelib.Sectors.Fight
