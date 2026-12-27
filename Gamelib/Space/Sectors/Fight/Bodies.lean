import Gamelib.Space.Sectors.Fight.Parts
import Gamelib.Verification.Balance.Lab

/-! The state of a fight on a level of `Sectors`, the damage and the enemies. All bodies have one row of numbers: first the enemies and things, then the heroes. -/

namespace Gamelib.Sectors.Fight
open Gamelib.Lab (Dice)

/-! ## The state -/

namespace Internal
inductive Mode where | sleep | chase | strike | pain | dead deriving DecidableEq, Inhabited
structure Unit_ where
  at_ : Spot
  z : Float
  health : Int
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
  gun : Nat := 0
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
  deriving Inhabited
structure World where
  dice : Dice
  now : Nat := 0
  heroes : Array Hero
  units : Array Unit_
  balls : Array Ball := #[]
  /-- The place, the height, the damage, the source and whether a thing burst. -/
  blasts : Array (Spot × Float × Nat × Nat × Bool) := #[]
  caught : Nat := 0
  opens : Array Nat
  shuts : Array Nat
  loot : Array (Drop × Spot)
  taken : Array Bool
  /-- The tick at which somebody took an item of the stage. -/
  gone : Array Nat := #[]
  over : Option End := none

abbrev M := StateM World
def roll (n : Nat) : M Nat := modifyGet fun w => let (k,d) := w.dice.roll n; (k,{w with dice := d})
/-- The difference of two random numbers, from -1 to 1. -/
def error : M Float := do return ((← roll 256).toFloat - (← roll 256).toFloat)/255
def damage (times sides : Nat) : M Nat := do return times*(1 + (← roll sides))
def turned (a : Spot) (angle : Float) : Spot := let (c,s) := (angle.cos,angle.sin); ⟨a.x*c-a.y*s,a.x*s+a.y*c⟩
def wide (a b : Spot) : Float := max (a.x-b.x).abs (a.y-b.y).abs
def shut (s : Site) (w : World) (i : Nat) : Bool := s.rooms[i]!.door && !(w.opens[i]! ≤ w.now && w.now < w.shuts[i]!)

variable (g : Game)

/-- The number of the first hero among all bodies, and the number of all bodies. -/
def lead : Nat := g.posts.size
def bodies : Nat := g.posts.size + g.players.size
def radiusOf (i : Nat) : Float := if lead g ≤ i then g.site.radius else g.posts[i]!.foe.radius
def heightOf (i : Nat) : Float := if lead g ≤ i then g.site.size else g.posts[i]!.foe.height
def place (w : World) (i : Nat) : Spot × Float := if lead g ≤ i then let m := w.heroes[i-lead g]!; (m.at_,m.z) else let u := w.units[i]!; (u.at_,u.z)
def living (w : World) (i : Nat) : Bool := if lead g ≤ i then w.heroes[i-lead g]!.alive else w.units[i]!.mode != .dead
def mine (h : Nat) (f : Hero → Hero) : M Unit := modify fun w => {w with heroes := w.heroes.modify h f}
/-- A new enemy with an old number is new for all eyes. -/
def forget (k : Nat) : M Unit := modify fun w => {w with heroes := w.heroes.map fun m => {m with first := m.first.set! k 0, last := m.last.set! k 0}}

def look (w : World) (a : Spot) (eye : Float) (i : Nat) : Bool :=
  let (b,z) := place g w i
  g.site.sees a eye b z (z+heightOf g i) (shut g.site w)

/-! ## Damage -/

def hurtHero (h n src : Nat) : M Unit := modify fun w =>
  let m := w.heroes[h]!
  if !m.alive || 0 < m.pack.powers.whole then w else
  let part := if g.rules.versus || src < lead g || src = lead g + h then 1 else g.rules.friendly
  let n := (n.toFloat*g.hurt*part).floor.toUInt64.toNat
  let saved := min m.pack.armor (n.toFloat*m.pack.save).floor.toUInt64.toNat
  let left := m.pack.health - (n-saved)
  let wounds := match g.site.roomAt m.at_ with | some r => m.wounds.modify r (· + n) | none => m.wounds
  {w with heroes := w.heroes.set! h {m with
    hurts := m.hurts.modify src (· + n), wounds, pack := {m.pack with armor := m.pack.armor-saved, health := left}, fell := if left = 0 then m.fell.or (some src) else m.fell}}

def hurtUnit (i n src : Nat) : M Unit := do
  let f := g.posts[i]!.foe
  let u := (← get).units[i]!
  if u.mode == .dead then return
  if u.health ≤ n then
    modify fun w => {w with units := w.units.set! i {u with health := 0, mode := .dead, dash := none, fell := w.now}}
    if lead g ≤ src then mine (src-lead g) fun m => {m with kills := m.kills + if 0 < f.stride then 1 else 0}
    if 0 < f.burst then modify fun w => {w with blasts := w.blasts.push (u.at_,u.z+16,f.burst,src,true)}
    if let some d := f.drop then modify fun w => {w with loot := w.loot.push (d,u.at_), taken := w.taken.push false}
  else
    let hit := (← roll 256) < f.pain && 0 < f.stride
    let turn := src != i && (lead g ≤ src || !g.posts[src]!.foe.raises) && (u.grudge = 0 || u.mode == .sleep)
    modify fun w => {w with units := w.units.set! i {u with
      health := u.health - n
      mode := if hit then .pain else if u.mode == .sleep && 0 < f.stride then .chase else u.mode
      clock := if hit then f.flinch else u.clock
      dash := if hit then none else u.dash
      react := if hit then 0 else u.react
      target := if turn then src else u.target, grudge := if turn then 100 else u.grudge}}

def hurt (i n src : Nat) : M Unit := if lead g ≤ i then hurtHero g (i-lead g) n src else hurtUnit g i n src

/-- Count a hit of a hero. A hit of a friend does not count. -/
def score (src i gun : Nat) : M Unit := if lead g ≤ src && (i < lead g || g.rules.versus) then mine (src-lead g) fun m => {m with hits := m.hits.modify gun (· + 1)} else pure ()

/-- A straight shot hits the first body near its line. -/
def shoot (src : Nat) (dir : Spot) (n : Nat) (length : Float := 2048) : M Unit := do
  let w ← get
  let (a,z) := place g w src
  let mut best : Option (Float × Nat) := none
  for i in [0:bodies g] do
    if i != src && living g w i then
      let d := (place g w i).1.sub a
      let t := dir.dot d
      if 0 < t && t < length + radiusOf g i && (dir.cross d).abs < radiusOf g i && best.all (t < ·.1) then
        if look g w a (z+36) i then best := some (t,i)
  if let some (_,i) := best then
    score g src i (((← get).heroes[src-lead g]?.map (·.gun)).getD 0)
    hurt g i n src

def launch (src : Nat) (dir : Spot) (s : Strike) (speed : Float) (blast : Nat) (aim : Nat) : M Unit := modify fun w =>
  let (a,z) := place g w src
  let (b,h) := if aim < bodies g then place g w aim else (a,z)
  let t := max 1 (a.far b/speed)
  {w with balls := w.balls.push {at_ := a, z := z+32, v := dir.scale speed, vz := if aim < bodies g then (h-z)/t else 0, times := s.times, sides := s.sides, blast, owner := src, born := w.now, aim, follows := s.follows, rays := s.rays, rayDamage := s.rayDamage, gun := if lead g ≤ src then w.heroes[src-lead g]!.gun else 0}}

def explode : M Unit := do
  -- A blast can start another one, and each thing bursts once.
  for _ in [0:g.posts.size+4] do
    let w ← get
    if w.blasts.isEmpty then return
    set {w with blasts := #[]}
    for (p,z,n,src,thing) in w.blasts do
      for i in [0:bodies g] do
        let w ← get
        if living g w i && (lead g ≤ i || !g.posts[i]!.foe.firm) then
          let d := (max 0 (wide (place g w i).1 p - radiusOf g i)).toUInt64.toNat
          if d < n && look g w p z i then
            if thing && i < lead g && 0 < g.posts[i]!.foe.stride then modify fun w => {w with caught := w.caught+1}
            hurt g i (n-d) src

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
    let p := b.at_.add b.v
    let z := b.z + b.vz
    let mut hit := none
    for i in [0:bodies g] do
      if i != b.owner && hit.isNone && living g w i && wide (place g w i).1 p < radiusOf g i + 6 then
        let h := (place g w i).2
        if h - 8 ≤ z && z ≤ h + heightOf g i + 8 then hit := some i
    let wall := match g.site.roomAt p with
      | none => true
      | some r => shut g.site w r || z < g.site.rooms[r]!.floor || g.site.rooms[r]!.ceiling < z
    if hit.isNone && !wall then modify fun w => {w with balls := w.balls.push {b with at_ := p, z}} else
      if let some i := hit then
        let friend := i < lead g && b.owner < lead g && g.posts[i]!.foe.kin == g.posts[b.owner]!.foe.kin
        score g b.owner i b.gun
        if !friend then hurt g i (← damage b.times b.sides) b.owner
      if 0 < b.blast then modify fun w => {w with blasts := w.blasts.push (if hit.isSome then p else b.at_,z,b.blast,b.owner,false)}
      for k in [0:b.rays] do
        shoot g b.owner (turned b.v.unit (1.5708*((k.toFloat+0.5)/b.rays.toFloat - 0.5))) b.rayDamage 1024

/-! ## Enemies -/

def compass : Array Spot := #[⟨1,0⟩,⟨0.72,0.72⟩,⟨0,1⟩,⟨-0.72,0.72⟩,⟨-1,0⟩,⟨-0.72,-0.72⟩,⟨0,-1⟩,⟨0.72,-0.72⟩]

/-- Another body stands at a place and the move leads nearer to it. -/
def crowded (w : World) (self : Nat) (from_ to : Spot) : Bool := Id.run do
  let r := radiusOf g self
  for i in [0:bodies g] do
    if i != self && living g w i then
      let q := (place g w i).1
      if wide q to < r + radiusOf g i && wide q to < wide q from_ then return true
  return false

def stepUnit (i dir : Nat) : M Bool := do
  if 8 ≤ dir then return false
  let w ← get
  let u := w.units[i]!
  let f := g.posts[i]!.foe
  let p := u.at_.add (compass[dir]!.scale f.stride)
  match g.site.feel p f.radius (shut g.site w) with
  | none => return false
  | some (top,roof,low) =>
    let step := g.site.step
    if roof - top < f.height || (!f.flies && (step < top - u.z || step < top - low)) || crowded g w i u.at_ p then return false
    set {w with units := w.units.set! i {u with at_ := p, z := if f.flies then max top (min (roof-f.height) (u.z + max (-12) (min 12 ((place g w u.target).2 - u.z)))) else top}}
    return true

/-- Look for a way toward the target: straight, then along one axis, then the old direction, then any other one, and back at last. -/
def turnUnit (i : Nat) : M Unit := do
  let w ← get
  let u := w.units[i]!
  let d := (place g w u.target).1.sub u.at_
  let h := if 10 < d.x then 0 else if d.x < -10 then 4 else 8
  let v := if 10 < d.y then 2 else if d.y < -10 then 6 else 8
  let diagonal := match h,v with | 0,2 => 1 | 4,2 => 3 | 4,6 => 5 | 0,6 => 7 | _,_ => 8
  let back := if u.dir < 8 then (u.dir+4)%8 else 9
  let swap := 200 < (← roll 256) || d.x.abs < d.y.abs
  let other := if (← roll 2) = 0 then [0,1,2,3,4,5,6,7] else [7,6,5,4,3,2,1,0]
  for dir in ([diagonal] ++ (if swap then [v,h] else [h,v]) ++ [u.dir] ++ other).filter (· != back) ++ [back%8] do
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
      let d := (place g w i).1.far p
      if best.all (d < ·.1) && ok i then best := some (d,i)
  return best.map (·.2)

def attack (i : Nat) (s : Strike) : M Unit := do
  let w ← get
  let u := w.units[i]!
  let f := g.posts[i]!.foe
  let (b,z) := place g w u.target
  let d := (b.sub u.at_).unit
  -- A hero in the mist draws the shots away by up to 45 degrees.
  let d ← if lead g ≤ u.target && 0 < w.heroes[u.target-lead g]!.pack.powers.dim then pure (turned d (0.78*(← error))) else pure d
  match s.reach with
  | .sight blast =>
    if look g w u.at_ (u.z+36) u.target then
      hurt g u.target (← damage s.times s.sides) i
      modify fun w => {w with blasts := w.blasts.push (b.add (d.scale (-24)),z+16,blast,i,false)}
  | .birth kin =>
    -- The new enemy flies at once at the target.
    let free := (List.range g.posts.size).find? fun k => g.posts[k]!.reserve && g.posts[k]!.foe.kin == kin && w.units[k]!.mode == .dead
    if let some k := free then
      let e := g.posts[k]!.foe
      let p := u.at_.add (d.scale (f.radius + e.radius + 8))
      if (g.site.feel p e.radius (shut g.site w)).any fun (top,roof,_) => e.height ≤ roof - top then
        let speed := match e.far.map (·.reach) with | some (.flight v _) => v | _ => 0
        forget k
        modify fun w => {w with units := w.units.set! k {at_ := p, z := u.z, health := e.health, mode := .chase, clock := 1, target := u.target, dash := if 0 < speed then some (d.scale speed) else none}}
  | .touch length =>
    if u.at_.far b < length - 16 + radiusOf g u.target && (z-u.z).abs < f.height + 16 && look g w u.at_ (u.z+36) u.target then hurt g u.target (← damage s.times s.sides) i
  | .line spread => for _ in [0:s.count] do shoot g i (turned d (spread*(← error))) (← damage s.times s.sides)
  | .flight speed blast =>
    if f.charges then modify fun w => {w with units := w.units.modify i ({· with dash := some (d.scale speed)})}
    else for k in [0:s.count] do launch g i (turned d (0.1*k.toFloat)) s speed blast u.target

def begin_ (i : Nat) (s : Strike) (close : Bool) : M Unit := do
  let (n,shots) := s.frames[0]?.getD (1,0)
  modify fun w => {w with units := w.units.modify i ({· with mode := .strike, close, frame := 0, clock := n, just := !close})}
  for _ in [0:shots] do attack g i s

def think (i : Nat) : M Unit := do
  let w ← get
  let u := w.units[i]!
  let f := g.posts[i]!.foe
  let u := {u with react := u.react-1, grudge := u.grudge-1, clock := f.beat}
  let some u := (if living g w u.target then some u else (closest g w u.at_).map fun k => {u with target := k, grudge := 0}) | modify fun w => {w with units := w.units.set! i u}
  set {w with units := w.units.set! i u}
  if u.just && !g.fierce then
    modify fun w => {w with units := w.units.modify i ({· with just := false})}
    turnUnit g i
    return
  let sees := look g w u.at_ (u.z+f.height*3/4) u.target
  -- An enemy without a grudge leaves a hero whom it does not see for one whom it sees.
  let other := if sees || 0 < u.grudge || g.players.size ≤ 1 || u.target < lead g then none else closest g w u.at_ (look g w u.at_ (u.z+f.height*3/4) ·)
  let (u,sees) := match other with | some k => ({u with target := k},true) | none => (u,sees)
  if other.isSome then modify fun w => {w with units := w.units.set! i u}
  let d := u.at_.far (place g w u.target).1
  if let some s := f.near then
    if d < 44 + radiusOf g u.target && sees then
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
      modify fun w => {w with units := (w.units.modify i ({· with clock := 30})).modify k fun v => {v with health := g.posts[k]!.foe.health, mode := .pain, clock := 30, target := u.target, grudge := 0, dash := none}}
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
          let free := (List.range (bodies g)).all fun k => k = i || !living g w k || radiusOf g k + f.radius ≤ wide (place g w k).1 p
          if free then
            forget i
            modify fun w => {w with units := w.units.set! i {at_ := p, z := ((g.site.roomAt p).map fun r => g.site.rooms[r]!.floor).getD 0, health := f.health, target := ((closest g w p).getD (lead g))}}
  if u.mode == .dead || f.stride ≤ 0 then return
  if let some v := u.dash then
    let p := u.at_.add v
    let mut hit := none
    for k in [0:bodies g] do
      if k != i && living g w k && wide (place g w k).1 p < f.radius + radiusOf g k then hit := some k
    let stop : Unit_ → Unit_ := ({· with dash := none, mode := .chase, clock := f.beat})
    if let some k := hit then
      modify fun w => {w with units := w.units.modify i stop}
      if let some s := f.far then hurt g k (← damage s.times s.sides) i
    else match g.site.feel p f.radius (shut g.site w) with
      | some (top,roof,_) =>
        if roof - top < f.height then modify fun w => {w with units := w.units.modify i stop}
        else modify fun w => {w with units := w.units.modify i ({· with at_ := p, z := max top (min (roof-f.height) u.z)})}
      | none => modify fun w => {w with units := w.units.modify i stop}
    return
  match u.mode with
  | .sleep =>
    if (w.now+i)%10 = 0 then
      if let some k := closest g w u.at_ (look g w u.at_ (u.z+f.height*3/4) ·) then
        modify fun w => {w with units := w.units.modify i ({· with mode := .chase, clock := 1, target := k})}
  | _ =>
    if 1 < u.clock then set {w with units := w.units.set! i {u with clock := u.clock-1}} else
    match u.mode with
    | .strike =>
      let some s := (if u.close then f.near else f.far) | return
      let next := u.frame+1
      let next := if next < s.frames.size then some next else s.held.bind fun k => if look g w u.at_ (u.z+36) u.target then some k else none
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

end Internal
end Gamelib.Sectors.Fight
