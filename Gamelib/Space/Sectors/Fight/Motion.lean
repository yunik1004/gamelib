import Gamelib.Space.Sectors.Fight.Arms

/-! How the bodies of `Sectors.Fight` move: heroes walk, jump and fall, and a current carries swimmers and boats. -/

namespace Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice)
variable (g : Game)

/-- Count the ticks in which a hero pushes and does not move from its old place. -/
def halts (h : Nat) (m : Hero) (dir : Spot) : M Unit := do
  if 1 < g.players.size && 0.5 < dir.size then
    let halted := if (← get).heroes[h]!.at_.far m.at_ < 1 then m.halted+1 else m.halted-1
    if halted != m.halted then mine h ({· with halted})
/-- The push of a hero along a direction. It goes ahead faster than to its side. -/
def pushed (m : Hero) (dir : Spot) : Spot :=
  let side : Spot := ⟨-m.face.y,m.face.x⟩
  (m.face.scale (g.push.1*m.face.dot dir)).add (side.scale (g.push.2*side.dot dir))
/-- Effects and water change the speed of a hero. -/
def pace (w : World) (h : Nat) : Float := Active.over w.heroes[h]!.pack.effects (·.speed) * (if wet g w h then g.swim.slow else 1)

/-- Move a hero that cannot jump. At a wall it slides along it. -/
def walk (h : Nat) (dir : Spot) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  if 0 < m.stall then mine h ({· with stall := m.stall-1, v := ⟨0,0⟩}) else
  let push := pushed g m dir
  let slow := pace g w h
  let rush := w.now < m.rush.1
  let v := if rush then m.rush.2 else if slow == 1 then m.v.add push else m.v.add (push.scale slow)
  let mut done := false
  for a in [0,0.6,-0.6,1.2,-1.2] do
    if !done && 0.01 < v.size then
      let u := (turned v a).scale (Float.cos a)
      let p := m.at_.add u
      if let some z := footing g w h m.z p then
        if m.leap || m.z - g.site.step ≤ z then
          let up := if g.site.step < z - m.z then ((z-m.z)/4).toUInt64.toNat else 0
          mine h ({· with at_ := p, z, v := if rush then ⟨0,0⟩ else u.scale g.grip, stall := up})
          done := true
  halts g h m dir
  if !done then mine h ({· with v := ⟨0,0⟩})

/-- Move a hero that can jump and fall. In the air it keeps its speed and steers a little. -/
def soar (h : Nat) (dir : Spot) (a : Air) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let s := g.site
  if 0 < m.stall then mine h ({· with stall := m.stall-1, v := ⟨0,0⟩}) else
  let (top,roof) := match touch g w m.at_ s.radius m.z s.size with | some x => (x.top,x.roof) | none => (m.z,m.z+s.size)
  let stands := m.vz ≤ 0 && m.z ≤ top + 0.01
  let left := if stands then m.pack.jumps else m.jumps
  let wet := wet g w h
  let jumps := m.hop && !wet && 0 < left && (stands || m.vz ≤ 0.15*a.jump)
  let stands := stands && !jumps
  let rush := w.now < m.rush.1
  let lift := m.pack.effects.findSome? (·.effect.soars)
  let stands := stands && lift.isNone
  let vz := if stands || rush then 0 else match lift with
    | some (speed,height) => if m.z < top + height then speed else 0
    | none => (if jumps then a.jump else m.vz) - a.gravity
  let z := if stands then top else m.z+vz
  let (z,vz) := if roof < z + s.size then (max top (roof-s.size),min 0 vz) else (z,vz)
  let lands := !stands && z ≤ top && vz ≤ 0
  let (z,deep) := if lands then (top,vz*vz/(2*max 1e-6 a.gravity)) else (z,0)
  let slow := pace g w h
  let push := (pushed g m dir).scale (slow*if stands then 1 else a.control)
  let v := if rush then m.rush.2 else m.v.add push
  let limit := max m.v.size (g.push.1*slow/max 1e-6 (1-g.grip))
  let v := if stands || rush || v.size ≤ limit then v else v.scale (limit/v.size)
  let (vz,left) := (if lands then 0 else vz,if jumps then left-1 else left)
  -- A hero that stands on its floor stays the same object.
  if m.hop || left != m.jumps || z.toBits != m.z.toBits || vz.toBits != m.vz.toBits then mine h ({· with z, vz, jumps := left, hop := false})
  -- Deep water makes a fall soft.
  if let some (safe,n) := a.hurts then if safe < deep && !Internal.wet g (← get) h then hurtHero g h ((deep-safe)*n).toUInt64.toNat (lead g + h) true
  let w ← get
  let mut done := false
  for b in [0,0.6,-0.6,1.2,-1.2] do
    if !done && 0.01 < v.size then
      let u := (turned v b).scale (Float.cos b)
      let p := m.at_.add u
      if let some ⟨y,r,_⟩ := tread g w h z p then
        if s.size ≤ r - max y z && (!stands || m.leap || z - s.step ≤ y) then
          let up := if s.step < y - z then ((y-z)/4).toUInt64.toNat else 0
          -- A body that leaves an edge falls. One that meets a floor in the air stands on it.
          let z := if stands && z - s.step ≤ y then y else max y z
          mine h fun m => {m with at_ := p, z, vz := if z ≤ y then max 0 m.vz else m.vz, v := if rush then ⟨0,0⟩ else if stands then u.scale g.grip else u, stall := up}
          done := true
  halts g h m dir
  if !done then mine h ({· with v := ⟨0,0⟩})

/-- The current carries a swimmer. -/
def drift (h : Nat) : M Unit := do
  let w ← get
  if !g.site.pools || !wet g w h then return
  let m := w.heroes[h]!
  if let some r := g.site.roomAt m.at_ then
    let f := g.site.rooms[r]!.flow
    if f.x == 0 && f.y == 0 then return
    let p := m.at_.add f
    if let some z := footing g w h m.z p then if z ≤ m.z + g.site.step then mine h ({· with at_ := p, z})
/-- The current carries a boat with its friends. -/
def float (i : Nat) : M Unit := do
  let w ← get
  let some s := g.roads | return
  let u := w.units[i]!
  if let some r := s.roomAt u.at_ then
    let f := s.rooms[r]!.flow
    if f.x == 0 && f.y == 0 then return
    let p := u.at_.add f
    if (s.roomAt p).any (s.rooms[·]!.swims) && !crowded g w i u.at_ p && (s.feelAt p g.posts[i]!.foe.radius u.z g.posts[i]!.foe.height (shut g.site w)).any fun (top,_,_) => top ≤ u.z + s.step then
      set {w with units := w.units.modify i ({· with at_ := p})}
/-- The direction in which a swimmer pushes to move along `dir`. It steers against the current, and without a goal it keeps its place. -/
def steer (w : World) (h : Nat) (dir : Spot) : Spot := if !g.site.pools || !wet g w h then dir else match g.site.roomAt w.heroes[h]!.at_ with
  | none => dir
  | some r =>
    let f := g.site.rooms[r]!.flow
    if f.x == 0 && f.y == 0 then dir else
    let v := max 0.01 (g.push.2*g.swim.slow*Active.over w.heroes[h]!.pack.effects (·.speed)/max 1e-6 (1-g.grip))
    if dir.size < 0.1 then f.scale (-(min 1 (v/max 1e-6 f.size))/v) else
    let u := dir.unit
    let c := f.sub (u.scale (f.dot u))
    if v ≤ c.size then c.unit.scale (-1) else ((u.scale (v*v-c.size*c.size).sqrt).sub c).unit

end Gamelib.Sectors.Fight.Internal
