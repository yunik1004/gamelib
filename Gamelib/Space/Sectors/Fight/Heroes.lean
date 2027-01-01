import Gamelib.Space.Sectors.Fight.Powers
import Gamelib.Space.Sectors.Fight.Rides

/-! The computer player of `Sectors.Fight`. It walks the planned way, fights what it sees, avoids shots and collects items. In a fight between heroes it looks for the others at the places
where it hears or saw them, and at other times it visits the places of items by chance. It reloads, uses its powers in the moments that the brief names, bends down behind low walls and rests
until its layers are back. -/

namespace Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice)
variable (g : Game)

/-- Turn, shoot, use powers and walk. -/
def act (h : Nat) (p : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  mine h ({· with fought := m.fought + if m.target.isSome then 1 else 0, face := toward m p (sight g w m (if m.move.size < 0.1 then m.face else m.move)), busy := m.busy-1})
  if bound_ g w h then mine h ({· with shots := #[]}) else
    fire g h p
    castTick g h p
    let w ← get
    let m := w.heroes[h]!
    if let some t := m.target then
      if m.busy = 0 then pull g h t
    if !wet g w h then duck g h p
  let w ← get
  match g.air with
  | some a => soar g h (steer g w h w.heroes[h]!.move) a
  | none => walk g h (steer g w h m.move)

/-- A hero on a rope goes on to its end. On a rope with free hands it shoots. -/
def ropeTick (h : Nat) (p : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let some (k,ahead,gone) := m.rope | return
  let r := g.site.ropes[k]!
  let (a,b,low,high) := if ahead then (r.a,r.b,r.low,r.high) else (r.b,r.a,r.high,r.low)
  let size := ((a.far b)*(a.far b)+(high-low)*(high-low)).sqrt
  let gone := gone+r.speed
  mine h ({· with roped := m.roped+1})
  if size ≤ gone then mine h fun m => {m with at_ := b, z := high, rope := none, v := ⟨0,0⟩, vz := 0, leg := m.leg+1} else
    let t := gone/max 1e-6 size
    mine h fun m => {m with at_ := a.add ((b.sub a).scale t), z := low+(high-low)*t, rope := some (k,ahead,gone), v := (b.sub a).unit.scale (r.speed*a.far b/max 1e-6 size), vz := 0}
    if r.free then
      if w.now%4 = 0 then
        let target ← watch g h p
        mine h ({· with target})
      let w ← get
      let m := w.heroes[h]!
      mine h ({· with face := toward m p (sight g w m m.v.unit), busy := m.busy-1})
      shoots g h p

/-- Plan a way if the old one ends, and take its next step. -/
def goes (h : Nat) (p : Player) : M Spot := do
  let w ← get
  if w.heroes[h]!.plan ≤ w.now then plan g h p
  follow g h

/-- Count the breath of a hero in deep water. The answer tells whether the hero is under water. -/
def swimTick (h : Nat) : M Bool := do
  let w ← get
  let m := w.heroes[h]!
  if wet g w h then
    let deep := (g.site.roomAt m.at_).any (g.site.rooms[·]!.dives)
    let seen := (rivals g w h).any fun k => 0 < m.last[lead g + k]! && w.now ≤ m.last[lead g + k]!+35 || (m.hurtAt != 0 && w.now < m.hurtAt+35)
    -- A hero under water stays there until its breath ends, and dives again after half of it is back.
    let under := deep && m.spent < g.swim.breath && (m.under || (seen && 2*m.spent ≤ g.swim.breath))
    mine h ({· with swam := m.swam+1, under, spent := if under then m.spent+1 else m.spent-2, target := if under then none else m.target})
    return under
  if m.under || 0 < m.spent then mine h ({· with under := false, spent := m.spent-2})
  return false

/-- A hero behind a low wall reloads and rests. It hears an enemy that comes near, and stands up. -/
def hideTick (h : Nat) : M Unit := do
  let w ← get
  let near := (List.range (bodies g)).any fun i => i != lead g + h && living g w i && (spotAt g w i).far w.heroes[h]!.at_ < 260 &&
    (if lead g ≤ i then !allied g w (lead g + h) i else w.units[i]!.mode != .sleep && 0 < g.posts[i]!.foe.stride)
  mine h fun m => {m with busy := m.busy-1, crouched := m.crouched+1, hide := if near || (m.reload.isNone && !m.pack.rests) then 0 else m.hide}

/-- The team needs the hero at a far place, and the target is much farther than the best distance of its gun. Then the hero shoots on its way and does not stop. -/
def passesBy (w : World) (h t : Nat) : Bool :=
  let m := w.heroes[h]!
  teamed g h && g.players[h]!.strides && (sneaks m).isNone && (duty g w h).any (fun (p,_) => 900 < p.far m.at_) && max 700 (2*ideal g.guns[m.gun]!) < (spotAt g w t).far m.at_

/-- The next step of a hero that sees a target. A hero in a hurry goes on, and so does one that passes by a far target. One with a long gun can climb to a place near it. -/
def fightStep (h t : Nat) (p : Player) : M Unit := do
  let w ← get
  if hurries g w h || bound_ g w h || passesBy g w h t then
    let move ← goes g h p
    return ← mine h ({· with move})
  -- A hero with a long gun goes up to a place near it and shoots on the way.
  if (w.now/4+3*h)%10 = 0 && w.heroes[h]!.climbs ≤ w.now && !w.heroes[h]!.pack.weak then
    if let some (q,r) := duty g w h then if 0 < r then if let some (to,z,way) := perch g w h q then
      if to.far w.heroes[h]!.at_ < 900 && w.heroes[h]!.z + g.site.step < z then
        mine h ({· with way, leg := 0, climbs := w.now+210, roam := some to, level := some z})
  let m := (← get).heroes[h]!
  if w.now < m.climbs then
    if m.level.any (m.z + 4 < ·) then
      let move ← follow g h
      return ← mine h ({· with move})
    else mine h ({· with climbs := w.now})
  let move ← dodge g h p w t g.guns[choose g w h t]!
  mine h fun m => {m with move, plan := min m.plan (w.now+8), leap := false}

/-- The next step of a hero without a target. It waits for friends and for its layers on a safe floor. -/
def quietStep (h : Nat) (p : Player) (m : Hero) : M Unit := do
  let w ← get
  let move ← goes g h p
  -- A hero whose layers come back waits for them on a safe floor.
  let near (q : Spot) : Bool := q.far m.at_ < 36
  let waits := (fainted g w h).any (near w.heroes[·]!.at_) || (g.rules.calls.1.zipIdx.any fun (q,i) => near q && !w.called[i]!) && ((mates g h).any fun k => !w.heroes[k]!.alive) || (g.rules.goal.isSome && m.roam.any near)
  let gathers := gathers g w h
  if gathers then mine h fun m => {m with waited := m.waited+1}
  let rest := waits || gathers || m.using_.isSome || p.rests && !hurries g w h && m.pack.rests && (m.hurtAt = 0 || m.hurtAt + 35 ≤ w.now) && (g.site.roomAt m.at_).all fun r => g.site.rooms[r]!.hurts = 0
  let move : Spot := if rest then ⟨0,0⟩ else move
  -- Two heroes in one door can stop each other. After half of a second one of them steps aside for a moment.
  let m := (← get).heroes[h]!
  if 16 ≤ m.halted then
    if (← roll 2) = 0 then
      let dir := compass[← roll 8]!.unit
      let n ← roll 24
      mine h ({· with halted := 0, aside := (w.now+12+n,dir)})
    else mine h ({· with halted := 4})
  let m := (← get).heroes[h]!
  mine h ({· with move := if w.now < m.aside.1 then m.aside.2 else move})

/-- One tick of a hero that a computer player leads. -/
def heroTick (h : Nat) (p : Player) : M Unit := do
  if !(← get).heroes[h]!.alive then return
  if (← get).heroes[h]!.aboard != 0 || (← get).heroes[h]!.chute.isSome then return ← glideTick g h
  drift g h
  -- A hero that cannot hold itself falls off its rope.
  if (← get).heroes[h]!.rope.isSome && ((← get).heroes[h]!.down || Active.held (← get).heroes[h]!.pack.effects) then
    -- Beside a wall there is no place to fall, so the hero hangs on.
    if (g.site.feel (← get).heroes[h]!.at_ g.site.radius fun _ => false).isNone then return
    mine h fun m => {m with rope := none, plan := 0, v := ⟨0,0⟩, z := if g.air.isSome then m.z else floorAt g m.at_}
  if (← get).heroes[h]!.down then
    if let some a := g.air then soar g h ⟨0,0⟩ a
    return
  if Active.held (← get).heroes[h]!.pack.effects then
    mine h ({· with v := ⟨0,0⟩, low := false, hide := 0, reload := none})
    if let some a := g.air then soar g h ⟨0,0⟩ a
    return
  loadTick g h
  useTick g h
  if (← get).now < (← get).heroes[h]!.hide then return ← hideTick g h
  if (← get).heroes[h]!.low then mine h ({· with low := false})
  if (← get).heroes[h]!.rides.isSome then return ← rideTick g h p
  if (← get).heroes[h]!.rope.isSome then return ← ropeTick g h p
  if g.site.pools then if ← swimTick g h then
    let move ← goes g h p
    mine h ({· with move})
    return ← act g h p
  -- Eyes. The hero looks around every fourth tick.
  if (← get).now%4 = 0 then
    let target ← watch g h p
    let m := (← get).heroes[h]!
    -- The end of a burst costs the pause of the gun.
    mine h fun m => if target != m.target && !m.fresh then {m with target, fresh := true, busy := m.busy + g.guns[m.gun]!.cool} else {m with target}
    match target with
    | some t => fightStep g h t p
    | none => quietStep g h p m
  act g h p

end Gamelib.Sectors.Fight.Internal
