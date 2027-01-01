import Gamelib.Core.Decimal
import Gamelib.Space.Sectors.Fight.Goals

/-! How a computer player of `Sectors.Fight` fights: it looks around, chooses a target and a gun, avoids shots, and shoots with the errors of its aim. -/

namespace Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice)
variable (g : Game)

/-- The hero can stand at a place after a step from height `z`, and with `crowd` it does not walk into a living body. -/
def tread (w : World) (h : Nat) (z : Float) (p : Spot) (crowd : Bool := true) : Option Site.Gap := match touch g w p g.site.radius z g.site.size with
  | none => none
  | some x =>
    if !(g.site.size ≤ x.roof - x.top) then none else
    let m := w.heroes[h]!
    let fits : Bool := if g.site.gated then (match g.site.roomAt p with
      | none => false
      | some r => let r := g.site.rooms[r]!; r.needs.all m.pack.held.contains && (x.top - z ≤ g.site.step || (r.lift.isSome && x.low - z ≤ g.site.step))) else x.top - z ≤ g.site.step
    if fits && !(crowd && crowded g w (lead g + h) m.at_ p) then some x else none
/-- `tread` with two numbers: the new height and the height of the ceiling. -/
def foothold (w : World) (h : Nat) (z : Float) (p : Spot) : Option (Float × Float) := (tread g w h z p).map fun x => (x.top,x.roof)
def footing (w : World) (h : Nat) (z : Float) (p : Spot) : Option Float := (tread g w h z p).map (·.top)

/-- A friend stands in the way of a shot from one place to another. -/
def between (w : World) (friends : List Nat) (a b : Spot) : Bool := !g.rules.passes && friends.any fun k =>
  let d := w.heroes[k]!.at_.sub a
  let v := b.sub a
  let dir := v.unit
  let t := dir.dot d
  0 < t && t < v.size && (dir.cross d).abs < 1.5*g.site.radius + 0.06*t
/-- The target sends balls with a blast. -/
def bursts (w : World) (t : Nat) : Bool :=
  if lead g ≤ t then g.guns[w.heroes[t-lead g]!.gun]!.blast != 0 else g.posts[t]!.foe.far.any fun s => s.reach matches .flight _ (_+1)

/-- The multiple of the damage that the effects of a hero give to a gun with these marks. -/
def dealing (m : Hero) (marks : List String) : Float := if m.pack.effects.isEmpty then 1 else
  Active.over (m.pack.effects.filter fun a => a.effect.marks.isEmpty || a.effect.marks.any marks.contains) (·.deals)

/-- The hero turns its face to a direction, as fast as its player can. -/
def toward (m : Hero) (p : Player) (want : Spot) : Spot :=
  let turn := Float.atan2 (m.face.cross want) (m.face.dot want)
  (turned m.face (max (-p.turn) (min p.turn turn))).unit
/-- The direction to the target, or another one without a target. -/
def sight (w : World) (m : Hero) (other : Spot) : Spot := match m.target with | some t => ((spotAt g w t).sub m.at_).unit | none => other

/-- The ticks that a gun needs until a target with this health falls at a distance, with its reloads and a price for its ammunition. -/
def killTime (m : Hero) (x : Gun) (k : Nat) (health : Nat) (d wide_ : Float) (firm : Bool) : Float :=
  let have_ := m.pack.rounds x k
  let share := match x.strike.reach with | .line spread => (if x.steady && d < 600 then 0.9 else min 1 (1.6*wide_/(d*max 0.001 (spread + match x.kick with | some k => k.most/2 | none => 0))))*x.strike.fade d | .flight v _ => min 1 (v*14/d) | _ => 1
  let rays := min x.strike.rays.real (2*wide_/d*x.strike.rays.real/1.5708)*x.strike.rayDamage.real
  let hit := max 1 (x.strike.mean*dealing m x.marks*x.strike.count.real*share + (if firm then 0 else x.blast.real) + rays)
  let shots := (health.real/hit).ceil
  let walk := match x.strike.reach with | .touch _ => d/12 + 50 | _ => 0
  let price := match x.ammo with | none => 0 | some _ => 250*shots*x.cost.real/have_.real
  let load := match x.magazine with
    | some n => let more := shots*x.cost.real - (m.pack.ready x k).real; if more ≤ 0 then 0 else (more/(max 1 n).real).ceil*x.reload.real
    | none => 0
  shots*x.cycle.real/x.shots.real + walk + price + (if k = m.gun then 0 else x.swap.real) + load

/-- The gun that kills the target in the least time, with the time of its reloads and a price for its ammunition. Its own blast forbids a gun at a short distance and next to a friend. -/
def choose (w : World) (h i : Nat) : Nat := Id.run do
  let m := w.heroes[h]!
  let to := (spotAt g w i)
  let health := if lead g ≤ i then w.heroes[i-lead g]!.pack.health + Layer.whole w.heroes[i-lead g]!.pack.layers else w.units[i]!.health.toNat + Layer.whole w.units[i]!.layers
  let d := max 1 (m.at_.far to - radiusOf g i)
  let near := (friends g w h).any fun k => w.heroes[k]!.at_.far to < 160
  let aids := allied g w (lead g + h) i
  let mut best := (1e18,m.gun)
  for k in [0:g.guns.size] do
    let x := g.guns[k]!
    if m.pack.guns[k]! && x.strike.mends == aids && x.cost ≤ m.pack.rounds x k then
      let blast := x.blast
      if blast = 0 || (220 < d && !near) then
        let time := killTime m x k health d (radiusOf g i) (i < lead g && g.posts[i]!.foe.firm)
        if time < best.1 then best := (time,k)
  return best.2

/-- A hidden hero whose next attack shows it. It comes this near before it attacks. -/
def sneaks (m : Hero) : Option Float := if m.pack.effects.isEmpty then none else (m.pack.effects.find? fun a => a.effect.breaks && a.effect.hides.isSome).bind (·.effect.hides)

/-- The nearest item that heals in the room of a hero. A wounded hero fights on the way to it. -/
def healer? (w : World) (m : Hero) : Option (Float × Spot) := (w.loot.zip w.taken).foldl (init := none) fun b ((e,q),gone) =>
  let n := q.far m.at_
  if !gone && e.heals && n < 700 && b.all (n < ·.1) && !(g.site.roomAt q).any (g.site.rooms[·]!.secret) && (e.take m.pack).isSome && (g.site.roomAt q).any (fun r => (g.site.roomAt m.at_).any (r = ·)) then some (n,q) else b

/-- What a hero knows of the danger around it when it chooses its next steps. -/
structure Danger where
  w : World
  me : Nat
  clever : Bool
  gun : Gun
  target : Nat
  to : Spot
  /-- Enemies that bite, shots that come, enemies that shoot, and attacks that never miss. -/
  near : Array (Unit_ × Nat)
  balls : Array Ball
  eyes : Array Nat
  fires : Array Nat
  blasts : Bool
  weak : Bool
  hides : Bool
  /-- The height that a low wall must hide. -/
  tall : Float
  friends : List Nat

/-- The points for a step that ends at `end_`, less those for the shots, the claws and the eyes that the hero meets there. `at_` tells where it is after some ticks. -/
def Danger.meets (x : Danger) (score z : Float) (at_ : Float → Spot) (end_ : Spot) : Float := Id.run do
  let mut score := score
  for b in x.balls do
    for n in [3,6,9,12,15,18,21,24] do
      if wide (b.at_.add (b.v.scale n)) (at_ n) < (if 0 < b.blast then 80 else 34) then
        score := score - (b.times*(b.sides+1)).real/2 - b.blast.real/2
        break
  for (u,i) in x.near do
    let d := u.at_.far end_ - g.posts[i]!.foe.radius
    if d < 110 && !(x.gun.strike.reach matches .touch _) then score := score - (110-d)/2
  for i in x.fires do
    let u := x.w.units[i]!
    if g.site.sees u.at_ (u.z+g.muzzle) end_ z (z+g.site.size) (shut g.site x.w) then score := score - 60
  if x.hides then
    for i in x.eyes do
      let (q,y) := place g x.w i
      if g.site.sees q (y+g.muzzle) end_ z (z+x.tall) (shut g.site x.w) then score := score - if x.weak then 14 else if x.blasts then 10 else 5
  return score

/-- The points for a step that ends at `end_`, less those for a place in the line of fire of a friend or behind a friend. -/
def Danger.crosses (x : Danger) (score : Float) (end_ : Spot) : Float := Id.run do
  let mut score := score
  if !x.friends.isEmpty then
    if between g x.w x.friends end_ x.to then score := score - 30
    for k in x.friends do
      let d := end_.sub x.w.heroes[k]!.at_
      let v := x.to.sub x.w.heroes[k]!.at_
      if 0 < v.dot d && d.size < v.size && (v.unit.cross d).abs < 2*g.site.radius then score := score - 20
  return score

/-- Compare nine directions by the shots and claws that they meet in the next two thirds of a second. A step only loses points, so the search starts with the directions
that lose least without a look at the ground, and stops when no other one can be better. -/
def dodge (h : Nat) (p : Player) (w : World) (t : Nat) (x : Gun) : M Spot := do
  let m := w.heroes[h]!
  let clever := (← roll 100) < p.dodge
  let noise ← roll 9
  let near := (Array.range w.units.size).filterMap fun i => let u := w.units[i]!
    if (u.mode == .chase || u.mode == .strike) && u.at_.far m.at_ < 500 && g.posts[i]!.foe.near.isSome then some (u,i) else none
  let balls := w.balls.filter fun b => b.owner != lead g + h && b.born + p.react ≤ w.now
  let weak := m.pack.weak
  let eyes := if !(clever && p.covers) then #[] else ((Array.range w.units.size).filter fun i => let u := w.units[i]!
    (u.mode == .chase || u.mode == .strike) && m.last[i]! + 8 ≥ w.now && g.posts[i]!.foe.far.isSome) ++
      (((rivals g w h).map (lead g + ·)).filter fun i => m.last[i]! + 8 ≥ w.now).toArray
  -- An attack that never misses ends only behind a wall.
  let fires := if !clever then #[] else (Array.range w.units.size).filter fun i => w.units[i]!.mode == .strike && !w.units[i]!.close &&
    g.posts[i]!.foe.far.any fun s => s.reach matches .sight _
  let blasts := eyes.any (bursts g w)
  -- A low wall does not stop a blast.
  let tall := match g.crouch with | some c => if blasts then g.site.size else c.height | none => g.site.size
  let hides := !eyes.isEmpty && m.shots.isEmpty && (weak || m.reload.isSome || 2 < eyes.size || blasts)
  let aid := if !weak || !clever then none else healer? g w m
  let to := (spotAt g w t)
  -- A hidden hero comes from behind.
  let to := if (sneaks m).isSome && lead g ≤ t then to.sub (w.heroes[t-lead g]!.face.scale (g.site.radius+24)) else to
  let friends := friends g w h
  let post := duty g w h
  -- A hero stays behind the wall that it has built.
  let own (i : Nat) : Bool := let u := w.units[i]!; u.side == some h && u.mode != .dead && g.posts[i]!.foe.thin && toFloat g.site.body.eye ≤ g.posts[i]!.foe.height
  let behind := (picks own w.units.size []).head?.map fun i => let u := w.units[i]!; u.at_.sub ((to.sub u.at_).unit.scale (g.posts[i]!.foe.radius*0.5+g.site.radius))
  let want := if (sneaks m).isSome then 0 else if bursts g w t then max 600 (ideal x) else ideal x
  let upper := !g.site.decks.isEmpty && teamed g h && 450 ≤ want
  let danger : Danger := {w,me := h,clever,gun := x,target := t,to,near,balls,eyes,fires,blasts,weak,hides,tall,friends}
  let hands := lead g ≤ t && x.strike.reach matches .touch _
  let dirs : Array Spot := (Array.range 9).map fun k => if k = 8 then ⟨0,0⟩ else compass[k]!.unit
  let glide := m.v.scale 5.6
  let place (dir : Spot) (n : Float) : Spot := m.at_.add ((if n < 8 then m.v.scale (n*0.7) else glide).add (dir.scale (15*max 0 (n-4))))
  -- The losses that need no look at the ground.
  let easy := dirs.mapIdx fun k dir => Id.run do
    let mut score := if k = noise then 6 else 0
    let end_ := place dir 20
    -- An enemy comes to the hero. A rival with bare hands waits too, so the hero goes there and counts the nearest point of the way.
    let miss (n : Float) : Float := (to.far (place dir n) - want).abs
    score := score - (if hands then min (miss 8) (min (miss 14) (miss 20)) else (to.far end_ - want).abs)/12
    if let some (_,q) := aid then score := score - q.far end_/6
    -- A hero does not leave the place that its team needs.
    if let some (p,r) := post then
      let d := p.far end_ - max 40 (r*0.8)
      if 0 < d && p.far m.at_ < r+400 then score := score - d/8
    if let some p := behind then score := score - (min 400 (p.far end_))/10
    return score
  let mut left := easy
  let mut best := (-1e18,(⟨0,0⟩ : Spot))
  for _ in [0:9] do
    -- The direction with the least easy loss comes next.
    let k := (List.range 9).foldl (fun b k => if left[b]! < left[k]! then k else b) 0
    let mut score := left[k]!
    if score ≤ best.1 then break
    left := left.set! k (-1e18)
    let dir := dirs[k]!
    let end_ := place dir 20
    -- Leave the line of fire of a friend, and find a free line.
    score := danger.crosses g score end_
    let mut z := m.z
    for n in [4,8,14] do
      if best.1 < score then
        match footing g w h z (place dir n) with
        | some h => z := h
        | none => score := score - 40
    if score ≤ best.1 then continue
    if let some r := g.site.roomAt (place dir 14) then if 0 < g.site.rooms[r]!.hurts then score := score - 25
    -- A hero with a long gun keeps its place on an upper floor.
    if upper && z + g.site.step < m.z then score := score - 14
    if clever then
      score := danger.meets g score z (place dir) end_
    if best.1 < score then best := (score,dir)
  return best.2

/-- Change to the best gun, reload it, or start an attack if the target is before the hero. -/
def pull (h t : Nat) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let k := choose g w h t
  -- Bare hands do nothing, and a weapon for rivals does nothing for a friend.
  if !(m.pack.guns[k]?).getD false || g.guns[k]!.strike.mends != allied g w (lead g + h) t then return
  if k != m.gun then mine h ({· with gun := k, busy := g.guns[k]!.swap, fresh := true, reload := none}) else
    let x := g.guns[k]!
    if m.pack.ready x k < x.cost && x.cost ≤ m.pack.rounds x k then mine h ({· with busy := x.reload, reload := some (w.now+x.reload), reloads := m.reloads+1}) else
    let to := (spotAt g w t)
    let d := to.sub m.at_
    let near := match x.strike.reach with | .touch n => decide (d.size < n + radiusOf g t - 6) && !(tall g && g.site.size+16 < ((feetAt g w t)-m.z).abs) | _ => true
    -- At a distance the hero waits until its aim is calm.
    let wild := match x.kick with | some c => g.players[h]!.calms && w.now < m.hot+c.rest && 1.5*g.site.radius < d.size*min c.most (c.more*m.heat.real) | none => false
    if near && !wild && (sneaks m).all (d.size < 0.8*·) then
      if 0.97 < m.face.dot d.unit && (x.strike.mends || !between g w (friends g w h) m.at_ to) then
        let mut n := w.now
        let mut shots := #[]
        for (tics,count) in x.strike.frames do
          for _ in [0:count] do shots := shots.push n
          n := n+tics
        mine h ({· with shots, busy := x.cycle})

/-- One attack of a hero at its target. `gun` is the number for the count of the hits. -/
def release (h : Nat) (p : Player) (s : Strike) (gun : Nat) (deals : Float) (steady : Bool := false) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let src := lead g + h
  mine h fun m => if m.pack.effects.any (·.effect.breaks) then {m with pack := {m.pack with effects := m.pack.effects.filter (!·.effect.breaks)}} else m
  if s.mends then
    if let some t := m.target then
      let near := match s.reach with | .touch n => (spotAt g w t).far m.at_ < n + radiusOf g t | _ => true
      if near && lead g ≤ t && allied g w src t && look g w m.at_ (m.z+muzzleOf g w src) t then
        for _ in [0:s.count] do
          mend (t-lead g) (scaled (← damage s.times s.sides) deals) h
          mine h fun m => {m with hits := m.hits.modify gun (· + 1)}
        if let some (e,n) := s.inflicts then mine (t-lead g) fun m => {m with pack := m.pack.gain e (some n)}
    return
  -- The hero aims a ball at the place where a walking target will stand.
  let aim := match m.target with
    | none => m.face
    | some t =>
      let (q,_) := place g w t
      let to := match s.reach with
        | .flight speed _ =>
          if lead g ≤ t then q.add (w.heroes[t-lead g]!.v.scale (q.far m.at_/speed)) else
            let u := w.units[t]!
            let f := g.posts[t]!.foe
            if u.mode == Mode.chase && u.dir < 8 && 0 < f.beat then u.at_.add (compass[u.dir]!.scale (f.stride/f.beat.real*u.at_.far m.at_/speed)) else u.at_
        | _ => q
      (to.sub m.at_).unit
  let aim := turned aim (p.aim*(← error))
  -- A target that is hard to see draws the shots away, and a dizzy hero shoots past it.
  let blur := Active.astray m.pack.effects (match m.target with | some t => effects g w t | none => [])
  let aim ← if 0 < blur then pure (turned aim (blur*(← error))) else pure aim
  let kick : Float := if gun < g.guns.size then (match g.guns[gun]!.kick with | some c => if w.now < m.hot+c.rest then min c.most (c.more*m.heat.real) else 0 | none => 0) else 0
  let aim ← if 0 < kick then pure (turned aim (kick*(← error))) else pure aim
  -- Where heights count, the same errors go up and down.
  let rise ← if !tall g then pure none else do
    let flat := match m.target with | some t => slope g w (m.z+muzzleOf g w src) t ((spotAt g w t).far m.at_) | none => 0
    pure (some (flat + (p.aim+blur+kick)*(← error)))
  let hits : M Nat := do let n ← damage s.times s.sides; return if deals == 1 then n else scaled n deals
  match s.reach with
  | .touch n => shoot g src aim (← hits) n (some gun) s.inflicts (some s) rise
  | .line spread => for _ in [0:s.count] do
      let e ← error
      shoot g src (turned aim (if steady then 0 else spread*e)) (← hits) g.range (some gun) s.inflicts (some s) (← if steady then pure rise else match rise with | some k => (do return some (k+spread*(← error))) | none => pure none)
  | .flight speed blast => launch g src aim s speed blast (m.target.getD (bodies g)) deals (some gun)
  | _ => pure ()

/-- The shots of the running attack that are due. -/
def fire (h : Nat) (p : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  if m.shots.isEmpty then return
  let due := (m.shots.filter (· ≤ w.now)).size
  if due = 0 then return
  let x := g.guns[m.gun]!
  mine h ({· with shots := m.shots.filter (w.now < ·)})
  for _ in [0:due] do
    let w ← get
    let m := w.heroes[h]!
    if m.pack.ready x m.gun < x.cost then return
    -- The hero holds the fire while a friend runs through the line.
    if m.target.any fun t => !x.strike.mends && between g w (friends g w h) m.at_ (spotAt g w t) then return
    mine h fun m => {m with pack := m.pack.spend x m.gun}
    mine h fun m => {m with loud := m.loud || !x.quiet, noise := if x.quiet then m.noise else w.now+1, fired := m.fired.modify m.gun (· + x.strike.count)}
    let steady := x.steady && m.fresh
    release g h p x.strike m.gun (dealing m x.marks) steady
    mine h fun m => {m with fresh := false, heat := match x.kick with | some c => if w.now < m.hot+c.rest then m.heat+1 else 1 | none => 0, hot := w.now+1}

/-- The hero looks around and chooses a target: an enemy, a thing with a blast beside it, or a friend that it heals. -/
def watch (h : Nat) (p : Player) : M (Option Nat) := do
  let w ← get
  let m := w.heroes[h]!
  let eye := m.z + eyeOf g w h
  let mut first := m.first
  let mut last := m.last
  let rivals := (rivals g w h).map (lead g + ·)
  for i in [0:w.units.size] do
    let u := w.units[i]!
    if u.mode != .dead && g.posts[i]!.foe.fights && u.at_.far m.at_ < g.view && !(u.side.isSome && allied g w (lead g + h) i) && spots g w m.at_ eye i then
      if last[i]! + 35 < w.now || last[i]! = 0 then first := first.set! i w.now
      last := last.set! i w.now
  for i in rivals do
    if (spotAt g w i).far m.at_ < g.rules.sight && spots g w m.at_ eye i then
      if last[i]! + 35 < w.now || last[i]! = 0 then first := first.set! i w.now
      last := last.set! i w.now
  let armed := g.guns.size.any fun k _ => let x := g.guns[k]!; m.pack.guns[k]! && !x.strike.mends && !(x.strike.reach matches .touch _) && x.cost ≤ m.pack.rounds x k
  -- A team shoots at one rival together.
  let helpers := if teamed g h then (mates g h).filter fun k => w.heroes[k]!.alive && !w.heroes[k]!.down else []
  let calls (i : Nat) : Float := if helpers.isEmpty then 0 else
    let q := w.heroes[i-lead g]!.pack
    let part := min 1 (q.health.real/(max 1 q.most).real)
    let n := (helpers.countP fun k => w.heroes[k]!.target == some i).real
    -- In a fight for a place, the rivals at the place come first.
    if g.rules.goal.isNone then 120*(min 2 n) else if (duty g w h).any fun (p,r) => (spotAt g w i).far p < max 150 r then 200+60*(1-part)+40*(min 2 n) else 0
  let mut best : Option (Float × Nat) := none
  for i in [0:w.units.size] do
    let u := w.units[i]!
    if u.mode != .dead && last[i]! = w.now && first[i]! + p.react ≤ w.now then
      let d := u.at_.far m.at_ + if m.target == some i then -200 else 0
      if (armed || d < 260) && best.all (d < ·.1) then best := some (d,i)
  for i in rivals do
    if last[i]! = w.now && first[i]! + p.react ≤ w.now then
      let d := (spotAt g w i).far m.at_ + (if m.target == some i then -200 else 0) + (if w.heroes[i-lead g]!.down then 600 else 0) - calls i
      if (armed || d < 260) && best.all (d < ·.1) then best := some (d,i)
  mine h ({· with first, last})
  -- A thing with a blast beside the enemy and far from the hero and its friends is a better target.
  let friends := friends g w h
  let trick := if !p.tricks then none else best.bind fun (_,i) => (List.range w.units.size).find? fun k =>
    let e := g.posts[k]!.foe
    let q := w.units[k]!
    0 < e.burst && e.stride ≤ 0 && q.mode != .dead && armed && wide q.at_ (spotAt g w i) < e.burst.real*0.6 + radiusOf g i &&
      e.burst.real + g.site.radius + 20 < wide q.at_ m.at_ && (if lead g ≤ i then true else 20 < w.units[i]!.health) && look g w m.at_ eye k &&
      friends.all fun f => e.burst.real + g.site.radius < wide q.at_ w.heroes[f]!.at_
  let target := trick.orElse fun _ => best.map (·.2)
  -- A healer helps a friend in view before it fights.
  let ward := if !mends g m.pack then none else (g.guns.zipIdx.find? fun (x,k) => x.strike.mends && m.pack.guns[k]! && x.cost ≤ m.pack.rounds x k).bind fun (x,_) =>
    let reach := match x.strike.reach with | .touch n => n + 60 | _ => g.rules.sight
    (friends.foldl (init := none) fun (b : Option (Float × Nat)) k =>
      let q := w.heroes[k]!
      let part := q.pack.health.real/(max 1 q.pack.most).real
      if !q.down && part < (if best.isSome then 0.75 else 1) && b.all (part < ·.1) && q.at_.far m.at_ < reach && look g w m.at_ eye (lead g + k) then some (part,k) else b).map (lead g + ·.2)
  let target := ward.orElse fun _ => target
  return target

/-- Shoot, and start the next attack if the hero is free. -/
def shoots (h : Nat) (p : Player) : M Unit := do
  fire g h p
  let w ← get
  if let some t := w.heroes[h]!.target then if w.heroes[h]!.busy = 0 then pull g h t

end Gamelib.Sectors.Fight.Internal
