import Gamelib.Core.Decimal
import Gamelib.Space.Sectors.Fight.Goals

/-! The computer player of `Sectors.Fight`. It walks the planned way, fights what it sees, avoids shots and collects items. In a fight between heroes it looks for the others at the places
where it hears or saw them, and at other times it visits the places of items by chance. It reloads, uses its powers in the moments that the brief names, bends down behind low walls and rests
until its layers are back. -/

namespace Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice)
variable (g : Game)

/-- The hero can stand at a place after a step from height `z` and does not walk into a living body. The result is the new height. -/
def footing (w : World) (h : Nat) (z : Float) (p : Spot) : Option Float := do
  let (top,roof,low) ← feel g w p g.site.radius z g.site.size
  let i ← g.site.roomAt p
  let m := w.heroes[h]!
  guard (!crowded g w (lead g + h) m.at_ p)
  guard (g.site.rooms[i]!.needs.all m.pack.held.contains)
  guard (g.site.size ≤ roof - top && (top - z ≤ g.site.step || (g.site.rooms[i]!.lift.isSome && low - z ≤ g.site.step)))
  return top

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

/-- The gun that kills the target in the least time, with the time of its reloads and a price for its ammunition. Its own blast forbids a gun at a short distance and next to a friend. -/
def choose (w : World) (h i : Nat) : Nat := Id.run do
  let m := w.heroes[h]!
  let to := (place g w i).1
  let health := if lead g ≤ i then w.heroes[i-lead g]!.pack.health + Layer.whole w.heroes[i-lead g]!.pack.layers else w.units[i]!.health.toNat + Layer.whole w.units[i]!.layers
  let d := max 1 (m.at_.far to - radiusOf g i)
  let near := (friends g w h).any fun k => w.heroes[k]!.at_.far to < 160
  let aids := allied g w (lead g + h) i
  let mut best := (1e18,m.gun)
  for (x,k) in g.guns.zipIdx do
    let have_ := m.pack.rounds x k
    if m.pack.guns[k]! && x.strike.mends == aids && x.cost ≤ have_ then
      let blast := x.blast
      if blast = 0 || (220 < d && !near) then
        let share := match x.strike.reach with | .line spread => (if x.steady && d < 600 then 0.9 else min 1 (1.6*radiusOf g i/(d*max 0.001 (spread + match x.kick with | some k => k.most/2 | none => 0))))*x.strike.fade d | .flight v _ => min 1 (v*14/d) | _ => 1
        let rays := min x.strike.rays.real (2*radiusOf g i/d*x.strike.rays.real/1.5708)*x.strike.rayDamage.real
        let hit := max 1 (x.strike.mean*dealing m x.marks*x.strike.count.real*share + (if i < lead g && g.posts[i]!.foe.firm then 0 else blast.real) + rays)
        let shots := (health.real/hit).ceil
        let walk := match x.strike.reach with | .touch _ => d/12 + 50 | _ => 0
        let price := match x.ammo with | none => 0 | some _ => 250*shots*x.cost.real/have_.real
        let load := match x.magazine with
          | some n => let more := shots*x.cost.real - (m.pack.ready x k).real; if more ≤ 0 then 0 else (more/(max 1 n).real).ceil*x.reload.real
          | none => 0
        let time := shots*x.cycle.real/x.shots.real + walk + price + (if k = m.gun then 0 else x.swap.real) + load
        if time < best.1 then best := (time,k)
  return best.2

/-- A hidden hero whose next attack shows it. It comes this near before it attacks. -/
def sneaks (m : Hero) : Option Float := if m.pack.effects.isEmpty then none else (m.pack.effects.find? fun a => a.effect.breaks && a.effect.hides.isSome).bind (·.effect.hides)

/-- Compare nine directions by the shots and claws that they meet in the next two thirds of a second. -/
def dodge (h : Nat) (p : Player) (w : World) (t : Nat) (x : Gun) : M Spot := do
  let m := w.heroes[h]!
  let clever := (← roll 100) < p.dodge
  let noise ← roll 9
  let near := w.units.zipIdx.filter fun (u,i) => (u.mode == .chase || u.mode == .strike) && u.at_.far m.at_ < 500 && g.posts[i]!.foe.near.isSome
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
  -- A wounded hero fights on the way to the nearest item that heals.
  let aid := if !weak || !clever then none else (w.loot.zip w.taken).foldl (init := none) fun (b : Option (Float × Spot)) ((e,q),gone) =>
    let n := q.far m.at_
    if !gone && e.heals && n < 700 && b.all (n < ·.1) && !(g.site.roomAt q).any (g.site.rooms[·]!.secret) && (e.take m.pack).isSome && (g.site.roomAt q).any (fun r => (g.site.roomAt m.at_).any (r = ·)) then some (n,q) else b
  let to := (place g w t).1
  -- A hidden hero comes from behind.
  let to := if (sneaks m).isSome && lead g ≤ t then to.sub (w.heroes[t-lead g]!.face.scale (g.site.radius+24)) else to
  let friends := friends g w h
  let post := duty g w h
  -- A hero stays behind the wall that it has built.
  let behind := (w.units.zipIdx.find? fun (u,i) => u.side == some h && u.mode != .dead && g.posts[i]!.foe.thin && toFloat g.site.body.eye ≤ g.posts[i]!.foe.height).map fun (u,i) => u.at_.sub ((to.sub u.at_).unit.scale (g.posts[i]!.foe.radius*0.5+g.site.radius))
  let want := if (sneaks m).isSome then 0 else if bursts g w t then max 600 (ideal x) else ideal x
  let upper := !g.site.decks.isEmpty && teamed g h && 450 ≤ want
  let mut best := (-1e18,(⟨0,0⟩ : Spot))
  for k in [0:9] do
    let dir := if k = 8 then ⟨0,0⟩ else compass[k]!.unit
    let at_ (n : Float) : Spot := m.at_.add ((m.v.scale (min n 8*0.7)).add (dir.scale (15*max 0 (n-4))))
    let mut score := if k = noise then 6 else 0
    let mut z := m.z
    for n in [4,8,14] do
      match footing g w h z (at_ n) with
      | some h => z := h
      | none => score := score - 40
    if let some r := g.site.roomAt (at_ 14) then if 0 < g.site.rooms[r]!.hurts then score := score - 25
    let end_ := at_ 20
    if clever then
      for b in balls do
        for n in [3,6,9,12,15,18,21,24] do
          if wide (b.at_.add (b.v.scale n)) (at_ n) < (if 0 < b.blast then 80 else 34) then
            score := score - (b.times*(b.sides+1)).real/2 - b.blast.real/2
            break
      for (u,i) in near do
        let d := u.at_.far end_ - g.posts[i]!.foe.radius
        if d < 110 && !(x.strike.reach matches .touch _) then score := score - (110-d)/2
      for i in fires do
        let u := w.units[i]!
        if g.site.sees u.at_ (u.z+g.muzzle) end_ z (z+g.site.size) (shut g.site w) then score := score - 60
      if hides then
        for i in eyes do
          let (q,y) := place g w i
          if g.site.sees q (y+g.muzzle) end_ z (z+tall) (shut g.site w) then score := score - if weak then 14 else if blasts then 10 else 5
    -- Leave the line of fire of a friend, and find a free line.
    if !friends.isEmpty then
      if between g w friends end_ to then score := score - 30
      for k in friends do
        let d := end_.sub w.heroes[k]!.at_
        let v := to.sub w.heroes[k]!.at_
        if 0 < v.dot d && d.size < v.size && (v.unit.cross d).abs < 2*g.site.radius then score := score - 20
    if let some (_,q) := aid then score := score - q.far end_/6
    -- A hero does not leave the place that its team needs.
    if let some (p,r) := post then
      let d := p.far end_ - max 40 (r*0.8)
      if 0 < d && p.far m.at_ < r+400 then score := score - d/8
    -- A hero with a long gun keeps its place on an upper floor.
    if upper && z + g.site.step < m.z then score := score - 14
    if let some p := behind then score := score - (min 400 (p.far end_))/10
    -- An enemy comes to the hero. A rival with bare hands waits too, so the hero goes there and counts the nearest point of the way.
    let miss (n : Float) : Float := (to.far (at_ n) - want).abs
    score := score - (if lead g ≤ t && x.strike.reach matches .touch _ then min (miss 8) (min (miss 14) (miss 20)) else (to.far end_ - want).abs)/12
    if best.1 < score then best := (score,dir)
  return best.2


/-- An item that this hero can take and needs. -/
def wants (m : Hero) (d : Drop) : Bool := !(g.rules.stays d.name && m.got.contains d.name) && (d.take m.pack).isSome

/-- A place at which a hero looks for the others: the one that it hears or saw in the last seconds, or the place of an item by chance until it stands there. -/
def search (h : Nat) : M (Option Nat) := do
  let w ← get
  let m := w.heroes[h]!
  let heard := match g.site.roomAt m.at_ with | some r => g.site.hears r (shut g.site w) | none => #[]
  let trace := if !g.rules.hunts m.pack then [] else (rivals g w h).filter fun k => let q := w.heroes[k]!
    (0 < m.last[lead g + k]! && w.now ≤ m.last[lead g + k]! + 100) ||
      (teamed g h && (mates g h).any fun f => let n := w.heroes[f]!.last[lead g + k]!; w.heroes[f]!.alive && 0 < n && w.now ≤ n+70 && q.at_.far m.at_ < 2*g.rules.sight) || (0 < q.noise && w.now ≤ q.noise + 70 && q.at_.far m.at_ < g.rules.earshot && (g.site.roomAt q.at_).any fun r => heard[r]?.getD false)
  let near := trace.foldl (fun (b : Option (Spot × Float)) k => let q := w.heroes[k]!; if b.all (q.at_.far m.at_ < ·.1.far m.at_) then some (q.at_,q.z) else b) none
  if let some (p,z) := near then
    mine h ({· with roam := none, level := none})
    return g.site.stand p (if tall g then some z else none)
  match m.roam.filter (100 < ·.far m.at_) with
  | some p => return g.site.stand p m.level
  | none =>
    let places := g.loot.map (fun (d,p) => (p,d.high)) ++ g.rules.starts.mapIdx fun i p => (p,(g.rules.homes[i]?).bind (·.high))
    let close := if 1e17 < g.rules.roams then #[] else places.filter fun (p,_) => p.far m.at_ < g.rules.roams && 300 < p.far m.at_
    let places := if close.isEmpty then places else close
    let k ← roll (max 1 places.size)
    let (p,z) := places[k]?.getD (g.exit,none)
    -- Nobody goes to a place in the storm or outside of the next circle.
    let p ← if g.rules.rings.isEmpty || p.far w.circle.to < w.circle.size then pure (p,z) else ground g w.circle.to w.circle.size
    let (p,z) := p
    mine h ({· with roam := some p, level := z})
    return g.site.stand p z

/-- The place on deep water nearest to a point. -/
def shore (s : Site) (p : Spot) : Option Nat := ((List.range s.flat).foldl (init := none) fun (b : Option (Float × Nat)) c =>
  let r := s.cells[c]!.room
  if r < s.rooms.size && s.rooms[r]!.swims then let d := (s.spotOf c).far p; if b.all (d < ·.1) then some (d,c) else b else b).map (·.2)

/-- A thing with a free seat that shortens a long way: one near the hero that stands empty or in which a friend sits. -/
def lift? (w : World) (h : Nat) (goal : Spot) : Option Nat := do
  let s ← g.roads
  let far := goal.far w.heroes[h]!.at_
  let m := w.heroes[h]!
  guard (m.target.isNone && !m.down && m.tired ≤ w.now)
  let good := (List.range g.posts.size).filter fun i => let u := w.units[i]!; match g.posts[i]!.foe.ride with
    | none => false
    | some r =>
      let inside := (List.range g.players.size).filter fun k => w.heroes[k]!.rides == some i
      u.mode != .dead && 2*u.health > (g.posts[i]!.foe.health : Int) && inside.length < r.seats && inside.all (g.rules.mates h ·) && u.v.size < 1 && u.at_.far m.at_ < min 1100 (far/2) && (inside.isEmpty → 1200 < far) &&
        -- A boat must bring the hero much nearer to the goal.
        (!r.sails || (shore s goal).any fun k => (s.spotOf k).far goal + 600 < far)
  (good.foldl (fun (b : Option (Float × Nat)) i => let d := w.units[i]!.at_.far m.at_; if b.all (d < ·.1) then some (d,i) else b) none).map (·.2)

/-- Choose the next goal: an item that heals a wounded hero, items on the way, the next stop, the exit. In a fight between heroes the goal after the items is a place to look for the others. -/
def plan (h : Nat) (p_ : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let s := g.site
  let some c := s.stand m.at_ (some m.z) | return
  let hidden (p : Spot) : Bool := !g.rules.versus && (s.roomAt p).any (s.rooms[·]!.secret)
  -- The hero cannot walk through things such as barrels.
  let mut blocked := if (w.units.zipIdx.any fun (u,i) => u.mode != .dead && g.posts[i]!.foe.solid) then Array.replicate s.cells.size false else #[]
  for (u,i) in w.units.zipIdx do
    if u.mode != .dead && g.posts[i]!.foe.solid then
      let r := g.posts[i]!.foe.radius + s.radius + 8
      let n := (r/Site.fine).ceil.toUInt64.toNat
      if let some k := s.cellAt u.at_ then
        for y in [0:2*n+1] do
          for x in [0:2*n+1] do
            let c := k + y*s.cols + x - n*s.cols - n
            if c < s.flat && wide u.at_ (s.spotOf c) < r then
              for l in [0:s.cells.size/max 1 s.flat] do
                let c := c+l*s.flat
                if c < s.flat || (s.cells[c]!.floor-u.z).abs < g.posts[i]!.foe.height then blocked := blocked.set! c true
  let closed := blocked
  let (first,after) ← if g.rules.versus then mission g h else pure (none,none)
  if let some (q,_) := first.orElse fun _ => after then
    if let some i := lift? g w h q then
      let u := w.units[i]!
      if u.at_.far m.at_ < (radiusOf g i+34)*1.42 + 14 then
        let driver := !(w.heroes.any fun x => x.rides == some i)
        mine h ({· with rides := some i, drives := driver, rode := 0, jam := 0, plan := 0, way := #[], leg := 0, shots := #[], reload := none, using_ := none})
        return
      let near := compass.toList.foldl (init := none) fun (b : Option (Float × Nat)) d => match s.stand (u.at_.add ⟨(radiusOf g i+34)*(d.x+0.5).floor,(radiusOf g i+34)*(d.y+0.5).floor⟩) (some u.z) with
        | some k => let n := (s.spotOf k).far m.at_; if b.all (n < ·.1) then some (n,k) else b
        | none => b
      if let some (_,k) := near then if let some (_,way) := s.route c k m.pack.held (fun k => closed[k]?.getD false) (climbOf g m.pack) (2*s.bound c k + 40) then
        mine h ({· with way, leg := 0, plan := w.now+35, stuck := false})
        return
  -- With a ring the level is large, so the hero chooses its goal first and then looks only as far as it must.
  let seek ← if first.isNone && after.isNone && !g.rules.rings.isEmpty then search g h else pure none
  let aim := ((first.orElse fun _ => after).bind fun (p,z) => s.stand p z).orElse fun _ => seek
  let climb := climbOf g m.pack
  let shutOff := fun k => closed[k]?.getD false
  -- A thing can stand on the goal. Then the hero goes to the nearest free place beside it.
  let beside (k : Nat) : Nat := if !shutOff k then k else ((List.range 6).findSome? fun r => compass.toList.findSome? fun d =>
    (s.stand ((s.spotOf k).add (d.scale ((r+1).real*Site.fine))) (some s.cells[k]!.floor)).filter fun e => !shutOff e).getD k
  let aim := aim.map beside
  -- Without an item in reach, only the way to the far goal counts. A cost of 130 is less than 1100 units.
  let picks := first.isNone && w.loot.zipIdx.any fun ((d,p),i) => !w.taken[i]! && p.far m.at_ < 1100 && wants g m d && !(storm g w p)
  let short (k : Nat) : Option (Nat × Array Nat) :=
    let more := boost g w h
    if (crate? g w h).isSome then s.route c k m.pack.held shutOff (climb+more) else
    let plain := s.route c k m.pack.held shutOff climb
    if more == 0 then plain else (s.route c k m.pack.held shutOff (climb+more) (most := (plain.map fun x => x.1-60).getD 1000000000)).orElse fun _ => plain
  if !picks then if let some k := aim then if let some (n,way) := short k then
    let way ← aside_ c k n way shutOff climb
    mine h ({· with way, leg := 0, plan := w.now+105, stuck := false})
    return
  let (cost,back) := s.spread c m.pack.held shutOff (aim.map fun _ => 130) climb
  let far := 1000000000
  let costOf (p : Spot) (z : Option Float := none) := match s.stand p z with | some k => cost[k]! | none => far
  let mut best := (far,far)
  for ((d,p),i) in w.loot.zipIdx do
    if !w.taken[i]! && wants g m d && (p_.seeks || !hidden p) && first.isNone && !(storm g w p) then
      let n := costOf p d.high
      -- A cost of two is one cell of 16 units.
      let limit := if d.heals && 2*m.pack.health < m.pack.most && aim.isNone then far else if hidden p || (g.rules.versus && g.rules.goal.isNone && g.rules.rings.isEmpty) then 400 else 130
      if n < limit && n < best.1 then best := (n,(s.stand p d.high).getD c)
  let goal ← if best.1 < far then pure (some best.2) else if let some (p,z) := first.orElse fun _ => after then pure (s.stand p z) else if seek.isSome then pure seek else if g.rules.versus then search g h else
    let stop := g.stops.find? fun n => !m.pack.held.contains n
    match stop with
    | none => pure (s.stand g.exit)
    | some n =>
      match g.loot.find? (·.1.name == n) with
      | some (_,p) => pure (s.stand p)
      | none => match g.triggers.find? (·.fact == n) with
        | some t => if t.slain == [] then pure (s.stand t.at_) else
          let prey := w.units.zipIdx.filter fun (u,i) => u.mode != .dead && t.slain.contains g.posts[i]!.foe.name
          -- The fact becomes true on one of the next ticks.
          if prey.isEmpty then
            mine h ({· with way := #[], leg := 0, plan := w.now+2})
            return
          let near := prey.foldl (fun (b : Nat × Option Nat) (u,_) => let n := costOf u.at_; if n < b.1 then (n,s.stand u.at_) else b) (far,none)
          -- An enemy beside a thing stands on a closed place.
          pure (near.2.orElse fun _ => prey[0]?.bind fun (u,_) => s.stand u.at_)
        | none => pure none
  -- On a large level the way to a far goal is a search of its own.
  if best.1 = far then if let some k := aim then if let some (_,way) := s.route c k m.pack.held (fun k => closed[k]?.getD false) climb then
    mine h ({· with way, leg := 0, plan := w.now+105, stuck := false})
    return
  match goal with
  | some k =>
    -- A thing beside the hero can close all places around it. Then the hero goes past the thing.
    if cost[k]! = far then
      let (cost,back) := s.spread c m.pack.held (climb := climb)
      if cost[k]! = far then mine h ({· with stuck := true, roam := none, plan := w.now+35}) else mine h ({· with way := Site.path back k, leg := 0, plan := w.now+35, stuck := false})
    else mine h ({· with way := Site.path back k, leg := 0, plan := w.now+105, stuck := false})
  | none => mine h ({· with stuck := true, roam := none, plan := w.now+35})
where
  /-- One of three heroes goes around the middle of the way of the others, if that is not much longer. -/
  aside_ (c k n : Nat) (way : Array Nat) (closed : Nat → Bool) (climb : Float) : M (Array Nat) := do
    let w ← get
    let m := w.heroes[h]!
    let s := g.site
    let number := ((mates g h).filter (· < h)).length
    let long := (List.range g.guns.size).any fun i => (m.pack.guns[i]?).getD false && (450 ≤ ideal g.guns[i]! || g.guns[i]!.strike.mends)
    let some (p,r) := duty g w h | return way
    if !teamed g h || !p_.rounds || r ≤ 0 || number%3 != 1 || long || holding g w h p || (g.rules.goal matches some (.escort ..)) || p.far m.at_ < 500 || ((mates g h).countP fun k => let q := w.heroes[k]!; q.alive && !q.down && q.at_.far p < p.far m.at_+500) < 2 then return way
    let middle ← match m.round_ with
      | some q => pure q
      | none =>
        let q := s.spotOf way[way.size/2]!
        mine h ({· with round_ := some q})
        pure q
    match s.route c k m.pack.held (fun e => closed e || (s.spotOf e).far middle < 200) climb (n*8/5+20) with
    | some (_,other) => return other
    | none => return way

/-- The hero walks straight to a place and stands on the ground all the way. With `floor` the way must end at this height, and not under a deck. -/
def straight (w : World) (h : Nat) (p : Spot) (floor : Option Float := none) : Bool := Id.run do
  let m := w.heroes[h]!
  let d := p.sub m.at_
  let n := (d.size/12).ceil.toUInt64.toNat
  let mut z := m.z
  for k in [1:n+1] do
    match footing g w h z (m.at_.add (d.scale (k.real/n.real))) with
    | some h =>
      if h < z - g.site.step && k < n then return false
      if w.units.zipIdx.any fun (u,i) => u.mode != .dead && g.posts[i]!.foe.solid && wide u.at_ (m.at_.add (d.scale (k.real/n.real))) < g.posts[i]!.foe.radius + g.site.radius then return false
      z := h
    | none => return false
  return floor.all fun f => (z-f).abs ≤ g.site.step

/-- The rope that comes next on the way: its number, its direction, and the place at which the hero takes it. -/
def nextRope (m : Hero) (leg : Nat) : Option (Nat × Bool × Spot × Float) := if g.site.ropes.isEmpty then none else do
  let d ← m.way[leg]?
  let c ← if leg = 0 then g.site.stand m.at_ (some m.z) else m.way[leg-1]?
  let (k,ahead) ← g.site.ropeOf c d
  let r := g.site.ropes[k]!
  return if ahead then (k,true,r.a,r.low) else (k,false,r.b,r.high)

def follow (h : Nat) : M Spot := do
  let w ← get
  let m := w.heroes[h]!
  let mut leg := m.leg
  while leg + 1 < m.way.size && (g.site.spotOf m.way[leg]!).far m.at_ < 14 && !(tall g && m.z + g.site.step < g.site.cells[m.way[leg]!]!.floor) do leg := leg+1
  let mut to := m.way[leg]?.map g.site.spotOf
  -- The hero does not pass a rope on its way.
  let ropes := g.site.ropes.size
  for k in [8,5,3,1] do
    if leg + k < m.way.size && (ropes = 0 || !(List.range (k+1)).any fun i => (nextRope g m (leg+i)).isSome) then
      let p := g.site.spotOf m.way[leg+k]!
      if straight g w h p (if tall g then some g.site.cells[m.way[leg+k]!]!.floor else none) then
        leg := leg+k
        to := some p
        break
  if let some (k,ahead,q,z) := nextRope g m leg then
    if q.far m.at_ < 30 && (m.z-z).abs ≤ g.site.step+1 && m.vz == 0 then
      mine h ({· with rope := some (k,ahead,0), leg, hop := false, shots := #[], reload := none, using_ := none})
      return ⟨0,0⟩
    mine h ({· with leg, leap := false, hop := false})
    return (q.sub m.at_).unit
  if ledge g {w with heroes := w.heroes.set! h {m with leg}} h then
    mine h ({· with leg, leap := false, hop := false})
    return ⟨0,0⟩
  let more := if (crate? g w h).isSome then 130 else 80
  let deep := (List.range 4).any fun k => (m.way[leg+k]?).any fun c => g.site.cells[c]!.floor < m.z - g.site.step
  -- A ledge before the hero, or a step over a gap.
  let hop := g.air.isSome && ((m.way[leg]?).any (fun c =>
    let q := g.site.spotOf c
    let floor := g.site.cells[c]!.floor
    let last := if leg = 0 then m.at_ else g.site.spotOf m.way[leg-1]!
    (m.z + g.site.step < floor && q.far m.at_ < more) || (30 < q.far last && m.z - g.site.step ≤ floor && q.far m.at_ < q.far last + 6)) ||
    -- From its own crate the hero jumps before it walks off.
    (more == 130 && (List.range 3).any fun k => (m.way[leg+k]?).any fun c => m.z + g.site.step < g.site.cells[c]!.floor && (g.site.spotOf c).far m.at_ < more))
  -- A hero that fell off its way looks for a new one.
  let lost := !hop && g.air.isSome && m.vz == 0 && (m.way[leg]?).any fun c => m.z + max g.site.step (climbOf g m.pack) + (if (crate? g w h).isSome then 0 else boost g w h) + 8 < g.site.cells[c]!.floor
  mine h fun m => {m with leg, leap := deep, hop, plan := if lost then min m.plan (w.now+4) else m.plan, climbs := if lost then 0 else m.climbs}
  return ((to.getD m.at_).sub m.at_).unit

def pull (h t : Nat) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let k := choose g w h t
  -- Bare hands do nothing, and a weapon for rivals does nothing for a friend.
  if !(m.pack.guns[k]?).getD false || g.guns[k]!.strike.mends != allied g w (lead g + h) t then return
  if k != m.gun then mine h ({· with gun := k, busy := g.guns[k]!.swap, fresh := true, reload := none}) else
    let x := g.guns[k]!
    if m.pack.ready x k < x.cost && x.cost ≤ m.pack.rounds x k then mine h ({· with busy := x.reload, reload := some (w.now+x.reload), reloads := m.reloads+1}) else
    let to := (place g w t).1
    let d := to.sub m.at_
    let near := match x.strike.reach with | .touch n => decide (d.size < n + radiusOf g t - 6) && !(tall g && g.site.size+16 < ((place g w t).2-m.z).abs) | _ => true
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
      let near := match s.reach with | .touch n => (place g w t).1.far m.at_ < n + radiusOf g t | _ => true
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
  -- A target that is hard to see draws the shots away.
  let blur := match m.target with | some t => Active.blur (effects g w t) | none => 0
  let aim ← if 0 < blur then pure (turned aim (blur*(← error))) else pure aim
  let kick : Float := if gun < g.guns.size then (match g.guns[gun]!.kick with | some c => if w.now < m.hot+c.rest then min c.most (c.more*m.heat.real) else 0 | none => 0) else 0
  let aim ← if 0 < kick then pure (turned aim (kick*(← error))) else pure aim
  -- Where heights count, the same errors go up and down.
  let rise ← if !tall g then pure none else do
    let flat := match m.target with | some t => slope g w (m.z+muzzleOf g w src) t ((place g w t).1.far m.at_) | none => 0
    pure (some (flat + (p.aim+blur+kick)*(← error)))
  let hits : M Nat := do let n ← damage s.times s.sides; return if deals == 1 then n else scaled n deals
  match s.reach with
  | .touch n => shoot g src aim (← hits) n (some gun) s.inflicts (some s) rise
  | .line spread => for _ in [0:s.count] do
      let e ← error
      shoot g src (turned aim (if steady then 0 else spread*e)) (← hits) g.range (some gun) s.inflicts (some s) (← if steady then pure rise else match rise with | some k => (do return some (k+spread*(← error))) | none => pure none)
  | .flight speed blast => launch g src aim s speed blast (m.target.getD (bodies g)) deals (some gun)
  | _ => pure ()

def fire (h : Nat) (p : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let due := (m.shots.filter (· ≤ w.now)).size
  if due = 0 then return
  let x := g.guns[m.gun]!
  mine h ({· with shots := m.shots.filter (w.now < ·)})
  for _ in [0:due] do
    let w ← get
    let m := w.heroes[h]!
    if m.pack.ready x m.gun < x.cost then return
    -- The hero holds the fire while a friend runs through the line.
    if m.target.any fun t => !x.strike.mends && between g w (friends g w h) m.at_ (place g w t).1 then return
    mine h fun m => {m with pack := m.pack.spend x m.gun}
    mine h fun m => {m with loud := m.loud || !x.quiet, noise := if x.quiet then m.noise else w.now+1, fired := m.fired.modify m.gun (· + x.strike.count)}
    let steady := x.steady && m.fresh
    release g h p x.strike m.gun (dealing m x.marks) steady
    mine h fun m => {m with fresh := false, heat := match x.kick with | some c => if w.now < m.hot+c.rest then m.heat+1 else 1 | none => 0, hot := w.now+1}

/-- The powers come back, and the computer player uses one of them in its moment. -/
def castTick (h : Nat) (p : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  if m.pack.powers.isEmpty then return
  let stock := m.stock.mapIdx fun k (n,next) => let x := m.pack.powers[k]!; if let some c := x.charge then (if c ≤ m.energy then 1 else 0,0) else if n < x.uses && next ≤ w.now then (n+1,w.now+x.cool) else (n,next)
  mine h ({· with stock})
  if 0 < g.rules.charge && w.now%32 = 0 then mine h fun m => {m with energy := m.energy+g.rules.charge}
  if m.pack.effects.any (·.effect.mutes) then return
  if !p.casts || w.now%4 != 0 || m.reload.isSome then return
  let fresh (i : Nat) : Bool := 0 < m.last[i]! && w.now ≤ m.last[i]! + 8
  let eyes := ((List.range (bodies g)).filter fun i => i != lead g + h && fresh i && living g w i).length
  let circle (d : Float) : List Nat := h :: (mates g h).filter fun k => let q := w.heroes[k]!; q.alive && !q.down && q.at_.far m.at_ < d && look g w m.at_ (m.z+eyeOf g w h) (lead g + k)
  for (x,k) in m.pack.powers.zipIdx do
    if 0 < stock[k]!.1 && (x.busy = 0 || (m.busy = 0 && m.shots.isEmpty)) then
      -- An attack needs a target in its reach, and a blast needs room for the hero and its friends.
      let fits : Bool := x.acts.all fun act => match act with
        | .cast s => (m.target.any fun t => !allied g w (lead g + h) t &&
          let q := (place g w t).1
          let d := q.far m.at_
          let far := match s.reach with | .touch n => d < n + radiusOf g t - 6 | _ => true
          fresh t && far && 0.97 < m.face.dot (q.sub m.at_).unit && !between g w (friends g w h) m.at_ q &&
            (s.blast = 0 || (s.blast.real + 30 < d && (friends g w h).all fun k => s.blast.real + 30 < w.heroes[k]!.at_.far q)))
        | .mend _ => decide (m.pack.health < m.pack.most)
        | .aid d _ => (circle d).any fun k => let q := w.heroes[k]!; decide (q.pack.health < q.pack.most)
        | .raise d => (corpse g w h d).isSome
        | .build kin _ _ => (List.range g.posts.size).any fun i => g.posts[i]!.reserve && g.posts[i]!.foe.kin == kin && (w.units[i]!.mode == .dead || w.units[i]!.side == some h)
        | .leap .. => g.air.isSome
        | .patch n _ => m.pack.layers.any fun l => l.name == n && l.points < l.most
        | _ => true
      let now_ : Bool := match x.moment with
        | .wounded n d => n ≤ ((circle d).filter fun k => let q := w.heroes[k]!.pack; 2*q.health < q.most).length
        | .friends n d => (m.target.any fun t => fresh t && !allied g w (lead g + h) t) && n+1 ≤ (circle d).length
        | .fallen d => (corpse g w h d).isSome
        | .guard d => m.target.isNone && (duty g w h).any (fun (q,_) => q.far m.at_ < d) && !w.units.any fun u => u.mode != .dead && u.side == some h
        | .travel d => m.target.isNone && d < 16*(m.way.size-m.leg).real
        | .ledge => (m.target.isNone || hurries g w h || w.now < m.climbs) && ledge g w h
        | .near d => m.target.any fun t => fresh t && !allied g w (lead g + h) t && (place g w t).1.far m.at_ < d
        | .crowd n => n ≤ eyes
        | .weak => m.pack.weak
        | .ball => w.balls.any fun b => b.owner != lead g + h && !allied g w b.owner (lead g + h) && b.born + p.react ≤ w.now && [3,6,9,12].any fun n => wide (b.at_.add (b.v.scale n)) m.at_ < g.site.radius + 24
      -- A team keeps its great powers for a fight of several.
      let saves := x.charge.isSome && teamed g h && !(x.moment matches .wounded .. | .fallen _ | .weak | .ball) && (eyes < 2 || (circle 900).length < 2) && ((mates g h).any fun k => w.heroes[k]!.alive)
      if fits && now_ && !saves then
        if (← roll 100) < p.dodge then
          mine h fun m => {m with stock := m.stock.modify k fun (n,next) => (n-1,if n = x.uses then w.now+x.cool else next), used := m.used.modify k (· + 1), energy := if x.charge.isSome then 0 else m.energy, busy := max m.busy x.busy}
          for act in x.acts do
            match act with
            | .gain e n => inflict g (lead g + h) (lead g + h) (some (e,n))
            | .mend n => mine h fun m => {m with pack := {m.pack with health := max m.pack.health (min m.pack.most (m.pack.health+n))}}
            | .patch name n => mine h fun m => {m with pack := {m.pack with layers := m.pack.layers.map fun l => if l.name == name then {l with points := max l.points (min l.most (l.points+n))} else l}}
            | .dash speed n => mine h fun m => {m with rush := (w.now+n,(if m.move.size < 0.1 then m.face else m.move.unit).scale speed)}
            | .leap up ahead => mine h fun m => {m with vz := up, z := m.z+0.1, v := m.v.add ((if m.move.size < 0.1 then m.face else m.move.unit).scale ahead)}
            | .share d e n => for k in circle d do mine k fun m => {m with pack := m.pack.gain e (some n)}
            | .aid d n => for k in circle d do mend k n h
            | .raise d => if let some k := corpse g (← get) h d then
                rise g k w.heroes[k]!.at_ (g.rules.packOf k) w.heroes[k]!.start
                mine h fun m => {m with helped := m.helped+1}
            | .build kin ahead time =>
              let w ← get
              let mine_ (i : Nat) : Bool := g.posts[i]!.reserve && g.posts[i]!.foe.kin == kin
              let i := ((List.range g.posts.size).find? fun i => mine_ i && w.units[i]!.mode != .dead && w.units[i]!.side == some h).orElse fun _ => (List.range g.posts.size).find? fun i => mine_ i && w.units[i]!.mode == .dead
              if let some i := i then
                let f := g.posts[i]!.foe
                let q := m.at_.add (m.face.scale ahead)
                let q := if (g.site.feel q (min f.radius Site.reach) (shut g.site w)).any fun (top,_,low) => top - m.z ≤ g.site.step && m.z - low ≤ g.site.step then q else m.at_
                forget i
                set {w with units := w.units.set! i {at_ := q, z := m.z, health := f.health, layers := f.layers, mode := .chase, clock := 1, react := 0, target := (closest g w q (!allied g w (lead g + h) ·)).getD (lead g + h), side := some h, ends := time.map (w.now + ·)}}
                -- A thing that carries lifts the bodies at its place, if there is room over them.
                if f.carries then for k in [0:g.players.size] do
                  let x := w.heroes[k]!
                  if x.alive && x.rides.isNone && wide x.at_ q < f.radius + g.site.radius && m.z ≤ x.z + 1 && x.z < m.z + f.height then
                    if (feel g w x.at_ g.site.radius x.z g.site.size).any fun (_,roof,_) => m.z + f.height + g.site.size ≤ roof then mine k fun x => {x with z := m.z + f.height, vz := 0}
            | .cast s =>
              mine h fun m => {m with loud := true, noise := w.now+1, fired := m.fired.modify (g.guns.size+k) (· + s.count)}
              release g h p s (g.guns.size+k) (dealing m [])
          return

/-- The end of a reload, and its start in a quiet moment. -/
def loadTick (h : Nat) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  match m.reload with
  | some n => if n ≤ w.now then mine h ({· with reload := none, pack := m.pack.reload g.guns[m.gun]! m.gun})
  | none =>
    let x := g.guns[m.gun]!
    if x.magazine.isSome && m.target.isNone && m.busy = 0 && m.shots.isEmpty && m.pack.ready x m.gun < x.magazine.getD 0 && m.pack.ready x m.gun < m.pack.rounds x m.gun then
      mine h ({· with busy := x.reload, reload := some (w.now+x.reload), reloads := m.reloads+1})

/-- Use an item of the bag in a quiet moment. A target or damage stops it, and the item stays in the bag. -/
def useTick (h : Nat) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  match m.using_ with
  | some (n,name) =>
    if m.target.isSome || (m.hurtAt != 0 && w.now < m.hurtAt+4) then mine h ({· with using_ := none, busy := 0}) else if n ≤ w.now then
      mine h fun m => {m with using_ := none, treats := m.treats+1, pack := match (g.rules.carries.find? (·.name == name)).bind (·.use m.pack) with | some p => p.store name (p.count name - 1) | none => m.pack}
  | none =>
    if m.pack.spare.isEmpty || m.target.isSome || m.busy != 0 || !m.shots.isEmpty || (m.hurtAt != 0 && w.now < m.hurtAt+35) then return
    if let some d := g.rules.carries.find? fun d => 0 < m.pack.count d.name && (d.use m.pack).isSome then
      mine h ({· with using_ := some (w.now+d.slow,d.name), busy := d.slow})

/-- Bend down behind a low wall for a reload or a rest, if no enemy in view sees a hero of that height, sends blasts or stands near. -/
def duck (h : Nat) (p : Player) : M Unit := do
  let some c := g.crouch | return
  let w ← get
  let m := w.heroes[h]!
  let rest := if m.pack.weak && m.pack.rests then 175 else 0
  let load := match m.reload with | some n => n - w.now | none => 0
  let time := max rest load
  if !p.covers || time < 8 || !m.shots.isEmpty then return
  let eyes := (List.range (bodies g)).filter fun i => i != lead g + h && 0 < m.last[i]! && w.now ≤ m.last[i]! + 8 && living g w i
  if eyes.isEmpty || eyes.any (bursts g w) then return
  if eyes.all fun i => let (q,z) := place g w i; 200 < q.far m.at_ && !g.site.sees q (z+g.muzzle) m.at_ m.z (m.z+c.height) (shut g.site w) then
    mine h ({· with hide := w.now+time, low := true, v := ⟨0,0⟩})

def walk (h : Nat) (dir : Spot) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  if 0 < m.stall then mine h ({· with stall := m.stall-1, v := ⟨0,0⟩}) else
  let side : Spot := ⟨-m.face.y,m.face.x⟩
  let push := (m.face.scale (g.push.1*m.face.dot dir)).add (side.scale (g.push.2*side.dot dir))
  let slow := Active.over m.pack.effects (·.speed) * (if wet g w h then g.swim.slow else 1)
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
  if 1 < g.players.size && 0.5 < dir.size then
    let d := (← get).heroes[h]!.at_.far m.at_
    mine h ({· with halted := if d < 1 then m.halted+1 else m.halted-1})
  if !done then mine h ({· with v := ⟨0,0⟩})

/-- Move a hero that can jump and fall. In the air it keeps its speed and steers a little. -/
def soar (h : Nat) (dir : Spot) (a : Air) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let s := g.site
  if 0 < m.stall then mine h ({· with stall := m.stall-1, v := ⟨0,0⟩}) else
  let (top,roof) := match feel g w m.at_ s.radius m.z s.size with | some (t,r,_) => (t,r) | none => (m.z,m.z+s.size)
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
  let side : Spot := ⟨-m.face.y,m.face.x⟩
  let push := (m.face.scale (g.push.1*m.face.dot dir)).add (side.scale (g.push.2*side.dot dir))
  let slow := Active.over m.pack.effects (·.speed) * (if wet then g.swim.slow else 1)
  let push := push.scale (slow*if stands then 1 else a.control)
  let v := if rush then m.rush.2 else m.v.add push
  let limit := max m.v.size (g.push.1*slow/max 1e-6 (1-g.grip))
  let v := if stands || rush || v.size ≤ limit then v else v.scale (limit/v.size)
  mine h ({· with z, vz := if lands then 0 else vz, jumps := if jumps then left-1 else left, hop := false})
  -- Deep water makes a fall soft.
  if let some (safe,n) := a.hurts then if safe < deep && !Internal.wet g (← get) h then hurtHero g h ((deep-safe)*n).toUInt64.toNat (lead g + h) true
  let w ← get
  let mut done := false
  for b in [0,0.6,-0.6,1.2,-1.2] do
    if !done && 0.01 < v.size then
      let u := (turned v b).scale (Float.cos b)
      let p := m.at_.add u
      if let some y := footing g w h z p then
        let clear := (feel g w p s.radius z s.size).any fun (t,r,_) => s.size ≤ r - max t z
        if clear && (!stands || m.leap || z - s.step ≤ y) then
          let up := if s.step < y - z then ((y-z)/4).toUInt64.toNat else 0
          -- A body that leaves an edge falls. One that meets a floor in the air stands on it.
          let z := if stands && z - s.step ≤ y then y else max y z
          mine h fun m => {m with at_ := p, z, vz := if z ≤ y then max 0 m.vz else m.vz, v := if rush then ⟨0,0⟩ else if stands then u.scale g.grip else u, stall := up}
          done := true
  if 1 < g.players.size && 0.5 < dir.size then
    let d := (← get).heroes[h]!.at_.far m.at_
    mine h ({· with halted := if d < 1 then m.halted+1 else m.halted-1})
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

/-- Turn, shoot, use powers and walk. -/
def act (h : Nat) (p : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let want := match m.target with | some t => ((place g w t).1.sub m.at_).unit | none => if m.move.size < 0.1 then m.face else m.move
  let turn := Float.atan2 (m.face.cross want) (m.face.dot want)
  mine h ({· with fought := m.fought + if m.target.isSome then 1 else 0, face := (turned m.face (max (-p.turn) (min p.turn turn))).unit, busy := m.busy-1})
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
    if (place g w i).1.far m.at_ < g.rules.sight && spots g w m.at_ eye i then
      if last[i]! + 35 < w.now || last[i]! = 0 then first := first.set! i w.now
      last := last.set! i w.now
  let armed := g.guns.zipIdx.any fun (x,k) => m.pack.guns[k]! && !x.strike.mends && !(x.strike.reach matches .touch _) && x.cost ≤ m.pack.rounds x k
  -- A team shoots at one rival together.
  let helpers := if teamed g h then (mates g h).filter fun k => w.heroes[k]!.alive && !w.heroes[k]!.down else []
  let calls (i : Nat) : Float := if helpers.isEmpty then 0 else
    let q := w.heroes[i-lead g]!.pack
    let part := min 1 (q.health.real/(max 1 q.most).real)
    let n := (helpers.countP fun k => w.heroes[k]!.target == some i).real
    -- In a fight for a place, the rivals at the place come first.
    if g.rules.goal.isNone then 120*(min 2 n) else if (duty g w h).any fun (p,r) => (place g w i).1.far p < max 150 r then 200+60*(1-part)+40*(min 2 n) else 0
  let mut best : Option (Float × Nat) := none
  for (u,i) in w.units.zipIdx do
    if u.mode != .dead && last[i]! = w.now && first[i]! + p.react ≤ w.now then
      let d := u.at_.far m.at_ + if m.target == some i then -200 else 0
      if (armed || d < 260) && best.all (d < ·.1) then best := some (d,i)
  for i in rivals do
    if last[i]! = w.now && first[i]! + p.react ≤ w.now then
      let d := (place g w i).1.far m.at_ + (if m.target == some i then -200 else 0) + (if w.heroes[i-lead g]!.down then 600 else 0) - calls i
      if (armed || d < 260) && best.all (d < ·.1) then best := some (d,i)
  mine h ({· with first, last})
  -- A thing with a blast beside the enemy and far from the hero and its friends is a better target.
  let friends := friends g w h
  let trick := if !p.tricks then none else best.bind fun (_,i) => (List.range w.units.size).find? fun k =>
    let e := g.posts[k]!.foe
    let q := w.units[k]!
    0 < e.burst && e.stride ≤ 0 && q.mode != .dead && armed && wide q.at_ (place g w i).1 < e.burst.real*0.6 + radiusOf g i &&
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
      let want := match m.target with | some t => ((place g w t).1.sub m.at_).unit | none => m.v.unit
      let turn := Float.atan2 (m.face.cross want) (m.face.dot want)
      mine h ({· with face := (turned m.face (max (-p.turn) (min p.turn turn))).unit, busy := m.busy-1})
      fire g h p
      let w ← get
      if let some t := w.heroes[h]!.target then if w.heroes[h]!.busy = 0 then pull g h t

/-- Leave the thing at a free place beside it. -/
def alight (h : Nat) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  if let some i := m.rides then
    let r := radiusOf g i + g.site.radius + 4
    let u := w.units[i]!
    let free := compass.toList.findSome? fun d =>
      let p := u.at_.add (d.unit.scale (r*1.42))
      match feel g w p g.site.radius u.z g.site.size with
      | some (top,roof,_) => if (top-u.z).abs ≤ g.site.step && g.site.size ≤ roof-top && (List.range (bodies g)).all (fun k => k = lead g + h || !living g w k || radiusOf g k + g.site.radius ≤ wide (place g w k).1 p) then some (p,top) else none
      | none => none
    match free with
    | some (p,z) => mine h fun m => {m with at_ := p, z, rides := none, drives := false, jam := 0, v := ⟨0,0⟩, plan := 0, way := #[], leg := 0, tired := w.now+140}
    | none => pure ()

/-- A hero in a thing: the driver follows its way, and the others look and shoot. All leave it at the goal, beside a rival or before it breaks. -/
def rideTick (h : Nat) (p : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let some i := m.rides | return
  let some ride := g.posts[i]!.foe.ride | return
  let u := w.units[i]!
  mine h fun m => {m with at_ := u.at_, z := u.z, v := ⟨0,0⟩, rode := m.rode+1, total := m.total+1}
  if w.now%4 = 0 then
    let target ← watch g h p
    mine h ({· with target})
  let w ← get
  let m := w.heroes[h]!
  let friend := (List.range g.players.size).filter fun k => w.heroes[k]!.rides == some i
  let close := m.target.any fun t => !allied g w (lead g + h) t && (place g w t).1.far u.at_ < 450
  let broken := 3*u.health < (g.posts[i]!.foe.health : Int)
  -- Without a driver nobody waits in it.
  let armed := ride.turret.isSome && !broken
  -- The gun on the thing shoots for the last friend in it.
  if let some k := ride.turret then if friend.getLast? == some h && m.target.any (fun t => !allied g w (lead g + h) t) && u.cools ≤ w.now then
    let x := g.guns[k]!
    let t := m.target.getD 0
    if (place g w t).1.far u.at_ < g.range && look g w u.at_ (u.z+muzzleOf g w (lead g + h)) t && !between g w (friends g w h) u.at_ (place g w t).1 then
      modify fun w => {w with units := w.units.modify i ({· with cools := w.now + max 1 (x.cycle+x.cool)})}
      for _ in [0:max 1 x.shots] do
        mine h fun m => {m with noise := w.now+1, fired := m.fired.modify k (· + x.strike.count)}
        release g h p x.strike k 1
  if (close && !armed) || broken || !(friend.any fun k => w.heroes[k]!.drives) then
    for k in friend do alight g k
    return
  if !m.drives then
    let want := match m.target with | some t => ((place g w t).1.sub m.at_).unit | none => u.v.unit
    let turn := Float.atan2 (m.face.cross want) (m.face.dot want)
    mine h ({· with face := (turned m.face (max (-p.turn) (min p.turn turn))).unit, busy := m.busy-1})
    if armed && friend.getLast? == some h then return
    fire g h p
    let w ← get
    if let some t := w.heroes[h]!.target then if w.heroes[h]!.busy = 0 then pull g h t
    return
  let some s := g.roads | return
  if ride.sails then float g i
  let w ← get
  let u := w.units[i]!
  -- The driver waits a moment for friends on their way.
  let waits := friend.length < ride.seats && m.rode < 140 && (mates g h).any fun k => let q := w.heroes[k]!; q.alive && !q.down && q.rides.isNone && q.target.isNone && q.at_.far u.at_ < 600
  if waits then return
  if m.plan ≤ w.now then
    let (first,after) ← mission g h
    let place ← match first.orElse fun _ => after with
      | some (q,z) => pure (g.site.stand q z)
      | none => search g h
    match place with
    | some c => drive s i c ride.sails
    | none =>
      for k in friend do alight g k
      return
  let w ← get
  let m := w.heroes[h]!
  let mut leg := m.leg
  while leg+1 < m.way.size && (s.spotOf m.way[leg]!).far u.at_ < 40 do leg := leg+1
  -- A thing that passed a point of its way beside it goes on to the next ones.
  for k in [1:14] do if let some c := m.way[m.leg+k]? then if (s.spotOf c).far u.at_ < (s.spotOf m.way[leg]!).far u.at_ then leg := max leg (m.leg+k)
  let some c := m.way[leg]? | (for k in friend do alight g k); return
  let to := s.spotOf c
  if leg+1 = m.way.size && to.far u.at_ < 60 then
    for k in friend do alight g k
    return
  -- Look ahead on the way, so the thing does not follow each corner of the grid.
  let ahead := s.spotOf m.way[min (leg+3) (m.way.size-1)]!
  let want := (ahead.sub u.at_).unit
  let speed := u.v.size
  let head := if speed < 0.5 then want else turned u.v.unit (max (-ride.turn) (min ride.turn (Float.atan2 (u.v.cross want) (u.v.dot want))))
  -- It brakes before a corner.
  let later := (s.spotOf m.way[min (leg+14) (m.way.size-1)]!).sub ahead
  let bend := min (head.dot want) (if later.size < 1 then 1 else head.dot later.unit)
  let limit := ride.speed*(if bend < 0.6 then 0.3 else if bend < 0.85 then 0.6 else if m.way.size < leg+12 then 0.5 else 1)
  let v := head.scale (if speed < limit then min limit (speed+ride.push) else max limit (speed-2*ride.push))
  let f := g.posts[i]!.foe
  let room (q : Spot) : Option Float := match s.feelAt q f.radius u.z f.height (shut g.site w) with
    | some (top,roof,_) => if top ≤ u.z+s.step && f.height ≤ roof-top then some top else none
    | none => none
  -- At a corner the thing goes slowly to the next point of its way, or along the wall.
  let slow := min v.size 6
  let tries := v :: (to.sub u.at_).unit.scale slow :: [0.5,-0.5,1,-1,1.6,-1.6].map fun a => turned (want.scale slow) a
  let step := tries.findSome? fun v => (room (u.at_.add v)).map (v,·)
  let v := (step.map (·.1)).getD v
  let q := u.at_.add v
  -- Others in the way get hurt. A thing in the way stops it.
  let hit := (List.range (bodies g)).filter fun k => k != i && living g w k && !(lead g ≤ k && w.heroes[k-lead g]!.rides.isSome) && !apart g w i k && wide (place g w k).1 q < f.radius + radiusOf g k && wide (place g w k).1 q < wide (place g w k).1 u.at_
  match (if hit.any (· < lead g) then none else step.map (·.2)) with
  | some z =>
    modify fun w => {w with units := w.units.modify i ({· with at_ := q, z, v})}
    mine h fun m => {m with leg, face := v.unit, jam := if v.size < 1 then m.jam+1 else 0}
    for k in hit do if !allied g w (lead g + h) k && w.now%8 = 0 then
      hurt g k (scaled ride.rams (v.size/max 0.1 ride.speed)) (lead g + h)
  | none =>
    modify fun w => {w with units := w.units.modify i ({· with v := ⟨0,0⟩})}
    mine h fun m => {m with jam := m.jam+1}
  if 70 < (← get).heroes[h]!.jam then for k in friend do alight g k
where
  /-- No way leads to the goal, so the hero goes on without the thing for some time. -/
  leave : M Unit := do
    alight g h
    mine h fun m => {m with tired := m.tired+1400}
  /-- A way for the thing to the place nearest to a goal. -/
  drive (s : Site) (i c : Nat) (sails : Bool) : M Unit := do
    let w ← get
    let u := w.units[i]!
    let goal := g.site.spotOf c
    let near := (List.range 7).findSome? fun n => compass.toList.findSome? fun d => (s.stand (goal.add (d.unit.scale (40*n.real)))).filter fun k => (s.spotOf k).far goal < 40*n.real+60
    let water (k : Nat) : Bool := s.rooms[s.cells[k]!.room]!.swims
    let near := if sails then shore s goal else near
    match s.stand u.at_ (some u.z),near with
    | some a,some b => match s.route a b w.heroes[h]!.pack.held (closed := fun k => s.pools && water k != sails) (ropes := false) with
      | some (_,way) => mine h ({· with way, leg := 0, plan := w.now+175})
      | none => leave
    | _,_ => leave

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
  if (← get).now < (← get).heroes[h]!.hide then
    -- The hero hears an enemy that comes near, and stands up.
    let w ← get
    let near := (List.range (bodies g)).any fun i => i != lead g + h && living g w i && (place g w i).1.far w.heroes[h]!.at_ < 260 &&
      (if lead g ≤ i then !allied g w (lead g + h) i else w.units[i]!.mode != .sleep && 0 < g.posts[i]!.foe.stride)
    mine h fun m => {m with busy := m.busy-1, crouched := m.crouched+1, hide := if near || (m.reload.isNone && !m.pack.rests) then 0 else m.hide}
    return
  if (← get).heroes[h]!.low then mine h ({· with low := false})
  if (← get).heroes[h]!.rides.isSome then return ← rideTick g h p
  if (← get).heroes[h]!.rope.isSome then return ← ropeTick g h p
  if g.site.pools then
    let w ← get
    let m := w.heroes[h]!
    if wet g w h then
      let deep := (g.site.roomAt m.at_).any (g.site.rooms[·]!.dives)
      let seen := (rivals g w h).any fun k => 0 < m.last[lead g + k]! && w.now ≤ m.last[lead g + k]!+35 || (m.hurtAt != 0 && w.now < m.hurtAt+35)
      -- A hero under water stays there until its breath ends, and dives again after half of it is back.
      let under := deep && m.spent < g.swim.breath && (m.under || (seen && 2*m.spent ≤ g.swim.breath))
      mine h ({· with swam := m.swam+1, under, spent := if under then m.spent+1 else m.spent-2, target := if under then none else m.target})
      if under then
        if m.plan ≤ w.now then plan g h p
        let move ← follow g h
        mine h ({· with move})
        return ← act g h p
    else if m.under || 0 < m.spent then mine h ({· with under := false, spent := m.spent-2})
  -- Eyes. The hero looks around every fourth tick.
  if (← get).now%4 = 0 then
    let target ← watch g h p
    let m := (← get).heroes[h]!
    -- The end of a burst costs the pause of the gun.
    mine h fun m => if target != m.target && !m.fresh then {m with target, fresh := true, busy := m.busy + g.guns[m.gun]!.cool} else {m with target}
    match target with
    | some t =>
      let w ← get
      if hurries g w h || bound_ g w h then
        if w.heroes[h]!.plan ≤ w.now then plan g h p
        let move ← follow g h
        mine h ({· with move})
        return ← act g h p
      -- A hero with a long gun goes up to a place near it and shoots on the way.
      if (w.now/4+3*h)%10 = 0 && w.heroes[h]!.climbs ≤ w.now && !w.heroes[h]!.pack.weak then
        if let some (q,r) := duty g w h then if 0 < r then if let some (to,z,way) := perch g w h q then
          if to.far w.heroes[h]!.at_ < 900 && w.heroes[h]!.z + g.site.step < z then
            mine h ({· with way, leg := 0, climbs := w.now+210, roam := some to, level := some z})
      let m := (← get).heroes[h]!
      if w.now < m.climbs then
        if m.level.any (m.z + 4 < ·) then
          let move ← follow g h
          mine h ({· with move})
          return ← act g h p
        else mine h ({· with climbs := w.now})
      let move ← dodge g h p w t g.guns[choose g w h t]!
      mine h fun m => {m with move, plan := min m.plan (w.now+8), leap := false}
    | none =>
      let w ← get
      if w.heroes[h]!.plan ≤ w.now then plan g h p
      let move ← follow g h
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
  act g h p

end Gamelib.Sectors.Fight.Internal
