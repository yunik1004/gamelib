import Gamelib.Space.Sectors.Fight.Arms

/-! Where a computer player of `Sectors.Fight` goes: to an item, to the goal of its team, to a thing that carries it, to the next stop, or to a place at which it hears or saw a rival. -/

namespace Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice)
variable (g : Game)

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
def shore (s : Site) (p : Spot) : Option Nat := if s.waters.isEmpty then none else some (nearest s.waters.size 0 0 ((s.spotOf s.waters[0]!).far p + 1))
where
  nearest : Nat → Nat → Nat → Float → Nat
    | 0,_,best,_ => best
    | k+1,i,best,far =>
      let c := s.waters[i]!
      let d := (s.spotOf c).far p
      if d < far then nearest k (i+1) c d else nearest k (i+1) best far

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

/-- The places that things such as barrels close have the number one in the table, and all others zero. -/
def closedCells (w : World) : Table := Id.run do
  let s := g.site
  let mut blocked := Table.filled 0 0
  let mut empty := true
  for i in [0:w.units.size] do
    let u := w.units[i]!
    if u.mode != .dead && g.posts[i]!.foe.solid then
      if empty then
        blocked := Table.filled s.cells.size 0
        empty := false
      let r := g.posts[i]!.foe.radius + s.radius + 8
      let n := (r/Site.fine).ceil.toUInt64.toNat
      if let some k := s.cellAt u.at_ then
        for y in [0:2*n+1] do
          for x in [0:2*n+1] do
            let c := k + y*s.cols + x - n*s.cols - n
            if c < s.flat && wide u.at_ (s.spotOf c) < r then
              for l in [0:s.cells.size/max 1 s.flat] do
                let c := c+l*s.flat
                if c < s.flat || (s.cells[c]!.floor-u.z).abs < g.posts[i]!.foe.height then blocked := blocked.set c 1
  return blocked
/-- The place has the number one in the table of the closed places. -/
@[inline] def closes (closed : Table) (k : Nat) : Bool := match closed.parts[k/256]? with
  | some l => (match l[k%256]? with | some n => n != 0 | none => false)
  | none => false

/-- Go to a thing that shortens the way to a goal, or step into it. The answer tells whether the hero does so. -/
def boards (h c : Nat) (closed : Table) (goal : Spot) : M Bool := do
  let w ← get
  let m := w.heroes[h]!
  let s := g.site
  let some i := lift? g w h goal | return false
  let u := w.units[i]!
  if u.at_.far m.at_ < (radiusOf g i+34)*1.42 + 14 then
    let driver := !(w.heroes.any fun x => x.rides == some i)
    let seat := w.heroes.foldl (fun n x => if x.rides == some i then max n (x.seat+1) else n) 0
    mine h ({· with rides := some i, drives := driver, seat, rode := 0, jam := 0, plan := 0, way := #[], leg := 0, shots := #[], reload := none, using_ := none})
    return true
  let near := compass.toList.foldl (init := none) fun (b : Option (Float × Nat)) d => match s.stand (u.at_.add ⟨(radiusOf g i+34)*(d.x+0.5).floor,(radiusOf g i+34)*(d.y+0.5).floor⟩) (some u.z) with
    | some k => let n := (s.spotOf k).far m.at_; if b.all (n < ·.1) then some (n,k) else b
    | none => b
  if let some (_,k) := near then if let some (_,way) := s.route c k m.pack.held (closes closed) (climbOf g m.pack) (2*s.bound c k + 40) then
    mine h ({· with way, leg := 0, plan := w.now+35, stuck := false})
    return true
  return false

/-- The place of the next stop, or the exit after the last one. `none` means that the fact of the stop becomes true on one of the next ticks. -/
def nextStop (w : World) (m : Hero) (costOf : Spot → Nat) : Option (Option Nat) :=
  let s := g.site
  match g.stops.find? fun n => !m.pack.held.contains n with
  | none => some (s.stand g.exit)
  | some n => match g.loot.find? (·.1.name == n) with
    | some (_,p) => some (s.stand p)
    | none => match g.triggers.find? (·.fact == n) with
      | none => some none
      | some t => if t.slain == [] then some (s.stand t.at_) else
        let prey := w.units.zipIdx.filter fun (u,i) => u.mode != .dead && t.slain.contains g.posts[i]!.foe.name
        if prey.isEmpty then none else
        let near := prey.foldl (fun (b : Nat × Option Nat) (u,_) => let n := costOf u.at_; if n < b.1 then (n,s.stand u.at_) else b) (1000000000,none)
        -- An enemy beside a thing stands on a closed place.
        some (near.2.orElse fun _ => prey[0]?.bind fun (u,_) => s.stand u.at_)

/-- One of three heroes goes around the middle of the way of the others, if that is not much longer. -/
def detour (h : Nat) (p_ : Player) (c k n : Nat) (way : Array Nat) (closed : Nat → Bool) (climb : Float) : M (Array Nat) := do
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

/-- Choose the next goal: an item that heals a wounded hero, items on the way, the next stop, the exit. In a fight between heroes the goal after the items is a place to look for the others. -/
def plan (h : Nat) (p_ : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let s := g.site
  let some c := s.stand m.at_ (some m.z) | return
  let hidden (p : Spot) : Bool := !g.rules.versus && (s.roomAt p).any (s.rooms[·]!.secret)
  let closed := closedCells g w
  let (first,after) ← if g.rules.versus then mission g h else pure (none,none)
  if let some (q,_) := first.orElse fun _ => after then if ← boards g h c closed q then return
  -- With a ring the level is large, so the hero chooses its goal first and then looks only as far as it must.
  let seek ← if first.isNone && after.isNone && !g.rules.rings.isEmpty then search g h else pure none
  let aim := ((first.orElse fun _ => after).bind fun (p,z) => s.stand p z).orElse fun _ => seek
  let climb := climbOf g m.pack
  let shutOff := closes closed
  -- A thing can stand on the goal. Then the hero goes to the nearest free place beside it.
  let beside (k : Nat) : Nat := if !shutOff k then k else ((List.range 6).findSome? fun r => compass.toList.findSome? fun d =>
    (s.stand ((s.spotOf k).add (d.scale ((r+1).real*Site.fine))) (some s.cells[k]!.floor)).filter fun e => !shutOff e).getD k
  let aim := aim.map beside
  -- Without an item in reach, only the way to the far goal counts. A cost of 130 is less than 1100 units.
  let rec lies : Nat → Bool
    | 0 => false
    | i+1 => (let (d,p) := w.loot[i]!; p.far m.at_ < 1100 && !w.taken[i]! && !(storm g w p) && wants g m d) || lies i
  let picks := first.isNone && lies w.loot.size
  let short (k : Nat) : Option (Nat × Array Nat) :=
    let more := boost g w h
    if (crate? g w h).isSome then s.route c k m.pack.held shutOff (climb+more) else
    let plain := s.route c k m.pack.held shutOff climb
    if more == 0 then plain else (s.route c k m.pack.held shutOff (climb+more) (most := (plain.map fun x => x.1-60).getD 1000000000)).orElse fun _ => plain
  if !picks then if let some k := aim then if let some (n,way) := short k then
    let way ← detour g h p_ c k n way shutOff climb
    mine h ({· with way, leg := 0, plan := w.now+105, stuck := false})
    return
  let far := 1000000000
  -- The items that the hero wants, each with its place and the greatest cost of a way to it. The search ends at the first one, so it reads only a small part of the level.
  let limit (d : Drop) (p : Spot) : Nat :=
    -- A cost of two is one cell of 16 units.
    if d.heals && 2*m.pack.health < m.pack.most && aim.isNone then far else if hidden p || (g.rules.versus && g.rules.goal.isNone && g.rules.rings.isEmpty) then 400 else 130
  -- The standing place of an item lies at most two columns and two rows beside it.
  let near (d : Drop) (p : Spot) : Bool := (s.cellAt p).any fun k => s.atLeast c k < limit d p + 6
  let items : Array (Nat × Nat) := if !first.isNone then #[] else w.loot.zipIdx.filterMap fun ((d,p),i) =>
    if !w.taken[i]! && (aim.isNone || p.far m.at_ < 1500 || !s.ropes.isEmpty) && !(storm g w p) && (p_.seeks || !hidden p) && near d p && wants g m d then (s.stand p d.high).bind fun k =>
      let limit := limit d p
      if s.atLeast c k < limit then some (k,limit) else none
    else none
  let aims := if items.isEmpty then none else some (items.foldl (fun (t : Table) (k,limit) => if t[k]! < limit then t.set k limit else t) (Table.filled s.cells.size 0))
  let look (_ : Unit) := s.spread c m.pack.held shutOff (aim.map fun _ => 130) climb aims
  let skips := items.isEmpty && aim.isSome
  let (cost,back) := if skips then (Table.filled 0 far,Table.filled 0 c) else look ()
  let costOf (p : Spot) := match s.stand p with | some k => cost[k]! | none => far
  let best := if items.isEmpty then (far,far) else items.foldl (fun (b : Nat × Nat) (k,limit) => let n := cost[k]!; if n < limit && n < b.1 then (n,k) else b) (far,far)
  let goal ← if best.1 < far then pure (some best.2) else if let some (p,z) := first.orElse fun _ => after then pure (s.stand p z) else if seek.isSome then pure seek else if g.rules.versus then search g h else
    match nextStop g w m costOf with
    | some k => pure k
    | none =>
      mine h ({· with way := #[], leg := 0, plan := w.now+2})
      return
  -- On a large level the way to a far goal is a search of its own.
  if best.1 = far then if let some k := aim then if let some (_,way) := s.route c k m.pack.held shutOff climb then
    mine h ({· with way, leg := 0, plan := w.now+105, stuck := false})
    return
  let (cost,back) := if skips then look () else (cost,back)
  match goal with
  | some k =>
    -- A thing beside the hero can close all places around it. Then the hero goes past the thing.
    if cost[k]! = far then
      let (cost,back) := s.spread c m.pack.held (climb := climb)
      if cost[k]! = far then mine h ({· with stuck := true, roam := none, plan := w.now+35}) else mine h ({· with way := Site.path back k, leg := 0, plan := w.now+35, stuck := false})
    else mine h ({· with way := Site.path back k, leg := 0, plan := w.now+105, stuck := false})
  | none => mine h ({· with stuck := true, roam := none, plan := w.now+35})

/-- A solid thing stands at a place. -/
private def solidAt (w : World) (p : Spot) (more : Float) : Nat → Bool
  | 0 => false
  | i+1 => (wide w.units[i]!.at_ p < g.posts[i]!.foe.radius + more && w.units[i]!.mode != .dead && g.posts[i]!.foe.solid) || solidAt w p more i
/-- The steps of `straight` from number `k` on, `n` in all. The body stands at the height `z`. -/
private def paces (w : World) (h : Nat) (a d : Spot) (n : Nat) (crowd solid : Bool) : Nat → Nat → Float → Option Float
  | 0,_,z => some z
  | m+1,k,z =>
    let p := a.add (d.scale (k.real/n.real))
    match tread g w h z p crowd with
    | none => none
    | some x => if (x.top < z - g.site.step && k < n) || (solid && solidAt g w p g.site.radius w.units.size) then none else paces w h a d n crowd solid m (k+1) x.top
/-- The hero walks straight to a place and stands on the ground all the way. With `floor` the way must end at this height, and not under a deck. -/
def straight (w : World) (h : Nat) (p : Spot) (floor : Option Float := none) : Bool :=
  let m := w.heroes[h]!
  let d := p.sub m.at_
  let n := (d.size/12).ceil.toUInt64.toNat
  -- One look at the bodies around tells whether the steps must look at them.
  let far := max d.x.abs d.y.abs
  match paces g w h m.at_ d n (meets g w (lead g + h) m.at_ far) (solidAt g w m.at_ (g.site.radius + far + 1) w.units.size) n 1 m.z with
  | none => false
  | some z => floor.all fun f => (z-f).abs ≤ g.site.step

/-- The rope that comes next on the way: its number, its direction, and the place at which the hero takes it. -/
def nextRope (m : Hero) (leg : Nat) : Option (Nat × Bool × Spot × Float) := if g.site.ropes.isEmpty then none else do
  let d ← m.way[leg]?
  let c ← if leg = 0 then g.site.stand m.at_ (some m.z) else m.way[leg-1]?
  let (k,ahead) ← g.site.ropeOf c d
  let r := g.site.ropes[k]!
  return if ahead then (k,true,r.a,r.low) else (k,false,r.b,r.high)

/-- The direction to the next point of the way. The hero takes ropes, jumps and drops on it. -/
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

end Gamelib.Sectors.Fight.Internal
