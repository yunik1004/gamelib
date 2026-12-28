import Gamelib.Core.Decimal
import Gamelib.Space.Sectors.Fight.Bodies

/-! The computer player of `Sectors.Fight`. It walks the planned way, fights what it sees, avoids shots and collects items. In a fight between heroes it looks for the others at the places
where it hears or saw them, and at other times it visits the places of items by chance. It reloads, uses its powers in the moments that the brief names, bends down behind low walls and rests
until its layers are back. -/

namespace Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice)
variable (g : Game)

/-- The hero can stand at a place after a step from height `z` and does not walk into a living body. The result is the new height. -/
def footing (w : World) (h : Nat) (z : Float) (p : Spot) : Option Float := do
  let (top,roof,low) ← g.site.feel p (g.site.radius) (shut g.site w)
  let i ← g.site.roomAt p
  let m := w.heroes[h]!
  guard (!crowded g w (lead g + h) m.at_ p)
  guard (g.site.rooms[i]!.needs.all m.pack.held.contains)
  guard (g.site.size ≤ roof - top && (top - z ≤ g.site.step || (g.site.rooms[i]!.lift.isSome && low - z ≤ g.site.step)))
  return top

/-- The living other heroes. -/
def others (w : World) (h : Nat) : List Nat := (List.range g.players.size).filter fun k => k != h && w.heroes[k]!.alive
def friends (w : World) (h : Nat) : List Nat := if g.rules.versus then [] else others g w h
def rivals (w : World) (h : Nat) : List Nat := if g.rules.versus then others g w h else []
/-- A friend stands in the way of a shot from one place to another. -/
def between (w : World) (friends : List Nat) (a b : Spot) : Bool := friends.any fun k =>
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
  let mut best := (1e18,m.gun)
  for (x,k) in g.guns.zipIdx do
    let have_ := m.pack.rounds x k
    if m.pack.guns[k]! && x.cost ≤ have_ then
      let blast := x.blast
      if blast = 0 || (220 < d && !near) then
        let share := match x.strike.reach with | .line spread => if x.steady && d < 600 then 0.9 else min 1 (1.6*radiusOf g i/(d*max 0.001 spread)) | .flight v _ => min 1 (v*14/d) | _ => 1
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

def ideal (x : Gun) : Float := match x.strike.reach with | .touch _ => 30 | .line _ => if 1 < x.strike.count then 220 else 350 | _ => 420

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
    if !gone && e.heals && n < 700 && b.all (n < ·.1) && !(g.site.roomAt q).any (g.site.rooms[·]!.secret) && (e.use m.pack).isSome && (g.site.roomAt q).any (fun r => (g.site.roomAt m.at_).any (r = ·)) then some (n,q) else b
  let to := (place g w t).1
  let friends := friends g w h
  let want := if bursts g w t then max 600 (ideal x) else ideal x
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
    -- An enemy comes to the hero. A rival with bare hands waits too, so the hero goes there and counts the nearest point of the way.
    let miss (n : Float) : Float := (to.far (at_ n) - want).abs
    score := score - (if lead g ≤ t && x.strike.reach matches .touch _ then min (miss 8) (min (miss 14) (miss 20)) else (to.far end_ - want).abs)/12
    if best.1 < score then best := (score,dir)
  return best.2

/-- An item that this hero can take and needs. -/
def wants (m : Hero) (d : Drop) : Bool := !(g.rules.stays d.name && m.got.contains d.name) && (d.use m.pack).isSome

/-- A place at which a hero looks for the others: the one that it hears or saw in the last seconds, or the place of an item by chance until it stands there. -/
def search (h : Nat) : M (Option Nat) := do
  let w ← get
  let m := w.heroes[h]!
  let heard := match g.site.roomAt m.at_ with | some r => g.site.hears r (shut g.site w) | none => #[]
  let trace := (rivals g w h).filter fun k => let q := w.heroes[k]!
    (0 < m.last[lead g + k]! && w.now ≤ m.last[lead g + k]! + 100) || (0 < q.noise && w.now ≤ q.noise + 70 && (g.site.roomAt q.at_).any fun r => heard[r]?.getD false)
  let near := trace.foldl (fun (b : Option Spot) k => let p := w.heroes[k]!.at_; if b.all (p.far m.at_ < ·.far m.at_) then some p else b) none
  if let some p := near then
    mine h ({· with roam := none})
    return g.site.stand p
  match m.roam.filter (100 < ·.far m.at_) with
  | some p => return g.site.stand p
  | none =>
    let places := g.loot.map (·.2) ++ g.rules.starts
    let k ← roll (max 1 places.size)
    let p := places[k]?.getD g.exit
    mine h ({· with roam := some p})
    return g.site.stand p

/-- Choose the next goal: an item that heals a wounded hero, items on the way, the next stop, the exit. In a fight between heroes the goal after the items is a place to look for the others. -/
def plan (h : Nat) (p_ : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let s := g.site
  let some c := s.stand m.at_ (some m.z) | return
  let hidden (p : Spot) : Bool := !g.rules.versus && (s.roomAt p).any (s.rooms[·]!.secret)
  -- The hero cannot walk through things such as barrels.
  let mut blocked := Array.replicate s.cells.size false
  for (u,i) in w.units.zipIdx do
    if u.mode != .dead && g.posts[i]!.foe.stride ≤ 0 then
      let r := g.posts[i]!.foe.radius + s.radius + 8
      let n := (r/Site.fine).ceil.toUInt64.toNat
      if let some k := s.cellAt u.at_ then
        for y in [0:2*n+1] do
          for x in [0:2*n+1] do
            let c := k + y*s.cols + x - n*s.cols - n
            if c < blocked.size && wide u.at_ (s.spotOf c) < r then blocked := blocked.set! c true
  let closed := blocked
  let (cost,back) := s.spread c m.pack.held (closed[·]!)
  let far := 1000000000
  let costOf (p : Spot) := match s.stand p with | some k => cost[k]! | none => far
  let mut best := (far,far)
  for ((d,p),i) in w.loot.zipIdx do
    if !w.taken[i]! && wants g m d && (p_.seeks || !hidden p) then
      let n := costOf p
      -- A cost of two is one cell of 16 units.
      let limit := if d.heals && 2*m.pack.health < m.pack.most then far else if hidden p || g.rules.versus then 400 else 130
      if n < limit && n < best.1 then best := (n,(s.stand p).getD c)
  let goal ← if best.1 < far then pure (some best.2) else if g.rules.versus then search g h else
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
  match goal with
  | some k =>
    -- A thing beside the hero can close all places around it. Then the hero goes past the thing.
    if cost[k]! = far then
      let (cost,back) := s.spread c m.pack.held
      if cost[k]! = far then mine h ({· with stuck := true, roam := none, plan := w.now+35}) else mine h ({· with way := Site.path back k, leg := 0, plan := w.now+35, stuck := false})
    else mine h ({· with way := Site.path back k, leg := 0, plan := w.now+105, stuck := false})
  | none => mine h ({· with stuck := true, roam := none, plan := w.now+35})

/-- The hero walks straight to a place and stands on the ground all the way. -/
def straight (w : World) (h : Nat) (p : Spot) : Bool := Id.run do
  let m := w.heroes[h]!
  let d := p.sub m.at_
  let n := (d.size/12).ceil.toUInt64.toNat
  let mut z := m.z
  for k in [1:n+1] do
    match footing g w h z (m.at_.add (d.scale (k.real/n.real))) with
    | some h =>
      if h < z - g.site.step && k < n then return false
      if w.units.zipIdx.any fun (u,i) => u.mode != .dead && g.posts[i]!.foe.stride ≤ 0 && wide u.at_ (m.at_.add (d.scale (k.real/n.real))) < g.posts[i]!.foe.radius + g.site.radius then return false
      z := h
    | none => return false
  return true

def follow (h : Nat) : M Spot := do
  let w ← get
  let m := w.heroes[h]!
  let mut leg := m.leg
  while leg + 1 < m.way.size && (g.site.spotOf m.way[leg]!).far m.at_ < 14 do leg := leg+1
  let mut to := m.way[leg]?.map g.site.spotOf
  for k in [8,5,3,1] do
    if leg + k < m.way.size then
      let p := g.site.spotOf m.way[leg+k]!
      if straight g w h p then
        leg := leg+k
        to := some p
        break
  let deep := (List.range 4).any fun k => (m.way[leg+k]?).any fun c => g.site.cells[c]!.floor < m.z - g.site.step
  mine h ({· with leg, leap := deep})
  return ((to.getD m.at_).sub m.at_).unit

def pull (h t : Nat) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let k := choose g w h t
  if k != m.gun then mine h ({· with gun := k, busy := g.guns[k]!.swap, fresh := true, reload := none}) else
    let x := g.guns[k]!
    if m.pack.ready x k < x.cost && x.cost ≤ m.pack.rounds x k then mine h ({· with busy := x.reload, reload := some (w.now+x.reload), reloads := m.reloads+1}) else
    let to := (place g w t).1
    let d := to.sub m.at_
    let near := match x.strike.reach with | .touch n => decide (d.size < n + radiusOf g t - 6) | _ => true
    if near then
      if 0.97 < m.face.dot d.unit && !between g w (friends g w h) m.at_ to then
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
  let hits : M Nat := do let n ← damage s.times s.sides; return if deals == 1 then n else scaled n deals
  match s.reach with
  | .touch n => shoot g src aim (← hits) n (some gun) s.inflicts
  | .line spread => for _ in [0:s.count] do
      let e ← error
      shoot g src (turned aim (if steady then 0 else spread*e)) (← hits) g.range (some gun) s.inflicts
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
    if m.target.any fun t => between g w (friends g w h) m.at_ (place g w t).1 then return
    mine h fun m => {m with pack := m.pack.spend x m.gun}
    mine h fun m => {m with loud := m.loud || !x.quiet, noise := if x.quiet then m.noise else w.now+1, fired := m.fired.modify m.gun (· + x.strike.count)}
    let steady := x.steady && m.fresh
    release g h p x.strike m.gun (dealing m x.marks) steady
    mine h ({· with fresh := false})

/-- The powers come back, and the computer player uses one of them in its moment. -/
def castTick (h : Nat) (p : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  if m.pack.powers.isEmpty then return
  let stock := m.stock.mapIdx fun k (n,next) => let x := m.pack.powers[k]!; if n < x.uses && next ≤ w.now then (n+1,w.now+x.cool) else (n,next)
  mine h ({· with stock})
  if !p.casts || w.now%4 != 0 || m.reload.isSome then return
  let fresh (i : Nat) : Bool := 0 < m.last[i]! && w.now ≤ m.last[i]! + 8
  let eyes := ((List.range (bodies g)).filter fun i => i != lead g + h && fresh i && living g w i).length
  for (x,k) in m.pack.powers.zipIdx do
    if 0 < stock[k]!.1 && (x.busy = 0 || (m.busy = 0 && m.shots.isEmpty)) then
      -- An attack needs a target in its reach, and a blast needs room for the hero and its friends.
      let fits : Bool := x.acts.all fun act => match act with
        | .cast s => (m.target.any fun t =>
          let q := (place g w t).1
          let d := q.far m.at_
          let far := match s.reach with | .touch n => d < n + radiusOf g t - 6 | _ => true
          fresh t && far && 0.97 < m.face.dot (q.sub m.at_).unit && !between g w (friends g w h) m.at_ q &&
            (s.blast = 0 || (s.blast.real + 30 < d && (friends g w h).all fun k => s.blast.real + 30 < w.heroes[k]!.at_.far q)))
        | .mend _ => decide (m.pack.health < m.pack.most)
        | .patch n _ => m.pack.layers.any fun l => l.name == n && l.points < l.most
        | _ => true
      let now_ : Bool := match x.moment with
        | .near d => m.target.any fun t => fresh t && (place g w t).1.far m.at_ < d
        | .crowd n => n ≤ eyes
        | .weak => m.pack.weak
        | .ball => w.balls.any fun b => b.owner != lead g + h && b.born + p.react ≤ w.now && [3,6,9,12].any fun n => wide (b.at_.add (b.v.scale n)) m.at_ < g.site.radius + 24
      if fits && now_ then
        if (← roll 100) < p.dodge then
          mine h fun m => {m with stock := m.stock.modify k fun (n,next) => (n-1,if n = x.uses then w.now+x.cool else next), used := m.used.modify k (· + 1), busy := max m.busy x.busy}
          for act in x.acts do
            match act with
            | .gain e n => inflict g (lead g + h) (lead g + h) (some (e,n))
            | .mend n => mine h fun m => {m with pack := {m.pack with health := max m.pack.health (min m.pack.most (m.pack.health+n))}}
            | .patch name n => mine h fun m => {m with pack := {m.pack with layers := m.pack.layers.map fun l => if l.name == name then {l with points := max l.points (min l.most (l.points+n))} else l}}
            | .dash speed n => mine h fun m => {m with rush := (w.now+n,(if m.move.size < 0.1 then m.face else m.move.unit).scale speed)}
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
  let slow := Active.over m.pack.effects (·.speed)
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

def heroTick (h : Nat) (p : Player) : M Unit := do
  if !(← get).heroes[h]!.alive then return
  if Active.held (← get).heroes[h]!.pack.effects then
    mine h ({· with v := ⟨0,0⟩, low := false, hide := 0, reload := none})
    return
  loadTick g h
  if (← get).now < (← get).heroes[h]!.hide then
    -- The hero hears an enemy that comes near, and stands up.
    let w ← get
    let near := (List.range (bodies g)).any fun i => i != lead g + h && living g w i && (place g w i).1.far w.heroes[h]!.at_ < 260 &&
      (if lead g ≤ i then g.rules.versus else w.units[i]!.mode != .sleep && 0 < g.posts[i]!.foe.stride)
    mine h fun m => {m with busy := m.busy-1, crouched := m.crouched+1, hide := if near || (m.reload.isNone && !m.pack.rests) then 0 else m.hide}
    return
  if (← get).heroes[h]!.low then mine h ({· with low := false})
  -- Eyes. The hero looks around every fourth tick.
  if (← get).now%4 = 0 then
    let w ← get
    let m := w.heroes[h]!
    let eye := m.z + toFloat g.site.body.eye
    let mut first := m.first
    let mut last := m.last
    let rivals := (rivals g w h).map (lead g + ·)
    for i in [0:w.units.size] do
      let u := w.units[i]!
      if u.mode != .dead && 0 < g.posts[i]!.foe.stride && u.at_.far m.at_ < g.view && look g w m.at_ eye i then
        if last[i]! + 35 < w.now || last[i]! = 0 then first := first.set! i w.now
        last := last.set! i w.now
    for i in rivals do
      if look g w m.at_ eye i then
        if last[i]! + 35 < w.now || last[i]! = 0 then first := first.set! i w.now
        last := last.set! i w.now
    let armed := g.guns.zipIdx.any fun (x,k) => m.pack.guns[k]! && (x.ammo.isSome || x.magazine.isSome) && x.cost ≤ m.pack.rounds x k
    let mut best : Option (Float × Nat) := none
    for (u,i) in w.units.zipIdx do
      if u.mode != .dead && last[i]! = w.now && first[i]! + p.react ≤ w.now then
        let d := u.at_.far m.at_ + if m.target == some i then -200 else 0
        if (armed || d < 260) && best.all (d < ·.1) then best := some (d,i)
    for i in rivals do
      if last[i]! = w.now && first[i]! + p.react ≤ w.now then
        let d := (place g w i).1.far m.at_ + if m.target == some i then -200 else 0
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
    -- The end of a burst costs the pause of the gun.
    mine h fun m => if target != m.target && !m.fresh then {m with target, fresh := true, busy := m.busy + g.guns[m.gun]!.cool} else {m with target}
    match target with
    | some t =>
      let w ← get
      let move ← dodge g h p w t g.guns[choose g w h t]!
      mine h fun m => {m with move, plan := min m.plan (w.now+8), leap := false}
    | none =>
      let w ← get
      if w.heroes[h]!.plan ≤ w.now then plan g h p
      let move ← follow g h
      -- A hero whose layers come back waits for them on a safe floor.
      let rest := p.rests && m.pack.rests && (m.hurtAt = 0 || m.hurtAt + 35 ≤ w.now) && (g.site.roomAt m.at_).all fun r => g.site.rooms[r]!.hurts = 0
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
  let w ← get
  let m := w.heroes[h]!
  let want := match m.target with | some t => ((place g w t).1.sub m.at_).unit | none => if m.move.size < 0.1 then m.face else m.move
  let turn := Float.atan2 (m.face.cross want) (m.face.dot want)
  mine h ({· with fought := m.fought + if m.target.isSome then 1 else 0, face := (turned m.face (max (-p.turn) (min p.turn turn))).unit, busy := m.busy-1})
  fire g h p
  castTick g h p
  let w ← get
  let m := w.heroes[h]!
  if let some t := m.target then
    if m.busy = 0 then pull g h t
  duck g h p
  walk g h m.move

end Gamelib.Sectors.Fight.Internal
