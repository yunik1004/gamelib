import Gamelib.Core.Decimal
import Gamelib.Space.Sectors.Fight.Bodies

/-! What several teams play for in `Sectors.Fight`: zones, a load on a path, flags, a ring that gets smaller, and the help for a hero on the floor. -/

namespace Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice)
variable (g : Game)

/-- The numbers below `n` for which `ok` holds, before the list `l`. -/
@[specialize] def picks (ok : Nat → Bool) : Nat → List Nat → List Nat
  | 0,l => l
  | n+1,l => picks ok n (if ok n then n :: l else l)
/-- The living heroes that stand on their feet. -/
def standing (w : World) : List Nat := (List.range g.players.size).filter fun k => let m := w.heroes[k]!; m.alive && !m.down && m.fell.isNone
/-- The friends of a hero, without the hero. -/
def mates (h : Nat) : List Nat := picks (fun k => k != h && g.rules.mates h k) g.players.size []
def teams : Nat := (List.range g.players.size).foldl (fun n h => max n (g.rules.teamOf h)) 0

/-- The hero has friends and plays with them. -/
def teamed (h : Nat) : Bool := g.rules.versus && g.rules.teamOf h != 0 && (g.players[h]?.any (·.plans))

/-! ## The plane -/

/-- The place of the plane. -/
def planeAt (f : Flight) (w : World) : Spot := w.plane.1.add (w.plane.2.scale (f.speed*w.now.real))
/-- A hero in the plane waits for its tick. A hero under its parachute flies to its place and comes down there. -/
def glideTick (h : Nat) : M Unit := do
  let some f := g.rules.flight | return
  let w ← get
  let m := w.heroes[h]!
  if m.aboard != 0 then
    let at_ := planeAt f w
    mine h ({· with at_, z := f.height, aboard := if m.aboard ≤ w.now+1 then 0 else m.aboard})
  else if let some (to,z) := m.chute then
    let d := to.sub m.at_
    let left := d.size/max 1e-6 f.glide
    let down := if left ≤ 1 then f.sink else min f.sink ((m.z-z)/left)
    let at_ := if d.size ≤ f.glide then to else m.at_.add (d.unit.scale f.glide)
    if m.z-down ≤ z && d.size ≤ f.glide then mine h ({· with at_, z, chute := none, landed := w.now, plan := 0, vz := 0, v := ⟨0,0⟩})
    else mine h ({· with at_, z := m.z-down, face := if d.size < 1 then m.face else d.unit})

/-! ## Life and death -/

/-- A hero stands up at a place with a pack. -/
def rise (h : Nat) (p : Spot) (pack : Pack) (start : Nat) (high : Option Float := none) : M Unit := do
  forget (lead g + h)
  let none_ := Array.replicate (bodies g) 0
  modify fun w => {w with heroes := w.heroes.modify h fun m => {m with
    at_ := p, z := floorAt g p high, vz := 0, hop := false, level := none, v := ⟨0,0⟩, pack, alive := true, gun := pack.first, busy := 0, fresh := true, loud := false, noise := 0
    way := #[], leg := 0, plan := 0, stall := 0, move := ⟨0,0⟩, leap := false, roam := none, stuck := false, first := none_, last := none_, got := [], born := w.now, start
    hurtAt := 0, reload := none, using_ := none, stock := pack.powers.map fun x => (if x.charge.isSome then 0 else x.uses,0), hide := 0, low := false, rush := (0,⟨0,0⟩), down := false, downer := none, help := 0, heat := 0, rope := none, under := false, spent := 0, round_ := none, waited := 0}}

/-- The nearest dead friend within a distance. -/
def corpse (w : World) (h : Nat) (radius : Float) : Option Nat := ((mates g h).foldl (init := none) fun (b : Option (Float × Nat)) k =>
  let m := w.heroes[k]!
  let d := m.at_.far w.heroes[h]!.at_
  if !m.alive && m.fell.isNone && d < radius && b.all (d < ·.1) then some (d,k) else b).map (·.2)

/-- The nearest friend on the floor. -/
def fainted (w : World) (h : Nat) (radius : Float := 1e18) : Option Nat := if g.rules.down.isNone then none else ((mates g h).foldl (init := none) fun (b : Option (Float × Nat)) k =>
  let m := w.heroes[k]!
  let d := m.at_.far w.heroes[h]!.at_
  if m.alive && m.down && d < radius && b.all (d < ·.1) then some (d,k) else b).map (·.2)

/-- The heroes on the floor lose their last health, and friends help them up. -/
def helpTick : M Unit := do
  if let some d := g.rules.down then
    for h in [0:g.players.size] do
      let w ← get
      let m := w.heroes[h]!
      if m.alive && m.down && m.fell.isNone then
        let helper := (mates g h).find? fun k => let q := w.heroes[k]!; q.alive && !q.down && q.fell.isNone && q.shots.isEmpty && q.at_.far m.at_ < 48 && (q.z-m.z).abs ≤ g.site.step
        match helper with
        | some k =>
          if d.help ≤ m.help+1 then
            mine h fun m => {m with down := false, downer := none, help := 0, pack := {m.pack with health := max 1 d.back}, plan := 0}
            mine k fun m => {m with helped := m.helped+1, plan := 0}
          else mine h ({· with help := m.help+1})
        | none =>
          let health := if w.now%(max 1 d.bleeds) = 0 then m.pack.health-1 else m.pack.health
          mine h fun m => {m with help := 0, pack := {m.pack with health}, fell := if health = 0 then some (lead g + h) else none}

/-- A hero at a place of a call brings its dead friends back. -/
def callTick : M Unit := do
  let (places,time) := g.rules.calls
  if places.isEmpty then return
  for h in standing g (← get) do
    let w ← get
    let m := w.heroes[h]!
    let spot := (List.range places.size).find? fun i => !w.called[i]! && places[i]!.far m.at_ < 48
    let dead := (mates g h).filter fun k => !w.heroes[k]!.alive && w.heroes[k]!.fell.isNone
    match spot with
    | some i => if dead.isEmpty then mine h ({· with calls := 0}) else
      if m.calls+1 < time then mine h ({· with calls := m.calls+1}) else
        set {w with called := w.called.set! i true}
        mine h ({· with calls := 0, plan := 0})
        for k in dead do rise g k m.at_ (g.rules.packOf k) w.heroes[k]!.start (some m.z)
    | none => if 0 < m.calls then mine h ({· with calls := 0})

/-! ## Zones, a load and flags -/

/-- The point of a path at a distance from its start. -/
def along (path : Array Spot) (d : Float) : Spot := Id.run do
  let mut left := d
  for i in [1:path.size] do
    let (a,b) := (path[i-1]!,path[i]!)
    let n := a.far b
    if left ≤ n then return a.add ((b.sub a).scale (left/max 1e-9 n))
    left := left-n
  return path.back?.getD ⟨0,0⟩
def length (path : Array Spot) : Float := ((List.range (path.size-1)).map fun i => path[i]!.far path[i+1]!).foldl (·+·) 0

/-- The number of heroes of each team in a circle. On a deck, a hero under the deck does not count, and one in a jump over it does. -/
def crowds (w : World) (p : Spot) (reach : Float) (high : Option Float := none) : Array Nat := (standing g w).foldl (init := Array.replicate (teams g + 1) 0) fun l h =>
  if w.heroes[h]!.at_.far p < reach && high.all (fun z => let d := w.heroes[h]!.z-z; -g.site.step ≤ d && d < 2*g.site.size) then l.modify (g.rules.teamOf h) (·+1) else l

/-- One tick of a zone. Only a team for which `may` holds can take it. The second result is true if the zone has a new owner. -/
def Hold.next (s : Hold) (z : Zone) (l : Array Nat) (may : Nat → Bool := fun _ => true) : Hold × Bool :=
  match (List.range l.size).filter fun t => t != 0 && 0 < l[t]! with
  | [] => ({s with done := s.done-1},false)
  | [t] =>
    let n := min l[t]! (max 1 z.most)
    if s.owner = t || !may t then ({s with done := s.done-n},false)
    else if s.by_ != t && 0 < s.done then ({s with done := s.done-n},false)
    else if z.take ≤ s.done+n then ({owner := t, by_ := 0, done := 0},true)
    else ({s with by_ := t, done := s.done+n},false)
  | _ => (s,false)

def wins (t : Nat) : M Unit := modify fun w => if w.over.isSome then w else {w with over := some .won, victor := t}

/-- The start of a flag. -/
def Flag.home (p : Spot) : Flag := {at_ := p}

def goalTick : M Unit := do
  let some goal := g.rules.goal | return
  let w ← get
  match goal with
  | .control zones need =>
    let crowd := zones.map fun z => crowds g w z.at_ z.reach z.high
    let holds := w.holds.mapIdx fun i s => (Hold.next s zones[i]! crowd[i]!).1
    let points := holds.foldl (fun (l : Array Nat) s => if s.owner = 0 then l else l.modify s.owner (min need <| ·+1)) w.points
    set {w with holds, points}
    for t in [1:points.size] do
      let fought := (List.range zones.size).any fun i => holds[i]!.owner = t && (List.range crowd[i]!.size).any fun q => q != t && 0 < crowd[i]![q]!
      if need ≤ points[t]! && !fought then wins t
  | .assault zones _ bonus =>
    if h : w.stage < zones.size then
      let z := zones[w.stage]
      let l := crowds g w z.at_ z.reach z.high
      let (s,new) := Hold.next w.holds[w.stage]! z l (· = 1)
      let stage := if new then w.stage+1 else w.stage
      set {w with holds := w.holds.set! w.stage s, stage, points := w.points.set! 1 stage, ends := if new then w.ends+bonus else w.ends,
                   steps := if new then w.steps.push w.now else w.steps, near := if new then 0 else max w.near s.done}
      if new then modify fun w => {w with heroes := w.heroes.map ({· with plan := 0})}
      if stage = zones.size then wins 1 else if !new && w.ends ≤ w.now && l[1]?.getD 0 = 0 then wins 2
  | .escort path reach speed back most gates _ bonus =>
    let l := crowds g w (along path w.load) reach
    let (a,d) := (l[1]?.getD 0,l[2]?.getD 0)
    let gate := gates.foldl (fun n x => if x ≤ w.load then max n x else n) 0
    let load := if 0 < a && d = 0 then w.load + speed*(1+(min a (max 1 most)-1).real/2) else if a = 0 && 0 < d then max gate (w.load-back) else w.load
    let stage := (gates.filter (· ≤ load)).length
    set {w with load, stage, points := w.points.set! 1 (max w.points[1]! load.floor.toUInt64.toNat), ends := w.ends + (stage-w.stage)*bonus}
    if length path ≤ load then wins 1 else if w.ends ≤ w.now && a = 0 then wins 2
  | .flags bases need home =>
    for i in [0:bases.size] do
      let w ← get
      let (team,base) := bases[i]!
      let f := w.flags[i]!
      let put (f : Flag) : M Unit := modify fun w => {w with flags := w.flags.set! i f}
      match f.carrier with
      | some h =>
        let m := w.heroes[h]!
        if !m.alive || m.down || m.fell.isSome then put {at_ := m.at_, lies := some w.now} else
          let own := g.rules.teamOf h
          let k := (List.range bases.size).find? fun k => bases[k]!.1 = own
          if k.any fun k => bases[k]!.2.far m.at_ < 48 && w.flags[k]!.carrier.isNone && w.flags[k]!.lies.isNone then
            put (.home base)
            mine h ({· with plan := 0})
            modify fun w => {w with points := w.points.modify own (·+1)}
            if need ≤ (← get).points[own]! then wins own
          else put {f with at_ := m.at_}
      | none =>
        let near := (standing g w).filter fun h => w.heroes[h]!.at_.far f.at_ < 40
        if f.lies.any fun n => n+home ≤ w.now || near.any fun h => g.rules.teamOf h = team then put (.home base)
        else if let some h := near.find? fun h => g.rules.teamOf h != team && !w.flags.any (·.carrier == some h) then
          put {at_ := w.heroes[h]!.at_, carrier := some h}
          mine h ({· with plan := 0})

/-! ## The ring -/

/-- A point in a circle by chance. All directions are as likely, and so are all parts of the area. -/
def inside (p : Spot) (radius : Float) : M Spot := do
  let a := (← roll 3600).real*3.14159265/1800
  let r := radius*(((← roll 1000).real/1000).sqrt)
  return p.add ⟨r*a.cos,r*a.sin⟩
/-- A place in a circle on which a hero can stand, with its height on a level with decks. -/
def ground (p : Spot) (radius : Float) : M (Spot × Option Float) := do
  for _ in [0:12] do
    let q ← inside p radius
    if let some c := g.site.stand q then
      let q := g.site.spotOf c
      if q.far p ≤ max radius 48 then
        if !g.site.layered then return (q,none)
        let all := (List.range (g.site.cells.size/max 1 g.site.flat)).filter fun l => g.site.cells[c%g.site.flat+l*g.site.flat]!.room < g.site.rooms.size
        let l := all.getD (← roll all.length) 0
        return (q,some g.site.cells[c%g.site.flat+l*g.site.flat]!.floor)
  return (p,none)

def aimRing (k : Nat) : M Unit := do
  if let some x := g.rules.rings[k]? then
    let c := (← get).circle
    let (to,_) ← ground g c.at_ (max 0 (c.radius-x.radius))
    modify fun w => {w with circle := {c with from_ := c.at_, old := c.radius, to, size := x.radius, begins := w.now, step := k}}

/-- The hero stands outside of the ring. -/
def storm (w : World) (p : Spot) : Bool := !g.rules.rings.isEmpty && w.circle.radius < p.far w.circle.at_

def ringTick : M Unit := do
  if g.rules.rings.isEmpty then return
  let w ← get
  let c := w.circle
  let k := min c.step (g.rules.rings.size-1)
  let x := g.rules.rings[k]!
  if c.step < g.rules.rings.size then
    let t := w.now-c.begins
    if x.wait + x.move ≤ t then
      modify fun w => {w with circle := {c with at_ := c.to, radius := c.size, step := c.step+1}}
      aimRing g (c.step+1)
    else if x.wait < t then
      let s := (t-x.wait).real/(max 1 x.move).real
      set {w with circle := {c with at_ := c.from_.add ((c.to.sub c.from_).scale s), radius := c.old+(c.size-c.old)*s}}
  if w.now%(max 1 x.every) = 0 then
    for h in [0:g.players.size] do
      let w ← get
      if w.heroes[h]!.alive && w.heroes[h]!.aboard = 0 && w.heroes[h]!.chute.isNone && storm g w w.heroes[h]!.at_ then hurtHero g h x.hurts (lead g + h) true

/-! ## Where a computer player wants to be -/

/-- The place that a hero defends or takes, and the distance from it that still counts. -/
def duty (w : World) (h : Nat) : Option (Spot × Float) := do
  let goal ← g.rules.goal
  let team := g.rules.teamOf h
  match goal with
  | .control zones _ =>
    let m := w.heroes[h]!
    -- The next zone that its team does not hold. A team that holds all of them spreads over them.
    let open_ := (List.range zones.size).filter fun i => w.holds[i]!.owner != team || 0 < w.holds[i]!.done
    let i ← match open_ with
      | [] => if zones.isEmpty then none else some (h%zones.size)
      | l => (l.foldl (fun (b : Option (Float × Nat)) i => let d := zones[i]!.at_.far m.at_; if b.all (d < ·.1) then some (d,i) else b) none).map (·.2)
    return (zones[i]!.at_,zones[i]!.reach)
  | .assault zones .. => (zones[w.stage]?).map fun z => (z.at_,z.reach)
  | .escort path reach .. => return (along path w.load,reach)
  | .flags bases .. =>
    let mine_ ← (List.range bases.size).find? fun i => bases[i]!.1 = team
    let other ← (List.range bases.size).find? fun i => bases[i]!.1 != team
    let (f,q) := (w.flags[mine_]!,w.flags[other]!)
    let n := ((List.range h).filter (g.rules.teamOf · = team)).length
    if q.carrier == some h then return (bases[mine_]!.2,0)
    -- One of three stays at the own flag. The others fetch the other one, guard the friend with it, or hunt the thief.
    if n%3 = 2 || (f.carrier.isSome && n%2 = 0) || (f.lies.isSome && q.carrier.isSome) then return (f.at_,if f.lies.isSome then 0 else 160)
    return (q.at_,if q.carrier.isSome then 200 else 0)

/-- The height of the zone at a place. -/
def dutyHigh (_ : World) (p : Spot) : Option Float := match g.rules.goal with
  | some (.control z _) | some (.assault z _ _) => (z.find? (·.at_.far p < 1)).bind (·.high)
  | _ => none

/-- The hero has something in its hands that it brings home, or it must leave the storm, and does not stop for a fight. -/
def hurries (w : World) (h : Nat) : Bool := w.flags.any (·.carrier == some h) || storm g w w.heroes[h]!.at_

/-- The friend that a healer follows: the one with the least health in view, or the nearest one. Healers do not follow each other. -/
def mends (g : Game) (p : Pack) : Bool := (List.range g.guns.size).any fun k => g.guns[k]!.strike.mends && (p.guns[k]?).getD false
def patient (w : World) (h : Nat) : Option Nat := if !mends g w.heroes[h]!.pack then none else
  ((mates g h).foldl (init := none) fun (b : Option (Float × Nat)) k =>
    let m := w.heroes[k]!
    let d := m.at_.far w.heroes[h]!.at_ + if 10*m.pack.health < 7*m.pack.most then -600 else 0
    if m.alive && !m.down && !mends g m.pack && b.all (d < ·.1) then some (d,k) else b).map (·.2)

def ideal (x : Gun) : Float := if let some d := x.apart then d else if x.strike.mends then (match x.strike.reach with | .touch n => n*0.6 | _ => 350) else match x.strike.reach with | .touch _ => 30 | .line _ => if 1 < x.strike.count then 220 else 350 | _ => 420
/-- The height that a hero gains with all of its jumps. -/
def climbOf (p : Pack) : Float := match g.air with | some a => max 0 (a.rise*p.jumps.real-4) | none => 0
/-- The height of the thing under a hero, or of the thing that the hero can build now to get onto a ledge. -/
def boost (w : World) (h : Nat) : Float :=
  if w.crates.isEmpty then 0 else match crate? g w h with
  | some i => g.posts[i]!.foe.height
  | none =>
    let m := w.heroes[h]!
    ((List.range m.pack.powers.size).findSome? fun k =>
      let x := m.pack.powers[k]!
      if !(x.moment matches .ledge) || (m.stock[k]?.getD (0,0)).1 = 0 || x.charge.any (m.energy < ·) then none else
      x.acts.findSome? fun | .build kin .. => (g.posts.find? fun q => q.reserve && q.foe.carries && q.foe.kin == kin).map (·.foe.height) | _ => none).getD 0
/-- The hero stands on the ground before a ledge on its way that it reaches only from a thing of its own. -/
def ledge (w : World) (h : Nat) : Bool :=
  let m := w.heroes[h]!
  let more := boost g w h
  let own := climbOf g m.pack
  0 < more && m.vz == 0 && (crate? g w h).isNone && ((List.range 3).any fun k => (m.way[m.leg+k]?).any fun c =>
    let floor := g.site.cells[c]!.floor - m.z
    own < floor && floor ≤ own+more && (g.site.spotOf c).far m.at_ < 100) &&
    (feel g w m.at_ g.site.radius m.z g.site.size).any fun (_,roof,_) => m.z + more + g.site.size ≤ roof
/-- The hero can shoot far, and a friend is nearer to the goal. Then the hero goes to an upper floor from which it sees the goal. The nearest one counts. -/
def perch (w : World) (h : Nat) (p : Spot) : Option (Spot × Float × Array Nat) := do
  guard (tall g && !g.site.decks.isEmpty && teamed g h)
  let m := w.heroes[h]!
  guard ((List.range g.guns.size).any fun k => (m.pack.guns[k]?).getD false && 450 ≤ ideal g.guns[k]! && !g.guns[k]!.strike.mends)
  -- The first team of an escort or an assault needs all heroes at the goal.
  guard (!(g.rules.goal matches some (.escort ..) | some (.assault ..)) || g.rules.teamOf h != 1)
  guard ((mates g h).any fun k => let q := w.heroes[k]!; q.alive && !q.down && q.at_.far p < m.at_.far p)
  let s := g.site
  let c ← s.stand m.at_ (some m.z)
  -- A bridge over the goal hides its middle, so the sides count too.
  let sides : List Spot := [⟨1,0⟩,⟨0,1⟩,⟨-1,0⟩,⟨0,-1⟩]
  let near := s.decks.toList.filterMap fun d =>
    let q : Spot := ⟨max (d.least.x+s.radius) (min (d.most.x-s.radius) p.x),max (d.least.y+s.radius) (min (d.most.y-s.radius) p.y)⟩
    -- A small plate is only a step to a greater one.
    if min (d.most.x-d.least.x) (d.most.y-d.least.y) < 4*s.radius || 900 < q.far p || !(p :: sides.map fun e => p.add (e.scale 130)).any (fun a => s.free q (d.floor+g.muzzle) a (floorAt g p+g.muzzle) true) then none else some (q.far m.at_,q,d.floor)
  let ways := (near.mergeSort fun a b => a.1 ≤ b.1).take 2
  ways.findSome? fun (_,q,z) => do
    let k ← s.stand q (some z)
    guard ((s.cells[k]!.floor-z).abs < 1)
    let (_,way) ← s.route c k m.pack.held (climb := climbOf g m.pack + boost g w h) (most := 2*s.bound c k+200)
    return (s.spotOf k,z,way)

/-- The living other heroes for whom `ok` holds. -/
def others (w : World) (h : Nat) (ok : Nat → Bool := fun _ => true) : List Nat := picks (fun k => k != h && ok k && (let m := w.heroes[k]!; m.alive && m.aboard = 0)) g.players.size []
def friends (w : World) (h : Nat) : List Nat := if g.rules.versus && g.rules.teams.isEmpty then [] else others g w h (g.rules.mates h ·)
def rivals (w : World) (h : Nat) : List Nat := if !g.rules.versus then [] else if g.rules.teams.isEmpty then others g w h else others g w h (!g.rules.mates h ·)
/-- The team of the hero holds the place that it needs, or defends it. -/
def holding (w : World) (h : Nat) (p : Spot) : Bool :=
  let team := g.rules.teamOf h
  match g.rules.goal with
  | some (.control zones _) => (List.range zones.size).any fun i => zones[i]!.at_.far p < 1 && w.holds[i]!.owner = team
  | some (.assault ..) => team = 2
  | _ => false

/-- The hero waits for friends on its way to a place at which no friend is and more rivals stand than it has friends beside it. It does not wait if no friend can come soon, or if the rivals are about to win. -/
def gathers (w : World) (h : Nat) : Bool :=
  teamed g h && g.players[h]!.groups && !hurries g w h && (let m := w.heroes[h]!
  let team := g.rules.teamOf h
  m.waited < 280 && (duty g w h).any fun (p,r) => 0 < r && !holding g w h p &&
    (let d := p.far m.at_
    500 < d && d < 1500 &&
    (let mates := mates g h
    let friends := mates.filter fun k => let q := w.heroes[k]!; q.alive && !q.down
    let there := friends.countP fun k => w.heroes[k]!.at_.far p < 500
    let near := 1 + friends.countP fun k => 500 ≤ w.heroes[k]!.at_.far p && w.heroes[k]!.at_.far m.at_ < 350
    let foes := (rivals g w h).countP fun k => w.heroes[k]!.at_.far p < 600 && (h :: friends).any fun f => let n := w.heroes[f]!.last[lead g + k]!; 0 < n && w.now ≤ n+210
    let ends := match g.rules.goal with
      | some (.control _ need) => (List.range w.points.size).any fun t => t != 0 && t != team && 5*need < 6*w.points[t]!
      | some (.assault ..) | some (.escort ..) => team = 1 && w.ends < w.now+700
      | _ => false
    let soon := mates.any fun k => let q := w.heroes[k]!
      if q.alive then !q.down && 350 ≤ q.at_.far m.at_ && d < q.at_.far p && q.at_.far p < d+1200
      else g.rules.back.any fun n => (q.falls.head?.map (·.tick)).getD 0 + n < w.now+140
    there = 0 && near < foes && !ends && soon)))

/-- A place at a post at which few ways into the post see the hero, although it sees the post. -/
def lair (h : Nat) (p : Spot) (r : Float) (high : Option Float) : M (Spot × Option Float) := do
  let w ← get
  let s := g.site
  let mut best := ((1000 : Nat),← ground g p r)
  for _ in [0:6] do
    let (q,z) ← ground g p r
    let foot := floorAt g q (high.orElse fun _ => z)
    let seen := (List.range 12).countP fun i =>
      let a := 6.2832*i.toFloat/12
      let e := p.add ⟨(r+420)*a.cos,(r+420)*a.sin⟩
      (s.roomAt e).any fun k => s.sees e (s.rooms[k]!.floor+toFloat s.body.eye) q foot (foot+s.size) (shut s w)
    let taken := (mates g h).any fun k => w.heroes[k]!.alive && w.heroes[k]!.at_.far q < 80
    let score := seen + if s.sees q (foot+toFloat s.body.eye) p (floorAt g p high) (floorAt g p high+s.size) (shut s w) then 0 else 20
    let score := if taken then score+4 else score
    if score < best.1 then best := (score,(q,z))
  return best.2

/-- The next goal of a hero that comes before items, and one that comes after them. A place in a ring or a zone stays the same until the hero is there. -/
def mission (h : Nat) : M (Option (Spot × Option Float) × Option (Spot × Option Float)) := do
  let w ← get
  let m := w.heroes[h]!
  let c := w.circle
  let at_ (k : Nat) : Spot × Option Float := (w.heroes[k]!.at_,if tall g then some w.heroes[k]!.z else none)
  let keep (p : Spot) (r : Float) (high : Option Float := none) : M (Spot × Option Float) := do
    match m.roam.filter fun q => q.far p ≤ max r 48 && 40 < q.far m.at_ with
    | some q => return (q,m.level)
    | none =>
      let (q,z) ← if teamed g h && g.players[h]!.lurks && holding g w h p then lair g h p r high else ground g p r
      let z := high.orElse fun _ => z
      mine h ({· with roam := some q, level := z})
      return (q,z)
  -- The way to the next circle takes this time with some reserve.
  let late := !g.rules.rings.isEmpty && c.step < g.rules.rings.size && (let x := g.rules.rings[c.step]!; let left := c.begins+x.wait+x.move-w.now
    let far := m.at_.far c.to - c.size; 0 < far && left.real < (g.players[h]?.elim 400 (·.care)).real+far/4)
  if storm g w m.at_ || late then do
    -- The nearest part of the next circle.
    let v := m.at_.sub c.to
    let p := if v.size < c.size*0.8 then m.at_ else c.to.add (v.unit.scale (c.size*0.8))
    return (some (← keep p (min 250 (c.size*0.15))),none)
  if let some k := fainted g w h 1500 then return (some (at_ k),none)
  if w.flags.any (·.carrier == some h) then return ((duty g w h).map fun x => (x.1,none),none)
  if let some k := patient g w h then if 120 < w.heroes[k]!.at_.far m.at_ then return (none,some (at_ k))
  if let some (p,r) := duty g w h then
    if 0 < r then if let some (q,z,_) := perch g w h p then
      mine h ({· with roam := some q, level := some z})
      return (none,some (q,some z))
    return (none,some (← if r = 0 then pure (p,none) else keep p (r*0.8) (dutyHigh g w p)))
  let friends := (mates g h).filter fun k => w.heroes[k]!.alive
  if (mates g h).any fun k => !w.heroes[k]!.alive then
    let l := (List.range g.rules.calls.1.size).filter fun i => !w.called[i]! && !storm g w g.rules.calls.1[i]!
    let near := l.foldl (fun (b : Option Spot) i => let p := g.rules.calls.1[i]!; if b.all (p.far m.at_ < ·.far m.at_) then some p else b) none
    if let some p := near then return (none,some (p,none))
  -- A squad stays together.
  if let some k := friends.head? then if g.rules.goal.isNone && k < h && 300 < w.heroes[k]!.at_.far m.at_ then return (some (at_ k),none)
  return (none,none)

end Gamelib.Sectors.Fight.Internal
