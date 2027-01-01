import Gamelib.Core.Decimal
import Gamelib.Core.Spawn
import Gamelib.Space.Sectors.Fight.Heroes

/-! Play a level of `Sectors` with one or more heroes against many enemies or against each other, tick by tick. The caller gives the guns, the enemies, the items, the powers,
the effects and the rules of the damage. A computer player with a given skill walks the planned way, fights what it sees and collects items. The result is a measure of the danger of a level and not a proof.

Without `Stage.air`, a move happens in the plane, a body stands on the highest floor that it touches, and aim has no error in the height. With it, bodies jump, fall and get pushed, and shots have a height.
`Stage.roads` lets heroes drive, and `Rules.flight` brings them with a plane.

Heroes swim and dive in rooms with deep water, climb the ropes of the level, drive wagons and boats, shoot from a thing with a `turret`, and set traps with `Foe.trips`.
Friends with `Player.plans` shoot at one rival together, know what the others see, go up to a place with a view if they have a long gun, wait for friends before a place with more rivals, send one of
three around, and set traps on ways that the rivals see late. `Player.groups`, `Player.rounds` and `Player.lurks` turn the last three off, so you can measure them. `Player.strides`
lets a hero with a far goal go on past a far rival.

Limits: a lift takes the hero up after a wait. The computer player knows the map, does not walk through living bodies and stops at edges that its way does not go down. It takes cover behind walls with
few places in view and does not shut doors as a shield. Friends do not talk. A driver with a turret aims like a hero on foot. A current has one direction and speed in each room. It moves
swimmers and boats, but no items or balls. A hero stands on a thing with `Foe.carries` that does not move. -/

namespace Gamelib.Sectors.Fight
open Gamelib.Lab (Dice)

namespace Internal
variable (g : Game)

/-- One of the first units, `k` in all, hunts and stands at this door. This loop runs for each door on each tick, so it makes no object. -/
private def knocks (w : World) (e : Site.Edge) : Nat → Bool
  | 0 => false
  | k+1 => (let u := w.units[k]!; u.mode == .chase && e.far u.at_ < g.posts[k]!.foe.radius + 14) || knocks w e k

def doorTick : M Unit := do
  let w ← get
  let s := g.site
  let mut opens := w.opens
  let mut shuts := w.shuts
  for k in s.gates do
    let e := s.edges[k]!
    let i := e.room
    let hand (_ : Unit) := w.heroes.any fun m => m.alive && m.target.isNone && e.far m.at_ < 44 && s.rooms[i]!.needs.all m.pack.held.contains
    let foe (_ : Unit) := s.rooms[i]!.needs.isEmpty && knocks g w e w.units.size
    let open_ := opens[i]! ≤ w.now && w.now < shuts[i]!
    if open_ then
      if foe () || w.heroes.any fun m => m.alive && e.far m.at_ < 34 then shuts := shuts.set! i (max shuts[i]! (w.now+g.doors.2))
    else if shuts[i]! ≤ w.now && (hand () || foe ()) then
      opens := opens.set! i (w.now+g.doors.1)
      shuts := shuts.set! i (w.now+g.doors.1+g.doors.2)
  set {w with opens, shuts}

def noiseTick : M Unit := do
  if (← get).now%6 = 0 then
    for h in [0:g.players.size] do
      let w ← get
      let m := w.heroes[h]!
      if m.loud then
        if let some r := g.site.roomAt m.at_ then
          let heard := g.site.hears r (shut g.site w)
          set {w with heroes := w.heroes.set! h {m with loud := false}, units := w.units.zipIdx.map fun ((u,i) : Unit_ × Nat) =>
            if u.mode == Mode.sleep && !g.posts[i]!.deaf && 0 < g.posts[i]!.foe.stride && (g.site.roomAt u.at_).any (heard[·]!) then {u with mode := .chase, clock := 1, target := lead g + h} else u}

/-- A fact that a room, a switch or the way of the stage asks for. All heroes share it. -/
def common (fact : String) : Bool := g.stops.contains fact || g.site.rooms.any (·.needs.contains fact) || g.triggers.any fun t => t.fact == fact || t.needs.contains fact
/-- All heroes learn a fact and make a new plan. -/
def tell (fact : String) : M Unit := modify fun w => {w with heroes := w.heroes.map fun m => if m.pack.held.contains fact then {m with plan := 0} else {m with plan := 0, pack := {m.pack with held := fact :: m.pack.held}}}

/-- The items from number `i` on that nobody has taken and that a hero at a place touches. -/
def inReach (w : World) (here : Spot) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,i => if wide w.loot[i]!.2 here < 36 && !w.taken[i]! then i :: inReach w here n (i+1) else inReach w here n (i+1)

def handTick : M Unit := do
  let turned := g.rules.turns && (← get).now%2 = 1
  for k in [0:g.players.size] do
    let h := if turned then g.players.size-1-k else k
    let w ← get
    if w.heroes[h]!.alive && !w.heroes[h]!.down then
      let here := w.heroes[h]!.at_
      -- The hero does not move here, and most items lie far away.
      for i in inReach w here w.loot.size 0 do
          let w ← get
          let (d,p) := w.loot[i]!
          let m := w.heroes[h]!
          if !(tall g && g.site.size < (floorAt g p d.high - m.z).abs) && !(g.rules.stays d.name && m.got.contains d.name) then
            if let some pack := d.take m.pack then
              let stays := g.rules.stays d.name
              set {w with heroes := w.heroes.set! h {m with pack, plan := 0, got := if stays then d.name :: m.got else m.got}, taken := if stays then w.taken else w.taken.set! i true, gone := if i < w.gone.size then w.gone.set! i w.now else w.gone}
              if 1 < g.players.size then for n in pack.held do if !m.pack.held.contains n && common g n then tell n
  for t in g.triggers do
    let w ← get
    if let some m := w.heroes.find? (fun m => t.needs.all m.pack.held.contains && !m.pack.held.contains t.fact) then
      let yes := if t.slain == [] then w.heroes.any (fun m => m.alive && t.at_.far m.at_ < 48) else !(w.units.zipIdx.any fun (u,i) => u.mode != .dead && t.slain.contains g.posts[i]!.foe.name)
      if yes && !m.pack.held.contains t.fact then tell t.fact
  for h in [0:g.players.size] do
    let w ← get
    let m := w.heroes[h]!
    if m.alive then
      if w.now%g.burn = 0 then
        if let some r := g.site.roomAt m.at_ then
          let n := g.site.rooms[r]!.hurts
          let part := Active.over m.pack.effects (·.floors)
          if 0 < n && 0 < part && m.z ≤ g.site.rooms[r]!.floor then hurtHero g h (if part == 1 then n else scaled n part) (lead g + h)
      let m := (← get).heroes[h]!
      if !g.rules.versus && m.fell.isNone && !m.stuck && g.exit.far m.at_ < 40 && g.stops.all m.pack.held.contains then modify fun w => {w with over := w.over.or (some .won)}

/-- The start for a hero, or nothing while living bodies stand on all of them. -/
def startOf (h : Nat) : M (Option Nat) := do
  let w ← get
  let places := if g.rules.starts.isEmpty then #[g.start] else g.rules.starts
  -- The own starts of the team, as long as they count.
  let own (i : Nat) : Bool := g.rules.homes[i]?.all fun x => x.team = g.rules.teamOf h && x.first ≤ w.stage && w.stage ≤ x.last
  let free (i : Nat) : Bool := own i && (List.range (bodies g)).all fun k => !living g w k || radiusOf g k + g.site.radius ≤ wide (spotAt g w k) places[i]!
  let l := (List.range places.size).filter free
  if g.rules.versus && !g.rules.homes.isEmpty then return l.head? else
  if g.rules.versus then
    let gap (i : Nat) : Float := (rivals g w h).foldl (fun d k => min d (w.heroes[k]!.at_.far places[i]!)) 1e18
    let l := ((l.map fun i => (gap i,i)).mergeSort fun a b => b.1 ≤ a.1).take (max 1 g.rules.far)
    if l.length ≤ 1 then return l.head?.map (·.2) else
    let k ← roll l.length
    return l[k]?.map (·.2)
  else return if l.contains (h%places.size) then some (h%places.size) else l.head?

/-- The dead leave the game, and those whose time has come stand up again. -/
def lifeTick : M Unit := do
  for i in [0:g.posts.size] do
    if (← get).units[i]!.ends.any (· ≤ (← get).now) then modify fun w => {w with units := w.units.modify i ({· with mode := .dead, ends := none, dash := none})}
  for h in [0:g.players.size] do
    let w ← get
    let m := w.heroes[h]!
    if let some src := m.fell then
      let storms := storm g w m.at_
      let own := src = lead g + h && m.downer.isNone
      let by_ := m.downer.orElse fun _ => if src = lead g + h then none else owner g w src
      let helped := !m.down && (mates g h).any fun k => let q := w.heroes[k]!; q.alive && !q.down && q.fell.isNone
      if let some d := if helped then g.rules.down else none then
        mine h fun m => {m with down := true, downer := by_, fell := none, help := 0, target := none, shots := #[], reload := none, using_ := none, hide := 0, low := false, v := ⟨0,0⟩, pack := {m.pack with health := max 1 d.health, layers := m.pack.layers.map ({· with points := 0}), effects := []}}
      else
      mine h ({· with alive := false, down := false, downer := none, fell := none, target := none, shots := #[], falls := {tick := w.now, born := m.born, start := m.start, by_, own} :: m.falls, frags := m.frags - if g.rules.versus && own && !storms then 1 else 0})
      for d in g.rules.spill m.pack do modify fun w => {w with loot := w.loot.push (if tall g then {d with high := some m.z} else d,m.at_), taken := w.taken.push false}
      if g.rules.versus then if let some k := by_.filter (!g.rules.mates h ·) then
        mine k fun m => {m with frags := m.frags+1}
        let w' ← get
        let team := g.rules.teamOf k
        let sum := if team = 0 then w'.heroes[k]!.frags else ((List.range g.players.size).filter (g.rules.teamOf · = team)).foldl (fun n i => n + w'.heroes[i]!.frags) 0
        if g.rules.frags.any fun n => (n : Int) ≤ sum then modify fun w => {w with over := w.over.or (some .won), victor := if w.over.isNone then team else w.victor}
    else if !m.alive then
      if let some n := g.rules.back then
        if (m.falls.head?.map (·.tick)).getD 0 + n ≤ w.now && g.rules.waves.all (fun k => w.now%(max 1 k) < 4) then
          if let some i := ← startOf g h then
            let p := (if g.rules.starts.isEmpty then #[g.start] else g.rules.starts)[i]!
            let fresh := g.rules.packOf h
            let held := fresh.held ++ m.pack.held.filter fun n => common g n && !fresh.held.contains n
            rise g h p {fresh with held} i ((g.rules.homes[i]?).bind (·.high))
  -- Without a friend on its feet, nobody helps the heroes on the floor.
  if g.rules.down.isSome then
    for h in [0:g.players.size] do
      let w ← get
      if w.heroes[h]!.down && w.heroes[h]!.fell.isNone && !((mates g h).any fun k => let q := w.heroes[k]!; q.alive && !q.down) then mine h fun m => {m with fell := some (lead g + h)}
  let w ← get
  if w.over.isNone then
    if !g.rules.versus && w.heroes.all (fun m => m.stuck || !m.alive) && w.heroes.any (·.stuck) then set {w with over := some .stuck}
    else if g.rules.back.isNone then
      let left := (List.range g.players.size).filter fun h => w.heroes[h]!.alive
      match left with
      | [] => set {w with over := some .dead}
      | k :: l => if g.rules.versus && l.all (g.rules.mates k ·) && !((List.range g.players.size).all (g.rules.mates k ·)) then set {w with over := some .won, victor := g.rules.teamOf k}

def returnTick : M Unit := do
  if let some n := g.rules.renew then
    let w ← get
    if w.now%16 = 0 then
      let taken := w.taken.zipIdx.map fun (t,i) => t && !(i < w.gone.size && w.gone[i]! + n ≤ w.now && g.rules.renews w.loot[i]!.1.name)
      set {w with taken}

def tick : M Unit := do
  doorTick g
  -- Teams take turns with the first look, so the numbers of the heroes give no team an advantage.
  let now := (← get).now
  let turned := if g.rules.turns then now%2 = 1 else !g.rules.teams.isEmpty && now/4%2 = 1
  for k in [0:g.players.size] do
    let h := if turned then g.players.size-1-k else k
    heroTick g h g.players[h]!
  noiseTick g
  for i in [0:g.posts.size] do unitTick g i
  flyBalls g
  explode g
  handTick g
  goalTick g
  ringTick g
  helpTick g
  callTick g
  effectTick g
  lifeTick g
  returnTick g
  modify fun w => {w with now := w.now+1}

def start (packs : Array Pack) (dice : Dice) : World :=
  let s := g.site
  let none_ := Array.replicate (bodies g) 0
  let empty (n : Nat) := Array.replicate n 0
  {
    dice, loot := g.loot, taken := .replicate g.loot.size false, gone := empty g.loot.size
    heroes := packs.mapIdx fun h pack =>
      let team := g.rules.teamOf h
      let homes := (List.range g.rules.homes.size).filter fun i => let x := g.rules.homes[i]!; x.team = team && x.first = 0
      let i := if g.rules.starts.isEmpty then 0 else if homes.isEmpty then h%g.rules.starts.size else homes[((List.range h).filter (g.rules.teamOf · = team)).length%homes.length]!
      let p := g.rules.starts[i]?.getD g.start
      {at_ := p, z := floorAt g p ((g.rules.homes[i]?).bind (·.high)), pack, gun := pack.first, start := i, first := none_, last := none_, hurts := none_, wounds := empty s.rooms.size, fired := empty (pack.guns.size+pack.powers.size), hits := empty (pack.guns.size+pack.powers.size), stock := pack.powers.map fun x => (if x.charge.isSome then 0 else x.uses,0), used := empty pack.powers.size}
    units := g.posts.map fun q => {at_ := q.at_, z := floorAt g q.at_, health := q.foe.health, layers := q.foe.layers, target := g.posts.size, mode := if q.reserve then .dead else .sleep}
    crates := (Array.range g.posts.size).filter fun i => g.posts[i]!.foe.carries
    opens := .replicate s.rooms.size 0, shuts := .replicate s.rooms.size 0
    points := empty (teams g + 1), called := .replicate g.rules.calls.1.size false
    holds := match g.rules.goal with | some (.control z _) | some (.assault z _ _) => .replicate z.size {} | _ => #[]
    flags := match g.rules.goal with | some (.flags l _ _) => l.map fun x => .home x.2 | _ => #[]
    ends := match g.rules.goal with | some (.assault _ n _) | some (.escort _ _ _ _ _ _ n _) => n | _ => 0}

/-- The teams land around starts by chance, and the first circle holds the whole level. -/
def land : M Unit := do
  if g.rules.lands && !g.rules.starts.isEmpty then
    -- The plane flies through a point near the middle in any direction.
    let s := g.site
    let size : Spot := ⟨Site.coarse*s.wide.real,Site.coarse*s.high.real⟩
    if g.rules.flight.isSome then
      let a := (← roll 3600).real*3.14159265/1800
      let q ← inside ((⟨s.left,s.low⟩ : Spot).add (size.scale 0.5)) (size.size/8)
      let dir : Spot := ⟨a.cos,a.sin⟩
      modify fun w => {w with plane := (q.add (dir.scale (-0.5*size.size)),dir)}
    let (from_,dir) := (← get).plane
    let near (i : Nat) : Bool := g.rules.flight.all fun f => (dir.cross (g.rules.starts[i]!.sub from_)).abs < 0.8*f.glide*f.height/max 1e-6 f.sink
    let mut free := (List.range g.rules.starts.size).filter near
    let sides := (List.range g.players.size).foldl (fun l h => if l.any (g.rules.mates h ·) then l else l ++ [h]) []
    for c in sides do
      if free.isEmpty then free := (List.range g.rules.starts.size).filter near
      if free.isEmpty then free := List.range g.rules.starts.size
      let i := free.getD (← roll free.length) 0
      free := free.filter (· != i)
      for h in c :: mates g c do
        let w ← get
        let mut p := g.rules.starts[i]!
        let mut z : Option Float := none
        for _ in [0:12] do
          let (q,y) ← ground g g.rules.starts[i]! 120
          if (List.range (bodies g)).all fun k => k = lead g + h || !living g w k || radiusOf g k + g.site.radius ≤ wide (spotAt g w k) q then
            p := q
            z := y
            break
        match g.rules.flight with
        | none => mine h fun m => {m with at_ := p, start := i, z := floorAt g p z}
        | some f => mine h fun m => {m with at_ := from_, start := i, z := f.height, chute := some (p,floorAt g p z), aboard := 1+(dir.dot (g.rules.starts[i]!.sub from_)/max 1e-6 f.speed).toUInt64.toNat+6*(h-c)}
  if !g.rules.rings.isEmpty then
    let s := g.site
    let (a,b) : Spot × Spot := (⟨s.left,s.low⟩,⟨s.left+Site.coarse*s.wide.real,s.low+Site.coarse*s.high.real⟩)
    modify fun w => {w with circle := {at_ := (a.add b).scale 0.5, radius := a.far b/2}}
    aimRing g 0

/-- A stage with one hero. -/
def alone (g : Stage) (guns : Array Gun) (p : Player) (pack : Pack) : Game := {g with guns, players := #[p], rules := {starts := #[g.start], fresh := pack}}
end Internal

open Internal in
/-- The report of one hero. The time and the killed enemies belong to all of them. -/
def report (g : Game) (w : World) (h : Nat := 0) (loads : Nat := 0) : Report :=
  let s := g.site
  let m := w.heroes[h]!
  let names := (g.posts.toList.map fun q => q.foe.name).eraseDups
  let sumOf (n : String) : String × Nat := (n,((List.range g.posts.size).map fun i => if g.posts[i]!.foe.name == n then m.hurts[i]! else 0).sum)
  let others := ((List.range g.players.size).map fun k => if k = h then 0 else m.hurts[lead g + k]!).sum
  {
    ending := w.over.getD .late, ticks := w.now, pack := m.pack, loads, fired := m.fired, hits := m.hits, fought := m.fought, caught := w.caught, used := m.used, reloads := m.reloads, treats := m.treats, crouched := m.crouched
    killed := (w.units.zipIdx.filter fun (u,i) => u.mode == .dead && 0 < g.posts[i]!.foe.stride && !g.posts[i]!.reserve).size
    place := ((s.roomAt m.at_).map fun i => s.rooms[i]!.name).getD ""
    at_ := m.at_
    wounds := (s.rooms.zip m.wounds).toList.filterMap fun (r,n) => if 0 < n then some (r.name,n) else none
    hurts := (names.map sumOf ++ [("another hero",others),("",m.hurts[lead g + h]!)]).filter fun (x : String × Nat) => 0 < x.2}

open Internal in
/-- Play one level. The same dice give the same fight. After `limit` ticks the result is `late`. -/
def play (g : Stage) (guns : Array Gun) (p : Player) (pack : Pack) (dice : Dice) (limit : Nat := 21000) : Report := Id.run do
  -- Games of a sample run at the same time, so each game reads its own copy.
  let (g,pack) := anew (alone g guns p pack,pack)
  let mut w := start g #[pack] dice
  for _ in [0:limit] do
    w := (tick g w).2
    if w.over.isSome then break
  return report g w

open Internal in
/-- Play one level with a saved moment. The hero saves after `every` ticks in a quiet moment with at least half of its health. After a death it goes back to the last saved moment with
new dice, and after three deaths from one moment to the start of the level. `tries` limits the deaths. The ticks of the report count only the way that the hero keeps. -/
def playSaved (g : Stage) (guns : Array Gun) (p : Player) (pack : Pack) (dice : Dice) (every : Nat := 1050) (tries : Nat := 30) (limit : Nat := 21000) : Report := Id.run do
  -- Games of a sample run at the same time, so each game reads its own copy.
  let (g,pack) := anew (alone g guns p pack,pack)
  let first := start g #[pack] dice
  let mut w := first
  let mut saved := first
  let mut falls := 0
  let mut here := 0
  for _ in [0:limit*4] do
    w := (tick g w).2
    if w.over == some .dead then
      if tries ≤ falls then return report g w 0 falls
      falls := falls+1
      here := here+1
      let seed := (w.dice.roll 1000000).1
      if 3 ≤ here then
        saved := first
        here := 0
      w := {saved with dice := .ofSeed (seed+1)}
    else if w.over.isSome || limit ≤ w.now then return report g w 0 falls
    else if w.heroes[0]!.target.isNone && saved.now + every ≤ w.now && w.heroes[0]!.pack.most ≤ 2*w.heroes[0]!.pack.health then
      saved := w
      here := 0
  return report g w 0 falls

open Internal in
/-- Play one level with a hero for each entry of `players`, together or against each other as `rules` says. All start with the fresh pack of the rules. The heroes act in the order of their
numbers. Give the players of a comparison all numbers in turn, because the first one also shoots first. -/
def playCrew (g : Stage) (guns : Array Gun) (rules : Rules) (players : Array Player) (dice : Dice) (limit : Nat := 21000) : Match := Id.run do
  let g : Game := anew {g with guns, players, rules}
  let mut w := (land g (start g (players.mapIdx fun h _ => rules.packOf h) dice)).2
  if players.isEmpty then return {ending := .stuck, ticks := 0, heroes := #[]}
  for _ in [0:limit] do
    w := (tick g w).2
    if w.over.isSome then break
  -- At the end of the time the team with the most points wins, or with the most frags in a game without a goal.
  let sums := if g.rules.goal.isSome then w.points else (List.range (teams g + 1)).toArray.map fun t => (((List.range players.size).filter (rules.teamOf · = t)).foldl (fun n h => n + w.heroes[h]!.frags) (0 : Int)).toNat
  let most := (List.range sums.size).foldl (fun n t => if t = 0 then n else max n sums[t]!) 0
  let victor := if w.over.isSome || (g.rules.goal matches some (.assault ..) | some (.escort ..)) then w.victor else match (List.range sums.size).filter fun t => t != 0 && sums[t]! = most with | [t] => t | _ => 0
  return {ending := w.over.getD .late, ticks := w.now, victor, points := sums, steps := w.steps, near := w.near, heroes := (w.heroes.mapIdx fun h m => {report := report g w h, kills := m.kills, frags := m.frags, falls := m.falls.reverse, dealt := m.dealt, healed := m.healed, helped := m.helped, rode := m.total, swam := m.swam, roped := m.roped, landed := m.landed, start := m.start})}

end Gamelib.Sectors.Fight
