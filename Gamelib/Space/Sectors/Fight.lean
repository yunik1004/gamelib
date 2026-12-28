import Gamelib.Core.Decimal
import Gamelib.Core.Spawn
import Gamelib.Space.Sectors.Fight.Heroes

/-! Play a level of `Sectors` with one or more heroes against many enemies or against each other, tick by tick. The caller gives the guns, the enemies, the items, the powers,
the effects and the rules of the damage. A computer player with a given skill walks the planned way, fights what it sees and collects items. The result is a measure of the danger of a level and not a proof.

Limits: a move happens in the plane, and a body stands on the highest floor that it touches. A lift takes the hero up after a wait. Aim has no error in the height. The
computer player knows the map, does not walk through living bodies and stops at edges that its way does not go down. It takes cover behind walls with few places in view and does not shut doors as a shield.
Friends do not talk to each other. Each one follows the same plan, leaves the line of fire of the others and does not shoot through them on purpose. Their shots still hurt a friend who walks into them. -/

namespace Gamelib.Sectors.Fight
open Gamelib.Lab (Dice)

namespace Internal
variable (g : Game)

def doorTick : M Unit := do
  let w ← get
  let s := g.site
  let mut opens := w.opens
  let mut shuts := w.shuts
  for e in s.edges do
    if e.beside < s.rooms.size && s.rooms[e.room]!.door then
      let i := e.room
      let hand := w.heroes.any fun m => m.alive && m.target.isNone && e.far m.at_ < 44 && s.rooms[i]!.needs.all m.pack.held.contains
      let foe := s.rooms[i]!.needs == [] && w.units.zipIdx.any fun (u,k) => u.mode == .chase && e.far u.at_ < g.posts[k]!.foe.radius + 14
      let open_ := opens[i]! ≤ w.now && w.now < shuts[i]!
      if open_ then
        if foe || w.heroes.any fun m => m.alive && e.far m.at_ < 34 then shuts := shuts.set! i (max shuts[i]! (w.now+g.doors.2))
      else if (hand || foe) && shuts[i]! ≤ w.now then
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

def handTick : M Unit := do
  for h in [0:g.players.size] do
    let w ← get
    if w.heroes[h]!.alive then
      for i in [0:w.loot.size] do
        let w ← get
        if !w.taken[i]! then
          let (d,p) := w.loot[i]!
          let m := w.heroes[h]!
          if wide p m.at_ < 36 && !(g.rules.stays d.name && m.got.contains d.name) then
            if let some pack := d.use m.pack then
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
  let free (i : Nat) : Bool := (List.range (bodies g)).all fun k => !living g w k || radiusOf g k + g.site.radius ≤ wide (place g w k).1 places[i]!
  let l := (List.range places.size).filter free
  if g.rules.versus then
    let gap (i : Nat) : Float := (others g w h).foldl (fun d k => min d (w.heroes[k]!.at_.far places[i]!)) 1e18
    let l := ((l.map fun i => (gap i,i)).mergeSort fun a b => b.1 ≤ a.1).take (max 1 g.rules.far)
    if l.length ≤ 1 then return l.head?.map (·.2) else
    let k ← roll l.length
    return l[k]?.map (·.2)
  else return if l.contains (h%places.size) then some (h%places.size) else l.head?

/-- The dead leave the game, and those whose time has come stand up again. -/
def lifeTick : M Unit := do
  for h in [0:g.players.size] do
    let w ← get
    let m := w.heroes[h]!
    if let some src := m.fell then
      let own := src = lead g + h
      let by_ := if lead g ≤ src && !own then some (src - lead g) else none
      mine h ({· with alive := false, fell := none, target := none, shots := #[], falls := {tick := w.now, born := m.born, start := m.start, by_, own} :: m.falls, frags := m.frags - if g.rules.versus && own then 1 else 0})
      if g.rules.versus then if let some k := by_ then
        mine k fun m => {m with frags := m.frags+1}
        let w' ← get
        if g.rules.frags.any fun n => (n : Int) ≤ w'.heroes[k]!.frags then modify fun w => {w with over := w.over.or (some .won)}
    else if !m.alive then
      if let some n := g.rules.back then
        if (m.falls.head?.map (·.tick)).getD 0 + n ≤ w.now then
          if let some i := ← startOf g h then
            let p := (if g.rules.starts.isEmpty then #[g.start] else g.rules.starts)[i]!
            forget (lead g + h)
            let held := g.rules.fresh.held ++ m.pack.held.filter fun n => common g n && !g.rules.fresh.held.contains n
            let none_ := Array.replicate (bodies g) 0
            mine h fun m => {m with
              at_ := p, z := ((g.site.roomAt p).map fun r => g.site.rooms[r]!.floor).getD 0, v := ⟨0,0⟩, pack := {g.rules.fresh with held}, alive := true, gun := 0, busy := 0, fresh := true, loud := false, noise := 0
              way := #[], leg := 0, plan := 0, stall := 0, move := ⟨0,0⟩, leap := false, roam := none, stuck := false, first := none_, last := none_, got := [], born := w.now, start := i
              hurtAt := 0, reload := none, stock := g.rules.fresh.powers.map (·.uses,0), hide := 0, low := false, rush := (0,⟨0,0⟩)}
  let w ← get
  if w.over.isNone then
    if !g.rules.versus && w.heroes.all (fun m => m.stuck || !m.alive) && w.heroes.any (·.stuck) then set {w with over := some .stuck}
    else if g.rules.back.isNone then
      let left := (w.heroes.filter (·.alive)).size
      if left = 0 then set {w with over := some .dead} else if g.rules.versus && left = 1 && 1 < g.players.size then set {w with over := some .won}

def returnTick : M Unit := do
  if let some n := g.rules.renew then
    let w ← get
    if w.now%16 = 0 then
      let taken := w.taken.zipIdx.map fun (t,i) => t && !(i < w.gone.size && w.gone[i]! + n ≤ w.now && g.rules.renews w.loot[i]!.1.name)
      set {w with taken}

def tick : M Unit := do
  doorTick g
  for h in [0:g.players.size] do heroTick g h g.players[h]!
  noiseTick g
  for i in [0:g.posts.size] do unitTick g i
  flyBalls g
  explode g
  handTick g
  effectTick g
  lifeTick g
  returnTick g
  modify fun w => {w with now := w.now+1}

def start (packs : Array Pack) (dice : Dice) : World :=
  let s := g.site
  let floorAt (q : Spot) := ((s.roomAt q).map fun i => s.rooms[i]!.floor).getD 0
  let none_ := Array.replicate (bodies g) 0
  let empty (n : Nat) := Array.replicate n 0
  {
    dice, loot := g.loot, taken := .replicate g.loot.size false, gone := empty g.loot.size
    heroes := packs.mapIdx fun h pack =>
      let i := if g.rules.starts.isEmpty then 0 else h%g.rules.starts.size
      let p := g.rules.starts[i]?.getD g.start
      {at_ := p, z := floorAt p, pack, start := i, first := none_, last := none_, hurts := none_, wounds := empty s.rooms.size, fired := empty (pack.guns.size+pack.powers.size), hits := empty (pack.guns.size+pack.powers.size), stock := pack.powers.map (·.uses,0), used := empty pack.powers.size}
    units := g.posts.map fun q => {at_ := q.at_, z := floorAt q.at_, health := q.foe.health, layers := q.foe.layers, target := g.posts.size, mode := if q.reserve then .dead else .sleep}
    opens := .replicate s.rooms.size 0, shuts := .replicate s.rooms.size 0}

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
    ending := w.over.getD .late, ticks := w.now, pack := m.pack, loads, fired := m.fired, hits := m.hits, fought := m.fought, caught := w.caught, used := m.used, reloads := m.reloads, crouched := m.crouched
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
  let mut w := start g (players.map fun _ => rules.fresh) dice
  if players.isEmpty then return {ending := .stuck, ticks := 0, heroes := #[]}
  for _ in [0:limit] do
    w := (tick g w).2
    if w.over.isSome then break
  return {ending := w.over.getD .late, ticks := w.now, heroes := (w.heroes.mapIdx fun h m => {report := report g w h, kills := m.kills, frags := m.frags, falls := m.falls.reverse})}

end Gamelib.Sectors.Fight
