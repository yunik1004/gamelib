import Gamelib.Space.Sectors.Fight

/-! Find mistakes in the rules of a fight between heroes before the first match. The checks read only the data. A game without a finding can still be unfair or dull. -/

namespace Gamelib.Sectors.Fight

inductive Issue where
  /-- The list `what` has another number of entries than there are heroes, guns or starts. -/
  | count (what : String) (have_ need : Nat)
  /-- This part of the rules works only in a fight between heroes, with `versus`. -/
  | together (what : String)
  /-- The hero with this number has no gun in its pack. -/
  | unarmed (hero : Nat)
  /-- A mending gun needs the reach `touch` or `sight`. -/
  | reach (gun : String)
  /-- No reserve of this kind waits on the stage. -/
  | missing (power kin : String)
  /-- The power has neither a pause nor a charge. -/
  | free (power : String)
  /-- Nobody can stand at this place. -/
  | wall (what : String)
  /-- No hero of this team has a start at the beginning. -/
  | homeless (team : Nat)
  /-- More heroes of the team than starts for them. -/
  | cramped (team : Nat)
  /-- The goal needs this team. -/
  | absent (team : Nat)
  /-- The team cannot walk from its start to this place. -/
  | cut (team : Nat) (what : String)
  /-- A ring is greater than the one before. -/
  | grows (ring : Nat)
  /-- `Rules.carries` does not list an item that heroes keep. -/
  | lost (item : String)
  /-- This gun, power or pack jumps, flies or pushes, but the stage has no `air`. -/
  | grounded (what : String)
  /-- The site is not prepared for the best jump, so computer players do not find the ways over ledges. -/
  | climb (have_ need : Float)
  /-- Heroes can drive this thing, but the stage has no `roads`. -/
  | parked (thing : String)
  /-- The gun on this thing has no number in the list of guns. -/
  | mount (thing : String)
  /-- The thing drives only on deep water and stands on dry ground, or it stands in water without floating. -/
  | dry (thing : String)
  /-- This thing carries heroes, but it moves or bodies walk through it. Or a power with `Moment.ledge` builds nothing that carries a hero. -/
  | crate (thing : String)
  /-- The site has a current, and heroes swim slower than the ways of the site assume. Prepare the site with a lower `pace`. -/
  | swim (have_ need : Float)
  /-- The plane needs `lands` and starts. -/
  | plane
  deriving Repr, BEq, Inhabited

open Internal in
/-- The mistakes in the rules of a game. -/
def Game.issues (g : Game) : List Issue := Id.run do
  let r := g.rules
  let n := g.players.size
  let mut out : Array Issue := #[]
  let has (l : Nat) (what : String) (need : Nat) : List Issue := if l = 0 || l = need then [] else [.count what l need]
  out := out ++ has r.teams.size "teams" n ++ has r.kits.size "kits" n ++ has r.homes.size "homes" r.starts.size
  if !r.versus then
    for (what,used) in [("teams",!r.teams.isEmpty),("goal",r.goal.isSome),("rings",!r.rings.isEmpty),("lands",r.lands)] do if used then out := out.push (.together what)
  for x in g.guns do if x.strike.mends && !(x.strike.reach matches .touch _ | .sight _) then out := out.push (.reach x.name)
  let packs := (List.range n).map r.packOf
  for (p,h) in packs.zipIdx do
    if p.guns.size != g.guns.size then out := out.push (.count s!"guns of hero {h}" p.guns.size g.guns.size)
    if !p.guns.any id then out := out.push (.unarmed h)
  let mut seen : List String := []
  for p in packs do
    for x in p.powers do
      if !seen.contains x.name then
        seen := x.name :: seen
        if x.cool = 0 && x.charge.isNone then out := out.push (.free x.name)
        for a in x.acts do if let .build kin _ _ := a then if !g.posts.any fun q => q.reserve && q.foe.kin == kin then out := out.push (.missing x.name kin)
  -- Jumps, flight and things that heroes drive.
  let throws (x : Strike) : Bool := x.push.1 != 0 || x.push.2 != 0
  match g.air with
  | some a =>
    let need := packs.foldl (fun n p => max n (a.rise*p.jumps.real)) 0
    if g.site.climb + 5 < need then out := out.push (.climb g.site.climb need)
  | none =>
    for x in g.guns do if throws x.strike then out := out.push (.grounded x.name)
    for (p,h) in packs.zipIdx do
      if 1 < p.jumps then out := out.push (.grounded s!"pack of hero {h}")
      for x in p.powers do
        if x.acts.any fun a => match a with | .leap .. => true | .cast s => throws s | .gain e _ | .share _ e _ => e.soars.isSome | _ => false then out := out.push (.grounded x.name)
  if g.roads.isNone then for q in g.posts do if q.foe.ride.isSome then out := out.push (.parked q.foe.name)
  for q in g.posts do if let some d := q.foe.ride then
    if d.turret.any (g.guns.size ≤ ·) then out := out.push (.mount q.foe.name)
    if (g.site.roomAt q.at_).any (fun k => g.site.rooms[k]!.swims != d.sails) then out := out.push (.dry q.foe.name)
  for q in g.posts do if q.foe.carries then
    if g.air.isNone then out := out.push (.grounded q.foe.name)
    if !q.foe.solid || q.foe.ride.isSome then out := out.push (.crate q.foe.name)
  if let some a := g.air then for p in packs do for x in p.powers do if x.moment matches .ledge then
    let height := x.acts.findSome? fun | .build kin .. => (g.posts.find? fun q => q.reserve && q.foe.kin == kin && q.foe.carries).map (·.foe.height) | _ => none
    if height.isNone then out := out.push (.crate x.name) else if g.site.climb + 5 < a.rise*p.jumps.real + height.getD 0 then out := out.push (.climb g.site.climb (a.rise*p.jumps.real + height.getD 0))
  if g.site.rooms.any fun q => q.swims && (q.flow.x != 0 || q.flow.y != 0) then
    let speed := (min g.push.1 g.push.2)*g.swim.slow/max 1e-6 (1-g.grip)
    if speed < 0.9*(g.site.pace/2) then out := out.push (.swim speed (g.site.pace/2))
  if r.flight.isSome && (!r.lands || r.starts.isEmpty) then out := out.push .plane
  -- A place that is less than a cell away from standing ground counts.
  let stands (p : Spot) (high : Option Float := none) : Bool := (g.site.stand p high).any fun k => (g.site.spotOf k).far p < 2*Site.fine && high.all fun z => (g.site.cells[k]!.floor-z).abs ≤ g.site.step
  let starts := if r.starts.isEmpty then #[g.start] else r.starts
  for (p,i) in starts.zipIdx do if !stands p ((r.homes[i]?).bind (·.high)) then out := out.push (.wall s!"start {i}")
  for q in g.site.ropes do if !stands q.a (some q.low) || !stands q.b (some q.high) then out := out.push (.wall q.name)
  for (p,i) in r.calls.1.zipIdx do if !stands p then out := out.push (.wall s!"call {i}")
  for ((d,p),_) in g.loot.zipIdx do
    if !stands p d.high then out := out.push (.wall d.name)
    if (0 < d.keep || 0 < d.slow) && !(r.carries.any fun c => c.name == d.name && 0 < c.keep) then out := out.push (.lost d.name)
  let goals : List (String × Spot) := match r.goal with
    | some (.control z _) | some (.assault z _ _) => z.toList.map fun z => (z.name,z.at_)
    | some (.escort path ..) => path.toList.zipIdx.map fun (p,i) => (s!"path {i}",p)
    | some (.flags l _ _) => l.toList.map fun (t,p) => (s!"flag of team {t}",p)
    | none => []
  let zones : Array Zone := match r.goal with | some (.control z _) | some (.assault z _ _) => z | _ => #[]
  for z in zones do if z.high.isSome && !stands z.at_ z.high then out := out.push (.wall z.name)
  for (what,p) in goals do if !stands p then out := out.push (.wall what)
  let have_ := ((List.range n).map r.teamOf).eraseDups
  let need : List Nat := match r.goal with | some (.assault ..) | some (.escort ..) => [1,2] | some (.flags l _ _) => (l.toList.map (·.1)).eraseDups | _ => []
  for t in need do if !have_.contains t then out := out.push (.absent t)
  for t in have_.filter (· != 0) do
    let own := (List.range starts.size).filter fun i => r.homes.isEmpty || r.homes[i]?.any fun h => h.team = t && h.first = 0
    if own.isEmpty then out := out.push (.homeless t) else
      if !r.homes.isEmpty && own.length < ((List.range n).filter (r.teamOf · = t)).length then out := out.push (.cramped t)
      if let some c := g.site.stand starts[own.headD 0]! then
        let cost := (g.site.spread c (r.packOf 0).held).1
        for (what,p) in goals do if (g.site.stand p).any fun k => 1000000000 ≤ cost[k]! then out := out.push (.cut t what)
  for i in [1:r.rings.size] do if r.rings[i-1]!.radius < r.rings[i]!.radius then out := out.push (.grows i)
  return out.toList.eraseDups

end Gamelib.Sectors.Fight
