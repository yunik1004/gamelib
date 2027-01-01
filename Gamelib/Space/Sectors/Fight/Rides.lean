import Gamelib.Space.Sectors.Fight.Motion
import Gamelib.Space.Sectors.Fight.Routes

/-! The things that carry the heroes of `Sectors.Fight` on roads and water: who drives, who shoots, and where all leave. -/

namespace Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice)
variable (g : Game)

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
      | some (top,roof,_) => if (top-u.z).abs ≤ g.site.step && g.site.size ≤ roof-top && (List.range (bodies g)).all (fun k => k = lead g + h || !living g w k || radiusOf g k + g.site.radius ≤ wide (spotAt g w k) p) then some (p,top) else none
      | none => none
    match free with
    | some (p,z) => mine h fun m => {m with at_ := p, z, rides := none, drives := false, jam := 0, v := ⟨0,0⟩, plan := 0, way := #[], leg := 0, tired := w.now+140}
    | none => pure ()

/-- No way leads to the goal, so the hero goes on without the thing for some time. -/
def leave (h : Nat) : M Unit := do
  alight g h
  mine h fun m => {m with tired := m.tired+1400}

/-- A way for the thing to the place nearest to a goal. -/
def drive (h : Nat) (s : Site) (i c : Nat) (sails : Bool) : M Unit := do
  let w ← get
  let u := w.units[i]!
  let goal := g.site.spotOf c
  let near := (List.range 7).findSome? fun n => compass.toList.findSome? fun d => (s.stand (goal.add (d.unit.scale (40*n.real)))).filter fun k => (s.spotOf k).far goal < 40*n.real+60
  let water (k : Nat) : Bool := s.rooms[s.cells[k]!.room]!.swims
  let near := if sails then shore s goal else near
  match s.stand u.at_ (some u.z),near with
  | some a,some b => match s.route a b w.heroes[h]!.pack.held (closed := fun k => s.pools && water k != sails) (ropes := false) with
    | some (_,way) => mine h ({· with way, leg := 0, plan := w.now+175})
    | none => leave g h
  | _,_ => leave g h

/-- The heroes in a thing. -/
def riders (w : World) (i : Nat) : List Nat := (List.range g.players.size).filter fun k => w.heroes[k]!.rides == some i

/-- The hero at the gun of a thing: the one who got in last. The driver has it only alone. -/
def gunner (w : World) (l : List Nat) : Option Nat :=
  ((l.foldl (init := none) fun (b : Option (Nat × Nat)) k => let m := w.heroes[k]!; if !m.drives && b.all (·.1 ≤ m.seat) then some (m.seat,k) else b).map (·.2)).orElse fun _ => l.head?

/-- The gun on the thing `i` shoots for the hero `h`. -/
def turretTick (h i k : Nat) (p : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  let u := w.units[i]!
  if m.target.any (fun t => !allied g w (lead g + h) t) && u.cools ≤ w.now then
    let x := g.guns[k]!
    let t := m.target.getD 0
    if (spotAt g w t).far u.at_ < g.range && look g w u.at_ (u.z+muzzleOf g w (lead g + h)) t && !between g w (friends g w h) u.at_ (spotAt g w t) then
      modify fun w => {w with units := w.units.modify i ({· with cools := w.now + max 1 (x.cycle+x.cool)})}
      for _ in [0:max 1 x.shots] do
        mine h fun m => {m with noise := w.now+1, fired := m.fired.modify k (· + x.strike.count)}
        release g h p x.strike k 1

/-- The speed of a thing on its way. It looks ahead, so it does not follow each corner of the grid, and brakes before a corner. -/
def headway (ride : Ride) (s : Site) (u : Unit_) (way : Array Nat) (leg : Nat) : Spot :=
  let ahead := s.spotOf way[min (leg+3) (way.size-1)]!
  let want := (ahead.sub u.at_).unit
  let speed := u.v.size
  let head := if speed < 0.5 then want else turned u.v.unit (max (-ride.turn) (min ride.turn (Float.atan2 (u.v.cross want) (u.v.dot want))))
  let later := (s.spotOf way[min (leg+14) (way.size-1)]!).sub ahead
  let bend := min (head.dot want) (if later.size < 1 then 1 else head.dot later.unit)
  let limit := ride.speed*(if bend < 0.6 then 0.3 else if bend < 0.85 then 0.6 else if way.size < leg+12 then 0.5 else 1)
  head.scale (if speed < limit then min limit (speed+ride.push) else max limit (speed-2*ride.push))

/-- The driver follows its way and leaves the thing with its friends at the goal. -/
def driveTick (h i : Nat) (ride : Ride) (m : Hero) (friend : List Nat) : M Unit := do
  let leaveAll : M Unit := do for k in friend do alight g k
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
    | some c => drive g h s i c ride.sails
    | none =>
      leaveAll
      return
  let w ← get
  let m := w.heroes[h]!
  let mut leg := m.leg
  while leg+1 < m.way.size && (s.spotOf m.way[leg]!).far u.at_ < 40 do leg := leg+1
  -- A thing that passed a point of its way beside it goes on to the next ones.
  for k in [1:14] do if let some c := m.way[m.leg+k]? then if (s.spotOf c).far u.at_ < (s.spotOf m.way[leg]!).far u.at_ then leg := max leg (m.leg+k)
  let some c := m.way[leg]? | (leaveAll); return
  let to := s.spotOf c
  if leg+1 = m.way.size && to.far u.at_ < 60 then
    leaveAll
    return
  let v := headway ride s u m.way leg
  let want := ((s.spotOf m.way[min (leg+3) (m.way.size-1)]!).sub u.at_).unit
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
  let hit := (List.range (bodies g)).filter fun k => k != i && living g w k && !(lead g ≤ k && w.heroes[k-lead g]!.rides.isSome) && !apart g w i k && wide (spotAt g w k) q < f.radius + radiusOf g k && wide (spotAt g w k) q < wide (spotAt g w k) u.at_
  match (if hit.any (· < lead g) then none else step.map (·.2)) with
  | some z =>
    modify fun w => {w with units := w.units.modify i ({· with at_ := q, z, v})}
    mine h fun m => {m with leg, face := v.unit, jam := if v.size < 1 then m.jam+1 else 0}
    for k in hit do if !allied g w (lead g + h) k && w.now%8 = 0 then
      hurt g k (scaled ride.rams (v.size/max 0.1 ride.speed)) (lead g + h)
  | none =>
    modify fun w => {w with units := w.units.modify i ({· with v := ⟨0,0⟩})}
    mine h fun m => {m with jam := m.jam+1}
  if 70 < (← get).heroes[h]!.jam then leaveAll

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
  let friend := riders g w i
  let close := m.target.any fun t => !allied g w (lead g + h) t && (spotAt g w t).far u.at_ < 450
  let broken := 3*u.health < (g.posts[i]!.foe.health : Int)
  -- Without a driver nobody waits in it.
  let armed := ride.turret.isSome && !broken
  -- The gun on the thing shoots for the last friend in it.
  let shooter := gunner w friend == some h
  if let some k := ride.turret then if shooter then turretTick g h i k p
  if (close && !armed) || broken || !(friend.any fun k => w.heroes[k]!.drives) then
    for k in friend do alight g k
    return
  if !m.drives then
    mine h ({· with face := toward m p (sight g w m u.v.unit), busy := m.busy-1})
    if armed && shooter then return
    return ← shoots g h p
  driveTick g h i ride m friend

end Gamelib.Sectors.Fight.Internal
