import Gamelib.Space.Sectors.Fight.Arms

/-! The powers, the reloads and the items of a computer player of `Sectors.Fight`, and the low walls behind which it reloads and rests. -/

namespace Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice)
variable (g : Game)

/-- The hero saw this body in the last moments. -/
def fresh (w : World) (m : Hero) (i : Nat) : Bool := 0 < m.last[i]! && w.now ≤ m.last[i]! + 8
/-- The number of enemies in view. -/
def inView (w : World) (h : Nat) : Nat := ((List.range (bodies g)).filter fun i => i != lead g + h && fresh w w.heroes[h]! i && living g w i).length
/-- The hero and the friends in view up to a distance. -/
def circle (w : World) (h : Nat) (d : Float) : List Nat :=
  let m := w.heroes[h]!
  h :: (mates g h).filter fun k => let q := w.heroes[k]!; q.alive && !q.down && q.at_.far m.at_ < d && look g w m.at_ (m.z+eyeOf g w h) (lead g + k)

/-- Something hurt the hero in the last second. -/
def threatened (w : World) (m : Hero) : Bool := m.hurtAt != 0 && w.now < m.hurtAt+35

/-- An act that cannot work now would waste the power. An attack needs a target in its reach, and a blast needs room for the hero and its friends. -/
def possible (w : World) (h : Nat) (act : Act) : Bool :=
  let m := w.heroes[h]!
  match act with
  | .cast s => (m.target.any fun t => !allied g w (lead g + h) t &&
    let q := (spotAt g w t)
    let d := q.far m.at_
    let far := match s.reach with | .touch n => d < n + radiusOf g t - 6 | _ => true
    fresh w m t && far && 0.97 < m.face.dot (q.sub m.at_).unit && !between g w (friends g w h) m.at_ q &&
      (s.blast = 0 || (s.blast.real + 30 < d && (friends g w h).all fun k => s.blast.real + 30 < w.heroes[k]!.at_.far q)))
  | .raise d => (corpse g w h d).isSome
  | .build kin _ _ => (List.range g.posts.size).any fun i => g.posts[i]!.reserve && g.posts[i]!.foe.kin == kin && (w.units[i]!.mode == .dead || w.units[i]!.side == some h)
  | .leap .. => g.air.isSome
  | _ => true

/-- An act changes something for the hero or a friend now. A dash helps a hero under fire. In a moment that is no fight at a distance, such as a ball that comes near, the moment is the reason for the dash. -/
def useful (w : World) (h : Nat) (moment : Moment) (act : Act) : Bool :=
  let m := w.heroes[h]!
  match act with
  | .mend _ => decide (m.pack.health < m.pack.most)
  | .aid d _ => (circle g w h d).any fun k => let q := w.heroes[k]!; decide (q.pack.health < q.pack.most)
  | .patch n _ => m.pack.layers.any fun l => l.name == n && l.points < l.most
  | .gain e _ => !m.pack.has e.name
  | .share d e _ => (circle g w h d).any fun k => !w.heroes[k]!.pack.has e.name
  | .dash .. => !(moment matches .near _) || threatened w m
  | _ => true

/-- All acts of the power are possible, and at least one is of use. So a power that heals and hides also starts without a wound. -/
def fits (w : World) (h : Nat) (x : Power) : Bool := x.acts.all (possible g w h) && x.acts.any (useful g w h x.moment)

/-- The moment that the brief names for a power has come. -/
def due (w : World) (h : Nat) (p : Player) (x : Power) : Bool :=
  let m := w.heroes[h]!
  match x.moment with
  | .wounded n d => n ≤ ((circle g w h d).filter fun k => let q := w.heroes[k]!.pack; 2*q.health < q.most).length
  | .friends n d => (m.target.any fun t => fresh w m t && !allied g w (lead g + h) t) && n+1 ≤ (circle g w h d).length
  | .fallen d => (corpse g w h d).isSome
  | .guard d => m.target.isNone && (duty g w h).any (fun (q,_) => q.far m.at_ < d) && !w.units.any fun u => u.mode != .dead && u.side == some h
  | .travel d => m.target.isNone && d < 16*(m.way.size-m.leg).real
  | .ledge => (m.target.isNone || hurries g w h || w.now < m.climbs) && ledge g w h
  | .near d => m.target.any fun t => fresh w m t && !allied g w (lead g + h) t && (spotAt g w t).far m.at_ < d
  | .crowd n => n ≤ inView g w h
  | .weak => m.pack.weak
  | .ball => w.balls.any fun b => b.owner != lead g + h && !allied g w b.owner (lead g + h) && b.born + p.react ≤ w.now && [3,6,9,12].any fun n => wide (b.at_.add (b.v.scale n)) m.at_ < g.site.radius + 24

/-- Build a thing before the hero, or move the one that it has built. -/
def build (h : Nat) (m : Hero) (kin : String) (ahead : Float) (time : Option Nat) : M Unit := do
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

/-- Do one act of the power with number `k`. `w` is the world in which the hero chose it. -/
def perform (w : World) (h : Nat) (p : Player) (k : Nat) (act : Act) : M Unit := do
  let m := w.heroes[h]!
  match act with
  | .gain e n => inflict g (lead g + h) (lead g + h) (some (e,n))
  | .mend n => mine h fun m => {m with pack := {m.pack with health := max m.pack.health (min m.pack.most (m.pack.health+n))}}
  | .patch name n => mine h fun m => {m with pack := {m.pack with layers := m.pack.layers.map fun l => if l.name == name then {l with points := max l.points (min l.most (l.points+n))} else l}}
  | .dash speed n => mine h fun m => {m with rush := (w.now+n,(if m.move.size < 0.1 then m.face else m.move.unit).scale speed)}
  | .leap up ahead => mine h fun m => {m with vz := up, z := m.z+0.1, v := m.v.add ((if m.move.size < 0.1 then m.face else m.move.unit).scale ahead)}
  | .share d e n => for k in circle g w h d do mine k fun m => {m with pack := m.pack.gain e (some n)}
  | .aid d n => for k in circle g w h d do mend k n h
  | .raise d => if let some k := corpse g (← get) h d then
      rise g k w.heroes[k]!.at_ (g.rules.packOf k) w.heroes[k]!.start
      mine h fun m => {m with helped := m.helped+1}
  | .build kin ahead time => build g h m kin ahead time
  | .cast s =>
    mine h fun m => {m with loud := true, noise := w.now+1, fired := m.fired.modify (g.guns.size+k) (· + s.count)}
    release g h p s (g.guns.size+k) (dealing m [])

/-- No power from number `k` on comes back on this tick or changes with the points of the hero. -/
def idles (w : World) (m : Hero) : Nat → Nat → Bool
  | 0,_ => true
  | i+1,k =>
    let x := m.pack.powers[k]!
    let (n,next) := m.stock[k]!
    (match x.charge with
      | some c => (n == if c ≤ m.energy then 1 else 0) && next == 0
      | none => !(n < x.uses && next ≤ w.now)) && idles w m i (k+1)

/-- The powers come back, and the computer player uses one of them in its moment. -/
def castTick (h : Nat) (p : Player) : M Unit := do
  let w ← get
  let m := w.heroes[h]!
  if m.pack.powers.isEmpty then return
  let calm := idles w m m.stock.size 0
  let stock := if calm then m.stock else m.stock.mapIdx fun k (n,next) =>
    let x := m.pack.powers[k]!
    if let some c := x.charge then (if c ≤ m.energy then 1 else 0,0) else if n < x.uses && next ≤ w.now then (n+1,w.now+x.cool) else (n,next)
  if !calm then mine h ({· with stock})
  if 0 < g.rules.charge && w.now%32 = 0 then mine h fun m => {m with energy := m.energy+g.rules.charge}
  if m.pack.effects.any (·.effect.mutes) then return
  if !p.casts || w.now%4 != 0 || m.reload.isSome then return
  let eyes := inView g w h
  for k in [0:m.pack.powers.size] do
    let x := m.pack.powers[k]!
    if 0 < stock[k]!.1 && (x.busy = 0 || (m.busy = 0 && m.shots.isEmpty)) then
      -- A team keeps its great powers for a fight of several.
      let saves := x.charge.isSome && teamed g h && !(x.moment matches .wounded .. | .fallen _ | .weak | .ball) && eyes < 2 && (circle g w h 900).length < 2 && ((mates g h).any fun k => w.heroes[k]!.alive)
      if fits g w h x && due g w h p x && !saves then
        if (← roll 100) < p.dodge then
          mine h fun m => {m with stock := m.stock.modify k fun (n,next) => (n-1,if n = x.uses then w.now+x.cool else next), used := m.used.modify k (· + 1), energy := if x.charge.isSome then 0 else m.energy, busy := max m.busy x.busy}
          for act in x.acts do perform g w h p k act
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

end Gamelib.Sectors.Fight.Internal
