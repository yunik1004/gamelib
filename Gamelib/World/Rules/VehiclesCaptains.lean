import Gamelib.World.Rules.VehiclesCharts

/-! Captains of ships and submarines. They give the same orders as a player: `go`, `depth`, `ping` and `fire`. A captain has the fact `mind` with the name of an entry in the list, and sits in the
first seat or is the ship itself. What to do stands in the fact `task`, which anybody can write:

* `go X Y` goes to a place, tells the event `arrived` and then stays.
* `patrol X Y GAP` searches around a place in a square that grows by GAP meters.
* `escort ID AHEAD ASIDE` keeps a place beside another ship, in meters ahead of it and to its left.
* `stalk X Y GAP` is the patrol of a submarine. It waits below the surface, meets a target ahead of its way, shoots and hides.

A captain knows only what the facts `seen:ID` tell, as `sonar` and `senses` write them. On a patrol or as an escort it goes to the last known place of an enemy, pings, drops its charges there and
searches around it. It looks ahead for shallow water, and with a chart it goes around coasts. It turns its narrow side to a launch that it hears, and it flees when it is weak.

Limits: one captain aims one gun. Put gunners with the rule `hunters` on other seats for more. It does not talk with other captains. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- A captain. `deep` is the water in meters that the ship needs, `top` its speed in m/s, and `polar` its speeds under sail for `sailing`. With a `cell` above zero it uses a chart with this grid in
meters. `sounds` is how many seconds it looks ahead. A submarine has `scope`, the depth of its attack. It fires the weapon `arm`, whose shot has the speed `shot` and goes `range` meters. `drop` is a
weapon that falls on a place below. `gun` is a weapon against things that it sees at the surface or above it, with the speed `shell` of its shot, `reach` meters and errors up to `error` degrees. The
shot starts at the captain, so a captain on the deck shoots over the water. It hears a launch within `hears` meters, and it hides for `hides` seconds after a shot or a ping. `recalls` is how long it
believes an old place, and `leash` how far it leaves its task for an enemy. `pings` is the seconds between two pings. `lead` is the part of the movement of a target that it counts. -/
structure Captain where
  name : String
  deep : Float := 5
  top : Float := 8
  polar : List (Float × Float) := []
  cell : Float := 0
  sounds : Float := 60
  cruise : Float := 0.6
  scope : Float := 0
  arm : String := ""
  shot : Float := 15
  range : Float := 2000
  drop : String := ""
  gun : String := ""
  shell : Float := 300
  reach : Float := 3000
  error : Float := 0.5
  hears : Float := 2000
  hides : Float := 300
  recalls : Float := 300
  leash : Float := 6000
  pings : Float := 0
  lead : Float := 1
  brave : Float := 0.3
  deriving Repr, BEq, Inhabited

/-- What a captain remembers: the corner of the search, the way of the chart with its goal, the second until which it hides, a danger with its last second, and the last known enemy with the place
and the second of two looks. -/
structure Logbook where
  who : Id
  task : String := ""
  corner : Nat := 0
  way : List Vec := []
  goal : Vec := {}
  hides : Float := -1
  threat : Option (Vec × Float) := none
  enemy : Option (Id × (Vec × Float) × Vec) := none
  ping : Float := -1e9
  deriving Repr, Inhabited

/-- The corner number `k` of a square that grows around a place. Nothing within `gap` meters beside the way stays unseen. -/
def searchSquare (middle : Vec) (gap : Float) (k : Nat) : Vec :=
  let r := (k/4 + 1).real*gap*0.5 + (k/4).real*gap*0.5
  middle + match k % 4 with | 0 => ⟨r,r,0⟩ | 1 => ⟨-r,r,0⟩ | 2 => ⟨-r,-r,0⟩ | _ => ⟨r + gap,-r,0⟩

/-- The corners of a search to and fro over a box with the size `size`. -/
def searchLanes (middle size : Vec) (gap : Float) : List Vec :=
  let n := (size.y/gap).ceil.toUInt64.toNat
  (List.range (max 1 n)).flatMap fun k =>
    let y := middle.y - size.y/2 + gap*(k.real + 0.5)
    let side := if k % 2 == 0 then -size.x/2 else size.x/2
    [⟨middle.x + side,y,middle.z⟩,⟨middle.x - side,y,middle.z⟩]

/-- The meters of water on the next part of a way are enough. -/
private def clearOf (w : World) (c : Captain) (p d : Vec) (far : Float) : Bool := ([0.25,0.5,0.75,1] : List Float).all fun k => (waterDepth w (p + d.scale (far*k))).any (c.deep ≤ ·)

/-- The depth at which a submarine hides: below the layer of warm water, but not below the part 0.9 of the stat `crush`. -/
def refuge (w : World) (i : Id) (p : Vec) : Float :=
  let crush := w.stat i "crush"
  let safe := if crush ≤ 0 then 200 else 0.9*crush
  let top := (waterTop w p).getD 0
  let layer := w.areas.foldl (init := (none : Option Float)) fun m a =>
    let low := top - (a.at_.z - a.size.z/2)
    if a.density < 100 || a.at_.z + a.size.z/2 < top - 0.01 || (p.x - a.at_.x).abs > a.size.x/2 || (p.y - a.at_.y).abs > a.size.y/2 then m else if m.all (low < ·) then some low else m
  match layer with | some l => if l + 15 < safe then l + 15 else 0.8*safe | none => 0.8*safe

def captains (list : List Captain) : Rule (List Logbook) := .keep "captains" (fun _ => []) fun w old => Id.run do
  let mut out := #[]
  let mut next := []
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty then continue
    let some c := (t.fact? "mind").bind fun n => list.find? (·.name == n) | continue
    let some task := t.fact? "task" | continue
    let some v := driven w i t | continue
    let u := w.things.getD v default
    let p := u.at_
    let order (o : Order) : Change := .order {o with who := i}
    let mut m := (old.find? (·.who == i)).getD {who := i}
    if m.task != task then m := {m with task,corner := 0,way := []}
    let word (s : String) : Float := ((s.toInt?).map (·.real)).getD 0
    let words := task.splitOn " "
    let stalks := words.head? == some "stalk"
    -- What the captain heard in this tick.
    for e in w.events do
      let some j := e.who | continue
      if j == i || j == v || !w.hostile i j then continue
      let far := (e.at_ - p).length
      if e.kind == "launched" && far < c.hears then m := {m with threat := some (e.at_,w.time + 1.5*far/max 1 c.shot + 20)}
      if e.kind == "ping" && stalks && far < 3*c.hears then m := {m with hides := w.time + c.hides}
    -- The newest place of an enemy, with its velocity from two looks.
    let mut best : Option (Id × Vec × Float) := none
    for (f,x) in t.facts ++ u.facts do
      if f.startsWith "seen:" then
        if let (some j,[some a,some x,some y,some z]) := ((f.drop 5).toNat?,(x.splitOn " ").map String.toInt?) then
          let time := a.real/100
          if w.time < time + c.recalls && w.hostile i j && (w.thing? j).isSome then
            let q : Vec := ⟨x.real/100,y.real/100,z.real/100⟩
            if best.all fun (_,b,_) => (q - p).length < (b - p).length then best := some (j,q,time)
    match best,m.enemy with
    | some (j,q,time),some (k,(old,was),vel) =>
      if j != k then m := {m with enemy := some (j,(q,time),{}),corner := 0}
      else if was + 5 < time then
        let fresh := (q - old).scale (1/(time - was))
        -- Errors of the places make a wrong speed, so the new one counts a little.
        let vel := if vel == {} then fresh else vel.scale 0.7 + fresh.scale 0.3
        let most := 2*c.top
        m := {m with enemy := some (j,(q,time),if most < vel.length then vel.unit.scale most else vel)}
    | some (j,q,time),none => m := {m with enemy := some (j,(q,time),{}),corner := 0}
    | none,_ => m := {m with enemy := none}
    let weak := (u.meter? "health").any fun x => x.value < c.brave*x.most
    let mut power := c.cruise
    let mut goal : Option Vec := none
    let mut deep : Option Float := if 0 < c.scope then some c.scope else none
    let search (middle : Vec) (gap : Float) (m : Logbook) : Vec × Logbook :=
      let q := searchSquare middle gap m.corner
      if (q - p).flat.length < 2*u.reach + 10 then (searchSquare middle gap (m.corner+1),{m with corner := m.corner+1}) else (q,m)
    match words with
    | ["go",x,y] =>
      let q : Vec := ⟨word x,word y,p.z⟩
      if (q - p).flat.length < 2*u.reach + 5 then out := out ++ #[.event {kind := "arrived",who := some i,at_ := p,what := task},.learn i "task" "stay"]
      else goal := some q
    | [_,x,y,g] =>
      if words.head? != some "escort" then
        let (q,n) := search ⟨word x,word y,p.z⟩ (max 1 (word g)) (if m.enemy.isSome then {m with corner := 0} else m)
        goal := some q
        if m.enemy.isNone then m := n
      else if let some a := x.toNat?.bind w.thing? then
        let nose := a.frame.ex.flat.unit
        let q := a.at_ + nose.scale (word y) + (⟨-nose.y,nose.x,0⟩ : Vec).scale (word g)
        let d := (q - p).flat
        -- The speed of the other ship, and some more toward the place.
        let wish := a.velocity.flat + d.scale 0.02
        goal := some (p + (wish.unitOr u.frame.ex).scale (10*c.top))
        -- The water holds a ship back with the square of its speed, so the power grows with the cube.
        let part := wish.length/c.top
        power := bound 0 1 (part*part*part + 0.3*(wish.length - u.velocity.dot wish.unit))
    | _ => pure ()
    if let some (j,(q,time),vel) := m.enemy then
      let now := q + vel.scale (c.lead*(w.time - time))
      let gap := (now - p).flat
      let far := gap.length
      let fresh := w.time - time < 30
      if weak then
        goal := some (p - (gap.unitOr u.frame.ex).scale 2000)
        power := 1
        deep := deep.map fun _ => refuge w v p
      else if stalks then
        if m.hides < w.time then
          -- Meet the target ahead of its way.
          let (way,_) := (leadShot gap (vel.scale c.lead) (c.cruise*c.top)).getD (gap.unit,0)
          goal := some (p + way.scale (max 100 far))
          if fresh && far < c.range && c.arm != "" then
            let (aim,_) := (leadShot (now - p) (vel.scale c.lead) c.shot).getD ((now - p).unit,0)
            out := out.push (order {who := i,verb := "fire",aim,target := some j,what := c.arm})
            m := {m with hides := w.time + c.hides}
      else if far < c.leash then
        if 60 < w.time - time || far < 2*u.reach then
          let (q,n) := search now (max 50 (4*u.reach)) m
          goal := some q
          m := n
        else goal := some now
        power := if far < 500 then 1 else max c.cruise 0.6
        -- With a gun the ship shows its side and does not come nearer.
        if c.gun != "" && far < 0.6*c.reach && (w.sees v j || (v != i && w.sees i j)) then
          let side := gap.unit.across
          goal := some (p + (if side.dot u.frame.ex < 0 then -side else side).scale (4*u.reach + 100))
        if fresh && c.drop != "" && far < 1.5*u.reach + 15 && now.z < p.z - 5 then out := out.push (order {who := i,verb := "fire",aim := ⟨0,0,-1⟩,target := some j,what := c.drop})
    -- A gun needs eyes on the target, and a boat below the surface cannot use it.
    if let some (j,_) := m.enemy then
      if let some a := w.thing? j then
        if c.gun != "" && (a.at_ - p).length < c.reach && (waterTop w a.at_).all (· < a.at_.z + 2*a.reach) && (waterTop w p).all (· < p.z + u.reach) && (w.sees v j || (v != i && w.sees i j)) then
          out := out.push (order {who := i,verb := "fire",aim := gunAim w i t.at_ (a.at_ - t.at_) (a.velocity - carried t) c.shell c.error,target := some j,what := c.gun})
    if 0 < c.pings && !stalks && m.ping + c.pings ≤ w.time then
      out := out.push (order {who := i,verb := "ping"})
      m := {m with ping := w.time}
    if 0 < c.scope && w.time < m.hides then
      -- Go below the layer, slowly, and away from the noise.
      deep := some (refuge w v p)
      power := 0.35
      if let some (_,(q,_),_) := m.enemy then goal := some (p - (q - p).flat.unit.scale 1000)
    if (u.meter? "battery").any fun b => b.value < 0.15*b.most then deep := deep.map fun _ => c.scope
    if let some (q,until_) := m.threat then
      if until_ < w.time then m := {m with threat := none} else
        goal := some (p - (q - p).flat.unit.scale 1000)
        power := 1
    match goal with
    | none => if words.head? == some "stay" then out := out.push (order {who := i,verb := "go",aim := u.frame.ex.scale 1e-3})
    | some q =>
      let d := (q - p).flat
      -- The chart leads around land. Near the goal the eyes are enough.
      let mut way := d
      if 0 < c.cell && 3*c.cell < d.length then
        if m.way.isEmpty || 2*c.cell < (q - m.goal).flat.length then
          m := {m with goal := q,way := ((chartWay (sailing w c.deep c.top c.polar) p q c.cell (if c.polar.isEmpty then 1.5*c.top else 3*c.top)).map (·.1)).getD [q]}
        if let a :: l := m.way then if (a - p).flat.length < 0.7*c.cell && !l.isEmpty then m := {m with way := l}
        way := ((m.way.head?.getD q) - p).flat
      let dir := way.unitOr u.frame.ex
      let far := max (2*u.reach) (c.sounds*max 1 u.velocity.length) |> min (max (2*u.reach) d.length)
      let free := ([0.0,20,-20,40,-40,60,-60,90,-90,130,-130,180] : List Float).findSome? fun a => let e := Blockout.Frame.spin Vec.up a dir; if clearOf w c p e far then some e else none
      let dir := free.getD dir
      out := out.push (order {who := i,verb := "go",aim := dir.scale power})
      if let some x := deep then
        let least := ([0,0.5,1] : List Float).foldl (fun m k => match waterDepth w (p + dir.scale (far*k)) with | some y => min m y | none => m) 1e9
        out := out.push (order {who := i,verb := "depth",amount := max 0 (min x (least - u.reach*0.3 - 4))})
    next := m :: next
  return (out,next)

end Gamelib.World.Rules.Vehicles
