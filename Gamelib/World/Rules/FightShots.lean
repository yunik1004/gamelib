import Gamelib.World.Rules.FightDanger

/-! Everything that flies and harms: bullets, arrows, balls of fire, grenades, beams, auras, mines and burning floors. A shot is a light record with a place and a velocity, so hundreds of them cost
little.

The order `launch` sends one: `what` is its kind, `aim` its direction, `target` the prey of a homing shot, and `amount` a factor on its harm. Rules for weapons, towers and blows give this
order. Shots meet the real bodies of the world, and they take along the speed of what the sender stands on. They pass their own side, and everything else stops them. The event `incoming`
warns a body some time before a shot can reach it, so computer players need no other knowledge.

Limits: two shots meet only if both have `clash`. A wide shot tests its width only against bodies and not against land. An arrow that flies over the edge of the world lives until the end of its
time. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- How a shot moves, besides `drop`, `gain` and `curve`. -/
inductive Course where
  | free
  /-- It turns to the target of the order, or to the nearest enemy within `sight` meters, by up to `turn` degrees in a second. -/
  | homing (turn sight : Float)
  /-- It goes around its owner at this distance with `turn` degrees in a second. -/
  | orbit (distance turn : Float)
  /-- It stays with its owner, as an aura or a beam does. -/
  | carried
  /-- After half of its life it flies back to its owner. -/
  | returns
  deriving Repr, BEq, Inhabited

/-- A kind of shot. Lengths are meters, times are seconds and angles are degrees. -/
structure Shot where
  name : String
  amount : Float := 0
  kind : String := ""
  /-- Zero stays at its place. With `beam` it does not fly but reaches `range` at once. -/
  speed : Float := 30
  beam : Bool := false
  range : Float := 1e9
  life : Float := 3
  radius : Float := 0
  flight : Course := .free
  /-- Meters per second squared: the fall and the change of the speed along the way. `curve` turns it. -/
  drop : Float := 0
  gain : Float := 0
  curve : Float := 0
  /-- Kilograms per cubic meter. Water stops a light shot soon. -/
  density : Float := 2000
  /-- It comes back from so many walls and keeps the part `keep` of its speed into the wall. -/
  bounce : Nat := 0
  keep : Float := 1
  /-- It passes so many bodies before it ends, and with `ghost` also walls. After a hit it turns to another enemy within `leap` meters, `chain` times, and keeps the part `fade` of its harm. -/
  pierce : Nat := 0
  ghost : Bool := false
  chain : Nat := 0
  leap : Float := 5
  fade : Float := 1
  /-- Above zero, it hits each body that it touches again after so many seconds and does not end by a hit. -/
  pulse : Float := 0
  /-- Seconds before it can harm, as a mine or a warned blow. -/
  arms : Float := 0
  /-- It bursts at its end, and with `near` also as soon as an enemy is within this distance. The harm falls to the part `edge` at the border. `self` also hurts the owner and its friends. -/
  blast : Float := 0
  harm : Float := 0
  edge : Float := 1
  near : Float := 0
  self : Bool := false
  friendly : Bool := false
  /-- At its end, so many shots of this kind leave with this angle between two of them. -/
  splits : Option (String × Nat × Float) := none
  /-- The harm is whole up to the first distance and falls to the part at the second one. -/
  fades : Option (Float × Float × Float) := none
  head : Float := 1
  back : Float := 1
  /-- The speed in meters per second that a hit gives to a body of 70 kilograms, along the shot and up, times its stat `light`, and the loss of poise. -/
  knock : Float := 0
  lift : Float := 0
  crush : Float := 0
  gives : List (String × Float) := []
  /-- No guard and no parry stops it, or only the named guards. Without `parry` a parry does not turn it. -/
  breaks : Bool := false
  stops : List String := []
  parry : Bool := true
  /-- It leaves the target one point, always or only through a guard. -/
  spare : Bool := false
  chips : Bool := false
  /-- Above zero, it meets enemy shots that have this number too. Both lose the smaller number, and a shot without a rest is gone. -/
  clash : Float := 0
  deriving Repr, BEq, Inhabited

/-- A shot on its way. `hits` holds the bodies that it has met, with the time of the meeting. -/
structure Flying where
  shot : Shot
  owner : Id
  target : Option Id := none
  at_ : Vec
  velocity : Vec
  /-- The direction for a beam, a carried shot and the shots at its end. -/
  aim : Vec
  power : Float := 1
  age : Float := 0
  way : Float := 0
  bounce : Nat := 0
  pierce : Nat := 0
  chain : Nat := 0
  /-- What is left for meetings with other shots. -/
  rest : Float := 0
  hits : List (Id × Float) := []
  warned : List Id := []
  deriving Repr, Inhabited

/-- The part of the harm after `d` meters. -/
def Shot.faded (s : Shot) (d : Float) : Float := match s.fades with
  | none => 1
  | some (a,b,k) => if d ≤ a then 1 else if b ≤ d then k else 1 + (k-1)*(d-a)/(b-a)

private def Shot.fly (s : Shot) (owner : Id) (at_ aim : Vec) (power : Float) (target : Option Id) (carry : Vec := {}) : Flying :=
  {shot := s,owner,target,at_,aim,power,velocity := if s.beam || s.speed == 0 then {} else aim.scale s.speed + carry,bounce := s.bounce,pierce := s.pierce,chain := s.chain,rest := s.clash}

/-- The shot can harm this body: not its owner, what carries it, or a friend. -/
private def Flying.hurts (w : World) (b : Flying) (i : Id) : Bool :=
  i != b.owner && root w.things i != root w.things b.owner && (b.shot.friendly || w.hostile b.owner i || ((w.thing? i).any (·.side == "")))

/-- It is a body with something to lose or to move. Everything else is a wall. -/
private def alive (t : Thing) : Bool := 0 < t.mass || !t.meters.isEmpty

private def asks (b : Flying) (i : Id) (at_ : Vec) : Array Change :=
  b.shot.gives.toArray.map fun (n,s) => .event {kind := "inflict",who := some b.owner,whom := some i,at_,what := n,amount := s}

/-- Harm to one body. `part` is the part of the harm that distance leaves. The law carries out the defence, and the second result tells which one it is. -/
private def harm (w : World) (b : Flying) (i : Id) (p dir from_ : Vec) (amount part : Float) : Array Change × Defense := Id.run do
  let s := b.shot
  let some u := w.thing? i | return (#[],.misses)
  let full := amount*b.power*part*weak w u p from_ s.head s.back*shell w i
  let breaks := s.breaks || !s.parry && 0 < w.stat i "parry"
  let hit : Hit := {source := some b.owner,target := i,amount := full,kind := s.kind,at_ := p,origin := some from_,breaks,stops := s.stops,spare := s.spare,cause := s.name}
  match w.defense hit with
  | .misses => return (if b.hits.any (·.1 == i) then #[] else #[.hit hit],.misses)
  | .turned => return (#[.hit hit],.turned)
  | .lands stopped =>
    let push : Vec := if firm w i then {} else (dir.scale (70*s.knock*part) + (over w u).scale (if stopped ≤ 0 then 70*s.lift*part else 0)).scale (w.stat i "light" 1)
    let out := if full ≤ 0 && push == {} then #[] else #[.hit {hit with push,spare := s.spare || s.chips && 0 < stopped}]
    if 0 < stopped then return (out,.lands stopped)
    let out := out.push (.event {kind := "landed",who := some b.owner,whom := some i,at_ := p,what := s.name,amount := 1}) ++ asks b i p
    return (if 0 < s.crush && (u.meter? "poise").isSome then out.push (.fill i "poise" (-s.crush)) else out,.lands 0)

/-- The velocity after one tick without walls. -/
private def Flying.steer (w : World) (b : Flying) (dt : Float) : Vec := Id.run do
  let s := b.shot
  let up := w.up b.at_
  let mut v := b.velocity
  if let .homing turn sight := s.flight then
    let seen := b.target.filter fun i => (w.thing? i).isSome
    let prey := seen.orElse fun _ => ((w.near b.at_ sight fun i t => alive t && w.hostile b.owner i)[0]?).map (·.1)
    if let some u := prey.bind w.thing? then
      let n := v.length
      let e := v.unit
      let want := (u.at_ - b.at_).unitOr e
      let angle := Angle.degrees (max (-1) (min 1 (e.dot want))).acos
      let most := turn*dt
      v := if angle ≤ most then want.scale n else (Blockout.Frame.spin ((e.cross want).unitOr up) most e).scale n
  if let .returns := s.flight then
    if s.life/2 ≤ b.age then if let some o := w.thing? b.owner then v := (o.at_ - b.at_).unitOr v |>.scale s.speed
  if s.curve != 0 then v := Blockout.Frame.spin up (s.curve*dt) v
  if s.gain != 0 then v := v.unitOr {} |>.scale (max 0 (v.length + s.gain*dt))
  if s.drop != 0 then v := v - up.scale (s.drop*dt)
  for a in w.areas do
    if 0 < a.density && 0 < a.drag && a.holds w.gravity w.time b.at_ then
      let slip := a.flow - v
      v := v + slip.scale (min 0.5 (a.drag*(1 + slip.length)*a.density/s.density*dt))
  return v

/-- The bodies that the way from `p` along `dir` meets, in their order, up to the first wall. The last result is this wall. -/
private def path (w : World) (b : Flying) (bodies : Array (Id × Thing)) (p dir : Vec) (far : Float) : Array (Id × Float × Vec) × Option Sight := Id.run do
  let carrier := root w.things b.owner
  let own (i : Id) : Bool := i == b.owner || i == carrier || root w.things i == carrier && i != carrier
  let wall := if b.shot.ghost || far ≤ 0 then none else w.ray p dir far fun i => own i || (w.thing? i).any alive
  let far := (wall.map (·.way)).getD far
  let limbs := w.marks.any (·.stat == "stretch")
  let mut found := #[]
  for (i,t) in bodies do
    let d := t.at_ - p
    if limbs && !own i then
      if let some v := limb? w i then
        -- A limb is a row of balls, one for each 20 centimeters.
        let n := max 1 (v.length/0.2).ceil.toUInt64.toNat
        let met := (List.range n).findSome? fun m =>
          let e := d + v.scale ((m.real + 1)/n.real)
          let k := max 0 (min far (e.dot dir))
          if (e - dir.scale k).length ≤ b.shot.radius + 0.15 then some k else none
        if let some k := met then
          if b.hurts w i then found := found.push (i,k,p + dir.scale k)
          continue
    let k := max 0 (min far (d.dot dir))
    let reach := t.reach + b.shot.radius
    if reach*reach < (d - dir.scale k).dot (d - dir.scale k) || own i || !b.hurts w i then continue
    -- A thin shot needs an exact ray. A wide one compares the nearest point of its way with the shape.
    let hit := t.parts.foldl (init := (none : Option Float)) fun m q =>
      let way := if 0 < b.shot.radius || far ≤ 0 then
          (if (q.shape.gap ((q.place t).toLocal (p + dir.scale k))).1 ≤ b.shot.radius then some k else none)
        else (rayShape q.shape (q.place t) p dir far).map (·.1)
      match m,way with | some a,some c => some (min a c) | none,x => x | x,none => x
    if let some k := hit then found := found.push (i,k,p + dir.scale k)
  return (found.qsort fun a b => a.2.1 < b.2.1 || a.2.1 == b.2.1 && a.1 < b.1,wall)

/-- The end of a shot: a blast and new shots. -/
private def finish (shots : List Shot) (w : World) (b : Flying) : Array Change × Array Flying := Id.run do
  let s := b.shot
  let mut out := #[]
  let mut more := #[]
  if 0 < s.blast then
    out := out.push (.event {kind := "burst",who := some b.owner,at_ := b.at_,what := s.name,amount := s.blast})
    for (i,gap) in w.near b.at_ s.blast fun i t => alive t && (s.self || b.hurts w i) do
      let some t := w.thing? i | continue
      let d := t.at_ - b.at_
      -- A wall between the blast and the body stops it.
      if 0.05 < d.length && (w.ray b.at_ d.unit d.length fun j => j == i || (w.thing? j).any alive).isSome then continue
      let part := 1 + (s.edge-1)*max 0 (gap/s.blast)
      out := out ++ (harm w b i t.at_ (d.unitOr (w.up b.at_)) b.at_ s.harm part).1
  if let some (name,n,angle) := s.splits then
    if let some c := shots.find? (·.name == name) then
      let up := w.up b.at_
      let flat := (level up b.aim).unitOr (up.cross ⟨0.6,0.8,0⟩)
      for k in [0:n] do
        more := more.push (c.fly b.owner (b.at_ - b.aim.scale 0.02) (Blockout.Frame.spin up (angle*(k.real - (n.real-1)/2)) flat) b.power none)
  return (out,more)

/-- One tick of a shot: the changes, the shot if it goes on, and new shots. -/
private def advance (shots : List Shot) (w : World) (bodies : Array (Id × Thing)) (b : Flying) : Array Change × Option Flying × Array Flying := Id.run do
  let s := b.shot
  let dt := w.tick
  let home := ((w.thing? b.owner).map (·.at_)).getD b.at_
  let age := b.age + dt
  let (p,step,v,aim) : Vec × Vec × Vec × Vec := match s.flight with
    | .orbit d turn => let up := w.up home; let e := Blockout.Frame.spin up (turn*age) ((level up b.aim).unitOr (up.cross ⟨0.6,0.8,0⟩)); (home + e.scale d,{},{},b.aim)
    | .carried => (home,{},{},if s.beam then ((w.thing? b.owner).map (·.frame.ex)).getD b.aim else b.aim)
    | _ => let v := b.steer w dt; (b.at_,v.scale dt,v,v.unitOr b.aim)
  let (dir,far) := if s.beam then (aim,s.range) else (step.unitOr aim,step.length)
  let mut b := {b with at_ := p,velocity := v,aim,age}
  let mut out := #[]
  let (found,wall) := if s.arms < age then path w b bodies p dir far else (#[],if far ≤ 0 || s.ghost then none else (path w b #[] p dir far).2)
  let mut ended := false
  let mut stop := far
  for (i,k,q) in found do
    if b.hits.any fun (j,t) => j == i && (s.pulse ≤ 0 || w.time < t + s.pulse - 1e-9) then continue
    let away := if s.beam || 0 < far then dir else ((((w.thing? i).map (·.at_)).getD p) - p).unitOr dir
    let (c,answer) := harm w b i q away (if s.beam || s.speed != 0 && s.flight matches .free then q - dir else home) s.amount (s.faded (b.way + k))
    out := out ++ c
    b := {b with hits := (i,w.time) :: b.hits.filter (·.1 != i)}
    if answer == .misses || 0 < s.pulse then continue
    if answer == .turned then
      -- The defender sends it back, and now it belongs to the defender.
      if s.beam || s.speed == 0 then ended := true; break
      let back := (home - q).unitOr (-dir)
      return (out,some {b with owner := i,target := some b.owner,at_ := q,velocity := back.scale s.speed,aim := back,hits := [(i,w.time)],age := 0},#[])
    if 0 < b.pierce then b := {b with pierce := b.pierce-1,power := b.power*s.fade}
    else if 0 < b.chain then
      let next := (w.near q s.leap fun j t => alive t && w.hostile b.owner j && !b.hits.any (·.1 == j))[0]?
      if let some u := next.bind fun (j,_) => w.thing? j then
        let e := (u.at_ - q).unitOr dir
        return (out,some {b with at_ := q,aim := e,velocity := e.scale s.speed,chain := b.chain-1,power := b.power*s.fade},#[])
      ended := true; stop := k; break
    else ended := true; stop := k; break
  if !ended then
    if let some x := wall then
      if !s.beam then
        if 0 < b.bounce then
          let v := b.velocity - x.normal.scale ((1 + s.keep)*b.velocity.dot x.normal)
          b := {b with bounce := b.bounce-1,velocity := v,aim := v.unitOr b.aim,hits := []}
          stop := max 0 (x.way - 0.01)
        else ended := true; stop := max 0 (x.way - 0.01)
  if !s.beam then b := {b with at_ := p + dir.scale stop,way := b.way + stop}
  if let .returns := s.flight then if s.life/2 ≤ age && (home - b.at_).length ≤ s.speed*dt + 0.5 then return (out,none,#[])
  if 0 < s.near && s.arms < age && bodies.any fun (i,t) => b.hurts w i && (t.at_ - b.at_).length ≤ s.near + t.reach then ended := true
  if ended || s.life ≤ age || s.range ≤ b.way then
    let (c,more) := finish shots w b
    return (out ++ c,none,more)
  return (out,some b,#[])

/-- Warn the bodies that the shot can reach within `warn` seconds. -/
private def warn (w : World) (seconds : Float) (bodies : Array (Id × Thing)) (b : Flying) : Array Change × Flying := Id.run do
  let n := b.velocity.length
  let arms := b.shot.arms - b.age
  let mut out := #[]
  let mut b := b
  for (i,t) in bodies do
    if t.legs ≤ 0 then continue
    let d := t.at_ - b.at_
    let time := if n < 0.1 then arms else d.dot b.velocity/(n*n)
    let wide := t.reach + max b.shot.radius (if b.shot.blast ≤ 0 then 0 else b.shot.blast) + 0.3
    if time < 0 || seconds < time || n < 0.1 && arms ≤ 0 then continue
    let miss := d - b.velocity.scale time
    if wide*wide < miss.dot miss || b.warned.contains i || !b.hurts w i then continue
    out := out.push (.event {kind := "incoming",who := some b.owner,whom := some i,at_ := b.at_,amount := time,what := b.shot.name})
    b := {b with warned := i :: b.warned}
  return (out,b)

/-- Enemy shots that come close in this tick wear each other out. -/
private def clashes (w : World) (l : Array Flying) : Array Change × Array Flying := Id.run do
  if l.countP (0 < ·.rest) < 2 then return (#[],l)
  let mut out := #[]
  let mut l := l
  for i in [0:l.size] do
    for j in [i+1:l.size] do
      let (a,b) : Flying × Flying := (l.getD i default,l.getD j default)
      if a.rest ≤ 0 || b.rest ≤ 0 || !w.hostile a.owner b.owner then continue
      -- The moment of the tick at which they are nearest to each other.
      let d := b.at_ - a.at_
      let v := (b.velocity - a.velocity).scale w.tick
      let k := if v.dot v < 1e-12 then 0 else max 0 (min 1 (-(d.dot v)/v.dot v))
      if max 0.1 (a.shot.radius + b.shot.radius) < (d + v.scale k).length then continue
      let less := min a.rest b.rest
      out := out.push (.event {kind := "clash",who := some a.owner,whom := some b.owner,at_ := a.at_ + a.velocity.scale (w.tick*k),what := a.shot.name,amount := less})
      l := (l.set! i {a with rest := a.rest - less}).set! j {b with rest := b.rest - less}
  return (out,l.filter fun b => b.shot.clash ≤ 0 || 0 < b.rest)

/-- What others can see of a shot on its way: where it flies, where its beam goes, and the ground that it will burn. -/
private def Flying.shown (w : World) (b : Flying) : Array Change := Id.run do
  let s := b.shot
  let wait := max 0 (s.arms - b.age)
  let x : Threat := {at_ := b.at_,velocity := b.velocity,radius := max 0.05 s.radius,due := wait,source := some b.owner,kind := s.name,amount := s.amount*b.power}
  let mut out := #[]
  if 0 < s.amount || !s.gives.isEmpty then
    if s.beam then
      let far := ((w.ray b.at_ b.aim (min 100 s.range) fun i => i == b.owner || (w.thing? i).any alive).map (·.way)).getD (min 100 s.range)
      out := out ++ along b.at_ b.aim far x
    else out := out.push (.threat x)
  if 0 < s.blast then
    let left := s.life - b.age
    let x := {x with radius := s.blast,amount := s.harm*b.power}
    if 0 < s.near then out := out.push (.threat {x with radius := s.near})
    else if b.velocity.length < 1 then out := out.push (.threat {x with due := left,velocity := {}})
    else if left < 1.5 then out := out.push (.threat {x with due := left,velocity := {},at_ := b.at_ + b.velocity.scale left})
  return out

/-- All shots of the world. Each one shows itself in the table `threats`. `early` is the time of the warning in seconds. -/
def shots (list : List Shot) (early : Float := 0.6) : Rule (Array Flying) := .keep "shots" (fun _ => #[]) fun w l => Id.run do
  let mut out : Array Change := #[]
  let mut l := l
  for o in w.orders do
    if o.verb != "launch" then continue
    let some s := list.find? (·.name == o.what) | continue
    let some t := w.thing? o.who | continue
    l := l.push (s.fly o.who t.at_ (o.aim.unitOr t.frame.ex) o.amount o.target ((t.support.map (·.velocity)).getD {}))
    out := out.push (.event {kind := "launched",who := some o.who,whom := o.target,at_ := t.at_,what := s.name})
  if l.isEmpty then return (out,l)
  let bodies := w.all.filter fun (_,t) => alive t && !t.parts.isEmpty
  let (c,kept) := clashes w l
  out := out ++ c
  let mut going := #[]
  for b in kept do
    let (c,next,more) := advance list w bodies b
    out := out ++ c
    if let some b := next then
      if 0 < early && !b.shot.beam then
        let (c,b) := warn w early bodies b
        out := out ++ c
        going := going.push b
      else going := going.push b
    going := going ++ more
  for b in going do out := out ++ b.shown w
  return (out,going)

end Gamelib.World.Rules.Fight
