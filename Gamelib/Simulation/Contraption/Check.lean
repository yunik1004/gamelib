import Gamelib.Simulation.Contraption.Run

/-! Find mistakes in the parts, in a mission and in a build before any machine starts. -/

namespace Gamelib.Contraption

/-- A mistake in the parts of a shop. -/
inductive ShopIssue where
  | repeated (name : String)
  /-- A size, a mass, a strength or a cell that is not above zero, or another number below zero. -/
  | badNumber (kind : String)
  /-- A wheel must be as tall as wide. -/
  | oval (kind : String)
  /-- An engine, a motor or a tank names a fuel that the shop does not have. -/
  | noFuel (kind fuel : String)
  /-- No tank of the shop holds the fuel. -/
  | noTank (kind fuel : String)
  /-- An engine and a motor in one part burn different fuels. -/
  | twoFuels (kind : String)
  /-- A motor without a wheel and without a hinge turns nothing. -/
  | idleMotor (kind : String)
  /-- The engine gives more work than its fuel holds, so a machine can gain energy from nothing. -/
  | fromNothing (kind : String)
  /-- The part has no attachment point. -/
  | noPort (kind : String)
  deriving Repr, DecidableEq

/-- The greatest power of an engine for the energy of its fuel in a second. A jet gives half of thrust times jet speed, and a propeller has its greatest power at half of its top speed.
`air` is the density of the air. A propeller in denser air gives more. -/
def Engine.gives (e : Engine) (f : Fuel) (air : Float := 1) : Float :=
  let have_ := e.flow*f.energy
  let power := match e.top with | some top => air*e.thrust*top/4 | none => if f.weight ≤ 0 || e.flow ≤ 0 then 1e18 else e.thrust*e.thrust/(2*e.flow*f.weight)
  if have_ ≤ 0 then 1e18 else power/have_

/-- All mistakes in the parts and fuels. `air` is the greatest density of the air in all worlds of the game. Without it, a propeller that makes energy in denser air stays unseen. -/
def Shop.issues (s : Shop) (air : Float := 1) : List ShopIssue :=
  let names := s.kinds.map (·.name)
  let tanks := s.kinds.filterMap fun k => k.tank.map (·.1)
  ((names.eraseDups.filter fun n => 1 < names.count n).map .repeated) ++
  (if s.cell ≤ 0 || s.fuels.any (fun f => f.weight < 0 || f.energy ≤ 0) then [.badNumber "shop"] else []) ++
  s.kinds.flatMap fun k =>
    let burns := (k.engine.map (·.burns)).toList ++ (k.motor.map (·.burns)).toList
    (if k.mass ≤ 0 || k.strength ≤ 0 || k.wide = 0 || k.tall = 0 || k.drag.x < 0 || k.drag.y < 0 || k.grip < 0 || k.tank.any (·.2 ≤ 0) || k.engine.any (fun e => e.thrust ≤ 0 || e.flow ≤ 0) ||
        k.motor.any (fun e => e.torque ≤ 0 || e.top ≤ 0) || k.link.any (fun l => l.spring < 0 || l.damping < 0 || l.travel < 0) || k.bears.any (· ≤ 0) then [.badNumber k.name] else []) ++
    (if k.round && k.wide ≠ k.tall then [.oval k.name] else []) ++
    ((burns ++ (k.tank.map (·.1)).toList).eraseDups.filter fun f => (s.fuel? f).isNone).map (.noFuel k.name) ++
    (burns.eraseDups.filter (!tanks.contains ·)).map (.noTank k.name) ++
    (if 1 < burns.eraseDups.length then [.twoFuels k.name] else []) ++
    (if k.motor.isSome && !k.round && !k.link.any (!·.slides) then [.idleMotor k.name] else []) ++
    (if k.engine.any fun e => (s.fuel? e.burns).any fun f => 1.001 < e.gives f air then [.fromNothing k.name] else []) ++
    (if k.ports.isEmpty then [.noPort k.name] else [])

/-- A reason why a build cannot start. -/
inductive Fault where
  | unknown (kind : String)
  /-- The mission does not offer this kind. -/
  | closed (kind : String)
  | tooMany (kind : String)
  /-- The build needs exactly one cargo. -/
  | cargo
  | outside (part : Nat)
  | overlap (a b : Nat)
  /-- The part hangs on nothing that leads to the cargo. -/
  | loose (part : Nat)
  /-- A part stands in the flame of an engine. -/
  | flame (engine part : Nat)
  | tooDear (cost : Nat)
  | tooHeavy (mass : Float)
  deriving Repr, BEq

/-- All reasons why the mission refuses this build. An empty list means that it can start. -/
def Mission.faults (s : Shop) (q : Mission) (parts : List Placed) : List Fault := Id.run do
  let l := parts.toArray
  let kinds := l.map fun p => (s.kind? p.kind).getD default
  let mut out : Array Fault := #[]
  for n in (parts.map (·.kind)).eraseDups do
    if (s.kind? n).isNone then out := out.push (.unknown n)
    else if n != q.cargo then match q.opens.lookup n with
      | none => out := out.push (.closed n)
      | some most => if most < parts.countP (·.kind == n) then out := out.push (.tooMany n)
  if parts.countP (·.kind == q.cargo) ≠ 1 then out := out.push .cargo
  let mut pairs : Array (Nat × Nat) := #[]
  for i in [0:l.size] do
    let p := l[i]!
    let (w,h) := kinds[i]!.sizeAt p.turn
    if p.x < 0 || p.y < 0 || q.room.1 < p.x+w || q.room.2 < p.y+h then out := out.push (.outside i)
    for j in [i+1:l.size] do
      let o := l[j]!
      let (v,g) := kinds[j]!.sizeAt o.turn
      if p.x < o.x+v && o.x < p.x+w && p.y < o.y+g && o.y < p.y+h then out := out.push (.overlap i j)
      else if (touching? p o kinds[i]! kinds[j]!).isSome then pairs := pairs.push (i,j)
  for i in [0:l.size] do
    if kinds[i]!.engine.any (·.flame) then
      let p := l[i]!
      let (w,h) := kinds[i]!.sizeAt p.turn
      let (dx,dy) := (Side.down.turned p.turn).step
      for j in [0:l.size] do
        let o := l[j]!
        let (v,g) := kinds[j]!.sizeAt o.turn
        if j ≠ i && kinds[j]!.frees.isNone && p.x+dx < o.x+v && o.x < p.x+dx+w && p.y+dy < o.y+g && o.y < p.y+dy+h then out := out.push (.flame i j)
  let core := (l.findIdx? (·.kind == q.cargo)).getD 0
  let hangs := ((groups l.size (Array.range l.size) pairs).find? (·.contains core)).getD #[]
  for i in [0:l.size] do if !hangs.contains i then out := out.push (.loose i)
  if q.budget < s.costOf parts then out := out.push (.tooDear (s.costOf parts))
  if let some most := q.weight then if most < s.massOf parts then out := out.push (.tooHeavy (s.massOf parts))
  return out.toList

/-- A mistake in a mission. -/
inductive MissionIssue where
  | unknown (kind : String)
  | noCargo
  /-- The budget does not pay for the cargo. -/
  | noMoney
  /-- An engine or a motor is open, but no tank with its fuel. -/
  | dryShop (kind : String)
  /-- The machine starts below the ground. -/
  | buried
  deriving Repr, DecidableEq

/-- All mistakes in a mission, before anybody builds. -/
def Mission.issues (s : Shop) (q : Mission) : List MissionIssue :=
  let open_ := q.opens.map (·.1)
  let kinds := (q.cargo :: open_).filterMap s.kind?
  let holds (f : String) := kinds.any fun k => k.tank.any (·.1 == f)
  let burns (k : Kind) := (k.engine.map (·.burns)).toList ++ (k.motor.map (·.burns)).toList
  let under := q.world.ground.any fun e => let t := q.start.x-e.a.x; let l := e.b.x-e.a.x; 0 < l && 0 ≤ t && t ≤ l && q.start.y < e.a.y+(e.b.y-e.a.y)*t/l-0.05
  ((open_.filter fun n => (s.kind? n).isNone).map .unknown) ++
  (match s.kind? q.cargo with | none => [.noCargo] | some k => if q.budget < k.cost then [.noMoney] else []) ++
  ((kinds.filter fun k => (burns k).any (!holds ·)).map (.dryShop ·.name)) ++
  (if under || (q.world.radius.isSome && q.start.y < -0.05) then [.buried] else [])

end Gamelib.Contraption
