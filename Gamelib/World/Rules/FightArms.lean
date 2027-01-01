import Gamelib.World.Rules.FightDanger

/-! Weapons: a magazine, a reload, bursts, pellets, an error of the aim that grows with each shot, a draw, and a recoil that really pushes. The rule decides when a weapon fires and where it
points. What flies is the affair of others: it only gives the order `launch`.

Orders: `fire` with `aim`. `what` names a weapon, and without it the fact `hand` or `worn:hand` counts. `reload` fills the magazine. `draw` takes the weapon `what` into the hand. Somebody has a
weapon if a good or a
stat of its name is above zero, so a ship or a tower can have one too. The meter `NAME:mag` holds the rounds in the magazine.

Limits: a weapon shoots at most once in a tick, so use pellets for a faster one. Rules for goods decide how a weapon wears out, by the event `fire`. A shot starts at the middle of the shooter and
not at a muzzle. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- A weapon. Times are seconds, and angles are degrees to each side. -/
structure Weapon where
  name : String
  /-- The kind of shot for the order `launch`, and the number of pellets with `fan` degrees between them. -/
  shot : String
  count : Nat := 1
  fan : Float := 0
  /-- The time between two uses, the shots of one use and the time between them. -/
  every : Float := 0.5
  burst : Nat := 1
  gap : Float := 0.1
  /-- One press gives one use. Without it the weapon goes on while the order stays. -/
  single : Bool := false
  /-- Rounds of the magazine, and the time to fill it. `ammo` is the good that fills it, or each shot takes it if there is no magazine. Without a good there are always new rounds. With `shells` a
  reload puts in one round after the other. -/
  magazine : Nat := 0
  reload : Float := 2
  shells : Bool := false
  ammo : Option String := none
  cost : List (String × Float) := []
  /-- The error of the aim at rest, the error that each shot adds, the most of it and the loss of it in a second, and the error for each meter per second of the own way over the ground. -/
  spread : Float := 0
  kick : Float := 0
  most : Float := 10
  calm : Float := 10
  moving : Float := 0
  /-- Seconds of a full draw. The shot leaves when the order ends, with the part of the draw as its force. -/
  pull : Float := 0
  /-- Newton seconds that push the shooter back for each shot. -/
  recoil : Float := 0
  /-- Seconds until the weapon is in the hand. -/
  swap : Float := 0.3
  /-- Meters from which others hear it. -/
  loud : Float := 60
  deriving Repr, BEq, Inhabited

/-- The name of the meter of the magazine. -/
def Weapon.mag (a : Weapon) : String := a.name ++ ":mag"
/-- Somebody has the weapon, as a good or as a stat. -/
def Weapon.owned (a : Weapon) (w : World) (i : Id) : Bool := (w.thing? i).any fun t => 0 < t.count a.name || 0 < t.base a.name

/-- The state of one weapon of one owner. `left` counts the shots of the running burst, and `heat` is the error that the last shots have added. `fills` is the end of a reload. -/
structure Trigger where
  who : Id
  weapon : Nat
  ready : Float := 0
  left : Nat := 0
  next : Float := 0
  aim : Vec := {}
  target : Option Id := none
  heat : Float := 0
  fills : Option Float := none
  pulled : Float := 0
  /-- The order was there in the last tick. -/
  held : Bool := false
  deriving Repr, Inhabited

private def refill (a : Weapon) (w : World) (t : Trigger) (u : Thing) : Array Change × Trigger :=
  let m := u.level a.mag
  let want : Float := if a.shells then min 1 (a.magazine.real - m) else a.magazine.real - m
  let n : Float := match a.ammo with | some g => min want (u.count g).real | none => want
  if n ≤ 0 then (#[],{t with fills := none}) else
  let rounds := n.toUInt64.toNat
  let pay : Array Change := match a.ammo with | some g => #[.deal [⟨some t.who,none,g,rounds⟩]] | none => #[]
  (pay.push (.fill t.who a.mag n),{t with fills := if a.shells && m + n < a.magazine.real && a.ammo.all (fun g => rounds < u.count g) then some (w.time + a.reload) else none})

/-- One shot leaves. -/
private def shoot (a : Weapon) (w : World) (t : Trigger) (u : Thing) (d : Lab.Dice) : Array Change × Trigger × Lab.Dice := Id.run do
  let i := t.who
  let ground : Vec := (u.support.map (·.velocity)).getD {}
  let wrong := a.spread + t.heat + a.moving*(u.velocity - ground).length + w.stat i "spread"
  let up := over w u
  let (aim,d) := astray t.aim wrong d up
  let mut out := #[.event {kind := "fire",who := some i,whom := t.target,at_ := u.at_,what := a.name,amount := a.loud}]
  let force := w.stat i "power" 1*(if 0 < a.pull then max 0.1 (min 1 (t.pulled/a.pull)) else 1)
  for k in [0:a.count] do
    let e := Blockout.Frame.spin up (a.fan*(k.real - (a.count.real-1)/2)) aim
    out := out.push (.order {who := i,verb := "launch",aim := e,target := t.target,what := a.shot,amount := force})
  if 0 < a.magazine then out := out.push (.fill i a.mag (-1))
  else if let some g := a.ammo then out := out.push (.deal [⟨some i,none,g,1⟩])
  for (m,x) in a.cost do out := out.push (.fill i m (-x))
  if 0 < a.recoil && 0 < u.mass && u.on.isNone then out := out.push (.kick i (aim.scale (-a.recoil/u.mass)))
  let left := t.left-1
  return (out,{t with left,next := w.time + a.gap,ready := if left == 0 then w.time + a.every else t.ready,heat := min a.most (t.heat + a.kick),pulled := 0},d)

/-- One weapon of one owner in one tick. -/
private def handle (a : Weapon) (w : World) (t : Trigger) (u : Thing) (o : Option Order) (load : Bool) (d : Lab.Dice) : Array Change × Trigger × Lab.Dice := Id.run do
  let i := t.who
  let mut t := {t with heat := max 0 (t.heat - a.calm*w.tick)}
  let free := able w i && (!busy w i || 0 < t.left)
  if !free then return (#[],{t with left := 0,fills := none,pulled := 0,held := o.isSome},d)
  let mut out := #[]
  if 0 < a.magazine && (u.meter? a.mag).isNone then
    -- A new weapon comes with a full magazine.
    return (#[.meter i a.mag (some {value := a.magazine.real,most := a.magazine.real})],t,d)
  let rounds := if 0 < a.magazine then u.level a.mag else match a.ammo with | some g => (u.count g).real | none => 1
  let spare := a.ammo.all fun g => 0 < u.count g
  if let some at_ := t.fills then
    if at_ ≤ w.time then
      let (c,s) := refill a w t u
      return (c,{s with held := o.isSome},d)
    -- A reload shell by shell stops for a shot.
    if !(a.shells && 1 ≤ rounds && o.isSome) then return (out,{t with held := o.isSome},d)
    t := {t with fills := none}
  let wants := 0 < a.magazine && rounds < a.magazine.real && spare && (load || rounds < 1 && (o.isSome || 0 < t.left))
  if wants then return (#[.event {kind := "reload",who := some i,at_ := u.at_,what := a.name}],{t with fills := some (w.time + a.reload),left := 0,held := o.isSome},d)
  let pays := a.cost.all fun (m,x) => x ≤ u.level m
  if let some o := o then t := {t with aim := o.aim.unitOr u.frame.ex,target := o.target}
  let start := t.left == 0 && t.ready ≤ w.time && if 0 < a.pull then t.held && o.isNone && 0 < t.pulled else o.isSome && !(a.single && t.held)
  if 0 < a.pull && o.isSome then t := {t with pulled := t.pulled + w.tick*w.pace i}
  if start then
    if rounds < 1 || !pays then
      t := {t with ready := w.time + a.every,pulled := 0}
      out := out.push (.event {kind := "dry",who := some i,at_ := u.at_,what := a.name})
    else t := {t with left := max 1 a.burst,next := w.time}
  let mut d := d

  if 0 < t.left && t.next ≤ w.time + 1e-9 then
    if rounds < 1 || !pays then t := {t with left := 0,ready := w.time + a.every} else
      let (c,s,e) := shoot a w t u d
      out := out ++ c
      t := s
      d := e
  return (out,{t with held := o.isSome},d)

/-- Weapons by the orders `fire`, `reload` and `draw`. They only give the order `launch`, so the flight of a shot is the affair of another rule. -/
def arms (list : List Weapon) : Rule (Array Trigger) := .keep "arms" (fun _ => #[]) fun w l => Id.run do
  let weapons := list.toArray
  let mut out := #[]
  let mut l := l.filter fun t => (w.thing? t.who).isSome
  let chosen (o : Order) : Option Nat := do
    let t ← w.thing? o.who
    let name := if o.what != "" then o.what else ((t.fact? "hand").orElse fun _ => t.fact? "worn:hand").getD ""
    if name != "" then weapons.findIdx? (·.name == name) else weapons.findIdx? (·.owned w o.who)
  let mut loads : Array (Id × Nat) := #[]
  let mut fired : Array (Id × Nat × Order) := #[]
  for o in w.orders do
    if o.verb == "draw" then
      if let some k := weapons.findIdx? (·.name == o.what) then
        if let some a := weapons[k]? then if a.owned w o.who && (w.thing? o.who).any (·.fact? "hand" != some a.name) then
          out := out.push (.learn o.who "hand" a.name)
          l := (l.filter fun t => t.who != o.who || t.weapon != k).push {who := o.who,weapon := k,ready := w.time + a.swap}
    else if o.verb == "fire" || o.verb == "reload" then
      if let some k := chosen o then
        if (weapons[k]?).any (·.owned w o.who) then
          if o.verb == "fire" && !fired.any (fun (i,j,_) => i == o.who && j == k) then fired := fired.push (o.who,k,o)
          if o.verb == "reload" then loads := loads.push (o.who,k)
          if !l.any fun t => t.who == o.who && t.weapon == k then l := l.push {who := o.who,weapon := k}
  let mut d := w.dice "arms"
  let mut going := #[]
  for t in l do
    let some a := weapons[t.weapon]? | continue
    let some u := w.thing? t.who | continue
    let (c,s,e) := handle a w t u ((fired.find? fun (i,j,_) => i == t.who && j == t.weapon).map (·.2.2)) (loads.contains (t.who,t.weapon)) d
    out := out ++ c
    d := e
    if a.owned w t.who then going := going.push s
    -- Others see a bow that somebody draws, and the line of a burst. How much harm comes, only the shot tells.
    if 0 < s.left || 0 < s.pulled then
      out := out ++ along u.at_ s.aim 20 {at_ := u.at_,radius := 0.25,due := if 0 < s.left then max 0 (s.next - w.time) else max 0 (a.pull - s.pulled),source := some t.who,kind := a.name}
  return (out,going)

end Gamelib.World.Rules.Fight
