import Gamelib.World.Rules.FightTool

/-! Take somebody into the arms, carry and throw them. A thrown body is a body like any other, so what it hits and how much that hurts is the affair of other rules.

Orders: `grab` takes `target`, or the nearest body in the direction `aim`. `hurl` throws it along `aim`, and `release` lets go. No guard stops a grab. The stat `lift` says how many kilograms
somebody can hold over the head, and how strong a held person is. Somebody without `lift`, for example asleep, cannot break free.

Limits: the mass of a held body does not count on its holder. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- The arms reach `reach` meters from edge to edge. Who is held breaks free after `hold` seconds, times the ratio of the two lifts. A throw of a body with the mass `lift` has the speed
`speed`, a lighter one flies faster up to `most`, and `up` is the part of it that goes up too. Who can still act gets only the part `awake` of this speed. `load` is the greatest mass in
parts of `lift`. The holder walks with the factor `walk` and waits `rest` seconds for the next grab. -/
structure Grip where
  reach : Float := 0.5
  arc : Float := 90
  hold : Float := 2
  load : Float := 1.5
  speed : Float := 5
  most : Float := 9
  up : Float := 0.4
  awake : Float := 0.5
  walk : Float := 0.6
  rest : Float := 1
  cost : List (String × Float) := []
  friends : Bool := false
  deriving Repr, BEq, Inhabited

/-- `left` is the time until the held body breaks free. -/
structure Hold where
  who : Id
  whom : Id
  left : Float
  awake : Bool
  deriving Repr, Inhabited

/-- The speed of a throw. -/
def Grip.throws (g : Grip) (lift mass : Float) (awake : Bool) : Float := min g.most (g.speed*lift/max 1 mass)*(if awake then g.awake else 1)

private def seize (g : Grip) (w : World) (holds : Array Hold) (o : Order) : Array Change × Option Hold := Id.run do
  let i := o.who
  let some t := w.thing? i | return (#[],none)
  let lift := w.stat i "lift"
  let can (j : Id) (u : Thing) : Bool := j != i && 0 < u.mass && u.on.isNone && u.mass ≤ g.load*lift && !holds.any (fun h => h.who == j || h.whom == j) && root w.things j != root w.things i &&
    w.stat j "immune" ≤ 0 && (g.friends || w.hostile i j || u.side == "") && (w.hostile i j || w.stat j "act" 1 ≤ 0 || u.legs ≤ 0 || g.friends) && w.sees i j
  let aim := o.aim.unitOr t.frame.ex
  let found := (w.near t.at_ (g.reach + t.reach) can).find? fun (j,_) => match o.target with
    | some k => j == k
    | none => (w.thing? j).any fun u => (u.at_ - t.at_).struck aim (g.reach + t.reach) g.arc u.reach
  let some (j,_) := found | return (#[],none)
  let some u := w.thing? j | return (#[],none)
  if g.cost.any fun (m,x) => t.level m < x then return (#[],none)
  let pay := g.cost.toArray.map fun (m,x) => .fill i m (-x)
  -- A light body goes over the head, and a heavy one stays where it is.
  let place : Vec := if u.mass ≤ lift then t.at_ + (over w t).scale (t.reach + u.reach + 0.05) else u.at_
  let strong := w.stat j "lift"
  return (pay ++ #[.place j {u.frame with at_ := place},.fix j i,.event {kind := "grabbed",who := some i,whom := some j,at_ := u.at_}],
    some {who := i,whom := j,left := if strong ≤ 0 then 1e9 else g.hold*lift/strong,awake := 0 < w.stat j "act" 1 && 0 < u.legs})

/-- The state: the holds, and when somebody can grab again. -/
def grabs (g : Grip := {}) : Rule (Array Hold × Array (Id × Float)) := .keep "grabs" (fun _ => (#[],#[])) fun w (holds,rests) => Id.run do
  let mut out := #[]
  let mut going := #[]
  let mut rests := rests.filter (w.time < ·.2)
  for h in holds do
    -- Another rule, a death or a change of hands can end a hold.
    let some u := w.thing? h.whom | continue
    if !u.on.any (·.1 == h.who) then continue
    let out_ (kind : String) : Array Change := #[.free h.whom,.event {kind,who := some h.who,whom := some h.whom,at_ := u.at_}]
    let hurl := w.order? h.who "hurl"
    if let some o := hurl then
      -- Legs leave a support only with more than two meters per second.
      if able w h.who then
        let aim := o.aim.unitOr (((w.thing? h.who).map (·.frame.ex)).getD ⟨1,0,0⟩)
        let v := g.throws (w.stat h.who "lift") u.mass h.awake
        out := out ++ out_ "thrown" ++ #[.kick h.whom (aim.scale v + (over w u).scale (max 2.5 (g.up*v)))]
        rests := rests.push (h.who,w.time + g.rest)
        continue
    let left := h.left - w.tick
    if left ≤ 0 || !able w h.who || (w.order? h.who "release").isSome then
      out := out ++ out_ "freed"
      -- It jumps down from the shoulders.
      if let some t := w.thing? h.who then if t.reach < (u.at_ - t.at_).dot (over w t) then out := out.push (.kick h.whom (t.frame.ex.scale 2 + (over w t).scale 2.5))
      rests := rests.push (h.who,w.time + g.rest)
      continue
    out := out ++ #[.mark {who := h.whom,stat := "held",plus := 1},.mark {who := h.who,stat := "walk",times := g.walk}]
    if h.awake then out := out.push (.mark {who := h.whom,stat := "act",times := 0})
    going := going.push {h with left}
  for o in w.orders do
    if o.verb != "grab" || going.any (·.who == o.who) || rests.any (·.1 == o.who) || !able w o.who || busy w o.who then continue
    let (c,h) := seize g w going o
    out := out ++ c
    if let some h := h then going := going.push h
  return (out,(going,rests))

end Gamelib.World.Rules.Fight
