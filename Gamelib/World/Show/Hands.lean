import Gamelib.Interaction.BodyPlay.Basic
import Gamelib.World.Rule

/-! Hands and a head that move like those of a person: with a greatest speed, a greatest change of the speed and an arm of a certain length, and an arm that gets tired. A hand is an ordinary body of
the world with a mass. So it pushes crates, presses plates, stops at walls and gives touches, and every rule and cue works with it.

A limb has the tie `limb` to its body and the fact `limb` with its name, for example `left` or `head`. The order `limb` of the body moves it: `what` is the name and `aim` the way from the middle of
the body. Without an order it rests. A tracked hand of a player with a headset and the hand of a computer player use the same order.

Stats of a limb: `joint x`, `joint y` and `joint z` are the place of its joint ahead, to the left and above the middle of the body, `joint long` is its length in meters, `quick` its speed in meters
per second, `haste` the change of the speed in meters per second squared, `raise` and `across` are how far it goes above the joint and past the middle, in meters. The meter `tired` goes from 0 to 1
and takes up to half of the push.

Limits: there is no elbow, and the body does not feel the push of its hands. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- Points of tiredness for each second, as in `BodyPlay.Toil`, as parts of one. `hold` counts for a straight arm, `over` is the factor above the joint, `move` counts for one meter per second and
`rest` goes away. -/
structure Toil where
  hold : Float := 0.014
  over : Float := 1.7
  move : Float := 0.006
  rest : Float := 0.007
  deriving Repr, BEq, Inhabited

/-- The joint of a limb in the world. -/
def joint (t limb : Thing) : Vec := t.at_ + t.frame.dir ⟨limb.base "joint x",limb.base "joint y",limb.base "joint z"⟩

/-- The nearest place to `p` that the limb reaches. -/
def reachable (t limb : Thing) (p : Vec) (up : Vec := Vec.up) : Vec :=
  let j := joint t limb
  let out := t.frame.ey.scale (if limb.base "joint y" < 0 then -1 else 1)
  let d := p - j
  let least := -(limb.base "joint y").abs - limb.base "across" 10
  let d := if d.dot out < least then d + out.scale (least - d.dot out) else d
  let d := d - up.scale (max 0 (d.dot up - limb.base "raise" 10))
  let arm := limb.base "joint long" 0.7
  if d.length ≤ arm then j + d else j + d.unit.scale arm

/-- The seconds that a limb needs for a way from rest to rest, in meters. -/
def travel (limb : Thing) (long : Float) : Float :=
  let (speed,push) := (limb.base "quick" 3,limb.base "haste" 28)
  if long*push ≤ speed*speed then 2*(long/push).sqrt else long/speed + speed/push

/-- How far the tool of a limb reaches ahead of the hand, in meters. -/
def tool (limb : Thing) : Float := limb.parts.foldl (fun m p => max m p.frame.at_.x) 0

/-- The rule for all limbs. -/
def limbs (toil : Toil := {}) : Rule Unit := .each "limbs" (fun t => t.ties.any (·.2.1 == "limb")) fun w i h => Id.run do
  let some (b,_,_) := h.ties.find? (·.2.1 == "limb") | return #[]
  let some t := w.thing? b | return #[.remove i]
  let name := (h.fact? "limb").getD ""
  let j := joint t h
  let up := w.up t.at_
  let arm := h.base "joint long" 0.7
  let goal := match w.orders.find? fun o => o.who == b && o.verb == "limb" && o.what == name with
    | some o => t.at_ + o.aim
    | none => j + t.frame.ex.scale (0.3*arm) - up.scale (if name == "head" then 0 else 0.8*arm)
  let goal := reachable t h goal up
  let d := goal - h.at_
  let n := d.length
  let weak := 1 - 0.5*h.level "tired"
  let push := w.stat i "haste" 28*weak
  let speed := min (w.stat i "quick" 3) (min ((2*push*n).sqrt) (n/w.tick))
  let want := (if n < 1e-6 then {} else d.scale (speed/n)) + t.velocity - h.velocity
  let most := push*w.tick
  let kick := if want.length ≤ most then want else want.unit.scale most
  let arms := h.at_ - j
  let held := toil.hold*(min 1 ((level up arms).length/arm))*(if 0 < arms.dot up then toil.over else 1)
  let own := (h.velocity - t.velocity).length
  return #[.kick i (kick - (w.pull h.at_).scale (w.stat i "weight" 1*w.tick)),.face i (heading up t.frame.ex),.fill i "tired" ((held + toil.move*own*own - toil.rest)*w.tick)]

private def meters (x : Nat) : Float := x.real/1000

/-- A hand with the measures of a player. `middle` is the height of the middle of the body thing above its feet, and `body` its number. `tool` is the length of a tool that points ahead. The hand
passes through its own body because it is small and not solid. Give `solid` for a hand that pushes things. -/
def hand (p : BodyPlay.Body) (side : BodyPlay.Side) (body : Id) (at_ : Vec) (middle : Float) (tool : Float := 0) (solid : Bool := false) : Thing :=
  let name := if side == .left then "left" else "right"
  let y := meters (p.height*p.shape.wide/1000)
  {name := s!"{name} hand",kind := "hand",mass := 0.5,upright := true,solid,frame := {at_}
   parts := #[{shape := .ball 0.05}] ++ if 0 < tool then #[{shape := .box ⟨tool,0.04,0.04⟩,frame := {at_ := ⟨tool/2,0,0⟩}}] else #[]
   ties := [(body,"limb",1)],facts := [("limb",name)],meters := [("tired",⟨0,1,0⟩)]
   stats := [("joint x",0),("joint y",if side == .left then y else -y),("joint z",meters p.shoulder - middle),("joint long",meters p.arm),("quick",meters p.speed),("haste",meters p.push),
     ("raise",meters (p.arm*p.raise/1000)),("across",meters (p.arm*p.cross/1000)),("take",0)]}

/-- The head as a limb that ducks and leans. -/
def head (p : BodyPlay.Body) (body : Id) (at_ : Vec) (middle : Float) : Thing where
  name := "head"
  kind := "head"
  mass := 1
  upright := true
  solid := false
  frame := {at_}
  parts := #[{shape := .ball 0.12}]
  ties := [(body,"limb",1)]
  facts := [("limb","head")]
  stats := [("joint x",0),("joint z",meters p.eye - middle),("joint long",meters (max p.duck p.lean)),("quick",meters p.headSpeed),("haste",meters p.headPush),("raise",0),("take",0)]

end Gamelib.World.Show
