import Gamelib.World.Rules.FightTool

/-! Harm that is on its way, as the table `World.threats` tells it: how near does it come to a body that walks on, and in which direction should the body go?

`Evasion` is the skill of somebody who weaves through many shots. It sees only what is not behind a wall, minds a limited number of threats, and thinks that each one flies on in a line. So a shot
that turns, or the next volley, surprises it.

Limits: a body counts as an upright column. The direction holds for one decision, so a closed trap far ahead is no reason for it to turn back. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- The radius of an upright body. -/
def thick (t : Thing) : Float := t.parts.foldl (init := 0) fun m p => max m ((⟨p.frame.at_.x,p.frame.at_.y,0⟩ : Vec).length + match p.shape with
  | .capsule r _ | .cylinder r _ | .ball r => r
  | .box s => max s.x s.y/2
  | x => x.reach)

/-- The arm or the leg that somebody stretches out in a blow, as a way from the middle of the body. The marks `stretch`, `stretch:x`, `stretch:y` and `stretch:z` tell it, so everybody can hit it. -/
def limb? (w : World) (i : Id) : Option Vec := if w.stat i "stretch" ≤ 0 then none else some ⟨w.stat i "stretch:x",w.stat i "stretch:y",w.stat i "stretch:z"⟩

/-- The smallest gap between a threat and a body that walks with the velocity `go`, and the seconds until then. The harm counts from its `due` on, and the look ends after `ahead` seconds. -/
def approach (w : World) (t : Thing) (go : Vec) (ahead : Float) (x : Threat) : Float × Float :=
  if ahead < x.due then (1e9,ahead) else
  let d := x.at_ - t.at_
  let v := x.velocity - go
  let time := if v.dot v < 1e-9 then x.due else max x.due (min ahead (-(d.dot v)/v.dot v))
  let d := d + v.scale time
  let up := over w t
  let high := max 0 ((d.dot up).abs - (t.stand - t.legs))
  let side := (level up d).length
  ((high*high + (max 0 (side - thick t))*(max 0 (side - thick t))).sqrt - x.radius,time)

/-- It can hurt this body: it is not its own, and does not come from a friend. Somebody who runs for a goal is no harm for a body. -/
def _root_.Gamelib.World.Threat.against (x : Threat) (w : World) (i : Id) (t : Thing) : Bool := x.kind != "leak" && match x.source with
  | none => true
  | some j => i != j && root w.things j != i && (w.things[j]?).all fun u => u.side == "" || u.side != t.side

/-- Nothing stands between the eyes and the threat, and it is in the view. -/
def _root_.Gamelib.World.Threat.seen (x : Threat) (w : World) (i : Id) (t : Thing) : Bool :=
  let d := x.at_ - t.at_
  let n := d.length
  let cone := w.stat i "cone" 360
  (360 ≤ cone || n < 1 || d.within t.frame.ex (cone/2)) &&
    (n < 0.5 || (w.ray t.at_ (d.scale (1/n)) n fun k => k == i || some k == x.source || root w.things k == i).isNone)

/-- Seconds since a flying threat left its sender, as far as the eye can tell. Nothing for a slow one. -/
def _root_.Gamelib.World.Threat.flown? (x : Threat) (w : World) : Option Float :=
  let speed := x.velocity.length
  if speed < 1 then none else some (((x.source.bind w.thing?).map fun u => (x.at_ - u.at_).length/speed).getD 1e9)

/-- Balls along a line, for harm that comes along a ray: a beam, or a gun that aims. They cannot be thinner than half a meter in all, and there are at most 24 of them. -/
def along (at_ dir : Vec) (far : Float) (x : Threat) : Array Change :=
  let n := min 24 (max 1 far.ceil.toUInt64.toNat)
  let gap := far/n.real
  (Array.range n).map fun k => .threat {x with at_ := at_ + dir.scale (gap*(k.real + 0.5)),radius := max x.radius 0.25}

/-- The skill of a body that weaves through harm.
* It minds the `minds` nearest threats and looks `ahead` seconds forward. It wants to keep `margin` meters away.
* `blur` is the greatest error in meters of its guess. -/
structure Evasion where
  minds : Nat := 12
  ahead : Float := 0.8
  margin : Float := 0.3
  blur : Float := 0.1
  deriving Repr, BEq, Inhabited

/-- The danger of a walk. A sure hit counts 1000 and more. -/
private def Evasion.cost (e : Evasion) (w : World) (t : Thing) (l : Array Threat) (error : Float) (go : Vec) : Float := l.foldl (init := 0) fun n x =>
  let (gap,time) := approach w t go e.ahead x
  let gap := gap + error
  if e.margin ≤ gap then n else
  let soon := 1.5 - time/e.ahead
  n + soon*(if gap < 0 then 1000 else 300*(e.margin - gap)/e.margin)

/-- The direction in which the body should go instead of `want`, with a length up to 1. `l` are the threats that it knows, `speed` is its speed, and `free` says where it can step. Without danger it
goes where it wants. -/
def Evasion.way (e : Evasion) (w : World) (t : Thing) (l : Array Threat) (speed : Float) (want : Vec) (free : Vec → Bool) (d : Lab.Dice) : Vec × Lab.Dice := Id.run do
  let near := l.filterMap fun x =>
    let n := (x.at_ - t.at_).length - x.radius - (x.velocity.length + speed)*e.ahead
    if n < e.margin + t.reach then some (n,x) else none
  if near.isEmpty then return (want,d)
  let near := ((if near.size ≤ e.minds then near else near.qsort (·.1 < ·.1)).extract 0 e.minds).map (·.2)
  let (k,d) := d.roll 2001
  let cost := e.cost w t near (e.blur*(k.real - 1000)/1000)
  let plain := cost (want.scale speed)
  if plain ≤ 0 then return (want,d)
  let up := over w t
  let (a,b) := (t.frame.ex,up.cross t.frame.ex)
  let mut best := (want,plain)
  for v in #[({} : Vec)] ++ (Array.range 16).map fun (k : Nat) => let h := Angle.radians (22.5*k.real); a.scale h.cos + b.scale h.sin do
    -- Of two safe ways it takes the one that is nearer to its wish.
    let c := cost (v.scale speed) + 40*(v - want).length
    if c < best.2 && (v.length < 0.1 || free v) then best := (v,c)
  return (best.1,d)

end Gamelib.World.Rules.Fight
