import Gamelib.World.Rules.FightTool

/-! Low bodies, and bodies on the floor that a friend can help up.

* `stances` makes a body lower while an order or a stat asks for it: a crouch, a slide, a lying body. The body of the world really changes, so a high blow, a shot and a low roof find the new one.
* `downs` lays somebody down instead of a death. The meter `blood` then tells the seconds that are left, and a friend with the order `help` ends it in time.

Limits: a low body changes its shape at once. The sides of a body that lies down are not tested for room. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- The order `verb`, given in each tick, or the stat `stance:VERB` above zero make the body lower. `tall` is the part of its height that is left, without the legs. `mods` changes stats meanwhile. -/
structure Stance where
  verb : String := "crouch"
  tall : Float := 0.5
  mods : List (String × Float × Float) := [("walk",0.5,0),("jump",0,0)]
  /-- The body lies along the ground: its height becomes its length, and its legs take no room below it. `tall` does not count then. -/
  flat : Bool := false
  deriving Repr, BEq, Inhabited

/-- The same parts with this part of their height. Nothing gets lower than it is wide. -/
def lowered (parts : Array Part) (k : Float) : Array Part := parts.map fun p =>
  {p with
    shape := match p.shape with
      | .capsule r h => .capsule r (max (2*r) (h*k))
      | .cylinder r h => .cylinder r (h*k)
      | .box s => .box {s with z := s.z*k}
      | x => x
    frame := {p.frame with at_ := {p.frame.at_ with z := p.frame.at_.z*k}}}

/-- The same body on the ground, with the head forward. A round part becomes a box. -/
def lying (parts : Array Part) : Array Part := parts.map fun p =>
  let at_ : Vec := ⟨p.frame.at_.z,p.frame.at_.y,-p.frame.at_.x⟩
  {p with
    shape := match p.shape with
      | .capsule r h | .cylinder r h => .box ⟨h,2*r,2*r⟩
      | .box s => .box ⟨s.z,s.y,s.x⟩
      | x => x
    frame := {p.frame with at_}}

/-- The body in this stance. -/
def Stance.body (s : Stance) (parts : Array Part) : Array Part := if s.flat then lying parts else lowered parts s.tall

/-- The length of the legs in this stance. A few centimeters stay, so that the body still walks. -/
def Stance.legs (s : Stance) (legs : Float) : Float := if s.flat then min legs 0.05 else legs

/-- The memory holds the body of everybody who is low, and the verb of the stance. A body gets up only if there is room over it. -/
def stances (list : List Stance := [{}]) : Rule (Array (Id × Array Part × Float × String)) := .keep "stances" (fun _ => #[]) fun w l => Id.run do
  let mut out := #[]
  let mut next := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || !t.upright || t.parts.isEmpty then continue
    let old := (l.find? (·.1 == i)).map (·.2)
    let wish := list.find? fun s => 0 < w.stat i s!"stance:{s.verb}" || able w i && w.orders.any fun o => o.who == i && o.verb == s.verb
    let whole := (old.map (·.1)).getD t.parts
    let legs := (old.map (·.2.1)).getD t.legs
    let up := over w t
    let free (s : Option Stance) : Bool :=
      let tall := (s.map (·.legs legs)).getD legs
      let need := ({t with parts := (s.map (·.body whole)).getD whole,legs := tall} : Thing).stand*2 - tall
      -- From the middle of the body: the height that it needs, less what lies below the middle.
      let here := t.stand*2 - t.legs
      need ≤ here + 1e-3 || (w.ray t.at_ up (need - t.stand) fun j => j == i || root w.things j == i).isNone
    let now := match old with | some (_,_,v) => list.find? (·.verb == v) | none => none
    let s := if free wish then wish else now
    if s.map (·.verb) != now.map (·.verb) then
      out := out.push (.parts i (match s with | some s => s.body whole | none => whole))
      let tall := (s.map (·.legs legs)).getD legs
      if tall != t.legs then out := out.push (.legs i tall)
    if let some s := s then
      for (stat,times,plus) in s.mods do out := out.push (.mark {who := i,stat,times,plus})
      next := next.push (i,whole,legs,s.verb)
  return (out,next)

/-- Somebody on the floor has `time` seconds, and each further harm takes `harm` of them. A friend within `reach` meters needs `help` seconds and brings back the part `heals` of the meter.
With `alone` the time is over as soon as no friend stands. `walk` is the factor for a crawl. -/
structure Down where
  time : Float := 20
  harm : Float := 5
  help : Float := 3
  reach : Float := 1
  heals : Float := 0.3
  alone : Bool := true
  walk : Float := 0.2
  deriving Repr, BEq, Inhabited

/-- A thing with the stat `downs` goes down when its `meter` is empty. The mark `downed` tells it, and the stat `stance:lie` asks for a low body. Let `mortal "blood"` end its life, and not
`mortal` of the same meter. Events: `downed`, `revived`. The memory holds the seconds of help. -/
def downs (d : Down := {}) (meter : String := "health") : Rule (Array (Id × Float)) := .keep "downs" (fun _ => #[]) fun w l => Id.run do
  let mut out := #[]
  let mut l := l
  let empty := w.events.filterMap fun e => if e.kind == "empty" && e.what == meter then e.who.map (·,e) else none
  for (i,_) in empty do
    let some t := w.thing? i | continue
    if t.base "downs" ≤ 0 then continue
    -- One point stays, so that further harm shows.
    out := out.push (.fill i meter 1)
    if l.any (·.1 == i) then out := out.push (.fill i "blood" (-d.harm)) else
      l := l.push (i,0)
      out := out ++ #[.meter i "blood" (some ⟨d.time,d.time,0⟩),.event {kind := "downed",who := some i,whom := (w.hits.find? (·.target == i)).bind (·.source),at_ := t.at_}]
  let mut next := #[]
  for (i,done) in l do
    let some t := w.thing? i | continue
    let friend (j : Id) (u : Thing) : Bool := j != i && !u.gone && u.side == t.side && t.side != "" && able w j && !l.any (·.1 == j)
    let helpers := w.orders.countP fun o => o.verb == "help" && o.target == some i && (w.thing? o.who).any fun u => friend o.who u && (u.at_ - t.at_).length ≤ d.reach + t.reach + u.reach
    let done := if 0 < helpers then done + helpers.real*w.tick else max 0 (done - w.tick)
    if d.help ≤ done then
      let most := ((t.meter? meter).map (·.most)).getD 0
      out := out ++ #[.fill i meter (d.heals*most - t.level meter),.meter i "blood" none,.event {kind := "revived",who := some i,at_ := t.at_}]
      continue
    let lost := d.alone && !w.things.zipIdx.any fun (u,j) => 0 < u.legs && friend j u
    if (t.meter? "blood").isSome then out := out.push (.fill i "blood" (if lost then -1e9 else if 0 < helpers then 0 else -w.tick))
    for (stat,times,plus) in ([("act",0,0),("walk",d.walk,0),("jump",0,0),("downed",1,1),("stance:lie",1,1)] : List (String × Float × Float)) do out := out.push (.mark {who := i,stat,times,plus})
    next := next.push (i,done)
  return (out,next)

end Gamelib.World.Rules.Fight
