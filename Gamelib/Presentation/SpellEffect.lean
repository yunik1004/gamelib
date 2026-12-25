import Gamelib.Interaction.SRGB

/-! Check that the picture of a skill tells the truth: where it hits, when it hits and how much it matters.

The rules follow the ideas of the [VFX guide of League of Legends](https://ricocc.github.io/lol-vfx-style-guide/en.html). An effect shows its
true area, warns before it hits, fades soon after the hit and is not louder than a more important one. Lengths are meters and times are seconds.
The checks read the plan of an effect and not a rendered picture. -/

namespace Gamelib.SpellEffect

/-- A place on the ground around the caster, who looks along the first axis. -/
inductive Area where
  | disc (x y radius : Float)
  /-- A strip that begins at a point and is `width` wide. `turn` is an angle to the left in degrees. -/
  | strip (x y length width : Float) (turn : Float := 0)
  /-- A part of a disc around the caster, `angle` degrees wide. -/
  | fan (radius angle : Float) (turn : Float := 0)
  deriving Repr, BEq, Inhabited

namespace Area
private def radians (d : Float) : Float := d*3.141592653589793/180

/-- Meters from a point to the area. The number is negative inside. -/
def gap : Area → Float × Float → Float
  | disc x y r,(a,b) => ((a-x)*(a-x) + (b-y)*(b-y)).sqrt - r
  | strip x y l w t,(a,b) =>
    let (c,s) := ((radians t).cos,(radians t).sin)
    let u := ((a-x)*c + (b-y)*s - l/2).abs - l/2
    let v := ((b-y)*c - (a-x)*s).abs - w/2
    let out := ((max 0 u)*(max 0 u) + (max 0 v)*(max 0 v)).sqrt
    if 0 < out then out else max u v
  | fan r angle t,(a,b) =>
    let d := (a*a + b*b).sqrt
    let turn := (b.atan2 a - radians t)
    let turn := (turn - 2*3.141592653589793*(turn/(2*3.141592653589793)).round).abs - radians angle/2
    if 360 ≤ angle then d - r else max (d - r) (if turn < 1.5707963267948966 then d*turn.sin else d)

/-- Square meters. -/
def size : Area → Float
  | disc _ _ r => 3.141592653589793*r*r
  | strip _ _ l w _ => l*w
  | fan r a _ => 3.141592653589793*r*r*(min 360 a)/360

/-- No point of the area is farther from the caster. -/
def reach : Area → Float
  | disc x y r => (x*x+y*y).sqrt + r
  | strip x y l w _ => (x*x+y*y).sqrt + l + w/2
  | fan r _ _ => r

def valid : Area → Bool
  | disc x y r => (x+y+r).isFinite && 0 < r
  | strip x y l w t => (x+y+l+w+t).isFinite && 0 < l && 0 < w
  | fan r a t => (r+a+t).isFinite && 0 < r && 0 < a

/-- Points of a square grid in the area, 80 along its longest reach. -/
def points (a : Area) : List (Float × Float) :=
  let r := a.reach
  let axis := (List.range 81).map fun i : Nat => r*(i.toFloat - 40)/40
  (axis.flatMap fun x => axis.map fun y => (x,y)).filter fun p => a.gap p ≤ 0
end Area

/-- The time and the place at which the rules of the game apply the skill. -/
structure Strike where
  start : Float
  stop : Float
  area : Area
  deriving Repr, BEq, Inhabited

/-- `focus` tells the player what to do. `detail` belongs to the theme and must stay behind it. -/
inductive Role where | focus | detail deriving DecidableEq, Repr, Inhabited

/-- One part of the picture. The opacity rises from `start` to `full`, stays until `fade` and ends at `stop`. -/
structure Layer where
  name : String
  role : Role := .focus
  area : Area
  color : RGB
  opacity : Float := 1
  start : Float
  full : Float
  fade : Float
  stop : Float
  deriving Repr, Inhabited

def Layer.at_ (l : Layer) (t : Float) : Float :=
  if t < l.start || l.stop < t then 0
  else if t < l.full then l.opacity*(t-l.start)/(l.full-l.start)
  else if t ≤ l.fade then l.opacity
  else l.opacity*(l.stop-t)/(l.stop-l.fade)

/-- `rank` is the importance for the game, for example 0 for a plain attack and 3 for an ultimate. -/
structure Skill where
  name : String
  rank : Nat
  strikes : List Strike
  layers : List Layer
  deriving Repr, Inhabited

/-- The demands of a game. `react` is the time that a player needs to leave an area. `linger` is the longest time
that a part of the picture stays after the last strike. `tolerance` is the greatest error of an edge. A layer
with less opacity than `seen` counts as not visible. -/
structure Demands where
  react : Float := 0.5
  linger : Float := 0.6
  tolerance : Float := 0.3
  seen : Float := 0.3
  /-- The colors of the ground on which the skill must be visible. -/
  grounds : List RGB
  /-- The smallest contrast ratio between a focus layer and each ground. -/
  contrast : Rat := 2
  deriving Repr, Inhabited

/-- The brightest channel of a color, from zero to one. Artists call it the value. -/
def value (c : RGB) : Float := (max c.red (max c.green c.blue)).toNat.toFloat/255
def saturation (c : RGB) : Float :=
  let low := (min c.red (min c.green c.blue)).toNat.toFloat/255
  if value c == 0 then 0 else (value c - low)/value c
/-- Degrees on the color wheel. A gray color has none. -/
def hue? (c : RGB) : Option Float :=
  let (r,g,b) := (c.red.toNat.toFloat,c.green.toNat.toFloat,c.blue.toNat.toFloat)
  let top := max r (max g b)
  let span := top - min r (min g b)
  if span == 0 then none else
    let h := if top == r then (g-b)/span else if top == g then 2 + (b-r)/span else 4 + (r-g)/span
    some (60*(if h < 0 then h+6 else h))

/-- A problem names the skill and its layer. -/
inductive Issue where
  /-- The areas, the times, an opacity or the colors of the grounds do not make sense. -/
  | bad (part : String)
  | noFocus
  /-- The skill hits this point, but no focus layer shows it at this time before the hit. -/
  | hidden (x y time : Float)
  /-- The layer shows danger at this point, but the skill never hits it. -/
  | overstates (layer : String) (x y : Float)
  /-- Nothing begins with this strike, so the hit looks like the warning. -/
  | silent (time : Float)
  /-- The layer stays visible for too long after the last strike. -/
  | lingers (layer : String)
  /-- The focus layer is too similar to this ground, or the comparison stays uncertain. -/
  | faint (layer : String) (ground : RGB)
  /-- Black and white belong to the ground and to the interface. -/
  | extreme (layer : String)
  /-- The detail layer is louder than each focus layer. -/
  | distracts (layer : String)
  /-- Two strong layers with opposite hues compete for attention. -/
  | clash (a b : String)
  deriving Repr, BEq

/-- `a` is at least as strong as `b` in size, opacity, saturation and value, and clearly stronger in one of them.
Two layers that win in different ways have no order, so the check stays silent about them. -/
def Layer.louder (a b : Layer) : Bool :=
  let pairs := [(a.area.size,b.area.size),(a.opacity,b.opacity),(saturation a.color,saturation b.color),(value a.color,value b.color)]
  pairs.all (fun (x,y) => y ≤ x) && pairs.any fun (x,y) => 1.1*y < x

namespace Skill
variable (s : Skill) (d : Demands)

def focus : List Layer := s.layers.filter (·.role == .focus)

private def broken : List Issue :=
  (if s.strikes.all fun h => h.area.valid && h.start ≤ h.stop && (h.start+h.stop).isFinite then [] else [.bad "strikes"]) ++
  (s.layers.filterMap fun l =>
    if l.area.valid && l.start ≤ l.full && l.full ≤ l.fade && l.fade ≤ l.stop && (l.start+l.stop).isFinite && 0 < l.opacity && l.opacity ≤ 1
      then none else some (.bad l.name)) ++
  (if d.grounds.isEmpty || !([d.react,d.linger,d.tolerance,d.seen].all fun x => 0 ≤ x && x.isFinite) then [.bad "demands"] else [])

/-- The first point of each strike that the picture does not show in time. -/
private def hidden : List Issue := s.strikes.filterMap fun h =>
  let points := h.area.points
  (List.range 6).findSome? fun i : Nat =>
    let t := h.start - d.react*(1 - i.toFloat/5)
    let shown := s.focus.filter fun l => d.seen ≤ l.at_ t
    (points.find? fun p => shown.all fun l => d.tolerance < l.area.gap p).map fun (x,y) => .hidden x y t

private def exact (l : Layer) : Rat := ((l.opacity*1000).round.toUInt64.toNat : Rat)/1000

/-- Rules for all skills, also for those without a strike. -/
private def shared : List Issue :=
  (s.focus.flatMap fun l => d.grounds.filterMap fun g =>
    if SRGB.inkContrast l.color g (exact l) d.contrast == .pass then none else some (.faint l.name g)) ++
  (s.layers.filterMap fun l => if value l.color ≤ 0.02 || (0.98 ≤ value l.color && saturation l.color ≤ 0.02) then some (.extreme l.name) else none) ++
  (s.layers.filterMap fun l => if l.role == .detail && !s.focus.isEmpty && s.focus.all l.louder then some (.distracts l.name) else none) ++
  (s.layers.zipIdx.flatMap fun (a,i) => s.layers.zipIdx.filterMap fun (b,j) =>
    let strong (l : Layer) := 0.5 ≤ l.opacity && 0.5 ≤ saturation l.color
    let opposite := match hue? a.color,hue? b.color with
      | some x,some y => 150 ≤ (x-y).abs && (x-y).abs ≤ 210
      | _,_ => false
    if i < j && strong a && strong b && opposite && a.start < b.stop && b.start < a.stop then some (.clash a.name b.name) else none)

/-- Problems of one skill. Areas are compared at grid points, so a smaller gap can stay unseen. -/
def issues : List Issue :=
  let broken := s.broken d
  if !broken.isEmpty then broken else
  if s.strikes.isEmpty then s.shared d else
  if s.focus.isEmpty then [.noFocus] else
  let last := s.strikes.foldl (fun m h => max m h.stop) (-1e9)
  s.hidden d ++
  (s.focus.filterMap fun l => (l.area.points.find? fun p => l.area.gap p < 0 && s.strikes.all fun h => d.tolerance < h.area.gap p).map
    fun (x,y) => .overstates l.name x y) ++
  (s.strikes.filterMap fun h => if s.layers.any fun l => (l.start - h.start).abs ≤ 0.05 then none else some (.silent h.start)) ++
  (s.layers.filterMap fun l => if d.seen ≤ l.at_ (last + d.linger) then some (.lingers l.name) else none) ++ s.shared d
end Skill

/-- Pairs of skills in which the less important one is louder: its loudest layer beats every layer of the other one. -/
def upstaged (skills : List Skill) : List (String × String) := skills.flatMap fun a => skills.filterMap fun b =>
  if a.rank < b.rank && a.layers.any (fun l => !b.layers.isEmpty && b.layers.all l.louder) then some (a.name,b.name) else none

/-- A skill that begins at a time and at a place of the fight. Its direction is an angle to the left in degrees. -/
structure Cast where
  skill : Skill
  time : Float := 0
  x : Float := 0
  y : Float := 0
  turn : Float := 0
  deriving Repr, Inhabited

/-- A point of the ground as the caster sees it. -/
def Cast.local_ (c : Cast) (p : Float × Float) : Float × Float :=
  let a := c.turn*3.141592653589793/180
  let (x,y) := (p.1-c.x,p.2-c.y)
  (x*a.cos + y*a.sin,y*a.cos - x*a.sin)
def Cast.global (c : Cast) (p : Float × Float) : Float × Float :=
  let a := c.turn*3.141592653589793/180
  (c.x + p.1*a.cos - p.2*a.sin,c.y + p.1*a.sin + p.2*a.cos)

/-- Warnings that other skills cover. The list runs from the lowest picture to the highest. A result names the hidden skill, the skill
above it, and the share of the warned area that is covered during the last `react` seconds before a strike. Several
layers of one skill add up. The check reports a share above `most`. -/
def covered (casts : List Cast) (d : Demands) (most : Float := 0.25) : List (String × String × Float) :=
  casts.zipIdx.flatMap fun (a,i) => (casts.zipIdx.filter fun (_,j) => i < j).filterMap fun (b,_) =>
    let share := a.skill.strikes.foldl (init := (0 : Float)) fun m h =>
      let points := h.area.points.map fun p => b.local_ (a.global p)
      let count := points.length.toFloat
      (List.range 6).foldl (init := m) fun m (k : Nat) =>
        let t := a.time + h.start - d.react*(1 - k.toFloat/5) - b.time
        -- The part of the light from below that still passes.
        let live := b.skill.layers.filterMap fun l => if 0 < l.at_ t then some (l.area,1 - l.at_ t) else none
        let blind := points.filter fun p => live.foldl (fun v (a,x) => if a.gap p ≤ 0 then v*x else v) 1 < 1 - d.seen
        if count == 0 then m else max m (blind.length.toFloat/count)
    if most < share then some (a.skill.name,b.skill.name,share) else none

end Gamelib.SpellEffect
