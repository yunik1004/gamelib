import Gamelib.Simulation.Horde.Tick
import Gamelib.Verification.Balance.Players

/-! Computer players for `Horde`. A player gets a `View` and never the world. The view holds only things on the screen that have been there for the time of reaction of the player. The player decides only now and then,
looks at a limited number of dangers, and thinks that everything flies on in a line. So it does not know the next volley, the dice or a shot that curves. These players are guesses of a designer and not records of people. -/

namespace Gamelib.Horde

/-! ## What a player sees -/

/-- Something that can hurt, with its last step. `wait` counts the ticks before it can hurt. A beam has a length and an angle. -/
structure Threat where
  x : Int
  y : Int
  dx : Int
  dy : Int
  radius : Nat
  harm : Nat
  wait : Nat := 0
  length : Nat := 0
  angle : Int := 0
  deriving Repr, Inhabited

/-- An enemy on the screen. -/
structure Target extends Threat where
  kind : Nat
  percent : Nat
  deriving Repr, Inhabited

structure View where
  time : Nat
  /-- The ticks of the whole game, for the clocks of the own weapons. -/
  all : Nat
  me : Hero
  /-- The places of the other heroes, and whether they are up. -/
  mates : Array (Point × Bool) := #[]
  foes : Array Target
  shots : Array Threat
  loot : Array (Nat × Point)
  stage : Stage
  /-- The ways around the walls, which a person sees on the screen. -/
  maps : Array Way := #[]
  deriving Inhabited

/-- What the hero `i` sees with a time of reaction of `late` ticks. -/
def look (g : @& Horde) (w : @& World) (i late : Nat) : View := Id.run do
  let me := w.heroes[i]!
  let (vx,vy) := g.rules.view
  let on := fun (x y : Int) (r : Nat) => (x-me.x).natAbs ≤ vx+r && (y-me.y).natAbs ≤ vy+r
  let mut foes := Array.emptyWithCapacity w.foes.size
  for e in w.foes do
    if e.health != 0 && late ≤ e.age && on e.x e.y e.foe.radius then
      let known := e.turned+late ≤ e.age
      let rush := match (match e.stage with | some p => p.gait | none => e.foe.gait) with | .charge _ _ n .. => n | _ => 0
      let (dx,dy) := if e.mood = 1 && known then scaled (me.x-e.x) (me.y-e.y) rush else if e.mood = 2 && !known then scaled e.dx e.dy e.foe.speed else (e.dx,e.dy)
      -- A rush starts at the end of its warning, so its line starts farther back.
      let wait : Int := if e.mood = 1 && known then e.left else 0
      foes := foes.push {x := e.x-dx*wait, y := e.y-dy*wait, dx, dy, radius := e.foe.radius, harm := part e.foe.touch e.rage, wait := wait.toNat, kind := e.kind, percent := e.health*100/max 1 e.full}
  let mut shots := Array.emptyWithCapacity w.balls.size
  for b in w.balls do
    if late ≤ b.age && on b.x b.y (b.radius+b.shot.length) then
      let s := b.shot
      -- A player sees the edge of a blast on the ground if the shot does not move.
      let still := s.speed = 0 && 0 < s.blast
      shots := shots.push {x := b.x, y := b.y, dx := b.vx, dy := b.vy, radius := if still then max b.radius s.blast else b.radius, harm := max b.damage (if still then part s.blastDamage b.might else 0), wait := if still && b.damage = 0 then b.life-b.age else s.arms-b.age, length := s.length, angle := b.angle}
  let loot := w.loot.filterMap fun l => if l.to.isNone && on l.x l.y 0 then some (l.kind,(l.x,l.y)) else none
  let mates := (w.heroes.mapIdx fun k h => (k,h.at_,h.up)).filterMap fun (k,p,up) => if k = i then none else some (p,up)
  return {time := w.time, all := w.all, me, mates, foes, shots, loot, stage := g.stage w.stage, maps := w.maps}

/-! ## Skill, style and plan -/

/-- The skill of a computer player. `late` is its reaction and `every` the time between two decisions, both in ticks. It looks `ahead` ticks forward at the `attention` nearest dangers. `margin` and `blur` count tenths of
a tick of its own walk: the distance that it wants to keep, and the greatest error of its guess. `aim` is the greatest error of its hand. It sees the moment for a power in `casts` of 100 decisions. -/
structure Skill where
  late : Nat
  every : Nat
  ahead : Nat
  attention : Nat
  margin : Nat := 20
  blur : Nat := 0
  aim : Nat := 0
  casts : Nat := 100
  /-- How much it looks for the side with the fewest enemies, in percent of `Style.shy`. -/
  outlook : Nat := 100
  deriving Repr, DecidableEq, Inhabited

/-- Three skills for a game with `second` ticks in a second. -/
def Skill.fresh (second : Nat) : Skill := {late := second*40/100, every := max 1 (second*30/100), ahead := second*6/10, attention := 7, margin := 15, blur := 20, aim := 120, casts := 40, outlook := 30}
def Skill.practiced (second : Nat) : Skill := {late := second*30/100, every := max 1 (second*20/100), ahead := second*9/10, attention := 12, margin := 25, blur := 12, aim := 40, casts := 80}
def Skill.strong (second : Nat) : Skill := {late := second*20/100, every := max 1 (second*15/100), ahead := second*8/10, attention := 28, margin := 25, blur := 4, aim := 15}

/-- What a player wants beside its life. The numbers are weights of a direction, and a sure hit weighs 1000. -/
structure Style where
  /-- Go to pickups, go away from crowds, and go to the own place. -/
  greed : Nat := 160
  shy : Nat := 90
  home : Option Point := none
  homely : Nat := 60
  /-- Come nearer to an enemy that is farther away than this distance. -/
  near : Nat := 1000000
  eager : Nat := 80
  /-- Use slow steps if they are safer. -/
  focus : Bool := false
  /-- Do not walk at all. -/
  still : Bool := false
  /-- Do not avoid anything. -/
  blind : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- How a player chooses upgrades and gear. The first entry of `wants` that is in the offer wins. If there is none, the player asks for another offer while it can. Then it takes the upgrade with the greatest guess
`Kit.force` times `Kit.body` if it is `greedy`, and else one by chance. It takes an upgrade of `avoids` only if there is no other one. -/
structure Plan where
  wants : List String := []
  avoids : List String := []
  greedy : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A computer player. `think` gives the order for the next `every` ticks. It gets the game for its public data, such as the gifts of a pickup. `pick` answers an offer with a position, or with nothing for another offer. Each entry of an offer holds the hero after this choice. `wear` compares the present hero with the hero after the change. -/
structure Player where
  name : String := ""
  late : Nat
  every : Nat
  think : Horde → View → Lab.Mind → Order × Lab.Mind
  pick : Hero → Array (Upgrade × Thunk Hero) → Lab.Mind → Option Nat × Lab.Mind
  wear : Hero → Hero → Bool := fun old new => old.kit.force*old.kit.body < new.kit.force*new.kit.body
  deriving Inhabited

/-! ## Decisions -/

/-- The distance of the middle of a hero from a threat at its nearest moment, if both go on in a line, and the ticks up to it. The distance stops at `most`. -/
@[inline] private def Threat.miss (t : Threat) (x y cx cy : Int) (ahead most : Nat) : Int × Nat :=
  let px := t.x-x
  let py := t.y-y
  let vx := t.dx-cx
  let vy := t.dy-cy
  let n := square vx vy
  let dot := -(px*vx+py*vy)
  let best := if n = 0 || dot ≤ 0 then 0 else dot.toNat/n
  let k := max t.wait (min ahead best)
  let qx := px+vx*k
  let qy := py+vy*k
  -- A greater distance than `most` needs no root.
  if t.length = 0 then (let n := square qx qy; if most*most ≤ n then most else root n,k) else
    -- The nearest point of a beam.
    let d := heading t.angle 1000
    let along := max 0 (min (t.length : Int) (-(qx*d.1+qy*d.2)/1000))
    ((Horde.length (qx+d.1*along/1000) (qy+d.2*along/1000) : Int),t.wait)

/-- The danger of a walk. A sure hit counts 1000 and more. `slack` is the distance that the player wants to keep. -/
private def danger (l : @& Array Threat) (x y cx cy : Int) (radius health slack ahead : Nat) (blur : Int) : Nat := l.foldl (init := 0) fun n t =>
  if ahead < t.wait then n else
  let (d,k) := t.miss x y cx cy ahead (slack+t.radius+radius+blur.natAbs)
  let gap := d-(t.radius+radius : Nat)+blur
  if (slack : Int) ≤ gap then n else
  let weight := 60+min 200 (200*t.harm/max 1 health)
  let soon := 2*ahead-k
  if gap < 0 then n+(1000+500*soon/max 1 ahead)*weight/100 else n+(300*(slack-gap.toNat)/max 1 slack)*soon*weight/(200*max 1 ahead)

/-- A walk leads into one of the threats. -/
private def caught (l : @& Array Threat) (x y cx cy : Int) (radius ahead : Nat) : Bool := l.any fun t => t.wait ≤ ahead && (t.miss x y cx cy ahead (t.radius+radius+1)).1 ≤ (t.radius+radius : Nat)

/-- The nearest threats, up to `count`. -/
private def nearestThreats (l : Array Threat) (x y : Int) (reach count : Nat) : Array Threat := Id.run do
  let mut out : Array (Int × Threat) := #[]
  for t in l do
    -- A threat that comes nearer counts as nearer.
    let d : Int := (length (t.x-x) (t.y-y) : Int)-t.radius-t.length
    if d ≤ reach+(t.dx.natAbs+t.dy.natAbs)*8 then out := out.push (d,t)
  if out.size ≤ count then return out.map (·.2)
  return ((out.qsort fun a b => a.1 < b.1).extract 0 count).map (·.2)

/-- The directions that a computer player tries. -/
private def ways : Array Int := (Array.range 16).map fun (k : Nat) => (225*k : Int)

/-- The use of a pickup for a player, as a weight for its distance. -/
private def Pickup.worth (p : Pickup) (h : Hero) : Nat := p.gifts.foldl (init := 0) fun n x => n+match x with
  | .wit _ => 2 | .mend k => if h.health+k ≤ h.kit.health || 2*h.health < h.kit.health then 8 else 0 | .gold _ => 1 | .fuel _ => if h.fuel < h.kit.fuel then 2 else 0 | .pull | .storm _ | .offer | .item => 8

/-- The number of enemies on the screen within a distance. -/
def View.within (v : View) (far : Nat) : Nat := v.foes.countP fun e => let q := far+e.radius; square (e.x-v.me.x) (e.y-v.me.y) ≤ q*q

private def Moment.now (v : View) (caught : Bool) : Moment → Bool
  | .danger => caught
  | .crowd n far => n ≤ v.within far
  | .target far => 1 ≤ v.within far
  | .weak p => v.me.health*100 < p*v.me.kit.health

/-- The nearest enemy with its distance and whether the hero sees it, and the danger in each of 16 directions. An enemy behind a wall comes first only if there is no other one. -/
private def scan (s : Skill) (v : View) (shy : Nat) : Option (Nat × Bool × Target) × Array Nat := Id.run do
  let h := v.me
  let (x,y) := h.at_
  let long := Condition.over h.statuses (·.speed) h.kit.speed*s.ahead+1
  let mut sides := Array.replicate 16 0
  -- A target behind a wall counts only if there is no other one.
  let mut first : Option (Nat × Bool × Target) := none
  for e in v.foes do
    let (dx,dy) := (e.x-x,e.y-y)
    let n := length dx dy
    let r := n-e.radius
    if first.all fun f => r < f.1 || !f.2.1 then
      let open_ := v.stage.sees (x,y) (e.x,e.y)
      if first.all fun f => if f.2.1 = open_ then r < f.1 else open_ then first := some (r,open_,e)
    if 0 < e.harm && 0 < shy && r < 4*long then
      let k := ((angle dx dy+112)/225%16).toNat
      sides := sides.modify k (·+100*long/(r+long))
  return (first,sides)

/-- The wishes of the player as one direction with a weight. `way` gives the next place on the way to a point. The second part is the exact direction of a way around a wall, because a gap can be
between two of the 16 directions. -/
private def wishes (g : @& Horde) (style : Style) (v : View) (way : Point → Point) (first : Option (Nat × Bool × Target)) : Point × Array (Int × Point) := Id.run do
  let h := v.me
  let (x,y) := h.at_
  let speed := Condition.over h.statuses (·.speed) h.kit.speed
  let mut lead : Array (Int × Point) := #[]
  let mut wx : Int := 0
  let mut wy : Int := 0
  if 0 < style.greed && !v.loot.isEmpty then
    let best := v.loot.foldl (init := (0,(0,0))) fun best (k,p) =>
      let n := (((g.pickups[k]?).map fun q => q.worth h).getD 0)*1000000/(length (p.1-x) (p.2-y)+4*speed)
      if best.1 < n then (n,p) else best
    if 0 < best.1 then
      let p := way best.2
      let v := scaled (p.1-x) (p.2-y) style.greed
      wx := wx+v.1
      wy := wy+v.2
  -- Help another hero who is down.
  if g.rules.raise.isSome then
    if let some (p,_) := v.mates.find? (!·.2) then
      let p := way p
      let v := scaled (p.1-x) (p.2-y) 300
      wx := wx+v.1
      wy := wy+v.2
  if let some p := style.home then
    let d := length (p.1-x) (p.2-y)
    if 4*speed < d then
      let p := way p
      let v := scaled (p.1-x) (p.2-y) style.homely
      wx := wx+v.1
      wy := wy+v.2
  if let some (r,open_,e) := first then
    -- A weapon with a fixed direction wants its target in this line.
    match h.kit.weapons.findSome? fun w => match w.aim,w.hand with | .fixed a,.auto | .fixed a,.held => if w.count*w.spread < 3000 then some a else none | _,_ => none with
    | some a =>
      let d := heading a 1000
      let side := ((e.x-x)*d.2-(e.y-y)*d.1)/1000
      if e.radius/2 < side.natAbs then
        let v := scaled (d.2*side.sign) (-d.1*side.sign) style.eager
        wx := wx+v.1
        wy := wy+v.2
    | none => if style.near < r || !open_ then
        let p := way (e.x,e.y)
        if p != (e.x,e.y) then lead := #[(angle (p.1-x) (p.2-y),p)]
        -- A walk around walls needs a stronger will than a walk over open ground.
        let v := scaled (p.1-x) (p.2-y) (if p == (e.x,e.y) then style.eager else 2*style.eager)
        wx := wx+v.1
        wy := wy+v.2
  return ((wx,wy),lead)

/-- Compare standing still with walks in 16 directions and along `lead` by their dangers, the walls and the wishes. The answer holds the worth, the direction, whether the hero walks slowly, and the
place at which it stops. -/
private def walk (s : Skill) (style : Style) (v : View) (threats : Array Threat) (shy : Nat) (sides : Array Nat) (pull : Point) (lead : Array (Int × Point)) (m : Lab.Mind) :
    (Int × Option Int × Bool × Option Point) × Lab.Mind := Id.run do
  let h := v.me
  let (x,y) := h.at_
  let (wx,wy) := pull
  let speed := Condition.over h.statuses (·.speed) h.kit.speed
  let slack := s.margin*speed/10
  let mut mind := m
  let mut best : Int × Option Int × Bool × Option Point := (0,none,false,none)
  let (blur,m) := mind.roll (2*s.blur*speed/10+1)
  mind := m
  let calm := danger threats x y 0 0 h.kit.radius h.health slack s.ahead ((blur : Int)-s.blur*speed/10)
  best := (-(calm : Int),none,false,none)
  for slow in (if style.focus then [false,true] else [false]) do
    let speed := if slow then part speed h.kit.focus else speed
    for (a,stop) in ways.map (·,none) ++ lead.map (fun (a,p) => (a,some p)), k in [0:17] do
      let i := if k < 16 then k else ((a+112)/225%16).toNat
      let c := heading a speed
      let (blur,m) := mind.roll (2*s.blur*speed/10+1)
      mind := m
      let n := danger threats x y c.1 c.2 h.kit.radius h.health slack s.ahead ((blur : Int)-s.blur*speed/10)
      -- A wall soon ends the walk.
      let far : Int := s.ahead/2+1
      let end_ : Point := match stop with
        | some q => if (length (q.1-x) (q.2-y) : Int) ≤ speed*far then q else (x+c.1*far,y+c.2*far)
        | none => (x+c.1*far,y+c.2*far)
      let wall : Int := if v.stage.free (x+c.1) (y+c.2) h.kit.radius then (if v.stage.free end_.1 end_.2 h.kit.radius then 0 else 90) else 900
      let wish := (c.1*wx+c.2*wy)/(max 1 speed : Nat)
      let same : Int := if h.face = a then 15 else 0
      let crowd := if shy = 0 then 0 else (2*sides[i]!+sides[(i+1)%16]!+sides[(i+15)%16]!)*shy/200
      let value := wish+same-wall-(n+min crowd (5*shy) : Nat)
      if best.1 < value then best := (value,some a,slow,stop)
  return (best,mind)

/-- The place at which the hand aims. It leads the target by the time of the flight. -/
private def aimAt (s : Skill) (h : Hero) (e : Target) (mind : Lab.Mind) : Point × Lab.Mind :=
  let (x,y) := h.at_
  let fast := (h.kit.weapons.findSome? fun w => if w.aim matches .hand && 0 < w.shot.speed then some w.shot.speed else none).getD 1000000
  let k : Int := length (e.x-x) (e.y-y)/max 1 fast
  let (err,m) := mind.roll (2*s.aim+1)
  let (dx,dy) := (e.x+e.dx*k-x,e.y+e.dy*k-y)
  let p := heading (angle dx dy+err-s.aim) (length dx dy)
  ((x+p.1,y+p.2),m)

/-- The first power that is ready in its moment. `hit` tells that the next step ends in a danger. -/
private def castOf (s : Skill) (v : View) (hit : Bool) (m : Lab.Mind) : Option Nat × Lab.Mind := Id.run do
  let h := v.me
  let mut mind := m
  let mut cast := none
  for k in [0:h.kit.weapons.size] do
    let w := h.kit.weapons[k]!
    let c := h.clocks[k]!
    if cast.isNone && w.hand == .power && c.ready ≤ v.all+s.every && w.cost ≤ h.fuel && c.stock != some 0 && w.moment.now v hit then
      let (t,m) := mind.roll 100
      mind := m
      if t < s.casts then cast := some k
  return (cast,mind)

/-- One decision: a walk, a target and maybe a power. -/
def decide_ (g : @& Horde) (s : Skill) (style : Style) (v : View) (m : Lab.Mind) : Order × Lab.Mind :=
  let h := v.me
  let (x,y) := h.at_
  let speed := Condition.over h.statuses (·.speed) h.kit.speed
  let slack := s.margin*speed/10
  -- The next place on the way, for example around a wall.
  let way := fun (p : Point) => toward v.maps v.stage.toFlatGround h.kit.radius (x,y) p
  let reach := 2*speed*s.ahead+slack
  let threats := if style.blind then #[] else nearestThreats (v.shots ++ (v.foes.filter fun e => 0 < e.harm).map (·.toThreat)) x y reach s.attention
  -- Dangers that no walk can meet in time count nothing, so they need no further look.
  let threats := threats.filter fun t => t.length != 0 || (length (t.x-x) (t.y-y) : Int) ≤ ((t.radius+h.kit.radius+slack+2*s.blur*speed/10+(length t.dx t.dy+speed+2)*(s.ahead+1)+2 : Nat) : Int)
  let shy := part style.shy s.outlook
  let (first,sides) := scan s v shy
  let (pull,lead) := wishes g style v way first
  let ((_,go,slow,stop),mind) := if style.still then ((0,none,false,none),m) else walk s style v threats shy sides pull lead m
  let step := match go with | some a => heading a (if slow then part speed h.kit.focus else speed) | none => (0,0)
  let hit := (h.kit.weapons.any (·.hand == .power)) && caught threats x y step.1 step.2 h.kit.radius s.ahead
  let (aim,mind) := match first with | some (_,_,e) => aimAt s h e mind | none => ((x+1,y),mind)
  let (cast,mind) := castOf s v hit mind
  ({go, stop, slow, aim, fire := first.any (·.2.1), cast},mind)

/-- The answer of a plan to an offer. -/
def Plan.pick (p : Plan) (h : Hero) (offer : Array (Upgrade × Thunk Hero)) (m : Lab.Mind) : Option Nat × Lab.Mind :=
  match p.wants.findSome? fun n => offer.findIdx? (·.1.name == n) with
  | some k => (some k,m)
  | none =>
    if !p.wants.isEmpty && 0 < h.rerolls then (none,m) else
    let good := (Array.range offer.size).filter fun k => !p.avoids.contains offer[k]!.1.name
    let good := if good.isEmpty then Array.range offer.size else good
    if p.greedy then (Lab.best? good fun k => let h := (offer[k]!.2).get; ((h.kit.force+1)*h.kit.body : Nat),m) else
    let (k,m) := m.roll good.size
    (good[k]?,m)

/-- A computer player with a skill, a style and a plan. -/
def pilot (s : Skill) (style : Style := {}) (plan : Plan := {}) (name : String := "pilot") : Player :=
  {name, late := s.late, every := max 1 s.every, think := fun g => decide_ g s style, pick := plan.pick}

end Gamelib.Horde
