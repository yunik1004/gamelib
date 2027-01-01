import Gamelib.World.Motion

/-! Carry out the changes of all rules together. Hits empty meters, goods change hands, and forces move bodies. These laws are the same for every game. -/

namespace Gamelib.World
open Blockout (Vec Frame Shape)

private def put [BEq K] (l : List (K × V)) (k : K) (v : V) : List (K × V) :=
  if l.any (·.1 == k) then l.map fun (i,x) => if i == k then (i,v) else (i,x) else l ++ [(k,v)]

private def bind_ (l : List (Id × String × Float)) (j : Id) (axis : String) (a : Float) : List (Id × String × Float) :=
  let here (e : Id × String × Float) : Bool := e.1 == j && e.2.1 == axis
  if l.any here then l.map fun e => if here e then (j,axis,e.2.2 + a) else e else l ++ [(j,axis,a)]

def set (w : World) (i : Id) (f : Thing → Thing) : World := {w with things := w.things.modify i fun t => if t.gone then t else f t}
def tell (w : World) (e : Event) : World := {w with events := w.events.push e}

/-- Add to a meter. The events `empty` and `full` tell that it has just reached a limit. The second result is the amount that fitted. -/
def fill (w : World) (i : Id) (meter : String) (amount : Float) : World × Float := match (w.thing? i).bind (·.meter? meter) with
  | none => (w,0)
  | some m =>
    let v := max m.least (min m.most (m.value + amount))
    let w := w.set i fun t => {t with meters := put t.meters meter {m with value := v}}
    let at_ := ((w.thing? i).map (·.at_)).getD {}
    let w := if v == m.least && m.least < m.value then w.tell {kind := "empty",who := some i,at_,what := meter} else w
    (if v == m.most && m.value < m.most then w.tell {kind := "full",who := some i,at_,what := meter} else w,v - m.value)

/-- What happens to a hit at its target. `stopped` is the part that a guard takes away. -/
inductive Defense where
  | misses | turned | lands (stopped : Float)
  deriving Repr, BEq, Inhabited

/-- What a target does about a hit, by its stats `immune`, `parry` and `guard`, see `Hit`. -/
def defense (w : World) (h : Hit) : Defense := match w.thing? h.target with
  | none => .misses
  | some t =>
    if h.kind != "" && 0 < w.stat h.target s!"immune:{h.kind}" then .misses else
    match h.origin with
    | none => .lands 0
    | some o =>
      if 0 < w.stat h.target "immune" then .misses else
      let way := level (w.up t.at_) (o - t.at_)
      if h.breaks || !(way.length < 1e-6 || 0 ≤ way.dot t.frame.ex) then .lands 0 else
      if 0 < w.stat h.target "parry" then .turned else
      let g := w.stat h.target "guard"
      if g ≤ 0 || !(h.stops.isEmpty || h.stops.any fun n => 0 < w.stat h.target s!"guard:{n}") then .lands 0 else .lands (min 1 g)

/-- One hit without what comes back from it. The stats `take` and `take:KIND` of the target multiply it: zero means that the target is safe.
The events `evaded`, `parried` and `guarded` tell what the target did about it, and `hit` tells what it really lost. -/
private def strikeOnce (w : World) (h : Hit) : World := match w.thing? h.target with
  | none => w
  | some t =>
    let full := h.amount*w.stat h.target "take" 1*(if h.kind == "" then 1 else w.stat h.target s!"take:{h.kind}" 1)
    let told (kind : String) (amount : Float) : Event := {kind,who := h.source,whom := some h.target,at_ := h.at_,amount,what := if h.kind == "" then h.cause else h.kind}
    match w.defense h with
    | .misses => w.tell (told "evaded" full)
    | .turned => w.tell (told "parried" full)
    | .lands stopped =>
      let w := if 0 < stopped then w.tell (told "guarded" (full*stopped)) else w
      let amount := full*(1 - stopped)
      let have_ := w.soak.foldl (fun s m => match t.meter? m with | some m => s + (m.value - m.least) | none => s) 0
      let amount := if h.spare || 0 < w.stat h.target "endure" then min amount (max 0 (have_ - 1)) else amount
      let (w,left) := w.soak.foldl (init := (w,amount)) fun (w,left) m => if left ≤ 0 then (w,left) else let (w,done) := w.fill h.target m (-left); (w,left + done)
      let w := if h.push == {} then w else w.set h.target fun t => if t.on.isSome then t else t.struck t.frame.at_ (h.push.scale (1 - stopped))
      {w.tell (told "hit" (amount - left)) with hits := w.hits.push {h with amount := amount - left}}

/-- A hit empties the meters in `soak`, one after the other. The stats `take` and `take:KIND` of the target multiply it: zero means that the target is safe. A target with the stat `endure` keeps at least
one point. The stat `reflect` is the part of a hit from one side that comes back to its source. What comes back does not come back again. -/
def strike (w : World) (h : Hit) : World :=
  let back := w.stat h.target "reflect"
  let after := w.strikeOnce h
  match h.source,h.origin,w.thing? h.target with
  | some i,some _,some t =>
    if back ≤ 0 || i == h.target then after else
      let at_ := ((w.thing? i).map (·.at_)).getD h.at_
      after.strikeOnce {h with source := some h.target,target := i,amount := h.amount*back,at_,push := h.push.scale (-back),origin := some t.at_,cause := "reflect"}
  | _,_,_ => after

/-- Move all gifts of a deal, or none of them. Goods that change hands never appear or disappear on the way. -/
def deal? (things : Array Thing) (gifts : List Gift) : Option (Array Thing) := gifts.foldlM (init := things) fun things g => do
  let things ← match g.source with
    | none => some things
    | some i =>
      let t ← things[i]?
      guard (!t.gone && g.count ≤ t.count g.good)
      some (things.set! i {t with goods := (put t.goods g.good (t.count g.good - g.count)).filter (0 < ·.2)})
  match g.target with
  | none => some things
  | some i =>
    let t ← things[i]?
    guard !t.gone
    some (if g.count == 0 then things else things.set! i {t with goods := put t.goods g.good (t.count g.good + g.count)})

/-- The shortest turn that brings the third axis to `up`, applied to a direction. -/
def lean (up v : Vec) : Vec :=
  if up == Vec.up then v else
    let axis := Vec.up.cross up
    let n := axis.length
    if n < 1e-9 then (if 0 < up.z then v else ⟨v.x,-v.y,-v.z⟩) else Frame.spin (axis.scale (1/n)) (Angle.degrees (n.atan2 up.z)) v

/-- The frame of an upright body at a place, turned to a heading in degrees around the direction up. -/
def upright (at_ : Vec) (heading : Float) (up : Vec := Vec.up) : Frame :=
  let e := lean up (Vec.heading heading)
  ⟨at_,e,up.cross e,up⟩

/-- The heading in degrees of a direction at a place, as `upright` counts it. -/
def heading (up dir : Vec) : Float :=
  let (x,y) := (lean up ⟨1,0,0⟩,lean up ⟨0,1,0⟩)
  Angle.degrees ((dir.dot y).atan2 (dir.dot x))

/-- One event `dealt` for each gift. -/
private def dealt (w : World) (gifts : List Gift) : World :=
  gifts.foldl (fun w g => w.tell {kind := "dealt",who := g.source,whom := g.target,what := g.good,amount := g.count.real}) w

private def refuse (w : World) : List Gift → World
  | g :: _ => w.tell {kind := "refused",who := g.source,whom := g.target,what := g.good,amount := g.count.real}
  | [] => w

private abbrev Forces := Array (Vec × Vec)

private def change : Nat → World × Forces → Change → World × Forces
  | 0,s,_ => s
  | n+1,(w,f),c => match c with
    | .push i force at_ =>
      let r := root w.things i
      let p := (w.things.getD r default).frame.at_
      let arm := (at_.getD (if r == i then p else (w.things.getD i default).frame.at_)) - p
      (w,f.modify r fun (a,t) => (a + force,t + arm.cross force))
    | .kick i v => (w.set i fun t => if t.on.isSome then t else {t with velocity := t.velocity + v},f)
    | .place i g => (w.set i fun t => {t with frame := g,velocity := {},spin := {},on := none,support := none},f)
    | .face i h => (w.set i fun t => if t.upright then {t with frame := upright t.frame.at_ h (w.up t.frame.at_),on := t.on.map fun (j,g) =>
        (j,let p := (w.things.getD j default).frame; let u := upright t.frame.at_ h (w.up t.frame.at_); ⟨g.at_,p.dirLocal u.ex,p.dirLocal u.ey,p.dirLocal u.ez⟩)} else t,f)
    | .order o => ({w with orders := w.orders.push o},f)
    | .hit h => (w.strike h,f)
    -- `apply` collects the marks before, so a mark of this tick cannot change a hit of this tick.
    | .mark _ => (w,f)
    | .fill i m a => ((w.fill i m a).1,f)
    | .meter i k m => (w.set i fun t => {t with meters := match m with | some m => put t.meters k m | none => t.meters.filter (·.1 != k)},f)
    | .deal gifts =>
      match deal? w.things gifts with
      | some things => ({w with things}.dealt gifts,f)
      | none => (w.refuse gifts,f)
    | .pay gifts after => match deal? w.things gifts with
      | some things => after.foldl (change n) ({w with things}.dealt gifts,f)
      | none => (w.refuse gifts,f)
    | .stat i k v => (w.set i fun t => {t with stats := match v with | some v => put t.stats k v | none => t.stats.filter (·.1 != k)},f)
    | .mass i m => (w.set i ({· with mass := m}),f)
    | .tick s => (if 0 < s then {w with epoch := (w.time + w.tick - s,w.steps),tick := s} else w,f)
    | .parts i parts => (w.set i fun t => {({t with parts}).ready with start := t.start},f)
    | .solid i b => (w.set i ({· with solid := b}),f)
    | .legs i h => (w.set i ({· with legs := max 0 h}),f)
    | .threat t => ({w with threats := w.threats.push t},f)
    | .tie i j axis a => (w.set i fun t => {t with ties := bind_ t.ties j axis a},f)
    | .learn i k v => (w.set i fun t => {t with facts := put t.facts k v},f)
    | .side i s => (w.set i ({· with side := s}),f)
    | .drive i d => (w.set i ({· with drive := d}),f)
    | .fix i j => (w.set i fun t => match w.thing? j with
        | some p => if root w.things j == i then t else
          {t with on := some (j,⟨p.frame.toLocal t.frame.at_,p.frame.dirLocal t.frame.ex,p.frame.dirLocal t.frame.ey,p.frame.dirLocal t.frame.ez⟩)}
        | none => t,f)
    | .free i => (w.set i ({· with on := none}),f)
    | .spawn t => (({w with things := w.things.push t.ready,heads := if t.parts.isEmpty then w.heads.push w.things.size else w.heads}).tell {kind := "born",who := some w.things.size,at_ := t.at_,what := t.name},f.push ({},{}))
    | .remove i => match w.thing? i with
      | none => (w,f)
      | some t =>
        let left (u : Thing) : Thing := if u.on.any (·.1 == i) then {u with on := none} else u
        let w : World := {w with things := (w.things.modify i fun t => {t with gone := true}).map left}
        (w.tell {kind := "gone",who := some i,at_ := t.at_,what := t.name},f)
    | .area a => ({w with areas := (w.areas.filter (·.name != a.name)).push a},f)
    | .dry a => ({w with areas := w.areas.filter (·.name != a)},f)
    | .event e => (w.tell e,f)
    | .later s c => if s ≤ 0 then change n (w,f) c else ({w with waiting := w.waiting.push (w.time + max s w.tick,c)},f)

/-- The marks that hold in the next tick. Marks after a payment do not wait for it, so use `later` with a short time for them. -/
private def marksOf : Nat → Array Change → Array Mark
  | 0,_ => #[]
  | n+1,l => l.flatMap fun
    | .mark m => #[m]
    | .later s c => if s ≤ 0 then marksOf n #[c] else #[]
    | _ => #[]

/-- Prepare the things of a new world. The first tick does this too. -/
def ready (w : World) : World := {w with things := w.things.map (·.ready),heads := w.things.zipIdx.filterMap fun (t,i) => if t.parts.isEmpty then some i else none}

/-- Carry out all changes and move the bodies for one tick. -/
def apply (w : World) (changes : Array Change) : World :=
  let (due,waiting) := w.waiting.partition fun (t,_) => t ≤ w.time + w.tick/1000
  let clean := {w with orders := #[],events := #[],hits := #[],threats := #[],waiting}
  let none_ : Forces := Array.replicate w.things.size ({},{})
  -- The marks of the last tick hold for the hits and the movement of this one.
  let all := due.map (·.2) ++ changes
  let marks := marksOf 4 all
  let (w',forces) := all.foldl (change 4) (clean,none_)
  let w' := move w' forces
  {w' with marks,steps := w.steps+1}

end Gamelib.World
