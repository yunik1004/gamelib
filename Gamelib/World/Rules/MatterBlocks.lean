import Gamelib.World.Rules.MatterGoods

/-! Blocks and walls that somebody can dig, place and break, and that fall if nothing carries them. A block is any fixed thing with the stat `block` and the meter `health`.
So each hit works on it: a pick, a shot, a
fire or a wagon. The goods of a block are what it leaves. Give it `spill` one and use the rule `piles`, and they lie there.

The world looks at all its things in each tick, so use these rules for some hundred blocks. Blocks fall along the third axis, also near a planet. For a whole land use the rule `cells`. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- The order `dig` works on the block `target`, or on the first body along `aim`. The stat `dig` gives the points in a second, and `dig:KIND` multiplies it for blocks whose fact `stuff` is this
kind. The stats `take`
and `take:dig` of the block count too. If the stat `tier` of the one who digs is below the stat `hard` of the block, the block breaks but leaves nothing.
A block whose meter `health` is empty goes away with the event `dug`, whoever broke it. Its fact `stuff` is in `what`. -/
def dig (reach : Float := 1) : Rule Unit := .of "dig" fun w => Id.run do
  let mut out : Array Change := #[]
  for o in acts w do
    if o.verb != "dig" then continue
    let some t := w.thing? o.who | continue
    let force := w.stat o.who "dig"
    if force ≤ 0 then continue
    let found := match o.target with
      | some j => if reaches w o.who j reach then some (j,((w.thing? j).map (·.at_)).getD t.at_) else none
      | none => (w.ray t.at_ (o.aim.unitOr t.frame.ex) (reach + t.reach) fun k => root w.things k == root w.things o.who && some k != t.support.map (·.on)).map fun s => (s.id,s.at_)
    let some (j,p) := found | continue
    let some u := w.thing? j | continue
    if u.base "block" ≤ 0 then continue
    let stuff := (u.fact? "stuff").getD ""
    out := out.push (.hit {source := some o.who,target := j,amount := force*(if stuff == "" then 1 else w.stat o.who s!"dig:{stuff}" 1)*w.tick*w.pace o.who,kind := "dig",at_ := p})
  for e in w.events do
    if e.kind != "empty" || e.what != "health" then continue
    let some i := e.who | continue
    let some t := w.thing? i | continue
    if t.base "block" ≤ 0 then continue
    let last := (w.hits.filter (·.target == i)).back?
    let who := last.bind (·.source)
    if last.any (·.kind == "dig") && who.any fun k => w.stat k "tier" < t.base "hard" then
      out := out ++ (t.goods.map fun (g,n) => Change.deal [⟨some i,none,g,n⟩]).toArray
    out := out ++ #[.remove i,.event {kind := "dug",who,whom := some i,at_ := t.at_,what := (t.fact? "stuff").getD t.name}]
  return out

/-- The order `build` puts the good `what` down as a thing. `kinds` gives the thing for each good, and `aim` is the way from the builder to its center.
With a `cell` above zero the place snaps to a grid of cubes.
The place must be within `reach` meters, free of bodies, and something solid must touch it. What is built on a moving body belongs to it. The event `built` tells the good. -/
def build (kinds : List (String × Thing)) (cell : Float := 0) (reach : Float := 3) : Rule Unit := .of "build" fun w => Id.run do
  let mut out : Array Change := #[]
  let mut new : Array Thing := #[]
  for o in acts w do
    if o.verb != "build" then continue
    let some t := w.thing? o.who | continue
    let some (_,u) := kinds.find? (·.1 == o.what) | continue
    let snap (x : Float) : Float := if cell ≤ 0 then x else ((x/cell).floor + 0.5)*cell
    let p := t.at_ + o.aim
    let u : Thing := Thing.ready {u with side := if u.side == "" then t.side else u.side,frame := {u.frame with at_ := ⟨snap p.x,snap p.y,snap p.z⟩}}
    let meets (v : Thing) : Array Float := if v.gone || !v.solid || v.parts.isEmpty || v.reach + u.reach + 0.05 < (v.at_ - u.at_).length then #[] else
      u.parts.flatMap fun a => v.parts.flatMap fun b => (meet a.shape (a.place u) b.shape (b.place v) {}).map fun (_,_,d) => d
    let all := w.things.zipIdx.flatMap fun (v,j) => (meets v).map fun d => (j,d)
    let hold := (all.find? fun (j,_) => j != o.who).map (·.1)
    if o.aim.length ≤ reach + t.reach && !(all.any fun (_,d) => 0.03 < d) && hold.isSome && new.all fun v => (meets v).all (· ≤ 0.03) then
      -- On a ship it is a part of the ship.
      let on := hold.bind fun j => let r := root w.things j; match w.thing? r with
        | some v => if 0 < v.mass || v.drive != .still then
            let f := v.frame
            some (r,({at_ := f.toLocal u.at_,ex := f.dirLocal u.frame.ex,ey := f.dirLocal u.frame.ey,ez := f.dirLocal u.frame.ez} : Frame)) else none
        | none => none
      new := new.push u
      out := out.push (.pay [⟨some o.who,none,o.what,1⟩] #[.spawn {u with on},.event {kind := "built",who := some o.who,at_ := u.at_,what := o.what}])
    else out := out.push (.event {kind := "refused",who := some o.who,at_ := p,what := o.what})
  return out

/-- Blocks fall if nothing carries them. A fixed thing without the stat `span` is firm. A block with a `span` needs a carried block below it, or a chain of blocks to the side that is not longer than
`span` meters up to one
that stands on something. A block that loses its hold becomes a loose body with its stat `weigh` in kilograms (100), and falls.
The memory says whether to look: at the start and after a thing has come or gone. -/
def support : Rule Bool := .keep "support" (fun _ => true) fun w look => Id.run do
  if !(look || w.events.any fun e => e.kind == "gone" || e.kind == "born") then return (#[],false)
  let solid := w.things.zipIdx.filter fun (t,_) => !t.gone && t.solid && !t.parts.isEmpty && t.mass ≤ 0 && t.on.isNone
  let n := solid.size
  let hangs := solid.map fun (t,_) => t.stats.any (·.1 == "span")
  let loose (k : Nat) : Bool := hangs.getD k false
  if !hangs.any id then return (#[],false)
  -- For each block the ones below it, and its neighbors to the side with their distance.
  let mut below : Array (List Nat) := .replicate n []
  let mut beside : Array (List (Nat × Float)) := .replicate n []
  for h : a in [0:solid.size] do
    if !loose a then continue
    let (t,_) := solid[a]
    for h : b in [0:solid.size] do
      let (u,_) := solid[b]
      if a == b || t.reach + u.reach + 0.02 < (t.at_ - u.at_).length then continue
      -- Two blocks that only share an edge do not hold each other.
      let near (d : Vec) : Bool := ((t.at_ - u.at_).dot d).abs < edge t d + edge u d - 0.02
      let all := t.parts.flatMap fun p => u.parts.flatMap fun q => meet p.shape (p.place t) q.shape (q.place u) {}
      if near ⟨1,0,0⟩ && near ⟨0,1,0⟩ && all.any fun (_,v,_) => 0.5 < v.z then below := below.modify a (b :: ·)
      else if near ⟨0,0,1⟩ && all.any fun (_,v,_) => v.z.abs < 0.5 then beside := beside.modify a ((b,(t.at_ - u.at_).flat.length) :: ·)
  let mut way : Array Float := hangs.map fun l => if l then 1e9 else 0
  for _ in [0:n+1] do
    let mut change := false
    for k in [0:n] do
      if !loose k then continue
      let span := ((solid[k]?).map fun (t,_) => t.base "span").getD 0
      let up : Float := if (below.getD k []).any fun b => way.getD b 1e9 < 1e9 then 0 else 1e9
      let far := (beside.getD k []).foldl (fun m (b,d) => let x := way.getD b 1e9 + d; if x ≤ span + 1e-6 then min m x else m) up
      if far < way.getD k 1e9 then
        way := way.set! k far
        change := true
    if !change then break
  let mut out : Array Change := #[]
  for h : k in [0:solid.size] do
    if loose k && 1e9 ≤ way.getD k 0 then
      let (t,i) := solid[k]
      out := out ++ #[.mass i (t.base "weigh" 100),.stat i "span" none,
        .event {kind := "fell",who := some i,at_ := t.at_,what := (t.fact? "stuff").getD t.name}]
  return (out,false)

end Gamelib.World.Matter
