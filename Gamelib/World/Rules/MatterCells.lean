import Gamelib.World.Rules.MatterFlow

/-! Land, water, gas and fire of cells in the world: the steps of `flow`, heat and reactions, and the way from cells to bodies and back.

The cells are the memory of the rule, and everything that others need is in the world:
* Solid cells and powder are fixed things with the stat `cells` and the fact `stuff`. They are boxes, so everybody walks on them, sees them and hits them.
The name of such a thing starts with the name of the land.
* Liquids, gases and fire with an `area` are areas of this kind. So the other rules lift a ship in a flood and burn a house in a fire. The flow of an area is the mean way of its cells.
* A fixed body stands in the way of all cells, and a loose one in the way of sand and stones. Water goes around it, so it floats. A hit on solid cells breaks them, like the order `dig`.

Limits: a land does not move, so a ship cannot carry one. A body under the surface lifts it by whole cells, and a body
that floats does not lift it. A cell that falls goes one cell in a step.
One step costs time for all awake cells, and reactions and heat look at all cells. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame Shape)

/-- A land of cells. `at_` is its lowest corner, and `cell` the edge of a cell in meters. `seconds` is the time of a step. `start` gives the material of each cell at the start.
`chunk` is the edge in cells of the blocks that become one thing. `rains` is the material that falls in areas of the kind `rain`, with the number of cells for a square meter and a second.
`kindle` is the heat that fire and burning things bring to the cells at their place. -/
structure Land where
  name : String := "land"
  law : Law
  reactions : List Reaction := []
  at_ : Vec := {}
  cell : Float := 1
  seconds : Float := 0.1
  start : Nat → Nat → Nat → String
  chunk : Nat := 8
  rains : Option (String × Float) := none
  kindle : Float := 600

/-- The memory of the rule. `done` holds the work on cells that somebody digs, `thing` the numbers of the things, `shown` the areas and `dirty` the parts of the land that look different now. -/
structure Cells where
  cells : Array Nat
  heat : FloatArray
  born : Array Nat
  shut : Array Nat
  awake : Array Nat
  time : Nat := 0
  done : List (Nat × Float) := []
  dirty : Array Bool
  ids : List (String × Id) := []
  shown : Array Area := #[]
  /-- Something has moved since the areas were written. -/
  wet : Bool := true
  deriving Inhabited

namespace Land
variable (l : Land)

/-- The cell at a place of the world. -/
def cellAt? (p : Vec) : Option Nat :=
  let q := (p - l.at_).scale (1/l.cell)
  if q.x < 0 || q.y < 0 || q.z < 0 then none else
  let (x,y,z) := (q.x.floor.toUInt64.toNat,q.y.floor.toUInt64.toNat,q.z.floor.toUInt64.toNat)
  if x < l.law.wide && y < l.law.deep && z < l.law.high then some (l.law.cell x y z) else none

/-- The middle of a cell. -/
def middle (i : Nat) : Vec := let (x,y,z) := l.law.spot i; l.at_ + (⟨x.real+0.5,y.real+0.5,z.real+0.5⟩ : Vec).scale l.cell

private def chunks : Nat × Nat × Nat := let c := max 1 l.chunk; ((l.law.wide+c-1)/c,(l.law.deep+c-1)/c,(l.law.high+c-1)/c)
private def chunkOf (i : Nat) : Nat := let c := max 1 l.chunk; let (x,y,z) := l.law.spot i; let (a,b,_) := l.chunks; x/c + a*(y/c + b*(z/c))

def begin_ : Cells :=
  let law := l.law
  let cells := (Array.range law.size).map fun i => let (x,y,z) := law.spot i; (law.id? (l.start x y z)).getD 0
  let (a,b,c) := l.chunks
  {cells,heat := ⟨.replicate law.size 0⟩,born := .replicate law.size 0,shut := .replicate law.size 0,
    awake := (Array.range law.size).filter fun i => cells.getD i 0 != 0,dirty := .replicate (a*b*c) true}

/-- The cells in which bodies stand: zero, one for a fixed body, or its number and two more. -/
private def bodies (w : World) : Array Nat := Id.run do
  let law := l.law
  let mut shut := Array.replicate law.size 0
  let index (x : Float) (most : Nat) : Nat := min most (if x ≤ 0 then 0 else x.floor.toUInt64.toNat)
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || !t.solid || t.parts.isEmpty || 0 < t.base "cells" || t.reach < l.cell/2 then continue
    let p := (t.at_ - l.at_).scale (1/l.cell)
    let r := t.reach/l.cell
    let base := w.things.getD (root w.things i) t
    let mark := if base.mass ≤ 0 && base.drive == .still then 1 else i+2
    for z in [index (p.z-r) law.high:index (p.z+r+1) law.high] do
      for y in [index (p.y-r) law.deep:index (p.y+r+1) law.deep] do
        for x in [index (p.x-r) law.wide:index (p.x+r+1) law.wide] do
          let c := law.cell x y z
          if away t (l.middle c) < 0 then shut := shut.set! c mark
  return shut

/-- The first cell of this land along a ray, and the way to it. -/
def aimed? (w : World) (i : Id) (t : Thing) (aim : Vec) (far : Float) : Option (Nat × Vec) := do
  let d := aim.unitOr t.frame.ex
  let s ← w.ray t.at_ d far fun k => root w.things k == root w.things i
  let u ← w.thing? s.id
  guard (0 < u.base "cells")
  return (← l.cellAt? (s.at_ + d.scale (0.01*l.cell) - s.normal.scale (0.01*l.cell)),s.at_)

end Land

/-- Put a material into a cell, and wake the cells around it. -/
def Cells.become (s : Cells) (l : Land) (i k : Nat) (heat : Float := 0) : Cells :=
  if s.cells.getD i 0 = k && heat == 0 then s else
  {s with
    cells := s.cells.setIfInBounds i k
    heat := if heat == 0 then s.heat else s.heat.set! i (s.heat.get! i + heat)
    born := s.born.setIfInBounds i s.time
    awake := (s.awake ++ (l.law.around i).toArray).push i ++ ((l.law.around i).flatMap l.law.sides).toArray
    dirty := s.dirty.setIfInBounds (l.chunkOf i) true
    wet := true}

/-- The cells with the liquid that the free bodies push aside, for the lift. Such a cell counts if liquid stands beside the body in the same layer. -/
private def Cells.lifted (s : Cells) (l : Land) : Array Nat := Id.run do
  let law := l.law
  let list := (Array.range law.size).filter fun i => 2 ≤ s.shut.getD i 0 && s.cells.getD i 1 == 0
  let mut cells := s.cells
  for _ in [0:32] do
    let old := cells
    let found := list.filterMap fun i => if old.getD i 0 != 0 then none else
      ((law.sides i).find? fun j => (law.stuff (old.getD j 0)).phase == .liquid).map fun j => (i,old.getD j 0)
    if found.isEmpty then break
    for (i,k) in found do cells := cells.setIfInBounds i k
  return cells

/-- The liquid in the cells of a sunken body goes to open cells at the edge of its pool, the lowest first. So the surface rises, and nothing gets lost. Without an open cell it stays. -/
private def Cells.displace (s : Cells) (l : Land) : Cells := Id.run do
  let law := l.law
  let wet (i : Nat) : Bool := (law.stuff (s.cells.getD i 0)).phase == .liquid
  let all := (List.range law.size).filter fun i => 2 ≤ s.shut.getD i 0
  if !all.any wet then return s
  let cells := s.lifted l
  let afloat := (all.filter fun i => cells.getD i 0 == 0).map (s.shut.getD · 0)
  let mut left := all.filter fun i => wet i && !afloat.contains (s.shut.getD i 0)
  let mut s := s
  for _ in [0:8] do
    let some i := left.head? | break
    let k := s.cells.getD i 0
    let pool := law.pool s.cells i
    let inside := pool.foldl (fun (a : Array Bool) c => a.setIfInBounds c true) (.replicate law.size false)
    let (now,later) := left.partition (inside.getD · false)
    left := later
    let mut spare := #[]
    let mut seen := inside
    for c in pool do
      for n in law.around c do
        if s.cells.getD n 1 == 0 && s.shut.getD n 1 == 0 && !seen.getD n true then
          seen := seen.set! n true
          spare := spare.push n
    for (i,n) in now.toArray.zip (spare.qsort (· < ·)) do s := (s.become l i 0).become l n k
  return s

/-- Take a cell away and give its good: into the bag if it fits, and onto the ground if not. -/
private def Cells.take (s : Cells) (l : Land) (w : World) (goods : List Good) (i : Nat) (who : Option Id) (good : Bool) : Cells × Array Change :=
  let stuff := l.law.stuff (s.cells.getD i 0)
  let give : Array Change := if stuff.good == "" || !good then #[] else match who with
    | some k => if 0 < fits goods w k stuff.good then #[.deal [⟨none,some k,stuff.good,1⟩]] else #[.spawn (pileOf [(stuff.good,1)] (l.middle i))]
    | none => #[.spawn (pileOf [(stuff.good,1)] (l.middle i))]
  (s.become l i ((l.law.id? stuff.leaves).getD 0),give)

/-- One reaction for each cell at most, and the heat that goes to the neighbors. -/
private def Cells.react (s : Cells) (l : Land) (dice : UInt64) : Cells := Id.run do
  let law := l.law
  let mut s := s
  if !law.turns.all (·.isEmpty) then
    for i in [0:law.size] do
      let k := s.cells.getD i 0
      let list := law.turns.getD k []
      if list.isEmpty then continue
      let heat := s.heat.get! i
      let age := s.time - s.born.getD i 0
      let cells := s.cells
      let around := law.around i
      let found := list.findSome? fun t =>
        let r := t.rule
        if s.time % max 1 r.every != 0 || r.above.any (heat < ·) || r.below.any (· < heat) || age < r.after || r.air.any (fun a => around.any (cells.getD · 1 == 0) != a) then none else
        if 1 ≤ r.chance || ((Lab.scramble (dice + .ofNat i)).toNat % 1000000).real < r.chance*1000000 then
          match t.beside with
          | none => some (t,none)
          | some b => (around.find? (cells.getD · 0 == b)).map fun j => (t,some j)
        else none
      let some (t,side) := found | continue
      if t.into != k || t.rule.heat != 0 then
        let old := s.born.getD i 0
        s := s.become l i t.into t.rule.heat
        if t.into = k then s := {s with born := s.born.setIfInBounds i old}
      if let (some j,some n) := (side,t.leaves) then s := s.become l j n
  if law.stuffs.any fun x => 0 < x.conducts || x.glow != 0 || 0 < x.cools then
    let now := s.heat
    let mut heat := s.heat
    for i in [0:law.size] do
      let x := law.stuff (s.cells.getD i 0)
      let h := now.get! i
      let mut add := if x.glow != 0 && h < x.tops then min x.glow (x.tops - h) else 0
      add := add - h*x.cools
      if 0 < x.conducts then
        for j in law.around i do
          let y := (law.stuff (s.cells.getD j 0)).conducts
          if 0 < y then add := add + (now.get! j - h)*min x.conducts y
      if add != 0 then heat := heat.set! i (heat.get! i + add)
    s := {s with heat}
  return s

/-- One step of the cells: everything falls, flows and rises. The results are the cells, the exchanges, and the stones that want to fall on a body. -/
def Land.tick (l : Land) (s : Cells) : Cells × Array (Nat × Nat) × List Nat := Id.run do
  let law := l.law
  -- Each awake cell counts once, from the floor upward.
  let mut stamp := Array.replicate law.size false
  for i in s.awake do stamp := stamp.setIfInBounds i true
  let marks := stamp
  let awake := (Array.range law.size).filter fun i => marks.getD i false
  let (m,crush) := flow law s.cells s.shut awake s.time
  let mut dirty := s.dirty
  let mut heat := s.heat
  let mut born := s.born
  for (i,j) in m.moves do
    dirty := (dirty.setIfInBounds (l.chunkOf i) true).setIfInBounds (l.chunkOf j) true
    let (a,b) := (heat.get! i,heat.get! j)
    heat := (heat.set! i b).set! j a
    let (a,b) := (born.getD i 0,born.getD j 0)
    born := (born.setIfInBounds i b).setIfInBounds j a
  return ({s with cells := m.cells.1,heat,born,dirty,awake := m.wake,time := s.time+1,wet := s.wet || !m.moves.isEmpty || s.shown.any (·.flow != {})},m.moves,crush)

/-- Run the cells alone, without a world, until no cell changes for `calm` steps and no heat by a tenth, or for `most` steps. The flag
tells that they rest. With a reaction that waits for some steps, `calm` must be longer than this time. The dice follow from `seed`. -/
def Land.settle (l : Land) (s : Cells) (most : Nat := 600) (calm : Nat := 4) (seed : UInt64 := 0) : Cells × Bool := Id.run do
  let mut s := s
  let mut still := 0
  for _ in [0:most] do
    let old := s
    s := (l.tick (s.react l (Lab.scramble (seed + .ofNat s.time)))).1
    let heat := s.heat
    still := if s.cells == old.cells && (List.range l.law.size).all fun i => (heat.get! i - old.heat.get! i).abs < 0.1 then still+1 else 0
    if calm ≤ still then return (s,true)
  return (s,false)

/-- Rules for one land of cells.
* `dig` with an `aim` works on the first cell along it, as the stats `dig`, `dig:MATERIAL` and `tier` say.
`scoop` takes up to `amount` cells of a fluid or a powder at the way `aim` from the body, and `pour` brings cells of the good `what` there.
* A thing with the stat `spout` lets so many cells of the good in its fact `pours` out of its bag in a second. A thing with the stat `drain` takes so many cells of a fluid beside or below it.
With the fact `on` equal to
`no` they rest. * A tie `flow` from a thing with the stat `pump` leads to the other end of a pipe. It moves so many cells of a liquid in a second from one end to the other one, also upward.
With the stat `pipe` the liquid runs by itself from the higher surface to the lower one, in both directions, until both are level. The pipe goes through walls, and nothing gets lost.
* Any rule can bring a material: the event `poured` with its good in `what` fills a free cell at this place. -/
def cells (l : Land) (goods : List Good := []) (reach : Float := 2) : Rule Cells := .keep s!"cells {l.name}" (fun _ => l.begin_) fun w s => Id.run do
  let law := l.law
  let mut out : Array Change := #[]
  let mut s := s
  let free (s : Cells) (i : Nat) : Bool := s.cells.getD i 1 == 0 && s.shut.getD i 1 == 0
  let near (p : Vec) (s : Cells) : Option Nat := (l.cellAt? p).bind fun i => (List.range 4).findSome? fun k => let j := i + k*law.layer; if free s j then some j else none
  let ofGood (good : String) : Option Nat := if good == "" then none else law.stuffs.findIdx? (·.good == good)
  let hurt (s : Cells) (i : Nat) (work : Float) : Option (Cells × Bool) :=
    let x := law.stuff (s.cells.getD i 0)
    if x.firm ≤ 0 || law.fluid (s.cells.getD i 0) then none else
    let sum := ((s.done.find? (·.1 == i)).map (·.2)).getD 0 + work
    some ({s with done := if x.firm ≤ sum then s.done.filter (·.1 != i) else ((i,sum) :: s.done.filter (·.1 != i)).take 64},decide (x.firm ≤ sum))
  for e in w.events do
    if e.kind == "poured" then
      if let some k := ofGood e.what then
        for _ in [0:max 1 (whole e.amount)] do if let some i := near e.at_ s then s := s.become l i k
  for o in acts w do
    if !["dig","scoop","pour"].contains o.verb then continue
    let some t := w.thing? o.who | continue
    if o.verb == "dig" && o.target.all fun j => (w.thing? j).any (0 < ·.base "cells") then
      if w.stat o.who "dig" ≤ 0 then continue
      let some (i,p) := l.aimed? w o.who t o.aim (reach + t.reach) | continue
      let x := law.stuff (s.cells.getD i 0)
      if let some (s',broken) := hurt s i (w.stat o.who "dig"*w.stat o.who s!"dig:{x.name}" 1*w.tick*w.pace o.who) then
        s := s'
        if broken then
          let (s',give) := s.take l w goods i (some o.who) (x.hard ≤ w.stat o.who "tier")
          s := s'
          out := out ++ give.push (.event {kind := "dug",who := some o.who,at_ := p,what := x.name})
    else if o.verb != "dig" && o.aim.length ≤ reach + t.reach then
      let some i := l.cellAt? (t.at_ + o.aim) | continue
      if o.verb == "pour" then
        if 0 < t.count o.what && (ofGood o.what).isSome && (near (t.at_ + o.aim) s).isSome then
          out := out.push (.pay [⟨some o.who,none,o.what,1⟩] #[.event {kind := "poured",who := some o.who,at_ := t.at_ + o.aim,what := o.what,amount := 1}])
      else
        let k := s.cells.getD i 0
        let x := law.stuff k
        if x.good == "" || x.phase == .solid then continue
        let n := min 64 (min (whole o.amount) (fits goods w o.who x.good))
        let mut got := 0
        let mut wave := [i]
        for _ in [0:n] do
          let some c := wave.head? | break
          wave := (wave.drop 1 ++ (law.around c).filter fun j => s.cells.getD j 0 == k && j != c).eraseDups
          s := s.become l c 0
          got := got+1
          wave := wave.filter fun j => s.cells.getD j 0 == k
        if 0 < got then out := out ++ #[.deal [⟨none,some o.who,x.good,got⟩],.event {kind := "scooped",who := some o.who,at_ := t.at_ + o.aim,what := x.good,amount := got.real}]
  for h in w.hits do
    if h.kind == "dig" || !(w.thing? h.target).any (fun t => 0 < t.base "cells" && t.name.startsWith l.name) then continue
    let some i := (l.cellAt? h.at_).bind fun i => (i :: law.around i).find? fun j => (law.stuff (s.cells.getD j 0)).phase == .solid | continue
    if let some (s',true) := hurt s i h.amount then
      let (s',give) := s'.take l w goods i none true
      s := s'
      out := out ++ give
    else if let some (s',_) := hurt s i h.amount then s := s'
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.fact? "on" == some "no" then continue
    let due (rate : Float) : Bool := 0 < rate && (w.steps + i) % w.ticks (1/rate) == 0
    if 0 < t.base "spout" && due (w.stat i "spout") then
      let good := (t.fact? "pours").getD ""
      let p := t.at_ + t.frame.ex.scale (edge t t.frame.ex + l.cell/2)
      if 0 < t.count good && (near p s).isSome then out := out.push (.pay [⟨some i,none,good,1⟩] #[.event {kind := "poured",who := some i,at_ := p,what := good,amount := 1}])
    let spots (t : Thing) : Array Vec := ((#[⟨1,0,0⟩,⟨-1,0,0⟩,⟨0,1,0⟩,⟨0,-1,0⟩,⟨0,0,-1⟩,⟨0,0,1⟩] : Array Vec).map fun d => t.at_ + d.scale (edge t d + l.cell/2)).push t.at_
    for (name,level) in [("pump",false),("pipe",true)] do
      if t.base name ≤ 0 || !due (w.stat i name) then continue
      for (j,axis,v) in t.ties do
        if axis != "flow" || v ≤ 0 then continue
        let some u := w.thing? j | continue
        let cells := s.cells
        -- An end: the cell of a liquid there, or else an open one.
        let wet (t : Thing) : Option Nat := (spots t).findSome? fun p => (l.cellAt? p).filter fun c => (law.stuff (cells.getD c 0)).phase == .liquid
        let dry := s
        let open_ (t : Thing) : Option Nat := (spots t).findSome? fun p => (l.cellAt? p).filter (free dry)
        let top (pool : Array Nat) : Nat := pool.foldl (fun m c => max m (c/law.layer)) 0
        let (a,b) := (wet t,wet u)
        let (pa,pb) := ((a.map (law.pool cells)).getD #[],(b.map (law.pool cells)).getD #[])
        -- The height of the surface at an end. An end in the air counts one cell lower, because the liquid stands in the cell itself.
        let high (t : Thing) (e : Option Nat) (pool : Array Nat) : Option Nat := if e.isSome then some (top pool + 1) else (open_ t).map (·/law.layer)
        let (some ha,some hb) := (high t a pa,high u b pb) | continue
        let back := level && ha < hb
        let (e,pool,f,other,goal) := if back then (b,pb,a,pa,t) else (a,pa,b,pb,u)
        let some c := e | continue
        if level && max ha hb ≤ min ha hb + 1 || (f.any fun f => cells.getD f 0 != cells.getD c 0 || pool.contains f) then continue
        let k := cells.getD c 0
        let from_ := (pool.find? fun c => c/law.layer == top pool).getD c
        -- The lowest open cell beside the other liquid.
        let side := (other.flatMap fun c => ((law.around c).filter fun n => c ≤ n + 1 + law.wide && free dry n).toArray).foldl (fun b n => if b.all (n < ·) then some n else b) (none : Option Nat)
        if let some d := if f.isSome then side else open_ goal then s := (s.become l from_ 0).become l d k
    if 0 < t.base "drain" && due (w.stat i "drain") then
      if let some c := (spots t).findSome? fun p => (l.cellAt? p).filter fun c =>
          let x := law.stuff (s.cells.getD c 0); x.phase == .liquid && x.good != "" && 0 < fits goods w i x.good && ((t.fact? "wants").all (· == x.good)) then
        out := out.push (.deal [⟨none,some i,(law.stuff (s.cells.getD c 0)).good,1⟩])
        s := s.become l c 0
  -- Steps of the cells.
  if w.steps % w.ticks l.seconds == 0 then
    let shut := l.bodies w
    for i in [0:law.size] do
      if shut.getD i 0 != s.shut.getD i 0 && (shut.getD i 0 = 0 || s.cells.getD i 0 != 0) then
        s := {s with awake := (s.awake ++ (law.around i).toArray).push i ++ ((law.around i).flatMap law.sides).toArray}
      if shut.getD i 0 != s.shut.getD i 0 && (i :: law.around i).any fun j => (law.stuff (s.cells.getD j 0)).phase == .liquid then s := {s with wet := true}
    s := {s with shut}
    if s.wet then s := s.displace l
    let dice := (w.dice s!"cells {l.name}").state
    if let some (name,rate) := l.rains then
      if let some k := law.id? name then
        for a in w.areas do
          if a.kind != "rain" then continue
          let drops := rate*a.size.x*a.size.y*l.seconds
          let n := whole drops + if ((Lab.scramble (dice + 77)).toNat % 1000).real < 1000*(drops - drops.floor) then 1 else 0
          for d in [0:n] do
            let u (k : UInt64) : Float := ((Lab.scramble (dice + .ofNat (7*d) + k)).toNat % 100000).real/100000 - 0.5
            let p := a.at_ + ⟨a.size.x*u 1,a.size.y*u 2,0⟩
            -- A drop comes down to the first thing in its way.
            let top := min (a.at_.z + a.size.z/2) (l.at_.z + law.high.real*l.cell - 0.01)
            let far := match w.ray {p with z := top} ⟨0,0,-1⟩ 1000 with | some s => s.way | none => 1000
            if let some i := l.cellAt? {p with z := max (l.at_.z + 0.01) (top - far + l.cell/2)} then
              let low := (List.range (i/law.layer+1)).map fun z => i%law.layer + z*law.layer
              if let some j := low.find? fun j => top - far ≤ (l.middle j).z && free s j then s := s.become l j k
    for (t,_) in w.all.filterMap fun (i,t) => if t.fact? "burning" == some "yes" then some (t,i) else none do
      if let some i := l.cellAt? t.foot then
        for j in i :: law.around i do if s.heat.get! j < l.kindle then s := {s with heat := s.heat.set! j l.kindle}
    let (next,moves,crush) := l.tick (s.react l dice)
    for i in crush do
      let who := s.shut.getD (i-law.layer) 2 - 2
      let x := law.stuff (s.cells.getD i 0)
      out := out.push (.hit {target := who,amount := x.weight,kind := "crush",at_ := l.middle i,origin := some (l.middle i)})
    s := next
    for i in crush do
      let (s',give) := s.take l w goods i none true
      s := s'
      out := out ++ give
    -- The fluids as areas.
    if s.wet then
      let cells := s.lifted l
      let list := boxes law cells (fun k => k != 0 && (law.stuff k).area != "" && law.fluid k) (0,0,0) (law.wide,law.deep,law.high)
      let list := list.mapIdx fun n (i,(nx,ny,nz),k) =>
        let x := law.stuff k
        let size := (⟨nx.real,ny.real,nz.real⟩ : Vec).scale l.cell
        let p := l.middle i - (⟨0.5,0.5,0.5⟩ : Vec).scale l.cell
        let (ax,ay,az) := law.spot i
        let ways := moves.foldl (init := ({} : Vec)) fun v (c,e) =>
          let (bx,by_,bz) := law.spot e
          if ax ≤ bx && bx < ax+nx && ay ≤ by_ && by_ < ay+ny && az ≤ bz && bz < az+nz && cells.getD e 0 = k then
            let d := l.middle e - l.middle c
            if d.length < 6*l.cell then v + d else v else v
        let flow := ways.scale (1/(l.seconds*(nx*ny*nz).real))
        let flow := if flow.length < 0.02 then {} else flow.scale (min 1 (3/flow.length))
        ({name := s!"{l.name} {n}",kind := x.area,at_ := p + size.scale 0.5,size,density := x.density,drag := x.drag,flow} : Area)
      for h : n in [0:list.size] do if (s.shown[n]?).all (· != list[n]) then out := out.push (.area list[n])
      for n in [list.size:s.shown.size] do out := out.push (.dry s!"{l.name} {n}")
      s := {s with shown := list,wet := false}
  -- The solids as things, one for each material in each part of the land.
  let (a,b,_) := l.chunks
  let c := max 1 l.chunk
  for n in [0:s.dirty.size] do
    if !s.dirty.getD n false then continue
    let (x,y,z) := (n%a*c,n/a%b*c,n/(a*b)*c)
    let list := boxes law s.cells (fun k => !law.fluid k) (x,y,z) (min law.wide (x+c),min law.deep (y+c),min law.high (z+c))
    let at_ := l.at_ + (⟨(x+c/2).real,(y+c/2).real,(z+c/2).real⟩ : Vec).scale l.cell
    let mut wait := false
    for h : k in [0:law.stuffs.size] do
      let stuff := law.stuffs[k]
      if law.fluid k then continue
      let name := s!"{l.name} {n} {stuff.name}"
      let parts := list.filterMap fun (i,(nx,ny,nz),j) => if j != k then none else
        let size := (⟨nx.real,ny.real,nz.real⟩ : Vec).scale l.cell
        some ({shape := .box size,grip := stuff.grip,frame := {at_ := l.middle i - (⟨0.5,0.5,0.5⟩ : Vec).scale l.cell + size.scale 0.5 - at_}} : Part)
      match ((s.ids.find? (·.1 == name)).map (·.2)) with
      | some i => out := out.push (.parts i parts)
      | none => if !parts.isEmpty then match w.find? name with
        | some i =>
          s := {s with ids := (name,i) :: s.ids}
          out := out.push (.parts i parts)
        | none =>
          -- The number of the new thing is known in the next tick.
          wait := true
          out := out.push (.spawn {name,kind := "land",frame := {at_},parts,stats := [("cells",1)],facts := [("stuff",stuff.name)],meters := [("health",⟨1e15,1e15,0⟩)]})
    if !wait then s := {s with dirty := s.dirty.set! n false}
  return (out,s)

/-- What areas do to everybody in them: fire, acid, gas, cold. Each entry gives a kind of area, the points in a second and the kind of the hit.
The stat `take:KIND` of the thing counts, as for each hit.
A thing takes part if it has a meter that a hit empties, and if the area comes closer than 0.1 meters to the box around its body. -/
def hazards (list : List (String × Float × String)) : Rule Unit := .of "hazards" fun w => w.areas.flatMap fun a => match list.find? (·.1 == a.kind) with
  | none => #[]
  | some (_,amount,kind) => w.things.zipIdx.filterMap fun (t,i) =>
    if t.gone || t.parts.isEmpty || !(t.meters.any fun (m,_) => w.soak.contains m) || 0 < t.base "cells" then none else
    let near (d : Vec) (way size : Float) : Bool := way.abs ≤ size/2 + edge t d + 0.1
    if a.holds w.gravity w.time t.at_ || near ⟨1,0,0⟩ (t.at_.x - a.at_.x) a.size.x && near ⟨0,1,0⟩ (t.at_.y - a.at_.y) a.size.y && near ⟨0,0,1⟩ (t.at_.z - a.at_.z) a.size.z then
      some (.hit {target := i,amount := amount*w.tick*w.pace i,kind,at_ := t.at_})
    else none

end Gamelib.World.Matter
