import Gamelib.Simulation.BlockWorld.Terrain

/-! One tick of a world of blocks: the order of the player, falling bodies and blocks, fluids, creatures, plants that grow, hunger and the look around.

An order that the rules do not allow changes nothing and counts in `Book.refused`. So a computer player cannot do more than a person. -/

namespace Gamelib.BlockWorld

/-- What the player can do in one tick. A direction is a side from 0 to 3. Hold `dig` on one cell until the block breaks. -/
inductive Order where
  | wait
  /-- Walk to the side. The body climbs one block by itself. -/
  | go (dir : Nat)
  /-- Jump over one cell. -/
  | leap (dir : Nat)
  /-- Up or down in a fluid. There, the body rises up to the surface, and from there `go` leads to a bank. -/
  | climb
  | sink
  | dig (cell : Nat)
  | put (cell item : Nat)
  /-- Jump and put a block below the feet. -/
  | pillar (item : Nat)
  | craft (recipe : Nat)
  | eat (item : Nat)
  | hit (beast : Nat)
  /-- Throw away one slot of a good. Nobody finds it again. -/
  | toss (item : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace World

/-! ## The bag -/

def slotsUsed (g : Game) (bag : Array Nat) : Nat := Id.run do
  let mut n := 0
  for i in [0:bag.size] do
    let k := get bag i
    if 0 < k then
      let s := max 1 (g.item i).stack
      n := n+(k+s-1)/s
  return n
/-- Put goods into the bag. What finds no slot is lost. The answer has the lost amount too. -/
def gain (g : Game) (w : World) (i n : Nat) : World × Nat :=
  if n = 0 || w.bag.size ≤ i then (w,0) else
  let s := max 1 (g.item i).stack
  let have_ := get w.bag i
  let free := (g.rules.slots-slotsUsed g w.bag)*s+((s-have_%s)%s)
  let take := min n free
  let first := if 0 < take && (w.book.first.getD i none).isNone then w.book.first.setIfInBounds i (some w.time) else w.book.first
  let w := {w with bag := add w.bag i take, book := {w.book with first, lost := add w.book.lost i (n-take)}}
  (w,n-take)
/-- The best tool in the bag for a block: enough tier first, then speed. The answer has the speed, whether the block leaves its goods, and the item. -/
def toolFor (g : Game) (bag : Array Nat) (k : Nat) : Nat × Bool × Option Nat := Id.run do
  let b := g.block k
  let mut best : Nat × Bool × Option Nat := (100,b.tier = 0,none)
  if let some class_ := b.tool then
    for i in [0:g.items.size] do
      if 0 < get bag i then
        let x := g.item i
        if x.tool == some class_ then
          let fits := decide (b.tier ≤ x.tier)
          if (fits && !best.2.1) || (fits == best.2.1 && best.1 < x.speed) then best := (x.speed,fits,some i)
  return best
/-- Ticks to dig a kind of block with the goods of a bag. `none` means never. -/
def digTicks (g : Game) (bag : Array Nat) (k : Nat) : Option Nat := (g.block k).hard.map fun h => let s := max 1 (toolFor g bag k).1; max 1 ((h*100+s-1)/s)
/-- The strongest weapon in the bag. -/
def weapon (g : Game) (bag : Array Nat) : Nat × Option Nat := Id.run do
  let mut best : Nat × Option Nat := (g.rules.bare,none)
  for i in [0:g.items.size] do
    if 0 < get bag i && best.1 < (g.item i).harm then best := ((g.item i).harm,some i)
  return best
def shield (g : Game) (bag : Array Nat) : Nat := Id.run do
  let mut best := 0
  for i in [0:g.items.size] do
    if 0 < get bag i then best := max best (g.item i).shield
  return min 100 best
/-- One use of a tool. It breaks after its last use. -/
private def wearOut (g : Game) (w : World) (i : Nat) : World :=
  match (g.item i).uses with
  | none => w
  | some n => if get w.wear i+1 < n then {w with wear := add w.wear i 1} else
    {w with wear := w.wear.setIfInBounds i 0, bag := w.bag.modify i (·-1), book := {w.book with worn := add w.book.worn i 1}}

/-! ## Changes of the grid -/

/-- Cells around `i` in which a block can lose its hold. -/
private def shaken (g : Game) (grid : Grid) (i : Nat) (l : Array Nat) : Array Nat := Id.run do
  let mut l := l
  let look (l : Array Nat) (j : Nat) : Array Nat := let b := g.block (grid.kind j); if b.falls || b.span.isSome then l.push j else l
  l := look (look l i) (i+grid.up)
  let n : Nat := g.wide
  for a in [0:2*n+1] do
    for b in [0:2*n+1] do
      let away := ((a : Int)-n).natAbs+((b : Int)-n).natAbs
      if 0 < away && away ≤ n then
        let j := i+a+b*grid.wide-n-n*grid.wide
        l := look (look l j) (j+grid.up)
  return l
/-- The only way in which a block changes. It keeps the book, the light, the falling blocks, the fluids, the growing plants and the finds up to date. -/
def change (g : Game) (w : World) (i k : Nat) (strength : Nat := 0) : World :=
  let old := w.grid.kind i
  let same := get g.optics.dims old = get g.optics.dims k && get g.optics.glow old = get g.optics.glow k
  let grid := w.grid
  let w := {w with grid := default}
  let grid := grid.put i k strength
  let grid := if same then grid else grid.relight g.optics i
  let loose := shaken g grid i w.loose
  let flows (j : Nat) : Bool := let k := grid.kind j; k = air || (g.block k).fluid.isSome
  let wet := if [i,i+1,i-1,i+grid.wide,i-grid.wide,i+grid.up,i-grid.up].any fun j => (g.block (grid.kind j)).fluid.isSome then
      [i,i+1,i-1,i+grid.wide,i-grid.wide,i-grid.up,i+grid.up].foldl (fun l j => if flows j then l.push j else l) w.wet else w.wet
  let growing := match (g.block k).grows with | some (_,n) => if old = k then w.growing else w.growing.push (w.time+n,i,k) | none => w.growing
  let finds := if !(g.common.getD k true) && old ≠ k && w.seen.getD i false && (g.block k).fluid.isNone then w.finds.modify k (·.push i) else w.finds
  {w with grid, loose, wet, growing, finds, chased := 0
          book := if old = k then w.book else {w.book with came := add w.book.came k 1, went := add w.book.went old 1}}

/-- Lost health by a cause: a creature, or `g.creatures.size` plus a kind of block, and then the fall, a falling block and hunger. -/
def hurt (w : World) (n cause : Nat) : World := let n := min n w.health; {w with health := w.health-n, book := {w.book with harm := add w.book.harm cause n}}
def fallCause (g : Game) : Nat := g.creatures.size+g.blocks.size

/-! ## Orders -/

/-- The cells that hands reach from a cell: the body, the floor, the cell above the head, and on each side four cells. A cell beside the floor or above the head needs a free cell on the way. -/
def touched (g : Game) (w : World) (c : Nat) : List Nat :=
  let u := w.grid.up
  let top := !w.solid g (c+2*u)
  [c,c+u,c-u,c+2*u] ++ [0,1,2,3].flatMap fun d =>
    let s := w.grid.next c d
    [s,s+u] ++ (if top || !w.solid g (s+u) then [s+2*u] else []) ++ if !w.solid g s then [s-u] else []
/-- Two bodies are near enough for a blow. -/
def close (grid : Grid) (a b : Nat) : Bool :=
  let (x,y,z) := grid.spot a; let (u,v,t) := grid.spot b
  let across := ((x : Int)-u).natAbs+((y : Int)-v).natAbs
  let height := ((z : Int)-t).natAbs
  (across ≤ 1 && height ≤ 1) || (across = 0 && height ≤ 2)
/-- A station of this kind within three cells along each axis. -/
def station (g : Game) (w : World) (kind : Nat) : Bool := kind < g.blocks.size && (w.finds.getD kind #[]).any fun i =>
  w.grid.kind i = kind && let (x,y,z) := w.grid.spot i; let (u,v,t) := w.grid.spot w.at_; ((x : Int)-u).natAbs ≤ 3 && ((y : Int)-v).natAbs ≤ 3 && ((z : Int)-t).natAbs ≤ 3

private def refuse (w : World) : World := {w with book := {w.book with refused := w.book.refused+1}}
private def inBody (w : World) (i : Nat) : Bool := i = w.at_ || i = w.at_+w.grid.up || w.beasts.any fun b => i = b.at_ || i = b.at_+w.grid.up
/-- A cell that a block can fill: air or a fluid. -/
def isOpen (g : Game) (w : World) (i : Nat) : Bool := let k := w.grid.kind i; k = air || (g.block k).fluid.isSome
/-- One of the six neighbors is solid, so a new block has something to stick to. -/
def leans (g : Game) (w : World) (i : Nat) : Bool := [0,1,2,3,4,5].any fun d => w.solid g (w.grid.next i d)
private def strength (g : Game) (k : Nat) : Nat := ((g.block k).fluid.map (·.reach+1)).getD 0
private def place (g : Game) (w : World) (i item k : Nat) : World :=
  let w := {w with bag := w.bag.modify item (·-1), book := {w.book with placed := add w.book.placed item 1}}
  -- The player knows where the own blocks are.
  let w := {w with seen := w.seen.setIfInBounds i true}
  w.change g i k (strength g k)

private def dig (g : Game) (w : World) (i : Nat) : World := Id.run do
  let k := w.grid.kind i
  let b := g.block k
  let some hard := b.hard | return w.refuse
  if !(w.touched g w.at_).contains i then return w.refuse
  let (speed,fits,tool) := toolFor g w.bag k
  let speed := if w.light g w.at_ < g.rules.gleam then max 1 (speed*g.rules.dim/100) else speed
  let done := (if w.digging.1 = i then w.digging.2 else 0)+speed
  let mut w := {w with empty_ := w.empty_+g.rules.toil*g.rules.hunger, digging := (i,done), book := {w.book with toil := add w.book.toil k 1}}
  if done < hard*100 then return w
  w := {w with digging := (0,0), book := {w.book with broke := add w.book.broke k 1}}
  if fits then
    for (x,n) in b.drops do
      w := {(w.gain g x n).1 with book := let book := (w.gain g x n).1.book; {book with dug := add book.dug x n}}
  if let some t := tool then w := w.wearOut g t
  return w.change g i (b.turns.getD air)

/-- Carry out one order. -/
def act (g : Game) (w : World) (order : Order) : World :=
  let r := g.rules
  let u := w.grid.up
  let c := w.at_
  let slow (i : Nat) : Nat := if (g.block (w.grid.kind i)).fluid.isSome then 2 else 0
  match order with
  | .wait => w
  | .go d =>
    let t := w.grid.next c (d%4)
    if w.room g t then {w with at_ := t, busy := r.step-1+slow t}
    else if w.solid g t && w.room g (t+u) && !w.solid g (c+2*u) then {w with at_ := t+u, busy := 2*r.step-1}
    else w.refuse
  | .leap d =>
    let t := w.grid.next c (d%4)
    let t2 := w.grid.next t (d%4)
    if r.leap && w.room g t && w.room g t2 && !w.solid g (c+2*u) && w.grid.kind t ≠ rim then {w with at_ := t2, busy := 3*r.step-1} else w.refuse
  | .climb =>
    let k := g.block (w.grid.kind c)
    if k.fluid.isSome && (g.block (w.grid.kind (c+u))).fluid.isSome && !w.solid g (c+2*u) then {w with at_ := c+u, busy := slow c} else w.refuse
  | .sink => if w.solid g (c-u) then w.refuse else {w with at_ := c-u, busy := slow c}
  | .dig i => w.dig g i
  | .put i x =>
    match (g.item x).puts with
    | some k =>
      if 0 < get w.bag x && k < g.blocks.size && w.isOpen g i && (w.touched g c).contains i && !(g.isSolid k && w.inBody i) && w.leans g i then w.place g i x k else w.refuse
    | none => w.refuse
  | .pillar x =>
    match (g.item x).puts with
    | some k =>
      if 0 < get w.bag x && k < g.blocks.size && g.isSolid k && w.isOpen g c && w.solid g (c-u) && !w.solid g (c+2*u) then {w.place g c x k with at_ := c+u, busy := 2*r.step-1} else w.refuse
    | none => w.refuse
  | .craft n =>
    match g.crafts[n]? with
    | some x =>
      if x.at_.all (w.station g ·) then
        match Supply.pay? w.bag x.takes with
        | some bag =>
          let w := {w with bag, busy := x.ticks-1, book := {w.book with crafts := add w.book.crafts n 1, spent := Supply.gain w.book.spent x.takes, made := Supply.gain w.book.made x.gives}}
          x.gives.foldl (fun w (i,k) => (w.gain g i k).1) w
        | none => w.refuse
      else w.refuse
    | none => w.refuse
  | .eat x =>
    let i := g.item x
    if 0 < get w.bag x && 0 < i.food then
      {w with bag := w.bag.modify x (·-1), food := min r.food (w.food+i.food), busy := r.second-1, book := {w.book with eaten := add w.book.eaten x 1}}
    else w.refuse
  | .toss x =>
    let n := min (get w.bag x) (max 1 (g.item x).stack)
    if n = 0 then w.refuse else {w with bag := w.bag.modify x (·-n), book := {w.book with lost := add w.book.lost x n}}
  | .hit j =>
    match w.beasts[j]? with
    | some b =>
      if !close w.grid c b.at_ then w.refuse else
      let (harm,tool) := weapon g w.bag
      let w := match tool with | some t => w.wearOut g t | none => w
      let w := {w with busy := r.swing-1}
      if harm < b.health then {w with beasts := w.beasts.modify j fun b => {b with health := b.health-harm}} else
      let w := {w with beasts := w.beasts.eraseIdxIfInBounds j, book := {w.book with slain := add w.book.slain b.kind 1}}
      (g.creatures.getD b.kind default).drops.foldl (fun w (i,n) => let w := (w.gain g i n).1; {w with book := {w.book with dug := add w.book.dug i n}}) w
    | none => w.refuse

/-! ## Falling and flowing -/

/-- A block with a span or a falling one keeps its place. -/
def held (g : Game) (w : World) (i : Nat) : Bool := Id.run do
  let grid := w.grid
  let b := g.block (grid.kind i)
  if w.solid g (i-grid.up) then return true
  if b.falls then return false
  let some span := b.span | return true
  let mut edge := #[i]
  let mut known := #[i]
  for _ in [0:span] do
    let mut next := #[]
    for c in edge do
      for d in [0:4] do
        let j := grid.next c d
        if !known.contains j && w.solid g j then
          let b := g.block (grid.kind j)
          if (b.span.isNone && !b.falls) || w.solid g (j-grid.up) then return true
          known := known.push j
          if b.span.isSome then next := next.push j
    edge := next
  return false

/-- Blocks without a hold fall one cell. A block that meets a body hurts it and breaks. -/
private def settle (g : Game) (w : World) : World := Id.run do
  if w.loose.isEmpty then return w
  let batch := w.loose
  let mut w := {w with loose := #[]}
  for i in batch do
    let k := w.grid.kind i
    let b := g.block k
    if (b.falls || b.span.isSome) && !w.held g i then
      let j := i-w.grid.up
      if j = w.at_ || j = w.at_+w.grid.up then w := (w.change g i air).hurt b.weight (fallCause g+1)
      else if let some n := w.beasts.findIdx? fun b => j = b.at_ || j = b.at_+w.grid.up then
        w := w.change g i air
        w := {w with beasts := w.beasts.modify n fun a => {a with health := a.health-b.weight}}
      else
        w := w.change g j k
        w := w.change g i air
  return w

/-- What flows into a cell: the kind and the strength. -/
private def inflow (g : Game) (w : World) (i : Nat) : Nat × Nat := Id.run do
  let grid := w.grid
  let above := grid.kind (i+grid.up)
  if let some f := (g.block above).fluid then return (above,f.reach)
  let mut best := (air,0)
  for d in [0:4] do
    let j := grid.next i d
    let k := grid.kind j
    if let some f := (g.block k).fluid then
      let l := get grid.level j
      if best.2+1 < l && (f.reach < l || w.solid g (j-grid.up)) then best := (k,l-1)
  return best

private def flow (g : Game) (w : World) : World := Id.run do
  if w.wet.isEmpty then return w
  let batch := w.wet
  let mut w := {w with wet := #[]}
  for i in batch do
    let k := w.grid.kind i
    let mine := (g.block k).fluid
    if k ≠ air && mine.isNone then continue
    let level := get w.grid.level i
    let (kind,strength) := if (mine.any fun f => f.reach < level) then (k,level) else w.inflow g i
    let pace := match (g.block (if kind = air then k else kind)).fluid with | some f => max 1 f.pace | none => 1
    if w.time % pace ≠ 0 then
      w := {w with wet := w.wet.push i}
      continue
    let turned := (g.block kind).fluid.bind fun f => f.meets.bind fun (other,into) => if [0,1,2,3,4,5].any fun d => w.grid.kind (w.grid.next i d) = other then some into else none
    if let some into := turned then w := w.change g i into
    else if kind ≠ k || strength ≠ level then w := w.change g i kind strength
  return w

private def grow (g : Game) (w : World) : World := Id.run do
  if w.growing.isEmpty || w.time % 16 ≠ 0 then return w
  let (due,rest) := w.growing.partition fun (t,_) => t ≤ w.time
  let mut w := {w with growing := rest}
  for (_,i,k) in due do
    if w.grid.kind i = k then
      if let some (into,_) := (g.block k).grows then
        if g.isSolid into && w.inBody i then w := {w with growing := w.growing.push (w.time+16,i,k)} else w := w.change g i into
  return w

/-! ## Creatures -/

/-- Write the way of each near cell to the player into `trail`. One search serves all creatures. -/
private def chase (g : Game) (w : World) (most : Nat) : World := Id.run do
  let grid := w.grid
  let u := grid.up
  let mark := w.mark+most+2
  let mut trail := w.trail
  let w := {w with trail := #[], mark, chased := w.at_}
  let stands (i : Nat) : Bool := w.room g i && w.holds g i
  trail := trail.setIfInBounds w.at_ mark
  let mut q := #[w.at_]
  let mut k := 0
  while k < q.size && k < 3000 do
    let c := get q k
    k := k+1
    let n := get trail c+1
    if mark+most < n then continue
    let mut next : Array Nat := #[]
    for d in [0:4] do
      let s := grid.next c d
      if stands s then next := next.push s
      if !w.solid g (s+u) && stands (s-u) then next := next.push (s-u)
      -- A creature goes down up to four cells.
      let mut p := s+u
      for step in [1:5] do
        if w.solid g (c+(step+1)*u) then break
        if stands p then next := next.push p
        p := p+u
    if w.room g (c+u) && w.holds g (c+u) then next := next.push (c+u)
    if w.room g (c-u) && w.holds g (c-u) then next := next.push (c-u)
    for p in next do
      if get trail p < mark then
        trail := trail.setIfInBounds p n
        q := q.push p
  return {w with trail}

/-- A creature falls, burns, strikes, follows the trail, digs or wanders. The answer is `none` if it dies or is far away. -/
private def move (g : Game) (w : World) (b : Beast) : World × Option Beast := Id.run do
  let grid := w.grid
  let u := grid.up
  let kind := g.creatures.getD b.kind default
  let mut b := b
  let far := grid.far b.at_ w.at_
  if b.health = 0 || 3*g.rules.far < far then return (w,none)
  if w.time % g.rules.second = 0 then
    let harm := (g.block (grid.kind b.at_)).harm+(if kind.burns ≠ 0 && !w.isNight g && get grid.sky (b.at_+u) = bright then kind.burns else 0)
    if b.health ≤ harm then return (w,none)
    b := {b with health := b.health-harm}
  if !w.holds g b.at_ then
    return (w,some (if w.solid g (b.at_-u) then b else {b with at_ := b.at_-u}))
  if 0 < b.wait then return (w,some {b with wait := b.wait-1})
  if !kind.tame && close grid b.at_ w.at_ then
    let harm := (kind.harm*(100-shield g w.bag)+99)/100
    return (w.hurt harm b.kind,some {b with wait := kind.rest-1})
  let here := get w.trail b.at_
  if !kind.tame && w.mark ≤ here && here ≤ w.mark+kind.sight then
    for d in [0:4] do
      let s := grid.next b.at_ d
      for p in [s,s+u,s-u,s-2*u,s-3*u,s-4*u] do
        let t := get w.trail p
        if w.mark ≤ t && t < here && !w.beasts.any (·.at_ = p) then return (w,some {b with at_ := p, wait := kind.pace-1})
    for p in [b.at_+u,b.at_-u] do
      let t := get w.trail p
      if w.mark ≤ t && t < here then return (w,some {b with at_ := p, wait := kind.pace-1})
    return (w,some {b with wait := kind.pace-1})
  if 0 < kind.digs && far ≤ kind.sight then
    let (x,y,z) := grid.spot b.at_; let (a,c,t) := grid.spot w.at_
    let (dx,dy) := (((x : Int)-a).natAbs,((y : Int)-c).natAbs)
    let side := if dy ≤ dx then (if x < a then 0 else 1) else if y < c then 2 else 3
    let s := grid.next b.at_ side
    let cells := if dx = 0 && dy = 0 then (if z < t then [b.at_+2*u] else [b.at_-u]) else if z < t then [s+2*u,b.at_+2*u,s+u] else if t < z then [s+u,s,s-u] else [s+u,s]
    let blocked := cells.filter (w.solid g)
    match blocked with
    | [] =>
      let p := if dx = 0 && dy = 0 then (if z < t then b.at_+u else b.at_-u) else if z < t then s+u else if t < z then s-u else s
      return (w,some (if w.room g p then {b with at_ := p, wait := 2*kind.pace-1} else {b with wait := kind.pace-1}))
    | i :: _ =>
      match (g.block (grid.kind i)).hard with
      | some h => if h ≤ kind.digs then return (w.change g i air,some {b with wait := h-1}) else return (w,some {b with wait := kind.rest})
      | none => return (w,some {b with wait := kind.rest})
  let (d,dice) := w.dice.roll 8
  let w := {w with dice}
  let s := w.grid.next b.at_ d
  if d < 4 then
    for p in [s,s+u,s-u] do
      if w.room g p && w.holds g p then return (w,some {b with at_ := p, wait := 2*kind.pace-1})
  return (w,some {b with wait := 2*kind.pace-1})

private def creatures (g : Game) (w : World) : World := Id.run do
  if w.beasts.isEmpty then return w
  let mut w := w
  let hostile (b : Beast) : Bool := !(g.creatures.getD b.kind default).tame
  -- A drop is free along the way, so a near creature can be some cells more away than its sight.
  let awake := w.beasts.any fun b => hostile b && w.grid.far b.at_ w.at_ ≤ (g.creatures.getD b.kind default).sight+4
  -- The old ways stay right until the player moves or a block changes.
  if awake && w.time % 4 = 0 && (w.chased ≠ w.at_ || get w.trail w.at_ ≠ w.mark) then w := w.chase g (g.creatures.foldl (fun m c => if c.tame then m else max m c.sight) 0)
  let list := w.beasts
  let mut out := #[]
  for b in list do
    let (w',b') := w.move g b
    w := w'
    if let some b := b' then out := out.push b
  return {w with beasts := out}

/-- Try some places around the player for a new creature. -/
private def appear (g : Game) (w : World) : World := Id.run do
  let r := g.rules
  if g.creatures.isEmpty || r.every = 0 || w.time % r.every ≠ 0 then return w
  let mut w := w
  let tame (b : Beast) : Bool := (g.creatures.getD b.kind default).tame
  let all := g.creatures.foldl (fun n c => n+c.weight) 0
  let (x,y,z) := w.grid.spot w.at_
  for _ in [0:r.tries] do
    let (a,d) := w.dice.roll (2*r.far+1); let (b,d) := d.roll (2*r.far+1); let (c,d) := d.roll 17; let (pick,d) := d.roll all
    w := {w with dice := d}
    let (px,py,pz) := ((x : Int)+a-r.far,(y : Int)+b-r.far,(z : Int)+c-8)
    if px < 1 || py < 1 || pz < 1 || (w.grid.wide : Int) ≤ px+1 || (w.grid.deep : Int) ≤ py+1 || (w.grid.high : Int) ≤ pz+3 then continue
    let mut i := w.grid.cell px.toNat py.toNat pz.toNat
    for _ in [0:8] do
      if w.solid g i || w.holds g i then break
      i := i-w.grid.up
    if !(w.room g i && w.solid g (i-w.grid.up)) || w.grid.far i w.at_ < r.near then continue
    let mut n := pick
    let mut kind := 0
    for k in [0:g.creatures.size] do
      kind := k
      let v := (g.creatures.getD k default).weight
      if n < v then break
      n := n-v
    let k := g.creatures.getD kind default
    let light := w.light g i
    let height := i/w.grid.up
    let full := if k.tame then r.herd ≤ w.beasts.countP tame else r.crowd ≤ w.beasts.countP (!tame ·)
    if !full && k.dark ≤ light && light ≤ k.light && k.low ≤ height && height ≤ k.high && k.from_ ≤ w.day g then
      w := {w with beasts := w.beasts.push {kind, at_ := i, health := k.health, wait := k.rest}}
  return w

/-! ## The body and the eyes -/

private def body (g : Game) (w : World) : World := Id.run do
  let r := g.rules
  let mut w := w
  let u := w.grid.up
  -- A block came into the body: the body goes up.
  if w.solid g w.at_ then w := {w with at_ := w.at_+u}
  if !w.holds g w.at_ then
    w := {w with at_ := w.at_-u, dropped := w.dropped+1}
    if w.holds g w.at_ then
      let soft := (g.block (w.grid.kind w.at_)).fluid.isSome
      if r.safe < w.dropped && !soft then w := w.hurt ((w.dropped-r.safe)*r.fall) (fallCause g)
      w := {w with dropped := 0}
  else w := {w with dropped := 0}
  w := {w with empty_ := w.empty_+100}
  if 100*r.hunger ≤ w.empty_ then w := {w with empty_ := w.empty_-100*r.hunger, food := w.food-1}
  if w.food = 0 then
    w := {w with heal := w.heal+1}
    if r.starve ≤ w.heal then w := {w.hurt 1 (fallCause g+2) with heal := 0}
  else if r.fed ≤ w.food && w.health < r.health then
    w := {w with heal := w.heal+1}
    if r.mend ≤ w.heal then w := {w with heal := 0, health := w.health+1}
  if w.time % r.second = 0 then
    let here := w.grid.kind w.at_
    let floor := w.grid.kind (w.at_-u)
    let worst := if (g.block here).harm < (g.block floor).harm then floor else here
    let harm := (g.block worst).harm
    if 0 < harm then w := w.hurt harm (g.creatures.size+worst)
  return w

/-- Mark the blocks on all free lines from the eye. -/
private def look (g : Game) (w : World) : World := Id.run do
  if w.looked = w.at_ && w.time % 8 ≠ 0 then return w
  let grid := w.grid
  let eye := w.at_+grid.up
  let sun := w.sun g
  let mut seen := w.seen
  let mut finds := w.finds
  let w := {w with seen := #[], finds := #[], looked := w.at_}
  seen := (seen.setIfInBounds w.at_ true).setIfInBounds eye true
  for ray in g.rays do
    let mut near := 0
    -- The light on a wall is that of the open cell before it.
    let mut last := eye
    for step in ray do
      let i := ((eye : Int)+step).toNat
      let k := grid.kind i
      let wall := bright ≤ get g.optics.dims k
      near := near+1
      if !seen.getD i true then
        if near < 5 || g.rules.gleam ≤ grid.lightAt sun (if wall then last else i) then
          seen := seen.setIfInBounds i true
          if !(g.common.getD k true) && (g.block k).fluid.isNone then finds := finds.modify k (·.push i)
      if wall then break
      last := i
  return {w with seen, finds}

/-- The player falls: a part of each good is lost, and the player wakes up at home. -/
private def fallen (g : Game) (w : World) (cause : Nat) : World :=
  let r := g.rules
  let gone := w.bag.map (·*r.lost/100)
  let home := ((List.range w.grid.high).map (w.home+·*w.grid.up)).find? (w.room g) |>.getD w.home
  let deaths := w.book.deaths.push (w.time,cause,w.at_/w.grid.up)
  {w with bag := Supply.minus w.bag gone, at_ := home, health := r.health, food := max (r.food/2) w.food, beasts := #[], dropped := 0, busy := r.second*5, digging := (0,0), chased := 0
          book := {w.book with deaths, lost := w.book.lost.mapIdx fun i n => n+get gone i}
          over := if r.lives.any (· ≤ deaths.size) then some false else none}

/-- One tick. An order has no effect while the player is busy or falls. -/
def tick (g : Game) (w : World) (order : Order) : World := Id.run do
  if w.over.isSome then return w
  let mut w := w
  let before := w.book.harm
  if 0 < w.busy then w := {w with busy := w.busy-1}
  else if w.holds g w.at_ then w := w.act g order
  w := w.settle g
  w := w.flow g
  w := w.grow g
  w := w.creatures g
  w := w.appear g
  w := w.body g
  w := w.look g
  w := {w with time := w.time+1}
  if w.health = 0 then
    let mut cause := 0
    let mut most := 0
    for i in [0:before.size] do
      let n := get w.book.harm i-get before i
      if most < n then
        most := n
        cause := i
    return w.fallen g cause
  if w.time % g.rules.second = 0 && w.wins g then return {w with over := some true}
  return if g.design.limit ≤ w.time then {w with over := some false} else w

end World
end Gamelib.BlockWorld
