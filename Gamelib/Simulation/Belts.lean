import Gamelib.Core.Depot
import Gamelib.Simulation.RecipeBook
import Gamelib.Space.Placement
import Gamelib.Verification.Orbit.Repeat

/-! Conveyor belts, splitters, crossings, sorters, machines, stores and generators that push items to each other tick by tick, with back-pressure: a full machine stops the belt in front of it. The same engine fits a
factory, a mail room, a water works or a kitchen line. It proves that no item is lost or doubled, and it finds the exact rate in the long run, a deadlock and the bottleneck. The rules are deterministic. -/

namespace Gamelib.Belts

/-- What a node does.
* `belt` holds one item for `pace` ticks. With several ways it is a splitter and serves them in turn. A way that is full or does not take the item is left out.
* `machine` runs a recipe of the book. It stocks inputs for two runs and holds a finished run back until the outputs of the last one are gone.
* `store` takes `room` items of any kind and gives them away in the order of their numbers. Use it as a buffer or as a chest.
* `hub` is the end of the line. It takes these items without a limit, or all items for `none`.
* `burner` turns one item `fuel` into `power` for `ticks` ticks. -/
inductive Work where
  | belt (pace : Nat)
  | machine (recipe : Nat)
  | store (room : Nat)
  | hub (wants : Option (List Nat) := none)
  | burner (fuel ticks power : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A way to the node `to`. With `only`, just this item can take it, and the item takes no other way. A splitter with such a way is a sorter. -/
structure Way where
  to : Nat
  only : Option Nat := none
  deriving Repr, DecidableEq, Inhabited
/-- `speed` is 1000 for a usual machine and 2000 for one with twice the speed. -/
structure Node where
  work : Work
  ways : List Way := []
  speed : Nat := 1000
  deriving Repr, DecidableEq, Inhabited

/-- A line of nodes. Items are the numbers below `items`. `mains` is power that is always there. `none` means that the game has no power, or enough of it. A recipe with power zero never slows down.
Build it with `line` or `ofLayout`, because they compute `order`. -/
structure _root_.Gamelib.Belts where
  book : RecipeBook
  items : Nat
  nodes : Array Node
  order : List Nat
  mains : Option Nat := none

/-- A line from nodes. The nodes move from the ends to the starts, so that a full row of items moves at once. In a ring one gap of a tick can stay. -/
def line (book : RecipeBook) (items : Nat) (nodes : Array Node) (mains : Option Nat := none) : Belts :=
  let n := nodes.size
  -- The longest way to an end, or `n` in a ring.
  let far := (List.range n).foldl (fun (far : Array Nat) _ => (List.range n).foldl (fun far i => far.setIfInBounds i (min n ((nodes.getD i default).ways.foldl (fun m w => max m (far.getD w.to 0+1)) 0))) far) (Array.replicate n 0)
  {book,items,nodes,mains,order := (Array.range n).qsort (fun a b => far.getD a 0 < far.getD b 0 || far.getD a 0 == far.getD b 0 && a < b) |>.toList}

/-- A moment of the line. Each node has two places: the even one for inputs and the odd one for outputs and items on a belt. `held` is the item on a belt plus one, `age` its ticks there, `turn` the next way of a splitter
and `work` the progress of a machine in thousandths of a tick. -/
structure State (places items : Nat) where
  counts : Array Nat
  size : counts.size = places*items
  held : Array Nat
  age : Array Nat
  turn : Array Nat
  work : Array Nat
  deriving DecidableEq

variable (b : Belts)
abbrev places : Nat := 2*b.nodes.size
abbrev Now := State b.places b.items
def node (i : Nat) : Node := b.nodes.getD i default
/-- An empty line. `start` puts items into the inputs of nodes: node, item and amount. -/
def begin_ (start : List (Nat × Nat × Nat) := []) : Now b :=
  let d := start.foldl (fun d (i,k,n) => d.add (2*i) k n) (Depot.empty b.places b.items)
  let z := Array.replicate b.nodes.size 0
  ⟨d.counts,d.size,z,z,z,z⟩

/-- What happened in one tick, or in several ones: made and used items by kind, items at each hub by node and kind, and the least power in thousandths of the demand. -/
structure Books where
  made : Array Nat
  used : Array Nat
  home : Array Nat
  power : Nat := 1000
  deriving Repr, DecidableEq, Inhabited
def Books.empty : Books := {made := Array.replicate b.items 0,used := Array.replicate b.items 0,home := Array.replicate (b.nodes.size*b.items) 0}
/-- Add the books of a later time. The power is the least one. -/
def Books.plus (x y : Books) : Books := ⟨Array.zipWith (·+·) x.made y.made,Array.zipWith (·+·) x.used y.used,Array.zipWith (·+·) x.home y.home,min x.power y.power⟩

/-- The demand for power now. -/
def demand (s : Now b) : Nat := (List.range b.nodes.size).foldl (fun n i => match (b.node i).work with | .machine r => if 0 < s.work.getD i 0 then n+(b.book.recipe r).power else n | _ => n) 0
def supply (s : Now b) : Nat := (List.range b.nodes.size).foldl (fun n i => match (b.node i).work with | .burner _ _ p => if 0 < s.work.getD i 0 then n+p else n | _ => n) (b.mains.getD 0)
/-- Power in thousandths of the demand, at most 1000. `extra` is a load outside of this line. -/
def powerNow (s : Now b) (extra : Nat := 0) : Nat :=
  if b.mains.isNone && !b.nodes.any (·.work matches .burner ..) then 1000 else let need := b.demand s+extra; if need == 0 then 1000 else min 1000 (1000*b.supply s/need)

/-- The node takes one more item of this kind. -/
def accepts (stock : Nat → Nat → Nat) (held : Array Nat) (j k : Nat) : Bool := match (b.node j).work with
  | .belt _ => held.getD j 0 == 0
  | .machine r => stock (2*j) k < 2*Exchange.amount (b.book.recipe r).takes k
  | .store room => (List.range b.items).foldl (fun n k => n+stock (2*j+1) k) 0 < room
  | .hub wants => wants.all (·.contains k)
  | .burner fuel _ _ => k == fuel && stock (2*j) k < 2
/-- The next way for an item from the way with the number `turn` on, and its number. -/
def way? (stock : Nat → Nat → Nat) (held : Array Nat) (i k turn : Nat) : Option (Nat × Way) :=
  let all := (b.node i).ways.zipIdx
  let all := if all.any (·.1.only == some k) then all.filter (·.1.only == some k) else all.filter (·.1.only.isNone)
  ((all.filter (turn ≤ ·.2) ++ all.filter (·.2 < turn)).find? fun (w,_) => b.accepts stock held w.to k).map fun (w,n) => (n,w)

/-- One tick. The books start empty, and the type of the depot holds the proof that they are right. -/
private def run1 (s : Now b) (extra : Nat) : (Depot b.places b.items (Depot.total b.places b.items s.counts)) × Array Nat × Array Nat × Array Nat × Array Nat × Array Nat × Nat := Id.run do
  let power := b.powerNow s extra
  let mut d := Depot.ofCounts s.counts s.size
  let mut held := s.held; let mut age := s.age; let mut turn := s.turn; let mut work := s.work
  let mut home := Array.replicate (b.nodes.size*b.items) 0
  for i in b.order do
    let x := b.node i
    let mut out : List Nat := []
    match x.work with
    | .belt pace =>
      if 0 < held.getD i 0 then
        let a := min pace (age.getD i 0+1)
        age := age.setIfInBounds i a
        if pace ≤ a then out := [held.getD i 0-1]
    | .machine r =>
      let c := b.book.recipe r
      let mut w := work.getD i 0
      if 0 < w then w := w+(if c.power == 0 then 1000 else power)*x.speed/1000
      if 1000*c.ticks < w then
        d := d.addAll (2*i+1) c.gives
        w := 0
      if w == 0 && c.gives.all (fun (k,q) => d.count (2*i+1) k ≤ q) then
        if let some e := d.useAll? (2*i) c.takes then
          d := e; w := 1
      work := work.setIfInBounds i w
      out := (c.gives.map (·.1)).eraseDups
    | .store _ => out := ((List.range b.items).find? fun k => 0 < d.count (2*i+1) k).toList
    | .burner fuel ticks _ =>
      let mut w := work.getD i 0
      if 0 < w then w := if ticks ≤ w then 0 else w+1
      if w == 0 then
        if let some e := d.use? (2*i) fuel then
          d := e; w := 1
      work := work.setIfInBounds i w
    | .hub _ => pure ()
    -- Send one item of each kind that is ready.
    for k in out do
      if let some (n,w) := b.way? d.count held i k (turn.getD i 0) then
        let place := match (b.node w.to).work with | .belt _ | .store _ => 2*w.to+1 | _ => 2*w.to
        if let some e := d.move? (2*i+1) place k then
          d := e
          turn := turn.setIfInBounds i (if n+1 < x.ways.length then n+1 else 0)
          if x.work matches .belt _ then
            held := held.setIfInBounds i 0; age := age.setIfInBounds i 0
          match (b.node w.to).work with
          | .belt _ => held := held.setIfInBounds w.to (k+1); age := age.setIfInBounds w.to 0
          | .hub _ =>
            if let some f := d.use? place k then
              d := f; home := home.modify (w.to*b.items+k) (·+1)
          | _ => pure ()
  return (d,held,age,turn,work,home,power)
def step (s : Now b) (extra : Nat := 0) : Now b × Books :=
  let (d,held,age,turn,work,home,power) := b.run1 s extra
  (⟨d.counts,d.size,held,age,turn,work⟩,⟨d.made,d.used,home,power⟩)

variable {b} in
/-- Items of one kind anywhere in the line. -/
def State.sum (s : Now b) (k : Nat) : Nat := Depot.total b.places b.items s.counts k
/-- No item is lost or doubled, for each line, each moment and each item: what lies in the line after a tick and what was used in it is what was there and what was made. Items at a hub count as used. -/
theorem step_balance (s : Now b) (extra k : Nat) (h : k < b.items) :
    (b.step s extra).1.sum k + (b.step s extra).2.used.getD k 0 = s.sum k + (b.step s extra).2.made.getD k 0 := (b.run1 s extra).1.balance k h

/-- Play some ticks from a moment, and add up the books. `extra` is the outside load at each tick. -/
def run (s : Now b) (ticks : Nat) (extra : Nat → Nat := fun _ => 0) : Now b × Books :=
  (List.range ticks).foldl (fun (s,x) t => let (s,y) := b.step s (extra t); (s,x.plus y)) (s,Books.empty b)

/-! ## The long run -/

/-- The round in which the line repeats itself: its first tick, its length and all that happens in it. -/
structure Round where
  first : Nat
  ticks : Nat
  books : Books
  deriving Repr, Inhabited
private def next (s : Now b) : Except Empty (Now b) := .ok (b.step s).1
/-- Follow the line until a moment comes back. From then on it repeats this round for ever, by `Orbit.firstRepeat?_periodic`, so all rates of the round are exact rates of the long run. `none` means that the search ended before. -/
def round? (start : Now b := b.begin_) (most : Nat := 20000) : Option Round :=
  (Orbit.firstRepeat? (next b) start most).map fun (i,j,s) => ⟨i,j-i,(b.run s (j-i)).2⟩
def Round.home (r : Round) (items item : Nat) : Nat := (List.range (r.books.home.size/max 1 items)).foldl (fun n i => n+r.books.home.getD (i*items+item) 0) 0
/-- Items of one kind for each tick at all hubs in the long run. A rate of zero is a deadlock, or an item that this line does not make. -/
def rate? (item : Nat) (start : Now b := b.begin_) (most : Nat := 20000) : Option Rat := (b.round? start most).map fun r => (r.home b.items item : Nat)/(r.ticks : Rat)
/-- The line stops for ever: in the round that repeats, no hub gets anything and no machine finishes. `some false` proves that it runs for ever. -/
def stuck? (start : Now b := b.begin_) (most : Nat := 20000) : Option Bool := (b.round? start most).map fun r => r.books.home.all (· == 0) && r.books.made.all (· == 0)

/-! ## Questions about a line -/

/-- All machines of one recipe work at `speed` thousandths of the usual speed. -/
def faster (recipe : Nat) (speed : Nat := 2000) : Belts := {b with nodes := b.nodes.map fun n => if n.work == .machine recipe then {n with speed} else n}
def recipes : List Nat := (b.nodes.toList.filterMap fun n => match n.work with | .machine r => some r | _ => none).eraseDups
/-- The bottleneck: recipes whose machines raise the rate of an item if they alone get twice as fast. The list is empty if two kinds hold the line back together, if the belts are too slow or if the search for a rate ends too early. -/
def bottlenecks (item : Nat) : List Nat := let base := b.rate? item; b.recipes.filter fun r => match base,(b.faster r).rate? item with | some x,some y => x < y | _,_ => false
/-- The same line with all belts at another pace. If this raises the rate, the belts are the bottleneck. -/
def withPace (pace : Nat) : Belts := {b with nodes := b.nodes.map fun n => if n.work matches .belt _ then {n with work := .belt pace} else n}
/-- Outputs without any way, by node and item. Such a machine fills up and stops. -/
def unsent : List (Nat × Nat) := (List.range b.nodes.size).flatMap fun i => match (b.node i).work with
  | .machine r => ((b.book.recipe r).gives.filter fun (k,_) => !(b.node i).ways.any fun w => w.only.all (· == k)).map fun (k,_) => (i,k)
  | _ => []
/-- Why a machine stands still: an input is missing, an output is not taken away, or it has no power. Show this to the player. -/
inductive Halt where | runs | starved (item : Nat) | full (item : Nat) | dark deriving Repr, DecidableEq
def halt (s : Now b) (i : Nat) : Halt :=
  let count (p k : Nat) : Nat := s.counts.getD (p*b.items+k) 0
  match (b.node i).work with
  | .machine r =>
    let c := b.book.recipe r
    if 0 < s.work.getD i 0 then if c.power != 0 && b.powerNow s == 0 then .dark else .runs
    else match c.gives.find? fun (k,q) => q < count (2*i+1) k with
      | some (k,_) => .full k
      | none => match c.takes.find? fun (k,_) => count (2*i) k < Exchange.amount c.takes k with | some (k,_) => .starved k | none => .runs
  | _ => .runs
/-- The reasons of all machines, with the numbers of their nodes. -/
def halts (s : Now b) : List (Nat × Halt) := (List.range b.nodes.size).filterMap fun i => if (b.node i).work matches .machine _ then some (i,b.halt s i) else none

/-! ## Lines on a grid -/

/-- The name of an opening. A part can hold several nodes, such as the two lanes of a crossing. `item` sends just one item through this output. -/
structure Slot where
  lane : Nat := 0
  item : Option Nat := none
  /-- The output can stay without a partner. -/
  free : Bool := false
  deriving Repr, DecidableEq, Inhabited
/-- A part for the grid: its shape and the work of each lane. `kind` is a name for prices and lists. -/
structure Part where
  kind : String
  form : Placement.Form Slot
  lanes : List Work
  speed : Nat := 1000
  deriving Repr, DecidableEq, Inhabited
namespace Part
open Placement
private def edge (cells : List Cell) : List (Cell × Nat) := cells.flatMap fun c => (List.range 4).filterMap fun h => if cells.contains (ahead c h) then none else some (c,h)
/-- A block of cells. Items leave through `outs`: a cell, a side and the item. Everything can come in on all other sides. -/
def block (kind : String) (work : Work) (width height : Nat) (outs : List (Cell × Nat × Option Nat) := []) : Part :=
  let cells := box width height
  {kind,lanes := [work],form := {cells,ports := outs.map (fun (c,h,k) => {name := {item := k},cell := c,side := h}) ++
    ((edge cells).filter fun x => !outs.any fun (c,h,_) => (c,h) == x).map fun (c,h) => {name := {},cell := c,side := h,gives := false}}}
/-- A belt that moves an item east in `pace` ticks. It takes items from behind and from both sides. Turn it for the other directions. -/
def belt (pace : Nat) (kind : String := "belt") : Part := block kind (.belt pace) 1 1 [((0,0),0,none)]
/-- A splitter takes items from behind and gives them in turn to the front and to both sides, as far as something takes them there. -/
def splitter (pace : Nat) (kind : String := "splitter") : Part :=
  {kind,lanes := [.belt pace],form := {cells := [(0,0)],ports := {name := {},side := 2,gives := false} :: [0,1,3].map fun h => {name := {free := true},side := h}}}
/-- A sorter sends one item to the right-hand side and everything else to the front. -/
def sorter (pace item : Nat) (kind : String := "sorter") : Part :=
  {kind,lanes := [.belt pace],form := {cells := [(0,0)],ports := [{name := {},side := 2,gives := false},{name := {},side := 0},{name := {item := some item},side := 1}]}}
/-- Two lanes that cross: one runs east. The other one runs south, or north with `north`. -/
def bridge (pace : Nat) (north : Bool := false) (kind : String := "bridge") : Part :=
  let (a,b) := if north then (1,3) else (3,1)
  {kind,lanes := [.belt pace,.belt pace],form := {cells := [(0,0)],ports := [{name := {},side := 2,gives := false},{name := {},side := 0},{name := {lane := 1},side := a,gives := false},{name := {lane := 1},side := b}]}}
end Part

/-- The rules for `Placement`: each output needs a partner unless it is free, and inputs can stay open. `stands` can ask for ore under a digger. -/
def rules (inside : Placement.Cell → Bool) (stands : Part → Placement.Cell → Bool := fun _ _ => true) : Placement.Rules Part Slot where
  form := Part.form
  inside := inside
  stands := stands
  open_ p := !p.gives || p.name.free
/-- A dragged belt through corners. The last cell has the heading `last`. -/
def drag (corners : List Placement.Cell) (last : Nat) (part : Part := .belt 5) : List (Placement.Piece Part) := (Placement.trail corners last).map fun (c,h) => ⟨part,c,h⟩
/-- The line of a layout. Lanes get their numbers in the order of the pieces. Check the layout with `Placement.Rules.issues` too, because an output without a partner has no way here. -/
def ofLayout (book : RecipeBook) (items : Nat) (l : List (Placement.Piece Part)) (mains : Option Nat := none) : Belts :=
  let r := rules fun _ => true
  let (lanes,_) := l.foldl (fun (out,n) p => (out ++ [(p,n)],n+p.kind.lanes.length)) (([] : List (Placement.Piece Part × Nat)),0)
  let ins : Std.HashMap (Placement.Cell × Nat) Nat := lanes.foldl (fun m (p,n) => (r.ports p).foldl (fun m q => if q.gives then m else m.insert (q.cell,q.side%4) (n+q.name.lane)) m) {}
  line book items (mains := mains) <| (lanes.flatMap fun (p,_) => p.kind.lanes.zipIdx.map fun (w,lane) =>
    {work := w,speed := p.kind.speed,ways := (r.ports p).filterMap fun q => if q.gives && q.name.lane == lane then ins[(Placement.ahead q.cell q.side,(q.side+2)%4)]?.map fun j => ⟨j,q.name.item⟩ else none}).toArray
/-- Lay belts from an output of the piece `src` to the piece `dst` over free cells. `item` picks the output. The belts take the shortest way and cross nothing. -/
def connect? (r : Placement.Rules Part Slot) (belt : Part) (l : List (Placement.Piece Part)) (src : Nat) (item : Option Nat) (dst : Nat) : Option (List (Placement.Piece Part)) := do
  let a ← l[src]?; let b ← l[dst]?
  let outs := (r.ports a).filter fun p => p.gives && p.name.item == item
  let ins := (r.ports b).filter (!·.gives)
  if outs.any fun p => ins.any (r.meet p) then return l
  let free := r.free l
  let ways := outs.flatMap fun p => ins.filterMap fun q => Placement.route? free (Placement.ahead p.cell p.side) (Placement.ahead q.cell q.side) ((q.side+2)%4)
  let best ← ways.foldl (fun (m : Option (List (Placement.Cell × Nat))) w => if m.all (w.length < ·.length) then some w else m) none
  return l ++ best.map fun (c,h) => ⟨belt,c,h⟩
/-- Lay all belts one after another: from a piece, its item and to a piece. The answer has no fault. `none` proves nothing, because an earlier belt can close the way of a later one. Try another order. -/
def wire? (r : Placement.Rules Part Slot) (belt : Part) (links : List (Nat × Option Nat × Nat)) (l : List (Placement.Piece Part)) : Option (List (Placement.Piece Part)) :=
  (links.foldlM (fun l (a,k,b) => connect? r belt l a k b) l).filter fun l => (r.issues l).isEmpty
theorem wire?_sound {r : Placement.Rules Part Slot} {belt : Part} {links : List (Nat × Option Nat × Nat)} {l m : List (Placement.Piece Part)} (h : wire? r belt links l = some m) : r.issues m = [] := by
  simpa using (Option.filter_eq_some_iff.mp h).2
/-- Place and route: find spots for the parts, next to the pieces in `fixed`, and lay the belts between them. `links` counts the fixed pieces first and then the parts. The search takes the first spots that work, so shuffle
or sort the spots for other layouts. The answer has no fault. `none` proves nothing. -/
def design? (r : Placement.Rules Part Slot) (belt : Part) (parts : List Part) (links : List (Nat × Option Nat × Nat)) (spots : List Placement.Cell) (fixed : List (Placement.Piece Part) := []) (turns : List Nat := [0])
    (tries : Nat := 2000) : Option (List (Placement.Piece Part)) :=
  (({r with open_ := fun _ => true} : Placement.Rules Part Slot).arrange? parts spots fixed turns tries fun l => (wire? r belt links l).isSome).bind (wire? r belt links)
theorem design?_sound {r : Placement.Rules Part Slot} {belt : Part} {parts : List Part} {links : List (Nat × Option Nat × Nat)} {spots : List Placement.Cell} {fixed m : List (Placement.Piece Part)} {turns : List Nat} {tries : Nat}
    (h : design? r belt parts links spots fixed turns tries = some m) : r.issues m = [] := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact wire?_sound h
/-- The number of the first node of a piece. -/
def nodeOf (l : List (Placement.Piece Part)) (piece : Nat) : Nat := ((l.take piece).map (·.kind.lanes.length)).sum
end Gamelib.Belts
