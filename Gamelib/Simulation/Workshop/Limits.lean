import Gamelib.Core.Spawn
import Gamelib.Simulation.Workshop.Round

/-! An upper limit for the score of a workshop. Hands, stations and plates each have a fixed number of ticks, and each dish needs a part of them.
No plan serves more dishes than all these limits allow. `Engine.play` gives a lower limit, so the best score lies between the two. -/

namespace Gamelib.Workshop

/-- One dish of each kind needs `uses` ticks of something, in the order of the dishes. All dishes of a round together need at most `cap`. -/
structure Limit where
  name : String
  cap : Nat
  uses : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- The sum of the products of two lists. Extra entries of the longer list do not count. -/
def dot : List Nat → List Nat → Nat
  | u :: us,n :: ns => u*n + dot us ns
  | _,_ => 0

/-- These numbers of served dishes respect the limit. -/
def Limit.holds (l : Limit) (counts : List Nat) : Bool := dot l.uses counts ≤ l.cap

/-- What is left after `n` dishes of the first kind. -/
def Limit.after (l : Limit) (n : Nat) : Limit := {l with cap := l.cap - l.uses.headD 0*n,uses := l.uses.tail}

/-- The greatest value of all numbers of dishes that respect every limit. Each dish has a value and a greatest number. The search tries all numbers, so
use it for up to about five dishes. -/
def most : List (Nat × Nat) → List Limit → Nat
  | [],_ => 0
  | (value,top) :: rest,limits => ((List.range (top+1)).map fun n =>
      if limits.all fun l => l.uses.headD 0*n ≤ l.cap then value*n + most rest (limits.map (·.after n)) else 0).max?.getD 0

private theorem holds_cons {l : Limit} {n : Nat} {ns : List Nat} (h : l.holds (n :: ns) = true) :
    l.uses.headD 0*n ≤ l.cap ∧ (l.after n).holds ns = true := by
  unfold Limit.holds Limit.after at *
  cases e : l.uses with
  | nil => simp [dot]
  | cons u us =>
    simp only [e,dot,decide_eq_true_eq] at h
    exact ⟨by simp only [List.headD_cons]; omega,decide_eq_true (by simp only [List.headD_cons,List.tail_cons]; omega)⟩

/-- No numbers of dishes within the limits are worth more than `most`. This is a statement about all plans, if the limits are right for all plans. -/
theorem most_sound (dishes : List (Nat × Nat)) (limits : List Limit) (counts : List Nat) (size : counts.length = dishes.length)
    (top : ∀ p ∈ dishes.zip counts, p.2 ≤ p.1.2) (ok : ∀ l ∈ limits, l.holds counts = true) :
    dot (dishes.map (·.1)) counts ≤ most dishes limits := by
  induction dishes generalizing limits counts with
  | nil => simp [dot]
  | cons d rest ih =>
    obtain ⟨value,cap⟩ := d
    cases counts with
    | nil => simp at size
    | cons n ns =>
      have small : n ≤ cap := top ((value,cap),n) (by simp)
      have all_ : (limits.all fun l => l.uses.headD 0*n ≤ l.cap) = true := by
        simp only [List.all_eq_true,decide_eq_true_eq]
        exact fun l h => (holds_cons (ok l h)).1
      have tail := ih (limits.map (·.after n)) ns (by simpa using size) (fun p h => top p (by simp [h])) (by
        intro l h
        obtain ⟨m,mem,rfl⟩ := List.mem_map.mp h
        exact (holds_cons (ok m mem)).2)
      simp only [most,List.map_cons,dot]
      refine Nat.le_trans (Nat.add_le_add_left tail _) ?_
      have mem : value*n + most rest (limits.map (·.after n)) ∈ (List.range (cap+1)).map fun n =>
          if limits.all fun l => l.uses.headD 0*n ≤ l.cap then value*n + most rest (limits.map (·.after n)) else 0 :=
        List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),by rw [ite_eq_left all_]⟩
      exact List.le_max?_getD_of_mem mem

/-! ## Limits from the data of a workshop -/

namespace Engine
variable (r : Engine)

/-- Cells from which a worker reaches each station, on any floor. -/
private def reach : Array (List Nat) := (Array.range r.shop.stations.length).map fun s =>
  (r.shop.layout.floors.toList.flatMap fun f => (f.touch.getD s #[]).toList).eraseDups

/-- The ways of all floors, and the cells between which an item moves without hands: over a shelf, on a belt or with a moving floor. With `both` these ways are
open in both directions, and a fall leads to the starts. -/
private def ways (both : Bool) : Array (List (Nat × Bool)) × List (List Nat × List Nat) :=
  let w := r.shop
  let touch := reach r
  let count := ((w.layout.floors[0]?).map (·.links.size)).getD 0
  let index (n : String) : Nat := (w.stations.findIdx? (·.name == n)).getD 0
  let free := (w.stations.zipIdx.filterMap fun (s,i) => match s.use with
    | .shelf _ => some (touch.getD i [],touch.getD i [])
    | .belt to _ => some (touch.getD i [],touch.getD (index to) [])
    | _ => none) ++
    ((w.layout.spans.toList.flatMap fun (_,_,move) => move.toList.zipIdx.filterMap fun (q,c) =>
      match q with | some q => if q = c then none else some ([c],[q]) | none => if both then some ([c],w.starts) else none).eraseDups)
  ((Array.range count).map fun c => (w.layout.floors.toList.flatMap fun f => (f.links.getD c #[]).toList).eraseDups,
    if both then free ++ free.map fun (a,b) => (b,a) else free)

private def far₀ : Nat := 1000000

/-- The least ticks of hands from each cell to a cell with a start value, plus that value. All floors of the round count at once, so the answer is never too
large. -/
private def flood (net : Array (List (Nat × Bool)) × List (List Nat × List Nat)) (start : Array Nat) : Array Nat := Id.run do
  let mut far := start
  for _ in [0:start.size+1] do
    let old := far
    for c in [0:start.size] do
      for (q,diagonal) in net.1.getD c [] do
        far := far.modify c (min · (far.getD q far₀ + r.shop.stride diagonal))
    for (from_,to) in net.2 do
      let d := to.foldl (fun m c => min m (far.getD c far₀)) far₀
      for c in from_ do far := far.modify c (min · d)
    if far == old then break
  return far

private def seedAt (count : Nat) (cells : List Nat) (value : Nat → Nat) : Array Nat :=
  cells.foldl (fun a c => a.set! c (value c)) (Array.replicate count far₀)

/-- Ticks of hands for things that move over a floor.

`height` gives a number to each cell that changes by at most the ticks of a way. A worker who puts an item down at a high cell and takes the next one at a low cell
walks at least the difference without an item. So each way counts with its rise, and all these ways back count too. With a height of zero only the ways with items count. -/
private structure Hands where
  /-- The least ticks from one station to another one, with both grabs. -/
  leg : Nat → Nat → Bool → Nat
  /-- The least ticks for an item that waits at each station, from its crates on. A station that never gives the item has `far₀`. -/
  item : String → Array Nat

private def handsOf (net : Array (List (Nat × Bool)) × List (List Nat × List Nat)) (height : Array Nat) : Hands :=
  let w := r.shop
  let touch := reach r
  let count := net.1.size
  let stations := w.stations.toArray
  let table := stations.zipIdx.map fun (s,j) => if s.use.kind?.isNone && s.use != .hatch && !(s.use matches .stack ..) then #[] else
    let far := flood r net (seedAt count (touch.getD j []) (height.getD · 0))
    touch.map fun l => l.foldl (fun m c => min m (far.getD c far₀ - height.getD c 0)) far₀
  let leg (a b : Nat) (held : Bool) : Nat :=
    -- Work can go on at the shelf on which the item lies.
    if a = b && (stations.getD a default).use.shelf? then 0 else (table.getD b #[]).getD a far₀ + if held then w.grab else 2*w.grab
  let rec cost (i : String) : Nat → Array Nat
    | 0 => stations.map fun _ => 0
    | fuel+1 =>
      let made := match w.maker? i with
        | none => stations.map fun _ => far₀
        | some m =>
          let parts : List (Nat × Array Nat × Bool) := m.parts.map fun (k,n) => (n,cost k fuel,(w.maker? k).any fun (t : Step) => t.vessel.isSome)
          stations.zipIdx.map fun ((s,b) : Station × Nat) => if s.use.kind? != some m.at_ then far₀ else
            min far₀ (m.work + (parts.map fun ((n,from_,held) : Nat × Array Nat × Bool) => n*(from_.zipIdx.foldl (fun best (c,a) => min best (c + leg a b held)) far₀)).sum)
      stations.zipIdx.map fun (s,b) => match s.use with
        | .crate k => if k == i then 0 else far₀
        -- An item in a stack was made too. The first ones are free, and `limits` counts them apart.
        | .stack k _ => if k != i then made.getD b far₀ else if (w.maker? i).isNone then 0 else
          made.zipIdx.foldl (fun best (c,a) => min best (c + leg a b false)) far₀
        | _ => made.getD b far₀
  {leg,item := (cost · 12)}

/-- The least ticks of hands that bring an item to one of the stations, with everything that the item needs. -/
private def Hands.bring (h : Hands) (w : Workshop) (item : String) (to : Station → Bool) : Nat :=
  let held := (w.maker? item).any (·.vessel.isSome)
  let from_ := (h.item item).zipIdx
  w.stations.zipIdx.foldl (init := far₀) fun best (s,b) => if !to s then best else from_.foldl (fun best (c,a) => min best (c + h.leg a b held)) best

/-- The least ticks of one way of an item to one of the stations. -/
private def Hands.way (h : Hands) (w : Workshop) (item : String) (to : Station → Bool) : Nat :=
  let held := (w.maker? item).any (·.vessel.isSome)
  let from_ := (h.item item).zipIdx.filter (·.1 < far₀)
  let best := w.stations.zipIdx.foldl (init := far₀) fun best (s,b) => if !to s then best else from_.foldl (fun best (_,a) => min best (h.leg a b held)) best
  if best < far₀ then best else 0

/-- The limits for a team: its hands with the ways back, each kind of station that needs time, and each stack of items that come back, such as plates. The items of
a full stack at the start need no work, so they raise the limit. -/
def limits (workers : Nat) : List Limit := Id.run do
  let w := r.shop
  let net := ways r false
  let zero := Array.replicate net.1.size 0
  let runs := w.dishes.map fun d => w.runs d.item
  -- Full stacks at the start, with the station.
  let stock := w.stations.zipIdx.filterMap fun (s,i) => match s.use with | .stack k n => if 0 < n then some (k,n,i) else none | _ => none
  let team (h : Hands) (height : Nat) (name : String) : Limit :=
    {name,cap := workers*(w.time + height) + (stock.map fun (k,n,i) => let c := (h.item k).getD i 0; if c < far₀ then n*c else 0).sum
     uses := w.dishes.map fun d => h.bring w d.item (·.use == .hatch)}
  let flat := handsOf r net zero
  -- The distance to each station gives one height. Each height gives a sound limit, so keep the strongest ones.
  let level := ways r true
  let back := ((List.range w.stations.length).map fun s => spawn fun _ =>
    let height := flood r level (seedAt zero.size ((reach r).getD s []) fun _ => 0)
    -- Parts of the floor without any way to this station give no height.
    if height.any (far₀ ≤ ·) then none else
    some (team (handsOf r net height) (height.foldl max 0) s!"hands and ways to {((w.stations[s]?).map (·.name)).getD ""}")).filterMap Task.get
  let strong (l : Limit) : Nat := 1000*l.uses.sum/(max 1 l.cap)
  let kinds := (w.steps.filterMap fun s => if 0 < s.work + s.alone then some s.at_ else none).eraseDups
  return team flat 0 "hands" :: (back.mergeSort fun a b => strong b ≤ strong a).take 3 ++
    (kinds.map fun k =>
      let cost := w.steps.map fun s => if s.at_ == k then s.work+s.alone else 0
      {name := k,cap := w.stations.countP (·.use.kind? == some k)*w.time + (stock.map fun (i,n,_) => n*dot cost (w.runs i)).sum
       uses := runs.map (dot cost ·)}) ++
    ((stock.map (·.1)).eraseDups.filterMap fun i =>
      let count := (stock.map fun (j,n,_) => if i == j then n else 0).sum
      -- One item serves one dish at a time: to the food, to the hatch, back and through the washing.
      let wash := match w.maker? i with
        | none => 0
        | some m => m.work + m.alone + ((m.inputs.map fun (k,_) => flat.way w k (·.use.kind? == some m.at_)).foldl max 0)
      let cycle := w.dishes.map fun d =>
        let users := w.steps.zipIdx.filter fun (s,j) => s.parts.any (·.1 == i) && 0 < (w.runs d.item).getD j 0 && s.output != i
        if users.isEmpty && d.item != i then 0 else if d.returns.isNone then w.time else
          min w.time (w.back + wash + flat.way w d.item (·.use == .hatch) + (users.map fun (s,_) => flat.way w i (·.use.kind? == some s.at_)).foldl max 0)
      if cycle.all (· = 0) then none else some {name := i,cap := count*(w.time + cycle.foldl max 0),uses := cycle})

/-- The greatest number of one dish that all limits allow. Without a limit for the dish the answer is the time of the round. -/
def top (time : Nat) (limits : List Limit) (dish : Nat) : Nat :=
  limits.foldl (init := time) fun m l => let u := l.uses.getD dish 0; if u = 0 then m else min m (l.cap/u)

/-- An upper limit for the score of a team of this size with any plan. It takes the full tip for each dish and the dishes that pay best, and it knows no fine. -/
def bound (workers : Nat) : Nat :=
  let limits := r.limits workers
  most (r.shop.dishes.zipIdx.map fun (d,k) => (d.price+d.tip,top r.shop.time limits k)) limits

/-- Compare the upper limit with and without each single limit. The limit with the greatest number holds the score back the most. A number of zero means that
another limit is as strict. -/
def relief (workers : Nat) : List (String × Nat) :=
  let limits := r.limits workers
  let value (l : List Limit) := most (r.shop.dishes.zipIdx.map fun (d,k) => (d.price+d.tip,min 200 (top r.shop.time l k))) l
  let now := value limits
  limits.map fun l => (l.name,value (limits.filter (·.name != l.name)) - now)

/-- The least ticks from the start of a round to a finished dish at the hatch, with any number of workers and stations. An order with less patience than this is impossible, unless
the team prepares food before the order. -/
def lead (dish : String) : Nat :=
  let w := r.shop
  let net := ways r false
  let hands := handsOf r net (Array.replicate net.1.size 0)
  let rec time (item : String) : Nat → Nat
    | 0 => 0
    | fuel+1 => if (w.stations.any fun s => match s.use with | .stack i n => i == item && 0 < n | .crate i => i == item | _ => false) then 0 else
      match w.maker? item with
      | none => 0
      | some s =>
        let bring (i : String) := time i fuel + hands.way w i (·.use.kind? == some s.at_)
        max ((s.inputs.map fun (i,_) => bring i).foldl max 0 + s.work + s.alone) ((s.vessel.map bring).getD 0)
  time dish 12 + hands.way w dish (·.use == .hatch)

end Engine
end Gamelib.Workshop
