import Gamelib.Core.Grouping.Lookup
import Gamelib.Verification.Balance.Sample

/-! Describe a workshop in which a team works against the clock: items, steps at stations, orders and a floor that can change. A kitchen, a
potion shop and a repair bay fit this model. All times are ticks. All data use names, and `Workshop.issues` finds wrong names. -/

namespace Gamelib

/-- One step of the work. A station of the kind `at_` collects the `inputs` in any order. Then a worker works there for `work` ticks, and the
station goes on `alone` for some ticks. A worker can leave during `work`, and the progress stays. The finished `output` waits in the station. With
`spoils` it is ruined that many ticks after it is ready, and a worker needs `scrub` ticks to clean the station. With `vessel` a worker must bring this item
to take the output, for example a plate for soup from a pot. Then the vessel becomes the output. -/
structure Workshop.Step where
  name : String
  at_ : String
  inputs : List (String × Nat)
  output : String
  work : Nat := 0
  alone : Nat := 0
  spoils : Option Nat := none
  scrub : Nat := 60
  vessel : Option String := none
  deriving Repr, DecidableEq, Inhabited

/-- An item that customers order. An order pays `price` and a part of `tip` that falls to zero with its remaining time. It disappears after `patience` ticks.
`weight` is the number of these orders in one round of the stream. The item `returns` comes back to its stack after the meal, for example a dirty plate. -/
structure Workshop.Dish where
  item : String
  price : Nat
  tip : Nat := 0
  patience : Nat
  weight : Nat := 1
  returns : Option String := none
  deriving Repr, DecidableEq, Inhabited

/-- What a station does.
* `crate` gives one item without an end.
* `bench` does the steps of its kind, one batch at a time. It accepts only inputs of a step.
* `shelf` holds one item of any kind. It also does the steps of its kind, for example putting food on a plate.
* `stack` holds any number of one item and starts with `count`.
* `hatch` takes ordered items.
* `bin` takes everything. A stacked item inside, such as a plate, returns to its stack.
* `belt` moves an item to the shelf `to` in `ticks`. An item waits at the end while the shelf is full. -/
inductive Workshop.Use where
  | crate (item : String)
  | bench (kind : String)
  | shelf (kind : String := "counter")
  | stack (item : String) (count : Nat)
  | hatch
  | bin
  | belt (to : String) (ticks : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A station. Give it the name of its solid if the floor comes from a level. -/
structure Workshop.Station where
  name : String
  use : Use
  deriving Repr, DecidableEq, Inhabited

/-- The floor at one time. Cells have numbers. `links` lists the next cells of each cell, and `true` marks a diagonal way. `touch` lists for
each station the cells from which a worker reaches it. -/
structure Workshop.Floor where
  links : Array (Array (Nat × Bool)) := #[]
  touch : Array (Array Nat) := #[]
  deriving Repr, BEq, Inhabited

/-- The floors of a round. Each span has its first tick, the number of its floor and the new cell of a worker on each cell at the start of the span. A
worker without a new cell falls. An empty list of new cells moves nobody. The first span starts at zero. -/
structure Workshop.Layout where
  floors : Array Floor := #[]
  spans : Array (Nat × Nat × Array (Option Nat)) := #[]
  deriving Repr, BEq, Inhabited

/-- How orders come. A new one comes `every` ticks, and at once while fewer than `least` are open. At most `most` are open.
With `bag` the stream deals the dishes from a bag with `weight` pieces of each dish and fills the bag again when it is empty. Without it each order is
an independent draw, so long droughts are possible. -/
structure Workshop.Stream where
  every : Nat
  least : Nat := 1
  most : Nat := 5
  bag : Bool := true
  /-- Points that an expired order costs. -/
  fine : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A round of a workshop. `rate` is the number of ticks per second. A worker needs `pace` ticks for one meter and `grab` ticks to take or to put an
item. Two workers cannot stand on one cell. If one blocks the other for `squeeze` ticks, they change places. In a queue this takes four times as long. `back` ticks after a meal the returned item is there. A
worker who falls loses the item, and is back at the own start after `fall` ticks. -/
structure Workshop where
  stations : List Workshop.Station
  steps : List Workshop.Step
  dishes : List Workshop.Dish
  stream : Workshop.Stream
  layout : Workshop.Layout
  /-- The cells on which the workers start. A larger team starts from the first one again. -/
  starts : List Nat
  time : Nat
  rate : Nat := 20
  pace : Nat := 5
  grab : Nat := 3
  squeeze : Nat := 20
  back : Nat := 100
  fall : Nat := 80
  deriving Repr, Inhabited

namespace Workshop

/-- Ticks for one way between two next cells. A diagonal way is longer by the factor 1.41, rounded down. -/
def stride (w : Workshop) (diagonal : Bool) : Nat := if diagonal then w.pace*141/100 else w.pace

/-- The kind of a station that does steps. -/
def Use.kind? : Use → Option String | .bench k => some k | .shelf k => some k | _ => none
def Use.shelf? : Use → Bool | .shelf _ => true | _ => false

/-- All items, each once. -/
def items (w : Workshop) : List String :=
  ((w.stations.filterMap fun s => match s.use with | .crate i => some i | .stack i _ => some i | _ => none) ++
    (w.steps.flatMap fun s => s.output :: s.inputs.map (·.1) ++ s.vessel.toList) ++
    w.dishes.flatMap fun d => d.item :: d.returns.toList).eraseDups

/-- The step that makes an item. -/
def maker? (w : Workshop) (item : String) : Option Step := w.steps.find? (·.output == item)

/-- The items of this step with their counts. The vessel counts too. -/
def Step.parts (s : Step) : List (String × Nat) := s.inputs ++ s.vessel.toList.map (·,1)

/-- Runs of each step for one item, in the order of the steps. An item that stands in a crate needs no step. A chain longer than `fuel` steps stops. -/
def runs (w : Workshop) (item : String) : (fuel : Nat := 12) → List Nat
  | 0 => w.steps.map fun _ => 0
  | fuel+1 => match w.maker? item with
    | none => w.steps.map fun _ => 0
    | some s => s.parts.foldl (fun out (i,n) => List.zipWith (· + n*·) out (w.runs i fuel)) (w.steps.map fun t => if t == s then 1 else 0)

/-- Whether the item can be made, with chains of at most `fuel` steps. -/
def makes (w : Workshop) (item : String) : (fuel : Nat := 12) → Bool
  | 0 => false
  | fuel+1 => w.stations.any (fun s => match s.use with | .crate i => i == item | .stack i n => i == item && 0 < n | _ => false) ||
    w.steps.any fun s => s.output == item && (s.parts.all fun (i,_) => w.makes i fuel || w.dishes.any (·.returns == some i)) &&
      w.stations.any (·.use.kind? == some s.at_)

inductive Issue where
  | sameStation (name : String)
  | sameStep (name : String)
  /-- Two steps make the item, or a crate and a step give it. The model needs one source. -/
  | twoSources (item : String)
  /-- No crate, stack or step gives the item, no station does its step, or its steps form a circle. -/
  | noSource (item : String)
  /-- A step without an input, with an input of count zero, or with one input in two entries. -/
  | badStep (name : String)
  /-- A dish without patience or weight. -/
  | badDish (item : String)
  /-- The item returns to no stack. -/
  | noStack (item : String)
  /-- The belt leads to a station that is no shelf. -/
  | badBelt (name : String)
  | noHatch
  /-- Nobody can clear a wrong or an old item away. -/
  | noBin
  /-- A stream, a time or a rate of zero, or no dish. -/
  | badRules
  /-- The floors, spans, cells and starts do not fit together. -/
  | badLayout
  /-- No cell of any floor touches the station. -/
  | outOfReach (name : String)
  deriving Repr, DecidableEq

/-- Mistakes in the data. A round with an issue can stop without a result, so fix all of them first. -/
def issues (w : Workshop) : List Issue :=
  let names := w.stations.map (·.name)
  let crates := (w.stations.filterMap fun s => match s.use with | .crate i => some i | _ => none).eraseDups
  let stacks := w.stations.filterMap fun s => match s.use with | .stack i _ => some i | _ => none
  let cells := ((w.layout.floors[0]?).map (·.links.size)).getD 0
  let floor (f : Floor) : Bool := f.links.size = cells && f.touch.size = w.stations.length &&
    f.links.all (·.all (·.1 < cells)) && f.touch.all (·.all (· < cells))
  let sound := 0 < cells && w.layout.floors.all floor && !w.starts.isEmpty && w.starts.all (· < cells) &&
    (w.layout.spans[0]?).any (·.1 = 0) && (w.layout.spans.toList.zip (w.layout.spans.toList.drop 1)).all (fun (a,b) => a.1 < b.1) &&
    w.layout.spans.all fun (_,f,move) => f < w.layout.floors.size && (move.isEmpty || move.size = cells) && move.all (·.all (· < cells))
  (repeatedValues names).map .sameStation ++ (repeatedValues (w.steps.map (·.name))).map .sameStep ++
  ((repeatedValues (w.steps.map (·.output) ++ crates)).map .twoSources) ++
  ((w.dishes.map (·.item) ++ w.steps.flatMap fun s => s.parts.map (·.1)).eraseDups.filterMap fun i =>
    if w.makes i || w.dishes.any (·.returns == some i) then none else some (.noSource i)) ++
  (w.steps.filterMap fun s => if s.inputs.isEmpty || s.inputs.any (·.2 = 0) || !(repeatedValues (s.inputs.map (·.1))).isEmpty then some (.badStep s.name) else none) ++
  (w.dishes.filterMap fun d => if d.patience = 0 || d.weight = 0 then some (.badDish d.item) else none) ++
  ((w.dishes.filterMap (·.returns)).eraseDups.filterMap fun i => if stacks.contains i then none else some (.noStack i)) ++
  (w.stations.filterMap fun s => match s.use with
    | .belt to _ => if w.stations.any fun t => t.name == to && t.use.shelf? then none else some (.badBelt s.name)
    | _ => none) ++
  (if w.stations.any (·.use == .hatch) then [] else [.noHatch]) ++ (if w.stations.any (·.use == .bin) then [] else [.noBin]) ++
  (if 0 < w.time && 0 < w.rate && 0 < w.pace && 0 < w.stream.every && 0 < w.stream.most && !w.dishes.isEmpty then [] else [.badRules]) ++
  (if sound then [] else [.badLayout]) ++
  if !sound then [] else w.stations.zipIdx.filterMap fun (s,i) =>
    -- The end of a belt can lie behind a wall only if it is a shelf that a worker reaches, so it needs a cell too.
    if w.layout.floors.any fun f => !(f.touch.getD i #[]).isEmpty then none else some (.outOfReach s.name)

/-! ## Changes for a comparison -/

/-- Add a copy of a station at the same place. Two workers can then use both. An unknown name changes nothing. -/
def twin (w : Workshop) (name : String) : Workshop :=
  match w.stations.zipIdx.find? (·.1.name == name) with
  | none => w
  | some (s,i) =>
    let use := match s.use with | .stack k _ => .stack k 0 | u => u
    {w with
      stations := w.stations ++ [{s with name := name ++ " twin",use}]
      layout := {w.layout with floors := w.layout.floors.map fun f => {f with touch := f.touch.push (f.touch.getD i #[])}}}

/-- Keep the floor of the first span for the whole round. -/
def still (w : Workshop) : Workshop := {w with layout := {w.layout with spans := w.layout.spans.take 1}}

/-! ## Orders -/

/-- The numbers of the first `count` ordered dishes for one seed. They do not depend on the play, so two teams with one seed get the same orders. -/
def draws (w : Workshop) (count seed : Nat) : Array Nat := Id.run do
  let bag := w.dishes.zipIdx.flatMap fun (d,i) => List.replicate d.weight i
  let mut out := #[]
  let mut dice := Lab.Dice.ofSeed (7919*seed+13)
  if bag.isEmpty then return out
  for _ in [0:count] do
    if count ≤ out.size then break
    if w.stream.bag then
      let (l,d) := dice.shuffle bag.toArray
      dice := d
      out := out ++ l
    else
      let (k,d) := dice.roll bag.length
      dice := d
      out := out.push (bag.getD k 0)
  return out.extract 0 count

/-- The longest row of orders without the dish. -/
def drought (l : List Nat) (dish : Nat) : Nat := ((l ++ [dish]).foldl (init := (0,0)) fun (most,now) x => if x = dish then (max most now,0) else (most,now+1)).1

/-- The longest drought of any dish over all these seeds, for the first `count` orders. -/
def longestDrought (w : Workshop) (count : Nat) (seeds : List Nat) : Nat :=
  seeds.foldl (init := 0) fun m s => let l := (w.draws count s).toList; (List.range w.dishes.length).foldl (fun m d => max m (drought l d)) m

/-- The least and the greatest sum of prices of the first `count` orders over all these seeds. A wide range means that luck decides. -/
def spread (w : Workshop) (count : Nat) (seeds : List Nat) : Nat × Nat :=
  let price := (w.dishes.map (·.price)).toArray
  let sums := seeds.map fun s => ((w.draws count s).toList.map fun d => price.getD d 0).sum
  (sums.min?.getD 0,sums.max?.getD 0)

end Workshop
end Gamelib
