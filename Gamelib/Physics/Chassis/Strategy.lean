import Gamelib.Physics.Chassis.Race

/-! Plans for tires and fuel, and a fast race from round times.

`Book.of` drives long runs with `Track.laps` and writes down what each round costs on tires of each age. `Book.total` adds the rounds and the stops of a plan, and `Book.plans` lists all plans. So
a designer sees in a second which plan is the best, how much the others lose and which tire nobody needs.

`quick` plays a race from round times alone, for the many races of a season. Compare it with `race` before you trust it: it knows no corner, no contact and no slipstream, only a loss behind
another car and a chance to pass.

Limits: the book knows a dry and empty road with one driver. It does not know traffic, rain or a yellow flag. -/

namespace Gamelib.Chassis

/-- `rounds` holds the seconds of a round for each tire and each age, at the fuel load zero. A kilogram of fuel costs `load` seconds in a round, and a round burns `burn` kilograms. `loss` is the
time of a stop without fuel, against driving on. -/
structure Book where
  rounds : Array (Array Float)
  load : Float
  burn : Float
  loss : Float
  deriving Repr, Inhabited

/-- One stint: the tire and the number of rounds. -/
abbrev Stint := Nat × Nat

namespace Book

/-- Measure a car with a driver who makes no errors. The first round of each tire is colder and slower, and the first one of all does not count the start. `kinds` are the numbers of the tires in
the rules. -/
def of (t : Track) (g : Rules) (car : Car) (aids : Aids) (dr : Driver) (kinds : List Nat) (length : Nat := 12) (dt : Float := 0.01) : Book :=
  let calm := {dr with wobble := 0, lapse := 0}
  let run (tire : Nat) (n : Nat) (fuel : Float) : Track.Run := t.laps (car.rig (g.tires[tire]?.getD default) aids) calm n 1 fuel (dt := dt) (temp := 60)
  let first := kinds.headD 0
  let (a,b) := (run first 3 10,run first 3 40)
  let mean (r : Track.Run) : Float := ((r.rounds[1]?.getD 0)+(r.rounds[2]?.getD 0))/2
  let load := max 0 ((mean b-mean a)/30)
  let burn := (40-b.last.car.fuel)/3
  let rows := Lab.parallel (List.range g.tires.size) fun k => if !kinds.contains k then #[] else
    let r := run k length 35
    r.rounds.mapIdx fun i x => x-load*(35-burn*(i.real+0.5))
  let pit := t.land.pit
  -- The way past the pits takes this long on the road.
  let pace := t.pace (car.rig (g.tires[first]?.getD default) aids)
  let along := (List.range (pit.enter+pit.leave).toUInt64.toNat).foldl (fun s i => s+1/max 1 (t.read pace.flow (t.fit (t.length-pit.enter+i.real)))) 0
  {rounds := rows.toArray, load, burn, loss := (pit.enter+pit.leave)/pit.speed-along+g.calm+g.change}

variable (b : Book)
/-- Seconds of one round. An age after the end of the book counts as its last entry. -/
def round (tire age : Nat) : Float := let l := b.rounds[tire]?.getD #[]; (l[age]?.getD (l.back?.getD 1e6))
/-- Seconds of a whole race with these stints. The car starts with the fuel for all rounds and takes none in a stop. -/
def total (stints : List Stint) : Float :=
  let n := (stints.map (·.2)).sum
  let (time,_) := stints.foldl (init := (0.0,0)) fun (time,done) (tire,length) =>
    ((List.range length).foldl (fun s i => s+b.round tire i+b.load*b.burn*((n-done-i).real-0.5)) time,done+length)
  time+(stints.length-1).real*b.loss
/-- All plans for `n` rounds with up to `stops` stops and stints of at least `least` rounds. -/
def plans (kinds : List Nat) (n stops : Nat) (least : Nat := 2) : List (List Stint) := match stops with
  | 0 => kinds.map fun k => [(k,n)]
  | s+1 => plans kinds n 0 least ++ kinds.flatMap fun k => (List.range (n+1)).flatMap fun a => if a < least || n < a+least then [] else (plans kinds (n-a) s least).map ((k,a) :: ·)
/-- The plans that pass `ok`, the fastest one first, each with its seconds. -/
def ranking (kinds : List Nat) (n stops : Nat) (ok : List Stint → Bool := fun _ => true) (least : Nat := 2) : List (List Stint × Float) :=
  ((((plans kinds n stops least).filter ok).map fun p => (p,b.total p)).toArray.qsort fun x y => x.2 < y.2).toList
/-- The fastest plan for each order of tires, with its loss against the best one. A tire that stands in no order with a small loss has no use. -/
def orders (l : List (List Stint × Float)) : List (List Nat × Float) :=
  let best := (l.head?.map (·.2)).getD 0
  let names := (l.map fun p => p.1.map (·.1)).eraseDups
  names.filterMap fun n => (l.find? fun p => p.1.map (·.1) == n).map fun p => (n,p.2-best)
end Book

/-- The stints as a plan of a seat. -/
def Plan.ofStints (l : List Stint) (fuel : Float) (base : Plan := {}) : Plan :=
  let (_,stops) := l.foldl (init := (0,([] : List (Nat × Stop)))) fun (n,out) (tire,length) => (n+length,if n == 0 then out else out ++ [(n,{tire})])
  {base with tire := (l.head?.map (·.1)).getD 0, fuel, stops}

/-! ## A fast race -/

/-- Somebody in a fast race: the seconds of each round with the stops, the greatest error of a round to both sides in seconds, and the chance in 1000 for each round to lose `fall` seconds. -/
structure Entrant where
  rounds : Array Float
  spread : Float := 0.4
  slips : Nat := 5
  fall : Float := 12
  deriving Repr, Inhabited

/-- A race from round times. The entrants give the order of the grid, and each place on it costs `row` seconds at the start. Behind another car a driver loses `stay` seconds against it and needs
`wall`
seconds more pace in a round to pass surely. With less pace the chance falls evenly to zero. The answer holds the places and the seconds. -/
def quick (l : Array Entrant) (wall : Float := 1.5) (row : Float := 0.35) (stay : Float := 0.6) (dice : Lab.Dice) : Array Nat × Array Float := Id.run do
  let n := l.size
  let mut dice := dice
  let mut time : Array Float := (Array.range n).map fun i => i.real*row
  let mut order := Array.range n
  let rounds := l.foldl (fun m e => max m e.rounds.size) 0
  for k in [0:rounds] do
    let mut next := time
    for i in [0:n] do
      let e := l[i]?.getD default
      let (a,d) := dice.roll 2001
      let (b,d) := d.roll 2001
      let (c,d) := d.roll 1000
      dice := d
      next := next.set! i (time[i]?.getD 0+e.rounds[k]?.getD 0+e.spread*((a+b).real/2000-1)+(if c < e.slips then e.fall else 0))
    -- From the front to the back, each car passes the one ahead of it or stays behind it.
    for p in [1:n] do
      let mut q := p
      while 0 < q do
        let (i,j) := (order[q]?.getD 0,order[q-1]?.getD 0)
        let more := next[j]?.getD 0-next[i]?.getD 0
        if more ≤ 0 then
          -- A car right behind another one keeps a small gap.
          break
        let (c,d) := dice.roll 1000
        dice := d
        if c.real < 1000*more/max 0.01 wall then
          order := (order.set! q j).set! (q-1) i
          q := q-1
        else
          next := next.set! i (next[j]?.getD 0+stay)
          break
    time := next
  return ((Array.range n).map fun i => order.idxOf i,time)

end Gamelib.Chassis
