import Gamelib.World.Rules.MatterGoods
import Std.Data.HashMap

/-! A way through a land of cells for somebody who digs: walking, steps, jumps, falls, tunnels, and stairs and bridges of own blocks. This file has no rule.

`Known` is what one body has seen of the land. The search reads only this, and a cell that nobody has seen counts as a little work. So a way can fail, and then the body must look and ask again.

Limits: the cells are cubes along the axes of the world, and the body fits into one cell on each side. So it is no tool for planets. -/

namespace Gamelib.World.Matter
open Blockout (Vec)

/-- The number of a cell along each axis. -/
abbrev Spot := Int × Int × Int

/-- What a body knows of a cell. -/
inductive Seen where
  | open_
  /-- It can be dug away. -/
  | soft
  | firm
  /-- It is open, but it hurts. -/
  | hot
  deriving Repr, BEq, Inhabited

/-- The cells that somebody has seen. `at_` is a corner of the cells and `cell` their edge in meters. -/
structure Known where
  at_ : Vec := {}
  cell : Float := 1
  map : Std.HashMap Spot Seen := {}
  /-- Materials that it cannot dig, by the fact `stuff`. -/
  firm : List String := []
  deriving Inhabited

/-- How a body moves: its height and its deepest fall in cells, and whether it has blocks for stairs and bridges. `digs` is the price to dig a cell away, where one is the price of a step. -/
structure Digs where
  high : Nat := 2
  drop : Nat := 3
  stairs : Bool := false
  digs : Nat := 3
  deriving Repr, Inhabited

namespace Spot
def add (a b : Spot) : Spot := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def up (a : Spot) (n : Int) : Spot := (a.1,a.2.1,a.2.2+n)
/-- The steps to a side and along the height between two cells. -/
def far (a b : Spot) : Nat × Nat := ((a.1-b.1).natAbs + (a.2.1-b.2.1).natAbs,(a.2.2-b.2.2).natAbs)
end Spot

namespace Known
variable (k : Known)

def spot (p : Vec) : Spot := let q := (p - k.at_).scale (1/k.cell); (q.x.floor.toInt64.toInt,q.y.floor.toInt64.toInt,q.z.floor.toInt64.toInt)
def middle (c : Spot) : Vec := k.at_ + (⟨Float.ofInt c.1 + 0.5,Float.ofInt c.2.1 + 0.5,Float.ofInt c.2.2 + 0.5⟩ : Vec).scale k.cell

/-- See along a line: the free cells up to `far` meters, and the cell that ends it. Loose bodies do not count. `hot` names kinds of areas that hurt. -/
def see (w : World) (i : Id) (from_ dir : Vec) (far : Float) (hot : List String := []) : Known :=
  let s := w.ray from_ dir far fun j => root w.things j == root w.things i || (w.things[j]?).any (0 < ·.mass)
  let way := (s.map (·.way)).getD far
  let n := whole (2*way/k.cell)
  let map := (List.range n).foldl (init := k.map) fun m a =>
    let p := from_ + dir.scale ((a.real+0.5)*k.cell/2)
    m.insert (k.spot p) (if w.areas.any fun a => hot.contains a.kind && a.holds w.gravity w.time p then .hot else .open_)
  {k with map := match s with
    | some s =>
      let digs := (w.things[s.id]?).any fun t => (0 < t.base "cells" || 0 < t.base "block") && (t.fact? "stuff").all (!k.firm.contains ·)
      map.insert (k.spot (s.at_ - s.normal.scale (0.05*k.cell))) (if digs then .soft else .firm)
    | none => map}

/-- Look around: at the cells near by, and along `rays` lines in all directions. `turn` gives other lines for each look. -/
def look (w : World) (i : Id) (eye : Vec) (view : Float) (rays turn : Nat) (hot : List String := []) : Known := Id.run do
  let mut k := k
  let c := k.spot eye
  for x in ([-2,-1,0,1,2] : List Int) do for y in ([-2,-1,0,1,2] : List Int) do for z in ([-3,-2,-1,0,1,2] : List Int) do
    let d := k.middle (c.add (x,y,z)) - eye
    k := k.see w i eye (d.unitOr ⟨0,0,1⟩) (d.length + 0.1*k.cell) hot
  for a in [0:rays] do
    let z := 1 - 2*(a.real+0.5)/rays.real
    let t := 2.39996*a.real + 0.7*turn.real
    let r := (1 - z*z).sqrt
    k := k.see w i eye ⟨r*t.cos,r*t.sin,z⟩ view hot
  return k

/-- The price to go into a cell, and nothing if that is not possible. -/
def enter (d : Digs) (c : Spot) : Option Nat := match k.map[c]? with
  | some .open_ => some 0 | some .soft => some d.digs | none => some (d.digs/2+1) | _ => none
/-- Something carries a body over this cell. A cell that nobody has seen counts as ground. -/
def holds (c : Spot) : Bool := match k.map[c]? with | some .open_ | some .hot => false | _ => true
private def sum (d : Digs) (l : List Spot) : Option Nat := l.foldlM (fun s c => (k.enter d c).map (s + ·)) 0
private def column (c : Spot) (low high : Int) : List Spot := (List.range (high-low).toNat).map fun (n : Nat) => c.up (low + n)

/-- All next cells for the feet, with their price. -/
def steps (d : Digs) (c : Spot) : List (Spot × Nat) := Id.run do
  let h : Int := d.high
  let mut out := []
  for s in ([(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)] : List Spot) do
    let t := c.add s
    if let some body := k.sum d (column t 0 h) then
      if k.holds (t.up (-1)) then out := (t,1+body) :: out else
        if d.stairs then out := (t,4+body) :: out
        if let some n := (List.range d.drop).find? fun (n : Nat) => k.holds (t.up (-2-n)) then
          if (column t (-1-n) 0).all fun e => k.map[e]? != some .hot then out := (t.up (-1-n),2+n+body) :: out
      if k.holds (t.up (-2)) && k.holds (t.up (-1)) then if let some x := k.enter d (t.up (-1)) then out := (t.up (-1),2+body+x) :: out
    if k.holds t || d.stairs then
      if let some x := k.sum d (c.up h :: column t 1 (h+1)) then out := (t.up 1,(if k.holds t then 2 else 5)+x) :: out
  if let some x := k.enter d (c.up (-1)) then if k.holds (c.up (-2)) then out := (c.up (-1),2+x) :: out
  return out

/-- The cheapest way of the feet from a cell to one with `goal`, without the first cell. `aim` pulls the search. It gives up after `most` cells. -/
def way? (d : Digs) (from_ aim : Spot) (goal : Spot → Bool) (most : Nat := 3000) : Option (List Spot) := Id.run do
  let guess (c : Spot) : Nat := let (a,b) := c.far aim; a+b
  let mut map : Std.HashMap Spot (Nat × Spot) := .ofList [(from_,(0,from_))]
  let mut queue : Array (Array (Spot × Nat)) := (Array.replicate (guess from_) #[]).push #[(from_,0)]
  let mut b := guess from_
  let mut count := 0
  let mut found := none
  while b < queue.size && count < most do
    let row := queue.getD b #[]
    let some (c,paid) := row.back? | b := b+1; continue
    queue := queue.set! b row.pop
    if (map[c]?).any (·.1 < paid) then continue
    count := count+1
    if goal c then
      found := some c
      break
    for (n,x) in k.steps d c do
      let total := paid+x
      if (map[n]?).all (total < ·.1) then
        map := map.insert n (total,c)
        let f := max b (total + guess n)
        if queue.size ≤ f then queue := queue ++ Array.replicate (f+1-queue.size) #[]
        queue := queue.modify f (·.push (n,total))
  let some last := found | return none
  let mut out := []
  let mut c := last
  for _ in [0:most+1] do
    if c == from_ then break
    out := c :: out
    c := ((map[c]?).map (·.2)).getD from_
  return some out

/-- What the next step on a way needs first. -/
inductive Need where
  /-- Dig this cell away. -/
  | clear (c : Spot)
  /-- Put a block here. -/
  | fill (c : Spot)
  | go
  deriving Repr, BEq, Inhabited

def need (d : Digs) (c n : Spot) : Need :=
  let h : Int := d.high
  let t : Spot := (n.1,n.2.1,c.2.2)
  let cells := if (n.1,n.2.1) == (c.1,c.2.1) then column n 0 1 else if c.2.2 < n.2.2 then c.up h :: column n 0 h else column t 0 h ++ (column n 0 (c.2.2-n.2.2)).reverse
  match cells.find? fun e => k.map[e]? == some .soft with
  | some e => .clear e
  | none => if c.2.2 ≤ n.2.2 && k.map[n.up (-1)]? == some .open_ then .fill (n.up (-1)) else .go

end Known
end Gamelib.World.Matter
