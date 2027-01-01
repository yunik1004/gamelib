import Gamelib.Verification.Balance.Lab
import Gamelib.Space.FlatGround.Cells

/-! Ways on open and closed cells, and bodies that push each other apart. -/

namespace GamelibTest.Cells
open Gamelib Gamelib.FlatGround

/-- A field of 10 by 10 cells. A rock leaves the last row open. -/
def field : Cells := .build 1000 1000 [(400,0,100,900)]
#guard field.across = 10 && field.rocky && field.open_ (350,50) && !field.open_ (450,50) && field.open_ (450,950) && !field.open_ (-1,50) && !(Cells.build 1000 1000 []).rocky
-- A rock closes each cell that it touches, also by one unit.
#guard (List.range 10).filter (fun i => !(Cells.build 1000 1000 [(299,0,2,1)]).open_ ((i*100+50 : Nat),50)) == [2,3]
#guard !field.clear (50,50) (950,50) && field.clear (50,50) (350,950)
/-- The way in cells between two places, in fifths of a cell. -/
def way (g : Cells) (a b : Point) : Option Nat := let n := (g.distances (g.cellOf b)).getD (g.cellOf a) Cells.nowhere; if Cells.nowhere ≤ n then none else some n
-- Nine steps along an open row, and a longer way around the rock. A full wall leaves no way.
#guard way (.build 1000 1000 []) (50,50) (950,50) == some 45 && way field (50,50) (950,50) == some 114 && way field (50,50) (950,50) == way field (950,50) (50,50)
#guard way (.build 1000 1000 [(400,0,100,1000)]) (50,50) (950,50) == none
/-- A walker with steps of 40 units. The answer tells the number of steps, and no step stands on a rock. -/
def walk (a b : Point) : Option Nat := Id.run do
  let mut p := a
  let mut maps := field.maps
  for n in [0:200] do
    if p.far b < 40 then return some n
    let (to,m) := field.steer maps p b
    maps := m
    let q := to.getD b
    let v := scaled (q.1-p.1) (q.2-p.2) (min 40 (p.far q))
    p := (p.1+v.1,p.2+v.2)
    if !field.open_ p then return none
  return none
#guard (walk (50,50) (950,50)).any fun n => 40 ≤ n && n ≤ 60

/-- The places after `n` ticks of pushes. Bodies have a radius of 50. The first one is firm if `firm` is set. -/
def crowd (n : Nat) (l : Array Point) (firm : Bool := false) (meets : Nat → Nat → Bool := fun _ _ => true) : Array Point := (List.range n).foldl (init := l) fun l _ =>
  let shift := jostle l.size (l.getD · (0,0)) (fun _ => 50) (fun i => firm && i = 0) meets (fun i j => (i+j)%2 = 0)
  if shift.isEmpty then l else l.mapIdx fun i p => let v := shift.getD i (0,0); (p.1+v.1,p.2+v.2)
#guard crowd 1 #[(0,0),(100,0)] == #[(0,0),(100,0)] && (let l := crowd 20 #[(0,0),(60,0),(30,40)]; 98 ≤ l[0]!.far l[1]! && 98 ≤ l[1]!.far l[2]! && 98 ≤ l[0]!.far l[2]!)
#guard (crowd 20 #[(0,0),(60,0)] true)[0]! == (0,0) && 98 ≤ (crowd 20 #[(0,0),(60,0)] true)[1]!.far (0,0)
#guard crowd 5 #[(0,0),(60,0)] false (fun _ _ => false) == #[(0,0),(60,0)] && (crowd 20 #[(0,0),(0,0)])[0]! != (crowd 20 #[(0,0),(0,0)])[1]!

/-! ## The fast answers and the simple rules -/

/-- Fields with rocks by chance. -/
def fields : List Cells := (List.range 6).map fun k => .build 1200 900 ((List.range 9).map fun i =>
  let n (j m : Nat) : Nat := ((Lab.Dice.ofSeed (100*k+10*i+j)).roll m).1
  ((n 0 1100 : Nat),(n 1 800 : Nat),1+n 2 260,1+n 3 200))
/-- Make all costs better until nothing changes. -/
def slow (g : Cells) (goal : Nat) : Array Nat := Id.run do
  let size := g.across*g.down
  let mut cost := (Array.replicate size Cells.nowhere).set! goal 0
  for _ in [0:size] do
    let old := cost
    for i in [0:size] do for (j,s) in g.around i do if cost[i]!+s < cost[j]! then cost := cost.set! j (cost[i]!+s)
    if old == cost then break
  return cost
#guard fields.all fun g => [0,37,107].all fun k => g.distances k == slow g k
#guard fields.any fun g => (g.distances 0).contains Cells.nowhere
/-- The test of a line, point by point. -/
def open_ (g : Cells) (a b : Point) : Bool := let n := 2*a.far b/g.cell+1; (List.range n).all fun i => g.open_ (a.1+((b.1-a.1)*(i+1 : Nat)).tdiv n,a.2+((b.2-a.2)*(i+1 : Nat)).tdiv n)
-- The table of closed cells saves time and changes no answer.
#guard fields.all fun g => !g.closed.isEmpty && (List.range 20).all fun i => (List.range 20).all fun j =>
  let (a,b) : Point × Point := (((61*i : Nat),(47*i%900 : Nat)),((63*j : Nat),(900-46*j : Int))); g.clear a b == {g with closed := #[]}.clear a b
#guard fields.all fun g => (List.range 12).all fun i => (List.range 12).all fun j => let (a,b) : Point × Point := (((97*i : Nat),(61*i%900 : Nat)),((53*j : Nat),(850-70*j : Int))); g.clear a b == open_ g a b
-- A line that ends outside of the field is closed, also on a field without a rock near it.
#guard fields.all fun g => !g.clear (50,50) (-1,50) && !g.clear (50,50) (50,901)
/-- The pushes of all pairs, one after the other. -/
def pushes (l : Array Point) (radius : Nat → Nat) (firm : Nat → Bool) (meets : Nat → Nat → Bool) : Array Point := Id.run do
  let mut out : Array Point := .replicate l.size (0,0)
  for i in [0:l.size] do for j in [i+1:l.size] do
    let r := radius i+radius j
    let one := jostle 2 (fun k => l[if k = 0 then i else j]!) (fun k => radius (if k = 0 then i else j)) (fun k => firm (if k = 0 then i else j)) (fun _ _ => meets i j) (fun _ _ => (i+j)%2 = 0)
    if l[i]! != l[j]! && !one.isEmpty && (l[i]!).far l[j]! ≤ r then
      out := (out.modify i fun p => (p.1+one[0]!.1,p.2+one[0]!.2)).modify j fun p => (p.1+one[1]!.1,p.2+one[1]!.2)
  return out
def heap : Array Point := (Array.range 40).map fun i => let (x,d) := (Lab.Dice.ofSeed i).roll 400; ((x : Int),((d.roll 300).1 : Int))
#guard let (r,f,m) : (Nat → Nat) × (Nat → Bool) × (Nat → Nat → Bool) := (fun i => 20+i%5*10,fun i => i%7 = 0,fun i j => i%9 != 4 && j%9 != 4)
  let all := jostle heap.size (heap[·]!) r f m (fun i j => (i+j)%2 = 0)
  all == pushes heap r f m && all == jostle heap.size (heap[·]!) r f m (fun i j => (i+j)%2 = 0) (· % 9 = 4) && all.any (· != (0,0))
end GamelibTest.Cells
