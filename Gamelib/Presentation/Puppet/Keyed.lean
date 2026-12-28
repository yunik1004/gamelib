import Gamelib.Core.Decimal
import Gamelib.Core.BlendBound
import Gamelib.Presentation.Puppet.Picture

/-! Points that one or two parameters move between key forms. Check each blend over its whole range and find corners without a form.

A form is a list of points for one key of each axis. Between the keys the points move on a straight line for one axis, and as a blend of four forms for
two axes. The limits of `Keyed.issues` hold for all values between the keys, because `BlendBound` bounds the polynomial of each triangle.
The check reads the exact value of each `Float` in the forms. The rounding of the game while it blends is not included. -/

namespace Gamelib.Puppet

/-- The exact value of a finite number. -/
def exact (x : Float) : Rat :=
  let b := x.toBits.toNat
  let e := b/2^52 % 2048
  let m := if e == 0 then b % 2^52 else b % 2^52 + 2^52
  let e := max 1 e
  let v : Rat := if 1075 ≤ e then ((m*2^(e-1075) : Nat) : Rat) else mkRat m (2^(1075-e))
  if b/2^63 == 1 then -v else v

/-- The values of a parameter at which the artist draws a form, from low to high. -/
structure Axis where
  param : String
  keys : List Float
  deriving Repr, BEq, Inhabited

/-- Forms for no, one or two axes. The forms of the first key come first, in the order of the second axis. A form that is `none` was not drawn. -/
structure Keyed where
  axes : List Axis := []
  forms : Array (Option (Array Pt))
  deriving Repr, BEq, Inhabited

namespace Keyed

def still (points : Array Pt) : Keyed := {forms := #[some points]}
def along (param : String) (keys : List Float) (form : Float → Array Pt) : Keyed :=
  {axes := [⟨param,keys⟩], forms := (keys.map fun k => some (form k)).toArray}
def across (a : String) (ka : List Float) (b : String) (kb : List Float) (form : Float → Float → Array Pt) : Keyed :=
  {axes := [⟨a,ka⟩,⟨b,kb⟩], forms := (ka.flatMap fun x => kb.map fun y => some (form x y)).toArray}
/-- Take away the form at these places of the two axes. -/
def without (k : Keyed) (i j : Nat) : Keyed :=
  let n := ((k.axes[1]?).map (·.keys.length)).getD 1
  {k with forms := k.forms.setIfInBounds (i*n+j) none}

private def keys (k : Keyed) (i : Nat) : List Float := ((k.axes[i]?).map (·.keys)).getD [0]
private def drawn (k : Keyed) (i j : Nat) : Option (Array Pt) := (k.forms.getD (i*(k.keys 1).length+j) none)

/-- The form at a corner. For a missing corner add the changes of the two axes, as a tool does if the artist draws only the single axes. -/
def form (k : Keyed) (i j : Nat) : Array Pt :=
  match k.drawn i j with
  | some f => f
  | none =>
    let sums := (List.range (k.keys 0).length).flatMap fun a => (List.range (k.keys 1).length).filterMap fun b =>
      match k.drawn i b,k.drawn a j,k.drawn a b with
      | some x,some y,some z => some ((x.zip (y.zip z)).map fun (x,y,z) => x + (y - z))
      | _,_,_ => none
    -- The last sum comes from the largest keys, so take the middle one, which is close to rest in most rigs.
    ((sums[sums.length/2]?).orElse fun _ => k.forms.findSome? id).getD #[]

/-- The key below a value and the share of the way to the next one. Outside of the keys the last form holds. -/
private def locate (keys : List Float) (x : Float) : Nat × Float := Id.run do
  let l := keys.toArray
  let mut i := 0
  for n in [1:l.size] do if l[n]! ≤ x && n+1 < l.size then i := n
  let (a,b) := (l.getD i 0,l.getD (i+1) (l.getD i 0))
  return (i,if b ≤ a then 0 else max 0 (min 1 ((x-a)/(b-a))))

/-- The points for these values of the parameters. -/
def at_ (k : Keyed) (value : String → Float) : Array Pt :=
  let v n := ((k.axes[n]?).map fun a => value a.param).getD 0
  match k.axes with
  | [] => k.form 0 0
  | [a] =>
    let (i,s) := locate a.keys (v 0)
    if s == 0 then k.form i 0 else ((k.form i 0).zip (k.form (i+1) 0)).map fun (p,q) => p.lerp q s
  | a :: b :: _ =>
    let (i,s) := locate a.keys (v 0)
    let (j,t) := locate b.keys (v 1)
    let one (j : Nat) := if s == 0 then k.form i j else ((k.form i j).zip (k.form (i+1) j)).map fun (p,q) => p.lerp q s
    if t == 0 then one j else ((one j).zip (one (j+1))).map fun (p,q) => p.lerp q t

inductive Issue where
  /-- More than two axes, no key, or keys that do not rise. -/
  | axes
  /-- The forms do not match the keys, or a form has another number of points. -/
  | size (form : Nat)
  /-- Nobody drew the form for these two keys. -/
  | corner (x y : Float)
  /-- At these values the triangle keeps less than the wanted share of its area at rest. -/
  | shrinks (tri : Nat) (x y : Float) (share : Float)
  /-- At these values the edge is longer than the wanted multiple of its length at rest. -/
  | stretches (a b : Nat) (x y : Float) (ratio : Float)
  /-- The area or an edge of the triangle comes so close to its limit that the search gives no answer. -/
  | undecided (tri : Nat)
  deriving Repr, BEq

/-- Issues of the data alone. -/
def broken (k : Keyed) : List Issue :=
  if 2 < k.axes.length || k.axes.any fun a => a.keys.isEmpty || !((a.keys.zip (a.keys.drop 1)).all fun (x,y) => x < y) then [.axes] else
  let n := ((k.forms.findSome? id).map (·.size)).getD 0
  if k.forms.size != (k.keys 0).length*(k.keys 1).length then [.size k.forms.size] else
  ((List.range k.forms.size).filterMap fun i => if (k.forms.getD i none).any fun f => f.size != n || !f.all (·.finite) then some (.size i) else none) ++
  (k.keys 0).zipIdx.flatMap fun (x,i) => (k.keys 1).zipIdx.filterMap fun (y,j) => if (k.drawn i j).isNone then some (.corner x y) else none

/-- Bound the triangles of a mesh over every blend. `least` is a share of the area at rest and `most` a multiple of the length at rest. For each
field between the keys report the first triangle and the first edge that fails. No issue apart from a missing corner means that the limits hold for all values. -/
def issues (k : Keyed) (rest : Shape) (least most : Float) (depth : Nat := 6) : List Issue := Id.run do
  let bad := k.broken
  if bad.any fun | .corner .. => false | _ => true then return bad
  if (k.form 0 0).size != rest.points.size then return .size 0 :: bad
  let mut out := bad.toArray
  let real (q : Rat) := Float.ofInt q.num/q.den.real
  let (xs,ys) := ((k.keys 0).toArray,(k.keys 1).toArray)
  -- An axis with one key gives one field whose sides are equal.
  for i in [0:max 1 (xs.size-1)] do
    for j in [0:max 1 (ys.size-1)] do
      let (i',j') := (min (i+1) (xs.size-1),min (j+1) (ys.size-1))
      let (a,b,c,d) := (k.form i j,k.form i' j,k.form i j',k.form i' j')
      let points := (Array.range rest.points.size).map fun n =>
        let (a,b,c,d) := (a.getD n default,b.getD n default,c.getD n default,d.getD n default)
        (⟨⟨exact a.x,exact b.x,exact c.x,exact d.x⟩,⟨exact a.y,exact b.y,exact c.y,exact d.y⟩⟩ : BlendBound.Point)
      let value (s t : Rat) : Float × Float :=
        let go (l : Array Float) (i i' : Nat) (s : Rat) := l[i]! + (l[i']!-l[i]!)*real s
        (go xs i i' s,go ys j j' t)
      let blend (s t : Rat) : Shape := {rest with points := points.map fun p =>
        let (s,t) := (real s,real t)
        let mix (c : BlendBound.Corners) := (1-s)*(1-t)*real c.v00 + s*(1-t)*real c.v10 + (1-s)*t*real c.v01 + s*t*real c.v11
        ⟨mix p.x,mix p.y⟩}
      let point n := points.getD n ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩
      for t in rest.tris, n in [0:rest.tris.size] do
        match (BlendBound.area (point t.1) (point t.2.1) (point t.2.2)).judge (exact (least*rest.area t)) depth with
        | .proved => pure ()
        | .undecided => out := out.push (.undecided n); break
        | .broken u v =>
          let (x,y) := value u v
          out := out.push (.shrinks n x y ((blend u v).area t/rest.area t))
          break
      for t in rest.tris, n in [0:rest.tris.size] do
        let hit := (Shape.edges t).findSome? fun (a,b) =>
          let long := (rest.corner a - rest.corner b).norm
          match (BlendBound.shortness (point a) (point b)).judge (-exact (most*most*long*long)) depth with
          | .broken u v =>
            let (x,y) := value u v
            let q := blend u v
            some (Issue.stretches a b x y ((q.corner a - q.corner b).norm/long))
          | .undecided => some (.undecided n)
          | .proved => none
        if let some f := hit then
          out := out.push f
          break
  return out.toList

end Keyed
end Gamelib.Puppet
