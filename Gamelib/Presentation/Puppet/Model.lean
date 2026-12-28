import Gamelib.Core.Decimal
import Gamelib.Presentation.Puppet.Hang
import Gamelib.Presentation.Puppet.Keyed
import Gamelib.Verification.Balance.Lab
import Std.Data.HashMap.Basic

/-! A puppet that moves by parameters, for example a talking portrait. Each layer has key forms for one or two parameters, and parent deformers
bend or turn whole groups of layers.

All forms use the coordinates of the drawing at rest. A child first takes its own form. Then each parent moves the result, from the nearest one outward. The numbers therefore
differ from those of a commercial tool, which stores a child in the coordinates of its parent. -/

namespace Gamelib.Puppet

/-- A number that motions change. `cyclic` means that the two ends of the range are one pose, for example a full turn of a wheel. -/
structure Param where
  name : String
  low : Float := -1
  high : Float := 1
  rest : Float := 0
  cyclic : Bool := false
  deriving Repr, BEq, Inhabited

/-- What a deformer does to the points below it. -/
inductive Bend where
  /-- A grid with `nx` times `ny` cells over the box from `a` to `b`. The forms give the grid points, row by row from below. -/
  | warp (a b : Pt) (nx ny : Nat) (grid : Keyed)
  /-- Turn around a pivot. Each form has two entries: the shift of the pivot, and a pair of the angle in degrees and the growth. So two zero points mean rest. -/
  | turn (pivot : Pt) (form : Keyed)
  deriving Repr, BEq, Inhabited

def Bend.form : Bend → Keyed | .warp _ _ _ _ k | .turn _ k => k

/-- The points of a grid at rest. -/
def Bend.net (a b : Pt) (nx ny : Nat) : Array Pt := (Shape.grid a b nx ny).points

/-- A parent must stand before its children in the list. -/
structure Deformer where
  name : String
  parent : Option String := none
  bend : Bend
  deriving Repr, BEq, Inhabited

/-- One picture on a mesh. A form of `look` has one entry: the opacity, and the number of places that the layer moves forward in the draw order. A layer that is not `drawn` marks a region
for the rules. `paper` gives the points in the painted picture if they differ from the pose at rest. For example, a mouth is painted open and rests closed. The limits
for area and length count from the painted picture. -/
structure Layer where
  name : String
  parent : Option String := none
  tris : Array (Nat × Nat × Nat)
  form : Keyed
  look : Option Keyed := none
  paper : Option (Array Pt) := none
  drawn : Bool := true
  clip : List String := []
  page : Nat := 0
  deriving Repr, BEq, Inhabited

/-- A layer whose mesh moves only with its parents. -/
def Layer.of (name : String) (parent : Option String) (s : Shape) : Layer := {name, parent, tris := s.tris, form := .still s.points}
/-- A region that is not drawn. -/
def Layer.region (name : String) (parent : Option String) (s : Shape) : Layer := {Layer.of name parent s with drawn := false}

/-- The layers go from the back to the front. A hanging part reads parameters and writes others. -/
structure Model where
  params : List Param
  deformers : List Deformer := []
  layers : List Layer
  hangs : List Hang := []
  deriving Repr, Inhabited

abbrev Values := List (String × Float)

namespace Model
variable (m : Model)

def rest : Values := m.params.map fun p => (p.name,p.rest)
def param? (name : String) : Option Param := m.params.find? (·.name == name)
/-- Keep each value in the range of its parameter. -/
def clamp (v : Values) : Values := v.map fun (n,x) => (n,((m.param? n).map fun p => max p.low (min p.high x)).getD x)

/-- The move that a deformer makes for these values. -/
def Bend.move (b : Bend) (value : String → Float) : Pt → Pt :=
  match b with
  | .turn pivot k =>
    let f := k.at_ value
    let (shift,turn) := (f.getD 0 ⟨0,0⟩,f.getD 1 ⟨0,0⟩)
    let size := 1+turn.y
    fun p => pivot + shift + size*((p-pivot).turn turn.x)
  | .warp a b nx ny k =>
    let f := k.at_ value
    fun p =>
      let place (x lo hi : Float) (n : Nat) : Nat × Float :=
        let u := (x-lo)/(hi-lo)*n.real
        let i := if u ≤ 0 then 0 else min (n-1) u.floor.toUInt64.toNat
        (i,u-i.real)
      let (i,s) := place p.x a.x b.x nx
      let (j,t) := place p.y a.y b.y ny
      let at_ i j := f.getD (j*(nx+1)+i) ⟨0,0⟩
      ((at_ i j).lerp (at_ (i+1) j) s).lerp ((at_ i (j+1)).lerp (at_ (i+1) (j+1)) s) t

/-- The picture for these values. A parameter without a value takes its rest. The order at rest is the order of the list. -/
def pose (v : Values) : Picture := Id.run do
  let table : Std.HashMap String Float := .ofList (m.rest ++ v)
  let value n := table.getD n 0
  let mut moves : Std.HashMap String (Pt → Pt) := {}
  for d in m.deformers do
    let own := Bend.move d.bend value
    let up := (d.parent.bind (moves[·]?)).getD id
    moves := moves.insert d.name fun p => up (own p)
  let mut out := #[]
  for l in m.layers, i in [0:m.layers.length] do
    let look := (l.look.map fun k => (k.at_ value).getD 0 ⟨1,0⟩).getD ⟨1,0⟩
    let move := (l.parent.bind (moves[·]?)).getD id
    let piece : Piece := {name := l.name, shape := {points := (l.form.at_ value).map move, tris := l.tris}, drawn := l.drawn, shown := look.x, clip := l.clip, page := l.page}
    out := out.push (i.real+look.y,i,piece)
  return (out.qsort fun (a,i,_) (b,j,_) => a < b || (a == b && i < j)).map (·.2.2)

/-- The meshes as the artist paints them, in the order at rest. -/
def paper : Picture := (m.pose m.rest).map fun q => match (m.layers.find? (·.name == q.name)).bind (·.paper) with
  | some points => {q with shape := {q.shape with points}}
  | none => q

inductive Issue where
  /-- Two parts have one name. -/
  | twice (name : String)
  /-- The part names a parent, a parameter or a clip layer that does not exist, or a parent that comes later. -/
  | unknown (part name : String)
  /-- The range of the parameter is empty or does not contain its rest. -/
  | range (param : String)
  | mesh (layer : String) (issue : Shape.Issue)
  | form (part : String) (issue : Keyed.Issue)
  /-- No form and no hanging part reads the parameter. -/
  | idle (param : String)
  /-- The parameter moves no point by one pixel. -/
  | weak (param : String)
  /-- No layer hangs below the deformer. -/
  | empty (deformer : String)
  /-- The key lies outside of the range of its parameter, so nothing shows its form. -/
  | unreached (part param : String) (key : Float)
  /-- The parameter moves beyond the last key, and the part stops there. -/
  | frozen (part param : String) (end_ : Float)
  /-- The two ends of a cyclic parameter have different poses. -/
  | seam (part param : String) (size : Float)
  /-- A point of the part lies outside of the warp grid above it. -/
  | outside (part parent : String)
  /-- An output of a hanging part passes the range of its parameter in the test. -/
  | stopped (hang param : String) (value : Float)
  deriving Repr, BEq

/-- Values at which a sampled check looks: each parameter alone at its ends, at its keys and in the middle between two keys, and each pair of parameters at its four
corners. `random` adds mixed poses. In these, each parameter takes its low end, its high end, its rest or a value between them. -/
def samples (random : Nat := 100) (seed : Nat := 1) : List (String × Values) := Id.run do
  let mut out := #[]
  let label (l : Values) : String := ", ".intercalate (l.map fun (n,x) => s!"{n} {(x*100).round/100}")
  for p in m.params do
    let read (k : Keyed) : List Float := k.axes.flatMap fun a => if a.param == p.name then a.keys else []
    let keys := (m.deformers.flatMap fun d => read d.bend.form) ++ m.layers.flatMap fun l => read l.form ++ (l.look.map read).getD []
    let keys := ((p.low :: p.high :: keys).filter fun x => p.low ≤ x && x ≤ p.high).mergeSort (fun a b => decide (a ≤ b))
    let keys := keys.foldr (fun x l => if l.head? == some x then l else x :: l) []
    for x in keys ++ (keys.zip (keys.drop 1)).map fun (a,b) => (a+b)/2 do out := out.push [(p.name,x)]
  let l := m.params.toArray
  for p in l, i in [0:l.size] do
    for q in l.extract (i+1) do
      for x in [p.low,p.high] do for y in [q.low,q.high] do out := out.push [(p.name,x),(q.name,y)]
  let mut gen := Lab.Dice.ofSeed seed
  for _ in [0:random] do
    let mut v := []
    for p in l do
      let (n,g) := gen.roll 6
      let (x,g) := g.roll 1001
      gen := g
      v := (p.name,match n with | 0 => p.low | 1 => p.high | 2 => p.rest | _ => p.low+(p.high-p.low)*x.real/1000) :: v
    out := out.push v.reverse
  return (out.map fun v => (label v,v)).toList

/-- The greatest way of a point if one parameter moves through its range alone, in pixels. -/
def effect (p : Param) : Float :=
  let a := m.pose m.rest
  [p.low,(p.low+p.high)/2,p.high].foldl (fun out x =>
    let b := m.pose [(p.name,x)]
    b.foldl (fun out q => match (a.find? q.name).bind (a[·]?) with
      | some r => if r.shown != q.shown then max out 100 else (r.shape.points.zip q.shape.points).foldl (fun o (u,v) => max o (u-v).norm) out
      | none => out) out) 0

/-- Issues of the keys of one part against the ranges of the parameters. -/
private def keyIssues (part : String) (k : Keyed) : List Issue := k.axes.flatMap fun a => match m.param? a.param with
  | none => [.unknown part a.param]
  | some p =>
    let (lo,hi) := (a.keys.headD 0,a.keys.getLastD 0)
    ((a.keys.filter fun x => x < p.low || p.high < x).map (.unreached part p.name)) ++
    (if p.low < lo then [.frozen part p.name p.low] else []) ++ (if hi < p.high then [.frozen part p.name p.high] else []) ++
    if !p.cyclic then [] else
      let at_ x := k.at_ fun n => if n == p.name then x else ((m.param? n).map (·.rest)).getD 0
      let gap : Float := ((at_ p.low).zip (at_ p.high)).foldl (fun o (u,v) => max o (u-v).norm) 0
      if gap ≤ 0.5 then [] else [.seam part p.name gap]

/-- Issues of a part against its parent, which must be one of the deformers `before` it. -/
private def parentIssues (part : String) (parent : Option String) (points : Array Pt) (before : List Deformer) : List Issue :=
  match parent with
  | none => []
  | some q => match before.find? (·.name == q) with
    | none => [.unknown part q]
    | some e => match e.bend with
      | .warp a b .. => if points.all fun p => a.x-1 ≤ p.x && p.x ≤ b.x+1 && a.y-1 ≤ p.y && p.y ≤ b.y+1 then [] else [.outside part q]
      | .turn .. => []

/-- Issues of the data. The triangle limits hold for each layer and each grid on its own, for all values between the keys. A parent can add more, so check
sampled poses with `Picture.audit` too. -/
def issues (d : Demands) : List Issue := Id.run do
  let mut out := #[]
  let names := m.params.map (·.name)
  let parts := m.deformers.map (·.name) ++ m.layers.map (·.name)
  for l in [names,parts,m.hangs.map (·.name)] do
    for n in l.eraseDups do if 1 < l.count n then out := out.push (.twice n)
  for p in m.params do
    unless p.low < p.high && p.low ≤ p.rest && p.rest ≤ p.high do out := out.push (.range p.name)
  let value n := ((m.param? n).map (·.rest)).getD 0
  let mut before : List Deformer := []
  for e in m.deformers do
    out := out ++ m.keyIssues e.name e.bend.form
    match e.bend with
    | .warp a b nx ny k =>
      out := out ++ parentIssues e.name e.parent (Bend.net a b nx ny) before
      -- A cell cannot fold if its four corner triangles keep their direction.
      let net : Shape := {points := Bend.net a b nx ny, tris := ((List.range ny).flatMap fun j => (List.range nx).flatMap fun i =>
        let n := j*(nx+1)+i
        let (r,u,v) := (n+1,n+nx+1,n+nx+2)
        [(n,r,u),(r,v,n),(v,u,r),(u,n,v)]).toArray}
      let (least,most) := d.limits e.name
      out := out ++ (k.issues net least most).map (Issue.form e.name)
    | .turn _ k =>
      out := out ++ parentIssues e.name e.parent #[] before
      out := out ++ ((k.broken ++ if (k.form 0 0).size == 2 then [] else [Keyed.Issue.size 0]).map (Issue.form e.name))
    unless m.layers.any (·.parent == some e.name) || m.deformers.any (·.parent == some e.name) do out := out.push (.empty e.name)
    before := e :: before
  for l in m.layers do
    out := out ++ m.keyIssues l.name l.form
    if let some k := l.look then out := out ++ m.keyIssues l.name k ++ k.broken.map (Issue.form l.name)
    for c in l.clip do unless m.layers.any (·.name == c) do out := out.push (.unknown l.name c)
    let shape : Shape := {points := l.paper.getD (l.form.at_ value), tris := l.tris}
    let bad := shape.issues
    out := out ++ bad.map (Issue.mesh l.name)
    out := out ++ parentIssues l.name l.parent (l.form.at_ value) before
    if bad.isEmpty then
      let (least,most) := d.limits l.name
      out := out ++ (l.form.issues shape least most).map (Issue.form l.name)
  let keyed := (m.deformers.map (·.bend.form)) ++ m.layers.flatMap fun l => l.form :: l.look.toList
  for p in m.params do
    if !(keyed.any fun k => k.axes.any (·.param == p.name)) then
      unless m.hangs.any fun h => h.pulls.any (·.channel == p.name) do out := out.push (.idle p.name)
    else if m.effect p < 1 then out := out.push (.weak p.name)
  for h in m.hangs do
    for n in h.pulls.map (·.channel) ++ h.links.map (·.out) do if (m.param? n).isNone then out := out.push (.unknown h.name n)
  return out.toList

/-- The audit of the sampled poses. -/
def audit (d : Demands) (random : Nat := 100) (seed : Nat := 1) : List (String × Flaw) :=
  Picture.audit (m.pose m.rest) ((m.samples random seed).map fun (n,v) => (n,m.pose v)) d m.paper

/-- The pictures of all samples, for example to compute the margins of the paint. -/
def poses (random : Nat := 100) (seed : Nat := 1) : List Picture := (m.samples random seed).map fun (_,v) => m.pose v

/-- Points, texture and draw calls of the painted layers, and the numbers of parameters and drawn forms. -/
def cost : Cost × Nat × Nat :=
  let forms := (m.deformers.map (·.bend.form)) ++ m.layers.map (·.form)
  (m.paper.cost,m.params.length,(forms.map fun k => k.forms.countP (·.isSome)).sum)

/-- Push each hanging part with a quick change of each parameter that it reads, from the low to the high end. Report outputs beyond the range of their parameter
and all issues of the swing. `wish` gives the limits for each part. -/
def hangIssues (solver : Hang.Solver) (wish : String → Hang.Wish) : List (String × Hang.Issue) × List Issue := Id.run do
  let mut swings := #[]
  let mut stops := #[]
  for h in m.hangs do
    for q in h.pulls do
      let some p := m.param? q.channel | continue
      let value := Hang.nudge p.name p.low p.high
      swings := swings ++ ((h.issues solver value (wish h.name)).map fun f => (s!"{h.name} by {p.name}",f)).toArray
      let l := h.run solver (Hang.steady 60 (wish h.name).latest) value
      for n in h.links.map (·.out) do
        if let some r := m.param? n then
          let worst := l.foldl (fun x (_,o) => ((o.find? (·.1 == n)).map fun (_,y) => if x.abs < y.abs then y else x).getD x) 0
          if worst < r.low || r.high < worst then stops := stops.push (Issue.stopped h.name n worst)
  return (swings.toList,stops.toList)

end Model
end Gamelib.Puppet
