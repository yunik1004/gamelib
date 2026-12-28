import Gamelib.Core.Decimal
import Gamelib.Presentation.Puppet.Hang
import Gamelib.Presentation.Puppet.Track
import Std.Data.HashMap.Basic

/-! A side-view figure of bones, slots and skins. Bones move pictures and soft meshes, and constraints bend legs to their targets.

All places use the coordinates of the drawing at rest. A bone stores how far it leaves its rest, so a figure without a clip shows the drawing. A point with several
bones takes the weighted mean of their moves, as `Skinning.deform?` does in space. The math of a commercial tool can differ in details such as shear and the order of the constraints. -/

namespace Gamelib.Puppet

/-- A bone from its joint to its tip. `low` and `high` limit the angle against the rest in degrees. A bone with entries in `only` belongs to these skins alone. -/
structure Bone where
  name : String
  parent : Option String := none
  joint : Pt
  tip : Pt
  low : Float := -180
  high : Float := 180
  only : List String := []
  deriving Repr, BEq, Inhabited

inductive Joint.Part where | turn | x | y | grow deriving Repr, BEq, DecidableEq, Hashable, Inhabited
/-- One number of a bone: the angle in degrees to the left, a shift in pixels in the frame of its parent, or the growth, which is zero at rest. -/
structure Joint where
  bone : String
  part : Joint.Part := .turn
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- One picture on a mesh for a slot. `weights` lists the bones of each point with their shares. Without weights the bone of the slot moves all points. A part that is not
`drawn` marks a region or a hit box. -/
structure Part where
  slot : String
  name : String
  shape : Shape
  weights : Array (List (String × Float)) := #[]
  drawn : Bool := true
  clip : List String := []
  page : Nat := 0
  deriving Repr, BEq, Inhabited

/-- A place in the draw order that shows at most one part. `shows` is the part at rest. -/
structure Slot where
  name : String
  bone : String
  shows : Option String
  deriving Repr, BEq, Inhabited

structure Skin where
  name : String
  parts : List Part
  deriving Repr, BEq, Inhabited

/-- Two bones bend so that the tip of the lower one reaches the joint of the bone `target`. With `left` the lower bone turns to the left against the upper one. -/
structure Reach where
  name : String
  upper : String
  lower : String
  target : String
  left : Bool := true
  mix : Float := 1
  deriving Repr, BEq, Inhabited

/-- A bone adds a share of the angle of another bone to its own angle. With `late` it reads the angle after the legs have reached their targets. Then it must not carry a leg itself. -/
structure Copy where
  bone : String
  source : String
  share : Float
  late : Bool := false
  deriving Repr, BEq, Inhabited

/-- A parent stands before its children. The slots go from the back to the front. All skins share the parts in `common`. A hanging part reads the channel `b` as the horizontal place of
the joint of bone `b`, and `b turn` as its angle. It writes the angle of the bones named in its links. -/
structure Skeleton where
  bones : List Bone
  slots : List Slot
  skins : List Skin
  common : List Part := []
  reaches : List Reach := []
  copies : List Copy := []
  hangs : List Hang := []
  deriving Repr, Inhabited

/-- What the clips say at one moment. Joints that are not listed stay at rest. `shows` changes parts of slots, and `order` changes the draw order. -/
structure Frame where
  joints : List (Joint × Float) := []
  shows : List (String × Option String) := []
  order : Option (List String) := none
  deriving Repr, BEq, Inhabited

/-- The angle of the linear part and the move of each bone, from the drawing at rest to the pose. -/
structure Move where
  angle : Float := 0
  size : Float := 1
  shift : Pt := ⟨0,0⟩
  deriving Repr, BEq, Inhabited

/-- First turn and grow around the origin, then shift. -/
def Move.at_ (m : Move) (p : Pt) : Pt := m.size*(p.turn m.angle) + m.shift
def Move.after (outer inner : Move) : Move := ⟨outer.angle+inner.angle,outer.size*inner.size,outer.at_ inner.shift⟩
/-- Turn and grow around a place, then shift. -/
def Move.around (p : Pt) (angle size : Float) (shift : Pt) : Move := ⟨angle,size,p+shift-size*(p.turn angle)⟩

abbrev Moves := Std.HashMap String Move

namespace Skeleton
variable (s : Skeleton)

def bone? (name : String) : Option Bone := s.bones.find? (·.name == name)
def skin? (name : String) : Option Skin := s.skins.find? (·.name == name)
def part? (skin slot name : String) : Option Part :=
  let find (l : List Part) := l.find? fun p => p.slot == slot && p.name == name
  ((s.skin? skin).bind fun k => find k.parts).orElse fun _ => find s.common

private def chain (value : Std.HashMap Joint Float) : Moves :=
  s.bones.foldl (init := {}) fun out b =>
    let get p := value.getD ⟨b.name,p⟩ 0
    let own := Move.around b.joint (get .turn) (1+get .grow) ⟨get .x,get .y⟩
    out.insert b.name (((b.parent.bind (out[·]?)).getD {}).after own)

/-- The moves of all bones, the angles of the joints after the constraints, and the missing way to each target in pixels. -/
def solve (joints : List (Joint × Float)) : Moves × Std.HashMap Joint Float × List (String × Float) := Id.run do
  let mut value : Std.HashMap Joint Float := .ofList joints
  let copy (value : Std.HashMap Joint Float) (c : Copy) := value.insert ⟨c.bone,.turn⟩ (value.getD ⟨c.bone,.turn⟩ 0 + c.share*value.getD ⟨c.source,.turn⟩ 0)
  for c in s.copies do unless c.late do value := copy value c
  let mut moves := s.chain value
  let mut miss := []
  for r in s.reaches do
    let (some u,some l,some t) := (s.bone? r.upper,s.bone? r.lower,s.bone? r.target) | continue
    let up := (u.parent.bind (moves[·]?)).getD {}
    let scale := (moves.getD u.name {}).size
    let goal := (moves.getD t.name {}).at_ t.joint
    let from_ := (moves.getD u.name {}).at_ u.joint
    let (a,b) := (scale*(l.joint-u.joint).norm,scale*(l.tip-l.joint).norm)
    let way := goal-from_
    let d := max 1e-6 way.norm
    let least := max (a-b).abs (min (a+b) d)
    let bend (x y z : Float) : Float := Angle.degrees (max (-1) (min 1 ((x*x+y*y-z*z)/(2*x*y)))).acos
    let side : Float := if r.left then 1 else -1
    let angle (p : Pt) := Angle.degrees (p.y.atan2 p.x)
    -- The angle of the upper bone against the way to the target, and of the lower one against the upper one.
    let first := angle way - side*bend a least b
    let second := side*(180 - bend a b least)
    let turnU := shortTurn (first - angle (l.joint-u.joint) - up.angle)
    let turnL := shortTurn (second - (angle (l.tip-l.joint) - angle (l.joint-u.joint)))
    let (oldU,oldL) := (value.getD ⟨u.name,.turn⟩ 0,value.getD ⟨l.name,.turn⟩ 0)
    value := (value.insert ⟨u.name,.turn⟩ (oldU+r.mix*shortTurn (turnU-oldU))).insert ⟨l.name,.turn⟩ (oldL+r.mix*shortTurn (turnL-oldL))
    moves := s.chain value
    miss := (r.name,(d-least).abs) :: miss
  if s.copies.any (·.late) then
    for c in s.copies do if c.late then value := copy value c
    moves := s.chain value
  return (moves,value,miss.reverse)

/-- The part that a slot shows in a frame. -/
def showing (f : Frame) (l : Slot) : Option String := ((f.shows.find? (·.1 == l.name)).map (·.2)).getD l.shows

/-- The picture in one skin. The layers have the names of the slots. A slot whose part is missing in the skin shows nothing. -/
def pose (skin : String) (f : Frame := {}) : Picture :=
  let (moves,_,_) := s.solve f.joints
  let slots : List Slot := match f.order with
    | none => s.slots
    | some o => (o.filterMap fun n => s.slots.find? fun (l : Slot) => l.name == n) ++ s.slots.filter fun (l : Slot) => !o.contains l.name
  (slots.filterMap fun (l : Slot) => show Option Piece from do
    let p ← s.part? skin l.name (← showing f l)
    let home := moves.getD l.bone {}
    let points := if p.weights.isEmpty then p.shape.points.map home.at_ else
      (p.shape.points.zip p.weights).map fun (v,w) => w.foldl (fun (a : Pt) (e : String × Float) => a + e.2*((moves.getD e.1 {}).at_ v)) ⟨0,0⟩
    return {name := l.name, shape := {p.shape with points}, drawn := p.drawn, clip := p.clip, page := p.page}).toArray

inductive Issue where
  | twice (name : String)
  /-- The part names something that does not exist, or a parent that comes later. -/
  | unknown (part name : String)
  | mesh (skin slot : String) (issue : Shape.Issue)
  /-- The weights do not match the points, are negative or do not add up to one. -/
  | weights (skin slot : String) (point : Nat)
  /-- The skin has no part for a slot that shows one. -/
  | empty (skin slot part : String)
  /-- No slot and no clip shows the part. -/
  | unused (skin slot part : String)
  /-- A part of this skin or a slot hangs on a bone of other skins. -/
  | bone (skin slot bone : String)
  deriving Repr, BEq

private def owns (skin : String) (b : Bone) : Bool := b.only.isEmpty || b.only.contains skin

/-- Issues of the data at rest. `shown` lists the parts that clips put into slots. -/
def issues (shown : List (String × Option String) := []) : List Issue := Id.run do
  let mut out := #[]
  for l in [s.bones.map (·.name),s.slots.map (·.name),s.skins.map (·.name),s.reaches.map (·.name)] do
    for n in l.eraseDups do if 1 < l.count n then out := out.push (.twice n)
  let has n := (s.bone? n).isSome
  let mut before := []
  for b in s.bones do
    if let some p := b.parent then unless before.contains p do out := out.push (.unknown b.name p)
    before := b.name :: before
  for r in s.reaches do for n in [r.upper,r.lower,r.target] do unless has n do out := out.push (.unknown r.name n)
  for c in s.copies do for n in [c.bone,c.source] do unless has n do out := out.push (.unknown c.bone n)
  for h in s.hangs do for l in h.links do unless has l.out do out := out.push (.unknown h.name l.out)
  let wanted := (s.slots.filterMap fun l => l.shows.map fun p => (l.name,p)) ++ shown.filterMap fun (l,p) => p.map fun p => (l,p)
  for l in s.slots do unless has l.bone do out := out.push (.unknown l.name l.bone)
  for (l,_) in shown do unless s.slots.any (·.name == l) do out := out.push (.unknown "clip" l)
  for k in s.skins do
    for (l,p) in wanted.eraseDups do if (s.part? k.name l p).isNone then out := out.push (.empty k.name l p)
    for p in k.parts ++ (if (s.skins.head?).any (·.name == k.name) then s.common else []) do
      out := out ++ (p.shape.issues.map (Issue.mesh k.name p.slot)).toArray
      unless wanted.contains (p.slot,p.name) do out := out.push (.unused k.name p.slot p.name)
      let home := ((s.slots.find? (·.name == p.slot)).map (·.bone)).toList
      let used := if p.weights.isEmpty then home else (p.weights.toList.flatMap fun w => w.map (·.1)).eraseDups
      for b in used do match s.bone? b with
        | none => out := out.push (.unknown p.slot b)
        | some x => unless owns k.name x do out := out.push (.bone k.name p.slot b)
      if !p.weights.isEmpty then
        let bad := (List.range (max p.weights.size p.shape.points.size)).find? fun i => match p.weights[i]?,p.shape.points[i]? with
          | some w,some _ => w.any (fun (e : String × Float) => !(0 ≤ e.2)) || !(((w.foldl (fun a (e : String × Float) => a+e.2) 0)-1).abs ≤ 1e-6)
          | _,_ => true
        if let some i := bad then out := out.push (.weights k.name p.slot i)
  return out.toList

/-- The picture cost of a skin, the greatest number of bones on one point and the number of bones of this skin. -/
def cost (skin : String) (f : Frame := {}) : Cost × Nat × Nat :=
  let parts := s.common ++ ((s.skin? skin).map (·.parts)).getD []
  ((s.pose skin f).cost,parts.foldl (fun m p => p.weights.foldl (fun m w => max m w.length) (max m 1)) 0,s.bones.countP (owns skin))

/-- Weights of a band between two bones. A point below `from_` on the way from the first joint to the second tip belongs to the first bone, a point after `to_` to
the second one, and between them the shares change on a line. Both numbers count pixels from the joint between the bones, and a negative number lies before it. -/
def soft (first second : Bone) (from_ to_ : Float) (shape : Shape) : Array (List (String × Float)) :=
  shape.points.map fun p =>
    let way := second.tip-first.joint
    let x := (p-second.joint).dot ((1/max 1e-9 way.norm)*way)
    let k := max 0 (min 1 ((x-from_)/(max 1e-9 (to_-from_))))
    if k ≤ 0 then [(first.name,1)] else if 1 ≤ k then [(second.name,1)] else [(first.name,1-k),(second.name,k)]

end Skeleton
end Gamelib.Puppet
