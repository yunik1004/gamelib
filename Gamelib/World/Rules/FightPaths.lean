import Gamelib.World.Rules.FightWay

/-! Ways stay open. After somebody has built, this rule looks whether all places can still be reached. If the new thing closes the last way, it goes away again, its good comes back, and the event
`refused` tells it. So a maze of towers works without a word in the rule for building.

Limits: for one tick the thing stands there. The search looks at solids on a grid of `cell` meters, so a gap must be a little wider than the body. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- A way that must stay free for a body of this size, between two places under the feet. -/
structure Passage where
  from_ : Vec
  to : Vec
  radius : Float := 0.3
  tall : Float := 1.8
  step : Float := 0.4
  jump : Float := 0
  drop : Float := 3
  deriving Repr, BEq, Inhabited

/-- The body of a passage, as the search for a way wants it. It is nobody in the world. -/
def Passage.legs (p : Passage) (w : World) : Legs := {who := w.things.size,radius := p.radius,low := (p.tall + p.step)/2,step := p.step,jump := p.jump,drop := p.drop}

/-- Somebody can still go from one end to the other. -/
def Passage.free (p : Passage) (w : World) (cell : Float := 0.5) (most : Nat := 4000) : Bool := ((p.legs w).way w p.from_ p.to cell most).2

/-- Watch the events `built`. Everybody with the stat `leak`, who is on the way now, needs a way too. -/
def passages (list : List Passage) (cell : Float := 0.5) (most : Nat := 4000) : Rule Unit := .of "passages" fun w => Id.run do
  let mut out := #[]
  for e in w.events do
    if e.kind != "built" then continue
    let some i := w.things.zipIdx.findSome? (fun (t,i) => if !t.gone && (t.at_ - e.at_).length < 0.01 then some i else none) | continue
    let walkers := w.things.toList.filterMap fun t => if t.gone || t.base "leak" ≤ 0 || t.support.isNone then none else
      -- A walker goes to the end of the first passage.
      list.head?.map fun p => {p with from_ := t.foot}
    if (list ++ walkers).all (·.free w cell most) then continue
    let back : Array Change := match e.who with | some j => #[.deal [⟨none,some j,e.what,1⟩]] | none => #[]
    out := out ++ #[.remove i,.event {kind := "refused",who := e.who,whom := some i,at_ := e.at_,what := e.what}] ++ back
  return out

/-- How many meters of a way a tower at `p` covers: they lie at most `range` meters away, and no wall hides them. A way that comes by twice counts twice. `high` is the height of a walker above the
places of the way, and the way is looked at in pieces of `step` meters. -/
def covered (w : World) (p : Vec) (range : Float) (way : List Vec) (high : Float := 1) (step : Float := 0.25) : Float :=
  (way.zip way.tail).foldl (init := 0) fun sum (a,b) =>
    let n := max 1 ((b - a).length/step).ceil.toUInt64.toNat
    let piece := (b - a).length/n.real
    n.fold (init := sum) fun k _ sum =>
      let q := a + (b - a).scale ((k.real + 0.5)/n.real) + (w.up a).scale high
      let d := q - p
      let wall (i : Id) : Bool := (w.thing? i).any fun t => t.mass ≤ 0 && t.meters.isEmpty
      if d.length ≤ range && (d.length < 1e-6 || (w.ray p d.unit d.length fun i => !wall i).isNone) then sum + piece else sum

/-- Places for a tower with the meters of all ways that each one covers, the best first. Two places with the same number are an equal choice, and a great difference makes the choice easy. -/
def spots (w : World) (places : List Vec) (range : Float) (ways : List (List Vec)) : List (Vec × Float) :=
  (places.map fun p => (p,(ways.map (covered w p range)).foldl (· + ·) 0)).mergeSort fun a b => b.2 ≤ a.2

end Gamelib.World.Rules.Fight
