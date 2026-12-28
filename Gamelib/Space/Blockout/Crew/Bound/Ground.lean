import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Crew.Bound.Site

/-! The ground in the cells of `Crew.chart` and the flights between two grounds. A flight here is at least as good as each flight that the engine allows. -/

namespace Gamelib.Blockout.Crew.Bound

namespace Cells
variable (x : Cells)

/-- The top of the solid `i` in one part. A wall can cut it into several pieces. -/
def footings (part : Part) (i : Nat) : List Footing :=
  let grid := x.grid
  let s := x.solid i
  let (v,t) := (half s,x.top i)
  let hang := if s.kind == .cloud then t - 0.3 else t - (x.tall - x.thin)
  let hit := (x.near grid i (x.wide+x.cell)).filter fun k => x.has part k && (let z := (grid.middle k).z; hang - x.cell ≤ z && z ≤ t + x.cell) && x.over i k
  let e := x.cell/2
  -- Free space beside the solid and below its top shows a corner. A cell above the solid can hold a body that is up to 15 centimeters deep.
  let edge := s.kind == .block && hit.any fun k => (grid.middle k).z < t - 0.2 - grid.half
  (grid.pieces (once (hit.map (· % (grid.nx*grid.ny))))).map fun piece =>
    let a : Vec := piece.foldl (fun m k => let p := grid.middle k; ⟨min m.x p.x,min m.y p.y,t⟩) ⟨1e9,1e9,t⟩
    let b : Vec := piece.foldl (fun m k => let p := grid.middle k; ⟨max m.x p.x,max m.y p.y,t⟩) ⟨-1e9,-1e9,t⟩
    let a : Vec := ⟨max (a.x-e) (s.at_.x-v.x-x.wide),if x.side then grid.low.y else max (a.y-e) (s.at_.y-v.y-x.wide),t⟩
    let b : Vec := ⟨min (b.x+e) (s.at_.x+v.x+x.wide),if x.side then grid.low.y else min (b.y+e) (s.at_.y+v.y+x.wide),t⟩
    {part, pieces := [(a,b,piece.toList)], hang, top := t, edge, gift := if x.hidden.contains i then some i else none, belt := s.belt.flat.length}

/-- Join level ground without a gap. -/
def join (ground : List Footing) : Array Footing := Id.run do
  let mut feet : Array Footing := #[]
  for f in ground do
    let mut one := f
    let mut rest := #[]
    for o in feet do
      if o.part == one.part && o.gift.isNone && one.gift.isNone && (o.top - one.top).abs < 0.01 && (o.hang - one.hang).abs < 0.01 && o.pieces.any (fun (a,b,_) => one.off a b ≤ 0) then
        one := {one with pieces := one.pieces ++ o.pieces, edge := o.edge || one.edge, belt := max o.belt one.belt}
      else rest := rest.push o
    feet := rest.push one
  return feet

/-- The ground of all parts. A crate that falls out of the level could carry a player away, so the chart does not cover it. -/
def ground : Except Unknown (Array Footing) := do
  let kinds := (List.range' 1 x.rooms).map .room ++ x.zones
  let feet := join (kinds.flatMap fun part => x.floors.flatMap (x.footings part))
  if let some s := x.light.head? then
    if (List.range (x.grid.nx*x.grid.ny)).any fun k => x.state.getD k 1 = 0 && feet.any (·.part == .room (x.label.getD k 0)) then throw (.crate s.name)
    if x.level.solids.any moves then throw (.crate s.name)
  return feet

/-- The columns in which a cell passes the test. -/
def columns (f : Nat → Bool) : Array Bool :=
  let flat := x.grid.nx*x.grid.ny
  (List.range x.grid.count).foldl (fun (a : Array Bool) k => if f k then a.set! (k % flat) true else a) (.replicate flat false)

end Cells

/-! ## Flights -/

/-- The cells of a level with their ground. -/
structure Land extends Cells where
  feet : Array Footing
  /-- The lowest ground. -/
  least : Float
  /-- For each piece of each ground, the lengths of the ways around the walls. In a room, `inner` holds the ways that also go around the doors and presses. -/
  outer : Array (List (Array Float))
  inner : Array (List (Array Float))

/-- Find the ground and the ways from it. A side view has only straight ways. -/
def Land.of (x : Cells) : Except Unknown Land := do
  let feet ← x.ground
  let from_ (open_ : Array Bool) (f : Footing) : List (Array Float) := f.pieces.map fun (_,_,l) => if x.side then #[] else ways x.grid open_ l
  let open_ := x.columns x.free
  return {x with
    feet,least := feet.foldl (fun m f => min m f.top) 1e9
    outer := feet.map (from_ open_)
    inner := feet.map fun f => match f.part with
      | .room l => from_ (x.columns fun k => x.label.getD k 0 = l) f
      | _ => []}

namespace Land
variable (x : Land)

def foot (f : Nat) : Footing := x.feet.getD f default
/-- The ground in a part. -/
def feetOf (part : Part) : List Nat := (List.range x.feet.size).filter fun f => (x.foot f).part == body part

/-- After a jump from `f` with `k` friends below, a player can have the feet at `height` over a box of the ground that is `far` meters away. The speed of a friend or of a belt fades in
the air. Each friend can stand a little aside. -/
def flies (f : Footing) (k : Nat) (far height : Float) : Bool :=
  let gravity := x.level.gravity
  let n := k.real
  let still := x.light.isEmpty
  let drop := if still then 0 else (2*gravity*max 0 (f.top + x.stack - x.least)).sqrt
  let add := n*x.run + f.belt + drop
  let extra := slack + 2*n*x.wide + add*add/(2*x.ease) + (if still then 0 else x.stack + x.run*drop/gravity)
  let go (w base : Float) : Bool := height ≤ base + slack + peak w gravity x.level.tick x.run (max 0 (far - extra))
  let base := f.top + n*x.tall + x.stack
  go x.jump base || (if still then f.edge && k = 0 && go x.bump f.top else go x.bump base)

/-- The least flat distance from a ground to a box with these columns. With `inRoom` the player stays in the room. -/
def round (inRoom : Bool) (f : Nat) (low high : Vec) (columns : List Nat) : Float :=
  ((x.foot f).pieces.zip ((if inRoom then x.inner else x.outer).getD f [])).foldl (init := 1e9) fun best ((a,b,_),l) =>
    let straight := apart a b low high
    min best (if x.side then straight else max straight (0.92*(columns.foldl (fun m k => min m (l.getD k 0)) 1e9) - 1.5*x.cell))

/-- The distance from each ground to each ground. -/
def table (inRoom : Bool) : Array (Array Float) :=
  let all := (List.range x.feet.size).toArray
  all.map fun a => all.map fun b =>
    let (f,o) := (x.foot a,x.foot b)
    o.pieces.foldl (fun m (u,v,l) => min m (x.round (inRoom && f.part == o.part && (f.part matches .room _)) a u v l)) 1e9

end Land

/-- The ground of a level with all distances. -/
structure Flights extends Land where
  between : Array (Array Float)
  straight : Array (Array Float)

def Flights.of (x : Land) : Flights := {x with between := x.table true,straight := x.table false}

namespace Flights
variable (x : Flights)

/-- The player has not left the room of the last ground. A player who has come through a door or a press can have flown past the walls. -/
def inside (p : Post) : Bool := body p.part == (x.foot p.foot).part && (p.part matches .room _)

/-- The player can fly from the last ground to the cell `q`. -/
def reaches (p : Post) (q : Nat) : Bool :=
  let c := x.grid.middle q
  let e := x.cell/2
  let v : Vec := ⟨e,if x.side then 0 else e,0⟩
  let f := x.foot p.foot
  let height := c.z - e
  x.flies f p.lift 0 height && x.flies f p.lift (x.round (x.inside p) p.foot (c - v) (c + v) [q % (x.grid.nx*x.grid.ny)]) height

/-- The player can fly from the last ground to the ground `b`, or `more` meters less far to the head of a friend there. The head is higher than the ground of this friend. -/
def lands (p : Post) (b : Nat) (more : Float) : Bool :=
  let far := ((if x.inside p then x.between else x.straight).getD p.foot #[]).getD b 0
  x.flies (x.foot p.foot) p.lift (far - more) ((x.foot b).hang - 0.02 + if 0 < more then x.short - 0.3 else 0)

/-- Friends on a ground can also carry a player who only comes near it. -/
def wider : Float := 2*x.wide*x.friends.real

end Flights
end Gamelib.Blockout.Crew.Bound
