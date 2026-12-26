import Gamelib.Space.AreaMap.Crew
import Gamelib.Space.Blockout.Crew.Search

/-! Compare the exact map of a crew with the walks that the physics allows on the same level. -/

namespace Gamelib.Blockout.Crew

/-- How a fact of the map shows in the level: a solid is gone for good, or its center is in a zone. -/
inductive Sign where
  | gone (solid : String)
  | at_ (solid : String) (zone : Zone)
  deriving Repr, Inhabited

/-- The rooms and the facts of a map in the level. The first room that holds the feet of a player counts. -/
structure Reading (P F : Type) where
  rooms : List (P × Zone)
  facts : List (F × Sign) := []
  deriving Repr

/-- The differences between a map and an atlas. An empty `beyond` supports the answer "unreachable" of the map. It is no proof about the physics, because the atlas holds
only the walks that a search found.
* `outside` lists orders that end at a place without a room.
* `beyond` lists orders whose last walk leads to a state that the map does not reach from the state before.
* `unseen` lists states of the map that no walk has reached. They can come from a mistake in the level or from a short search. -/
structure Gaps (P F : Type) where
  outside : List (List Order) := []
  beyond : List (List Order × AreaMap.Crew.Party P F × AreaMap.Crew.Party P F) := []
  unseen : List (AreaMap.Crew.Party P F) := []
  deriving Repr

def Gaps.none {P F : Type} (g : Gaps P F) : Bool := g.outside.isEmpty && g.beyond.isEmpty && g.unseen.isEmpty

variable {P F : Type} [DecidableEq P] [DecidableEq F] [Hashable P] [Hashable F]

namespace Stage
variable (s : Stage)

/-- The state of the map that a state of the level shows. `ids` gives the numbers of the players in the map. The result is `none` if a player is in no room. -/
def read (r : Reading P F) (m : AreaMap.Crew P F) (ids : List Nat) (x : State) : Option (AreaMap.Crew.Party P F) := do
  let at_ ← (ids.zip x.players.toList).mapM fun (i,p) => (r.rooms.find? fun q => q.2.holds p.at_).map fun q => (i,q.1)
  let held := r.facts.filterMap fun (f,sign) =>
    let holds := match sign with
      | .gone n => (s.crew.level.index? n).any x.world.removed.contains
      | .at_ n z => (s.crew.level.index? n).any fun k => !x.world.removed.contains k && z.holds (s.place x k).at_
    if holds then some f else none
  return ⟨at_,m.gain [] held⟩

/-- Compare each link of an atlas with up to `limit` moves of the map, and each state of the map with the nodes. The map needs one player for each mate of the crew, in the same
order. `equal` lists groups of players with the same body and the same powers. They can change places in an atlas, so the comparison does not tell them apart. The map must
also treat them alike. One walk of the level can pass several places, so `limit` must be large enough for the longest walk. -/
def compare (a : Atlas) (r : Reading P F) (m : AreaMap.Crew P F) (start : List (Nat × P)) (equal : List (List Nat) := []) (limit : Nat := 12) : Gaps P F := Id.run do
  let ids := start.map (·.1)
  let sorted := m.sorted equal
  let seen := a.nodes.map fun n => (s.read r m ids n.state).map sorted
  let mut out : Gaps P F := {}
  for h : k in [0:seen.size] do
    if seen[k].isNone then out := {out with outside := a.orders k :: out.outside}
  let mut known : Std.HashMap (AreaMap.Crew.Party P F) (Std.HashSet (AreaMap.Crew.Party P F)) := ∅
  for (i,j) in a.links do
    if let (some p,some q) := ((seen[i]?).join,(seen[j]?).join) then
      if p == q then continue
      if !known.contains p then known := known.insert p (.ofList (m.states p.at_ limit p.held equal).1)
      if !(known.getD p ∅).contains q then out := {out with beyond := (a.orders j,p,q) :: out.beyond}
  let shown : Std.HashSet (AreaMap.Crew.Party P F) := .ofList (seen.toList.filterMap id)
  return {out with outside := out.outside.reverse,beyond := out.beyond.reverse,unseen := (m.states start 1000 [] equal).1.filter fun p => !shown.contains p}

end Stage
end Gamelib.Blockout.Crew
