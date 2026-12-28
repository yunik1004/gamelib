import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Crew.Bound.Chart

/-! Bound what a crew can do, so an answer "impossible" covers every play and not only the plays of a search.

`Crew.chart` turns a level into a finite `AreaMap.Crew`. The map allows at least each move that the engine allows, and often more. `Crew.bound` searches the
whole map. If the map has no way to the finish, then no play in the scope below has one.

**Proved in Lean.** `bound_impossible`: no sequence of moves on the map reaches the goal. `Bound.fall_sound`: a flight that keeps its limits of speed
and gravity stays below the parabola that the chart uses. `Bound.strip_sound`: nobody crosses a strip that is longer than the way of one pause between two hits.

**Computed with floating-point numbers.** The chart measures the solids in cells and compares the lengths with margins of two to ten centimeters. The step from the engine to
the limits is an argument about its rules and not a Lean proof. `GamelibTest.BlockoutCrewBound` compares random plays with the chart.

**Outside the scope.** The bound covers plays in which nobody is hit. A solid that is heavier than `pushLimit` for the whole crew counts as fixed. So the bound does not cover creeping or
ramming, in which players move such a solid a little many times. It does not cover errors of the contacts that put a player through a wall. A door with plates stays open while a player or a crate is in it, and the chart covers this. It gives `unknown` for solids that carry a player,
for turned solids, portals, launches, water, flight and shapes that are not boxes. -/

namespace Gamelib.Blockout.Crew

open Bound

namespace Bound.Chart

/-- All players stand in the finish and have all items. -/
def won (m : Chart) (p : AreaMap.Crew.Party Nat Nat) : Bool := p.at_.all (fun a => m.home.contains a.2) && m.takes.all p.held.contains

/-- The numbers of the ways that begin at each place. -/
def table (m : Chart) : Array (List Nat) := Array.ofFn (n := m.posts.size) fun p => (m.map.ways.zipIdx.filter (·.1.src = p.val)).map (·.2)

/-- The moves of one player that begin at the present places. -/
def choices (table : Array (List Nat)) (p : AreaMap.Crew.Party Nat Nat) : List AreaMap.Crew.Move :=
  p.at_.flatMap fun (i,a) => (table.getD a []).map fun w => ⟨w,[i]⟩

/-- Search the whole map. `unreachable` holds for every number of moves. Each way must move one player, which holds for each chart. -/
def route (m : Chart) (limit : Nat := 1000) : RouteResult AreaMap.Crew.Move :=
  if m.map.ways.all fun w => w.together = 1 && w.src < m.posts.size then
    let table := m.table
    (m.map.system m.start).findRouteBy (choices table) limit m.won
  else .cutoff

private theorem picks_one {l who : List Nat} (h : who ∈ AreaMap.Crew.picks 1 l) : ∃ i, who = [i] := by
  induction l with
  | nil => simp [AreaMap.Crew.picks] at h
  | cons a l ih =>
    simp only [AreaMap.Crew.picks,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton] at h
    rcases h with h | h
    · exact ⟨a,h⟩
    · exact ih h

theorem route_unreachable {m : Chart} {limit : Nat} (h : m.route limit = .unreachable) {p : AreaMap.Crew.Party Nat Nat}
    (reached : (m.map.system m.start).Reachable p) : m.won p = false := by
  unfold route at h
  split at h
  · rename_i single
    refine System.findRouteBy_unreachable _ h ?_ reached
    intro s _ a c ok
    simp only [AreaMap.Crew.system,Option.map_eq_some_iff] at ok
    obtain ⟨t,ok,_⟩ := ok
    simp only [AreaMap.Crew.step,Option.bind_eq_some_iff] at ok
    obtain ⟨w,hit,ok⟩ := ok
    split at ok
    · rename_i good
      have one := List.all_eq_true.mp single w (List.mem_of_getElem? hit)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at one
      have who := good.1
      rw [one.1] at who
      obtain ⟨i,who⟩ := picks_one who
      have at_ := (good.2.1 i (by simp [who])).1
      simp only [choices,List.mem_flatMap,List.mem_map]
      refine ⟨(i,w.src),at_,a.way,?_,?_⟩
      · simp only [table,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,one.2,dite_true,Option.getD_some,List.mem_map,List.mem_filter]
        exact ⟨(w,a.way),⟨List.mem_zipIdx_iff_getElem?.mpr hit,by simp⟩,rfl⟩
      · cases a; simp_all
    · cases ok
  · cases h

/-- Look through the map without a certificate. `some true` means that a state at the finish exists, and `some false` that none of the states is there. `none` means that the
map has more than `most` states before one of these answers. `route` can need much more time, so `Crew.bound` asks here first. -/
def scan (m : Chart) (most : Nat) : Option Bool := Id.run do
  let table := m.table
  let sys := m.map.system m.start
  if m.won sys.initial then return some true
  let mut seen : Std.HashSet (AreaMap.Crew.Party Nat Nat) := .ofList [sys.initial]
  let mut queue := #[sys.initial]
  let mut i := 0
  while h : i < queue.size do
    let p := queue[i]
    if most < queue.size then return none
    for a in choices table p do
      if let some c := sys.step p a then
        if !seen.contains c.state then
          if m.won c.state then return some true
          seen := seen.insert c.state
          queue := queue.push c.state
    i := i+1
  return some false

/-- The numbers of the grounds on which a player can stand with the feet at a point. -/
def under (m : Chart) (p : Vec) : List Nat := (List.range m.feet.size).filter fun i =>
  let f := m.feet.getD i default
  (f.top - p.z).abs ≤ 0.04 && f.off p p ≤ 0.001

/-- All states of the map in short form, for each choice of the players that count. A state holds the ground of these players and the taken items. -/
structure Reach where
  views : Array (Std.HashSet (List Nat × List Nat))
  states : Nat
  complete : Bool

/-- List all states of the map. -/
def reach (m : Chart) (most : Nat := 200000) : Reach := Id.run do
  let table := m.table
  let sys := m.map.system m.start
  let masks := 2^m.start.length
  let view (p : AreaMap.Crew.Party Nat Nat) (mask : Nat) : List Nat × List Nat :=
    (p.at_.zipIdx.map fun ((_,a),i) => if mask.testBit i then (m.posts.getD a default).foot+1 else 0,p.held.mergeSort)
  let mut views : Array (Std.HashSet (List Nat × List Nat)) := .replicate masks ∅
  let mut seen : Std.HashSet (AreaMap.Crew.Party Nat Nat) := .ofList [sys.initial]
  let mut queue := #[sys.initial]
  let mut i := 0
  while h : i < queue.size do
    let p := queue[i]
    if most < queue.size then return ⟨views,queue.size,false⟩
    for k in [0:masks] do views := views.modify k (·.insert (view p k))
    for a in choices table p do
      if let some c := sys.step p a then
        if !seen.contains c.state then
          seen := seen.insert c.state
          queue := queue.push c.state
    i := i+1
  return ⟨views,queue.size,true⟩

/-- A state of a real run is on the map. Only players who stand on the ground count, and only taken items. `false` for a clean run shows a mistake in the chart. -/
def allows (m : Chart) (r : Reach) (s : Stage) (x : State) : Bool :=
  let all := x.players.toList.zipIdx
  let spots := all.map fun (p,i) =>
    let own := s.body i
    let friend := all.any fun (q,j) => i != j && (q.at_.z + (s.body j).height - p.at_.z).abs < 0.35 && (q.at_-p.at_).flat.length < own.radius + (s.body j).radius
    if p.ground.isNone || friend then [] else m.under p.at_
  let held := (x.world.removed.filter fun k => (s.crew.level.solids.getD k default).kind matches .item ..).mergeSort
  let mask := spots.zipIdx.foldl (fun n (l,i) => if l.isEmpty then n else n + 2^i) 0
  let picks := spots.foldr (fun l out => (if l.isEmpty then [0] else l.map (·+1)).flatMap fun a => out.map (a :: ·)) [[]]
  !r.complete || picks.any fun l => (r.views.getD mask ∅).contains (l,held)

end Bound.Chart

/-- What the chart says about the finish. -/
inductive Bound where
  /-- No play in the scope of the chart ends well. -/
  | impossible
  /-- The chart allows a way. It ignores much, so this is no play. -/
  | open_
  | unknown (why : Unknown)
  deriving Repr, BEq, Inhabited

/-- Search all moves that the limits of the level allow. A map with more than `states` states gives `unknown`. -/
def bound (c : Crew) (cell : Float := 0.25) (states : Nat := 50000) : Crew.Bound := match c.chart cell with
  | .error e => .unknown e
  | .ok m => match m.scan states with
    | none => .unknown .places
    | some true => .open_
    | some false => if m.route = .unreachable then .impossible else .unknown .places

/-- `impossible` rests on a map in which no sequence of moves brings the crew to the finish. -/
theorem bound_impossible {c : Crew} {cell : Float} {states : Nat} (h : c.bound cell states = .impossible) :
    ∃ m, c.chart cell = .ok m ∧ ∀ p, (m.map.system m.start).Reachable p → m.won p = false := by
  unfold bound at h
  split at h
  · cases h
  · rename_i m ok
    refine ⟨m,ok,fun p reached => ?_⟩
    split at h
    · cases h
    · cases h
    · split at h
      · rename_i none
        exact m.route_unreachable none reached
      · cases h

/-- The answer to the question whether a crew can finish. -/
inductive Verdict where
  /-- `Crew.bound` covers every play in its scope, and none ends well. -/
  | impossible
  /-- These legs end well and without a hit. A replay of the engine confirms them. -/
  | possible (legs : List Leg)
  /-- The bound allows a way, but the search finds none. So the question stays open. -/
  | undecided (why : Option Unknown)
  deriving Repr, Inhabited

/-- Ask the bound first and then the search. The search runs only if the bound gives no answer. -/
def verdict (c : Crew) (q : Quest) (cell : Float := 0.25) : Verdict :=
  match c.bound cell with
  | .impossible => .impossible
  | b =>
    let s := c.stage q.seconds
    let a := s.explore (q.over c) true
    match a.wins.head?.bind (a.nodes[·]?) with
    | some n => if s.wins n.legs.reverse then .possible n.legs.reverse else .undecided none
    | none => .undecided (match b with | .unknown e => some e | _ => none)

/-- The verdict `impossible` comes only from the bound. -/
theorem verdict_impossible {c : Crew} {q : Quest} {cell : Float} (h : c.verdict q cell = .impossible) : c.bound cell = .impossible := by
  unfold verdict at h
  split at h
  · assumption
  · dsimp only at h
    split at h
    · split at h <;> cases h
    · cases h

/-- The verdict `possible` holds a play that the engine confirms. -/
theorem verdict_possible {c : Crew} {q : Quest} {cell : Float} {legs : List Leg} (h : c.verdict q cell = .possible legs) :
    (c.stage q.seconds).wins legs = true := by
  unfold verdict at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · split at h
      · rename_i ok
        cases h
        exact ok
      · cases h
    · cases h

end Gamelib.Blockout.Crew
