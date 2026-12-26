import Gamelib.Space.AreaMap

/-! Connect places for several players who help each other. Search all orders of their moves. The answers are exact for the map, because the map has
a finite number of states. -/

namespace Gamelib.AreaMap

/-- At least `count` players stand at `place` while others move. With `who` only these players count, for example those with a power. -/
structure Crew.Guard (P : Type) where
  place : P
  count : Nat := 1
  who : List Nat := []
  deriving Repr, DecidableEq

/-- A way from one place to another for `together` players at the same time. With `who` only these players can use it. The `helps` name places where other
players must stand at that moment, for example on a plate. The way needs the facts in `needs` and none in `without`. It adds the facts in `sets`.
A way with equal ends is an act at a place, for example to take a key or to push a crate. -/
structure Crew.Way (P F : Type) where
  src : P
  dst : P
  who : List Nat := []
  together : Nat := 1
  helps : List (Guard P) := []
  needs : List F := []
  without : List F := []
  sets : List F := []
  deriving Repr, DecidableEq

/-- A map for a crew. Take `Unit` for `F` if the map has no facts. The players have numbers. A player in `still` never moves, but can help at the own place. Facts are permanent. -/
structure Crew (P F : Type) where
  places : List P
  ways : List (Crew.Way P F)
  still : List Nat := []
  deriving Repr

namespace Crew
variable {P F : Type}

/-- The place of each player, and the facts in the order of their declaration. -/
structure Party (P F : Type) where
  at_ : List (Nat × P)
  held : List F
  deriving Repr, DecidableEq, Hashable

/-- These players take the way with this number. -/
structure Move where
  way : Nat
  who : List Nat
  deriving Repr, DecidableEq

/-- All choices of `n` entries in the order of the list. -/
def picks : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a :: l => (picks n l).map (a :: ·) ++ picks (n+1) l

variable [DecidableEq F] (m : Crew P F)

def facts : List F := (m.ways.flatMap (·.sets)).eraseDups
def gain (held new : List F) : List F := held.filter (· ∉ m.facts) ++ m.facts.filter fun f => f ∈ held ∨ f ∈ new

/-- Every choice of a way and of its players. -/
def moves (crew : List Nat) : List Move :=
  m.ways.zipIdx.flatMap fun (w,i) => (picks w.together crew).map fun who => ⟨i,who⟩

variable [DecidableEq P]

def Guard.met (g : Guard P) (s : Party P F) (busy : List Nat) : Bool :=
  g.count ≤ s.at_.countP fun (i,p) => p = g.place && !busy.contains i && (g.who.isEmpty || g.who.contains i)

def step (crew : List Nat) (s : Party P F) (a : Move) : Option (Party P F) :=
  (m.ways[a.way]?).bind fun w =>
    if a.who ∈ picks w.together crew ∧ (∀ i ∈ a.who, (i,w.src) ∈ s.at_ ∧ i ∉ m.still ∧ (w.who = [] ∨ i ∈ w.who)) ∧
        w.helps.all (·.met s a.who) = true ∧ Allowed w.needs w.without s.held then
      some ⟨s.at_.map fun (i,p) => if a.who.contains i then (i,w.dst) else (i,p),if w.sets.isEmpty then s.held else m.gain s.held w.sets⟩
    else none

/-- The moves of the players in `start`. Leave a player out to ask what the others can do alone. -/
def system (start : List (Nat × P)) (held : List F := []) : System (Party P F) Move Empty where
  initial := ⟨start,m.gain held []⟩
  step s a := (m.step (start.map (·.1)) s a).map fun t => ⟨t,[]⟩

/-- The list of moves holds every move that succeeds, so a search covers all of them. -/
theorem step_mem_moves {crew : List Nat} {s t : Party P F} {a : Move} (h : m.step crew s a = some t) : a ∈ m.moves crew := by
  simp only [step,Option.bind_eq_some_iff] at h
  obtain ⟨w,hit,h⟩ := h
  split at h
  · rename_i ok
    simp only [moves,List.mem_flatMap,List.mem_map]
    exact ⟨(w,a.way),List.mem_zipIdx_iff_getElem?.mpr hit,a.who,ok.1,rfl⟩
  · cases h

/-- No move changes the number of the players. -/
theorem step_length {crew : List Nat} {s t : Party P F} {a : Move} (h : m.step crew s a = some t) : t.at_.length = s.at_.length := by
  simp only [step,Option.bind_eq_some_iff] at h
  obtain ⟨w,_,h⟩ := h
  split at h
  · cases h; simp
  · cases h

section Search
variable [Hashable P] [Hashable F]

/-- A shortest list of moves that reaches the goal. -/
def walkthrough (start : List (Nat × P)) (goal : Party P F → Bool) (limit : Nat) (held : List F := []) : RouteResult Move :=
  (m.system start held).findRoute (m.moves (start.map (·.1))) limit goal

/-- `unreachable` covers every sequence of moves of these players, not only those within the limit. -/
theorem walkthrough_unreachable {start : List (Nat × P)} {goal : Party P F → Bool} {limit : Nat} {held : List F}
    (h : m.walkthrough start goal limit held = .unreachable) {s : Party P F} (reached : (m.system start held).Reachable s) : goal s = false := by
  apply System.findRoute_unreachable _ h _ reached
  intro s _ a c ok
  simp only [system,Option.map_eq_some_iff] at ok
  obtain ⟨t,ok,_⟩ := ok
  exact m.step_mem_moves ok

/-- Check that the crew can finish after every sequence of moves. `trapped` gives moves after which nobody can repair the state, for example because
one player is locked in. -/
def softlock (start : List (Nat × P)) (goal : Party P F → Bool) (limit : Nat) (held : List F := []) : RecoveryResult (Party P F) Move :=
  (m.system start held).recovery (m.moves (start.map (·.1))) limit goal

/-- Put the places of equal players into the order of the map, so two states that differ only by a change of equal players become one. `equal` lists the groups of equal players. -/
def sorted (equal : List (List Nat)) (p : Party P F) : Party P F :=
  equal.foldl (init := p) fun p group =>
    let ids := (p.at_.map (·.1)).filter group.contains
    let own := (p.at_.filter fun e => ids.contains e.1).map (·.2)
    let order := own.mergeSort fun a b => m.places.idxOf a ≤ m.places.idxOf b
    {p with at_ := p.at_.map fun (i,q) => (i,((ids.zip order).find? (·.1 == i)).elim q (·.2))}

/-- All states that the crew can reach within `limit` moves, and whether this list is complete. With groups in `equal` the list holds one state for all changes of
equal players. The map must treat these players alike: a list `who` or `still` holds all of a group or none of it. -/
def states (start : List (Nat × P)) (limit : Nat) (held : List F := []) (equal : List (List Nat) := []) : List (Party P F) × Bool := Id.run do
  let all := m.moves (start.map (·.1))
  let first := m.sorted equal (m.system start held).initial
  let mut seen : Std.HashSet (Party P F) := .ofList [first]
  let mut out := #[first]
  let mut layer := [first]
  for _ in [0:limit] do
    let mut next := []
    for s in layer do
      for a in all do
        if let some t := (m.step (start.map (·.1)) s a).map (m.sorted equal) then
          if !seen.contains t then
            seen := seen.insert t
            out := out.push t
            next := t :: next
    layer := next.reverse
    if layer.isEmpty then break
  return (out.toList,layer.isEmpty)

end Search

/-- A mistake in the declaration of a map for a crew. -/
inductive Issue (P F : Type) where
  | repeated (place : P)
  | unknown (place : P)
  | ungranted (fact : F)
  /-- The way needs no player, or more players than the crew or its `who` has. -/
  | badCount (way : Nat)
  deriving Repr, DecidableEq

/-- List the mistakes for these players. `carried` holds the facts at the start. -/
def issues (start : List (Nat × P)) (carried : List F := []) : List (Issue P F) :=
  let used := start.map (·.2) ++ m.ways.flatMap fun w => w.src :: w.dst :: w.helps.map (·.place)
  let asked := m.ways.flatMap fun w => w.needs ++ w.without
  (repeatedValues m.places).map .repeated ++ (used.eraseDups.filter (· ∉ m.places)).map .unknown ++
    (asked.eraseDups.filter fun f => f ∉ m.facts ∧ f ∉ carried).map .ungranted ++
    m.ways.zipIdx.filterMap fun (w,i) =>
      let able := start.countP fun (k,_) => w.who.isEmpty || w.who.contains k
      if w.together = 0 || able < w.together then some (.badCount i) else none

end Crew
end Gamelib.AreaMap
