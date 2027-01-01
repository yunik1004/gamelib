import Gamelib.World.Check.Seen

/-! Can the goal be reached, can somebody get stuck, and can somebody make goods without end? The search plays the real rules. It starts at a world, tries each choice of a list for some seconds, and
goes on from each new situation. Two worlds are the same situation if the caller's `key` gives them the same text, for example the room and the keys in the bag.

What is certain and what is only tested:
* A way to the goal is certain. `reach?` plays it again from the start, and `reach?_sound` proves that it ends at the goal.
* A way into a dead end is real, and the search saw no way out. It tried only the given choices, and only one world for each situation. So a person can still find a way out, and the finding needs
  a look. `trapped_sound` proves that no recorded way leads from a dead end to the goal.
* An empty list of dead ends is a test, because worlds with one key can differ. If the search stopped at `most` situations, `cut` is true, and situations at the edge count as open.
* A loop is real: the same situation came back with more goods in the world.

For a long way, such as a run through a level, give a `rank` and a `width`. Then the search goes on only from the best situations of each round and stops at the first goal. It forgets the others, so
`cut` is true, and only a found way says something. -/

namespace Gamelib.World.Check

/-- Something that a player can do for some seconds. `orders` gets the time since its begin and the world. So a choice can walk to a place first and then give something. -/
structure Choice where
  name : String
  seconds : Float
  orders : Float → World → Array Order

/-- The orders of one thing for each tick of a choice. -/
def Choice.hold (name : String) (seconds : Float) (orders : Array Order) : Choice := ⟨name,seconds,fun _ _ => orders⟩
/-- Orders for the first tick of a choice only. -/
def Choice.once (name : String) (seconds : Float) (orders : Array Order) : Choice := ⟨name,seconds,fun t _ => if t == 0 then orders else #[]⟩

/-- A search through the situations of a game. `goal` ends a way. `over` ends it too, for example a defeat, and does not count as stuck. `most` limits the number of situations. With a `width` above
zero, each round goes on only from so many situations, those with the smallest `rank`. -/
structure Search (σ : Type) where
  rules : Rule σ
  start : World
  choices : Array Choice
  key : World → String
  goal : World → Bool
  over : World → Bool := fun _ => false
  most : Nat := 300
  rank : World → Float := fun _ => 0
  width : Nat := 0

/-- One situation: the way to it, the situations that the choices give, and whether the search has tried all choices here. -/
structure Node where
  key : String
  way : List Nat
  next : Array Nat := #[]
  done : Bool := false
  goal : Bool := false
  over : Bool := false
  goods : List (String × Nat) := []
  time : Float := 0
  deriving Repr, Inhabited

/-- Goods that a loop makes: the way to the situation, the choices of the loop, the goods that came in addition and the seconds of one turn. -/
structure Loop where
  way : List String
  turn : List String
  gain : List (String × Nat)
  seconds : Float
  deriving Repr, BEq, Inhabited

/-- All situations that a search met. -/
structure Found where
  nodes : Array Node
  loops : List Loop := []
  /-- The search stopped at its limit, so some situations stayed open. -/
  cut : Bool := false
  deriving Repr, Inhabited

namespace Search
variable {σ : Type} (x : Search σ)

/-- Carry out one choice with the real rules. -/
def go (k : Nat) (s : World × σ) : World × σ := match x.choices[k]? with
  | none => s
  | some c => Id.run do
    let (w₀,m₀) := s
    let mut w := w₀
    let mut m := m₀
    for _ in [0:w₀.ticks c.seconds] do
      if x.goal w || x.over w then break
      (w,m) := stepWith x.rules (c.orders (w.time - w₀.time) w) w m
    return (w,m)

def first : World × σ := let w := ready x.start; (w,x.rules.start w)
/-- Play the choices with these numbers from the start. -/
def replay (way : List Nat) : World × σ := way.foldl (fun s k => x.go k s) x.first
def names (way : List Nat) : List String := way.map fun k => ((x.choices[k]?).map (·.name)).getD "?"

/-- What came in addition, if no good became less. Goods without a change stay out. -/
private def gain (before now : List (String × Nat)) : List (String × Nat) :=
  let of (l : List (String × Nat)) (g : String) : Nat := ((l.find? (·.1 == g)).map (·.2)).getD 0
  if before.any fun (g,n) => of now g < n then [] else now.filterMap fun (g,n) => let d := n - of before g; if d = 0 then none else some (g,d)

/-- Try all choices in all situations, the nearest ones first. Up to `tasks` workers share each round. -/
@[inline] def explore (tasks : Nat := 8) : Found := Id.run do
  let node (s : World × σ) (way : List Nat) : Node := {key := x.key s.1,way,goal := x.goal s.1,over := x.over s.1,goods := goodsOf s.1,time := s.1.time}
  let start := x.first
  let mut nodes := #[node start []]
  let mut at_ : Std.HashMap String Nat := .ofList [(x.key start.1,0)]
  let mut edge : List (Nat × (World × σ)) := [(0,start)]
  let mut loops := #[]
  let mut cut := false
  for _ in [0:x.most+1] do
    if edge.isEmpty then break
    let open_ := edge.filter fun (i,_) => let n := nodes.getD i default; !n.goal && !n.over
    if x.most ≤ nodes.size then
      cut := !open_.isEmpty
      break
    let jobs := open_.flatMap fun (i,s) => (List.range x.choices.size).map fun k => (i,k,s)
    let out := Lab.parallel jobs (fun (i,k,s) => let s := x.go k s; (i,k,(if x.width == 0 then 0 else x.rank s.1),s)) tasks
    edge := []
    let mut ranks := #[]
    for (i,k,rank,s) in out do
      let from_ := nodes.getD i default
      let n := node s (from_.way ++ [k])
      match at_.get? n.key with
      | some j =>
        let old := nodes.getD j default
        -- The same situation as before on this way, and the world holds more.
        if old.way.isPrefixOf n.way then
          let more := gain old.goods n.goods
          if !more.isEmpty then loops := loops.push ⟨x.names old.way,x.names (n.way.drop old.way.length),more,n.time - old.time⟩
        nodes := nodes.modify i fun m => {m with next := if m.next.contains j then m.next else m.next.push j}
      | none =>
        at_ := at_.insert n.key nodes.size
        nodes := nodes.modify i fun m => {m with next := m.next.push nodes.size}
        edge := (nodes.size,s) :: edge
        ranks := ranks.push rank
        nodes := nodes.push n
    for (i,_) in open_ do nodes := nodes.modify i fun m => {m with done := true}
    edge := edge.reverse
    if 0 < x.width then
      if edge.any fun (i,_) => (nodes.getD i default).goal then
        cut := true
        break
      if x.width < edge.length then
        let (ends,open_) := (edge.zip ranks.toList).partition fun ((i,_),_) => (nodes.getD i default).over
        let ranked := open_.toArray.qsort fun a b => a.2 < b.2 || a.2 == b.2 && a.1.1 < b.1.1
        if x.width < ranked.size then cut := true
        edge := (ends ++ ranked.toList.take x.width).map (·.1)
  return ⟨nodes,loops.toList,cut⟩

/-- The same search without the orders of one thing. -/
def still (who : Id) : Search σ := {x with choices := x.choices.map fun c => {c with orders := fun t w => (c.orders t w).filter (·.who != who)}}

/-- A way to the goal, as numbers of choices. It counts only if the same way from the start ends at the goal again. -/
def reach? (f : Found) : Option (List Nat) := ((f.nodes.find? (·.goal)).map (·.way)).filter fun way => x.goal (x.replay way).1

/-- The choices of `reach?` lead from the start to the goal with the real rules. -/
theorem reach?_sound {f : Found} {way : List Nat} (h : x.reach? f = some way) : x.goal (x.replay way).1 = true := (Option.filter_eq_some_iff.mp h).2
end Search

namespace Found
variable (f : Found)

def next (i : Nat) : Array Nat := ((f.nodes[i]?).map (·.next)).getD #[]
/-- The goal, the end of a game, and a situation in which the search did not try all choices. From here the search cannot say that somebody is stuck. -/
def free (i : Nat) : Bool := (f.nodes[i]?).all fun n => n.goal || n.over || !n.done

/-- The situations from which a recorded way leads to a free one. -/
private def saved : Array Bool := Id.run do
  let mut ok := (Array.range f.nodes.size).map f.free
  for _ in [0:f.nodes.size] do
    let mut new := false
    for i in [0:f.nodes.size] do
      if !ok.getD i true && (f.next i).any (ok.getD · true) then
        ok := ok.set! i true
        new := true
    if !new then break
  return ok

/-- No way leads out of `s`, and nothing in `s` is free. -/
def closed (s : Nat → Bool) : Bool := (List.range f.nodes.size).all fun i => !s i || !f.free i && (f.next i).all s

/-- The dead ends, as numbers of situations. The list is checked with `closed`, so a mistake of the search for it gives no answer. -/
def trapped : List Nat :=
  let ok := f.saved
  let l := (List.range f.nodes.size).filter fun i => !ok.getD i true
  if f.closed l.contains then l else []

/-- The recorded ways between situations. -/
inductive Way : Nat → Nat → Prop where
  | here (i : Nat) : Way i i
  | step {i j k : Nat} : j ∈ f.next i → Way j k → Way i k

theorem closed_way {s : Nat → Bool} (ok : f.closed s = true) (small : ∀ i, s i = true → i < f.nodes.size) {i j : Nat} (w : f.Way i j) (h : s i = true) :
    f.free j = false ∧ s j = true := by
  have all (i : Nat) (h : s i = true) : f.free i = false ∧ ∀ j ∈ f.next i, s j = true := by
    have := List.all_eq_true.mp ok i (List.mem_range.mpr (small i h))
    simp only [h,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Array.all_eq_true_iff_forall_mem] at this
    exact this
  induction w with
  | here i => exact ⟨(all i h).1,h⟩
  | step mem _ ih => exact ih ((all _ h).2 _ mem)

/-- No recorded way leads from a dead end to the goal, to an end or to a situation that the search left open. -/
theorem trapped_sound {i j : Nat} (h : i ∈ f.trapped) (w : f.Way i j) : f.free j = false := by
  unfold trapped at h
  dsimp only at h
  split at h
  · rename_i ok
    refine (f.closed_way ok (fun i hi => ?_) w (by simpa using h)).1
    have := List.contains_iff_mem.mp hi
    exact List.mem_range.mp (List.mem_filter.mp this).1
  · simp at h

/-- The problems of the situations: no way to the goal, dead ends, loops that make goods, and an end at the limit. `made` names the goods that a loop may make, such as those of a mine. -/
def faults {σ : Type} (x : Search σ) (made : List String := []) : List Fault :=
  let say (l : List Nat) : String := if l.isEmpty then "at the start" else s!"after {", ".intercalate (x.names l)}"
  (if (x.reach? f).isSome then [] else [⟨"search goal",if f.cut then s!"no way to the goal in {f.nodes.size} situations. The search stopped at its limit" else
    s!"no list of these choices reaches the goal. All {f.nodes.size} situations were tried"⟩]) ++
  (if f.cut && (x.reach? f).isSome then [⟨"search cut",s!"the search stopped at {f.nodes.size} situations, so it does not know the dead ends behind them"⟩] else []) ++
  -- Name the first situation of each dead end only.
  (let dead : List Node := f.trapped.filterMap fun i => f.nodes[i]?
   (dead.filter fun n => n.way.isEmpty || !dead.any (·.way == n.way.dropLast)).map fun n => ⟨s!"stuck {n.key}",s!"no way leads from '{n.key}' to the goal, {say n.way}"⟩) ++
  (f.loops.flatMap fun l => l.gain.filterMap fun (g,n) => if made.contains g then none else
    some ⟨s!"loop {g}",s!"the choices {", ".intercalate l.turn} lead to the same situation and make {n} of the good '{g}' each time"⟩).eraseDups

end Found
end Gamelib.World.Check
