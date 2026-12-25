import Gamelib.Verification.Balance.Lab

/-! A branching map that the player climbs floor by floor, as in many games with runs. Find dead ends and crossed paths, bound what every
route meets, count the real choices and draw maps from rules. -/

namespace Gamelib

/-- One place of a floor. `next` holds the positions on the floor above, counted from the left. -/
structure Climb.Node (R : Type) where
  room : R
  next : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- The floors from the bottom to the top. A route starts at any place of the first floor and ends on the last floor. -/
structure Climb (R : Type) where
  floors : List (Array (Climb.Node R))
  deriving Repr, DecidableEq, Inhabited

namespace Climb
variable {R S : Type}

/-! ## Structure -/

inductive Issue where
  | empty
  /-- A floor without a place. -/
  | bare (floor : Nat)
  /-- A link to a place that the next floor does not have. -/
  | missing (floor place target : Nat)
  /-- A place below the last floor without a way up. -/
  | deadEnd (floor place : Nat)
  /-- A place that no link reaches. -/
  | lonely (floor place : Nat)
  /-- Two links cross between this floor and the next one, so a player can misread the map. -/
  | crossed (floor left right : Nat)
  | repeated (floor place : Nat)
  deriving Repr, DecidableEq

private def pairIssues (floor : Nat) (low high : Array (Node R)) : List Issue :=
  let rows := low.toList.zipIdx
  (rows.flatMap fun (n,i) =>
    (if n.next.isEmpty then [.deadEnd floor i] else []) ++
    (if n.next.eraseDups.length < n.next.length then [.repeated floor i] else []) ++
    ((n.next.filter (high.size ≤ ·)).map (.missing floor i ·))) ++
  ((List.range high.size).filter fun j => !low.any (·.next.contains j)).map (.lonely (floor+1) ·) ++
  rows.flatMap fun (n,i) => (rows.filter fun (m,j) => i < j && n.next.any fun a => m.next.any (· < a)).map fun (_,j) => .crossed floor i j

/-- All faults of the structure. The numbers of floors and places start at zero. -/
def issues (m : Climb R) : List Issue :=
  if m.floors.isEmpty then [.empty] else
  (m.floors.zipIdx.flatMap fun (f,i) => if f.isEmpty then [.bare i] else []) ++
  ((m.floors.zip (m.floors.drop 1)).zipIdx.flatMap fun ((low,high),i) => pairIssues i low high) ++
  ((m.floors.getLast?).elim [] fun f => f.toList.zipIdx.flatMap fun (n,j) => n.next.map (.missing (m.floors.length-1) j ·))

/-! ## All routes -/

/-- The rooms of each route from place `j` of the first of these floors to the last floor. -/
def routesFrom : List (Array (Node R)) → Nat → List (List R)
  | [],_ => []
  | [f],j => (f[j]?).toList.map fun n => [n.room]
  | f :: g :: rest,j => (f[j]?).toList.flatMap fun n => n.next.flatMap fun k => (routesFrom (g :: rest) k).map (n.room :: ·)

/-- Every route. Their number grows fast with the floors, so use `span` and `count` for a large map. -/
def routes (m : Climb R) : List (List R) := (List.range ((m.floors.head?).elim 0 (·.size))).flatMap (routesFrom m.floors)

/-- The least and the greatest of some bounds. -/
def join : List (Int × Int) → Option (Int × Int)
  | [] => none
  | a :: l => some (l.foldl (fun s b => (min s.1 b.1,max s.2 b.2)) a)

/-- For each place of the first of these floors: the least and the greatest sum of weights on a route from there. A place without a route has no bounds. -/
def table (weight : R → Int) : List (Array (Node R)) → List (Option (Int × Int))
  | [] => []
  | [f] => f.toList.map fun n => some (weight n.room,weight n.room)
  | f :: g :: rest =>
    let up := table weight (g :: rest)
    f.toList.map fun n => (join (n.next.filterMap fun k => (up[k]?).join)).map fun s => (weight n.room + s.1,weight n.room + s.2)

/-- The least and the greatest sum of weights over all routes. Give a room the weight one and all others zero to count this room. The work grows with
the number of links and not with the number of routes. -/
def span (m : Climb R) (weight : R → Int) : Option (Int × Int) := join ((table weight m.floors).filterMap id)

private theorem join_bounds {l : List (Int × Int)} {a : Int × Int} (h : a ∈ l) : ∃ s, join l = some s ∧ s.1 ≤ a.1 ∧ a.2 ≤ s.2 := by
  cases l with
  | nil => cases h
  | cons x l =>
    refine ⟨_,rfl,?_⟩
    have keep : ∀ (l : List (Int × Int)) (s : Int × Int),
        (l.foldl (fun s b => (min s.1 b.1,max s.2 b.2)) s).1 ≤ s.1 ∧ s.2 ≤ (l.foldl (fun s b => (min s.1 b.1,max s.2 b.2)) s).2 := by
      intro l
      induction l with
      | nil => intro s; exact ⟨Int.le_refl _,Int.le_refl _⟩
      | cons b l ih => intro s; have := ih (min s.1 b.1,max s.2 b.2); simp only [List.foldl_cons]; omega
    rcases List.mem_cons.mp h with rfl | h
    · exact keep l a
    · induction l generalizing x with
      | nil => cases h
      | cons b l ih =>
        rcases List.mem_cons.mp h with rfl | h
        · have := keep l (min x.1 a.1,max x.2 a.2); simp only [List.foldl_cons]; omega
        · exact ih _ (List.mem_cons_of_mem _ h) h

theorem table_bounds (weight : R → Int) {floors : List (Array (Node R))} {j : Nat} {route : List R} (h : route ∈ routesFrom floors j) :
    ∃ s, (table weight floors)[j]? = some (some s) ∧ s.1 ≤ (route.map weight).sum ∧ (route.map weight).sum ≤ s.2 := by
  induction floors generalizing j route with
  | nil => cases h
  | cons f rest ih =>
    cases rest with
    | nil =>
      simp only [routesFrom,List.mem_map,Option.mem_toList] at h
      obtain ⟨n,hit,rfl⟩ := h
      exact ⟨(weight n.room,weight n.room),by simp [table,hit],by simp,by simp⟩
    | cons g rest =>
      simp only [routesFrom,List.mem_flatMap,List.mem_map,Option.mem_toList] at h
      obtain ⟨n,hit,k,hk,tail,mem,rfl⟩ := h
      obtain ⟨s,row,low,high⟩ := ih mem
      have here : s ∈ n.next.filterMap fun k => ((table weight (g :: rest))[k]?).join :=
        List.mem_filterMap.mpr ⟨k,hk,by simp [row]⟩
      obtain ⟨t,eq,a,b⟩ := join_bounds here
      refine ⟨(weight n.room + t.1,weight n.room + t.2),?_,?_,?_⟩
      · simp only [table,List.getElem?_map,Array.getElem?_toList,hit,Option.map_some,eq]
      · simp only [List.map_cons,List.sum_cons]; omega
      · simp only [List.map_cons,List.sum_cons]; omega

/-- The span bounds every route of the map, not only a sample of routes. -/
theorem span_bounds {m : Climb R} {weight : R → Int} {route : List R} (h : route ∈ m.routes) :
    ∃ s, m.span weight = some s ∧ s.1 ≤ (route.map weight).sum ∧ (route.map weight).sum ≤ s.2 := by
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨s,row,low,high⟩ := table_bounds weight mem
  have here : s ∈ (table weight m.floors).filterMap id := List.mem_filterMap.mpr ⟨some s,List.mem_of_getElem? row,rfl⟩
  obtain ⟨t,eq,a,b⟩ := join_bounds here
  exact ⟨t,eq,by omega,by omega⟩

/-- The least and the greatest number of rooms that satisfy `p` on a route. -/
def often (m : Climb R) (p : R → Bool) : Option (Int × Int) := m.span fun r => if p r then 1 else 0

/-- The number of routes. -/
def count (m : Climb R) : Nat :=
  let rec go : List (Array (Node R)) → List Nat
    | [] => []
    | [f] => f.toList.map fun _ => 1
    | f :: g :: rest => let up := go (g :: rest); f.toList.map fun n => (n.next.map fun k => up.getD k 0).sum
  (go m.floors).sum

/-- Write next to each room how many different rooms the player can choose from after it. A link to a missing place does not count. -/
def withChoices [BEq R] (m : Climb R) : Climb (R × Nat) :=
  ⟨(m.floors.zipIdx).map fun (f,i) => f.map fun n =>
    {n with room := (n.room,((n.next.filterMap fun k => ((m.floors[i+1]?).bind (·[k]?)).map (·.room)).eraseDups).length)}⟩

/-- The least and the greatest number of places on a route where two different rooms come next. A fork into equal rooms is no real choice. -/
def choices [BEq R] (m : Climb R) : Option (Int × Int) := m.withChoices.often (2 ≤ ·.2)

/-- The place with the best route for these weights among `open_`, for the rest of a map. The first one wins a tie. -/
def lead (weight : R → Int) (floors : List (Array (Node R))) (open_ : List Nat) : Option Nat :=
  let rows := table weight floors
  let good := open_.filterMap fun k => ((rows[k]?).join).map fun s => (k,s.2)
  (good.foldl (fun best x => match best with | some (b : Nat × Int) => if b.2 < x.2 then some x else best | none => some x) none).map (·.1)

/-- The rooms on the best route for fixed weights. -/
def follow (m : Climb R) (weight : R → Int) : List R := Id.run do
  let mut open_ := List.range ((m.floors.head?).elim 0 (·.size))
  let mut rest := m.floors
  let mut out := #[]
  for f in m.floors do
    let some k := lead weight rest open_ | return out.toList
    let some n := f[k]? | return out.toList
    out := out.push n.room
    open_ := n.next
    rest := rest.drop 1
  return out.toList

/-! ## Maps from rules -/

/-- Rules for a map. `paths` walkers climb over `width` columns and move at most one column aside, so links never cross. Each used place gets a room.
The last floor has one place with the room `top`. -/
structure Spec (R : Type) where
  /-- The number of floors with the last one. -/
  floors : Nat
  width : Nat
  paths : Nat
  top : R
  /-- The room for a place where no other room fits. -/
  base : R
  /-- Rooms with their weights. -/
  rooms : List (R × Nat)
  /-- Floors where every place has the same room. -/
  fixed : List (Nat × R) := []
  /-- The first floor of a room. Other rooms can come from the start. -/
  after : List (R × Nat) := []
  /-- Rooms that never follow themselves. -/
  apart : List R := []
  deriving Repr, DecidableEq, Inhabited

namespace Spec
variable [BEq R]

private def pick (rooms : List (R × Nat)) (base : R) (d : Lab.Dice) : R × Lab.Dice :=
  let sum := (rooms.map (·.2)).sum
  if sum = 0 then (base,d) else
  let (n,d) := d.roll sum
  let rec go (n : Nat) : List (R × Nat) → R
    | [] => base
    | (r,w) :: l => if n < w then r else go (n-w) l
  (go n rooms,d)

/-- Draw one map. Rooms after the same place differ if the rules leave another room. `apart` also holds next to a fixed floor above and below,
but a fixed floor itself always gets its room. -/
def draw (s : Spec R) (dice : Lab.Dice) : Climb R × Lab.Dice := Id.run do
  let height := s.floors - 1
  let mut d := dice
  -- Links between the columns of one floor and the next.
  let mut links : Array (List (Nat × Nat)) := .replicate (height-1) []
  let mut starts : List Nat := []
  for p in [0:s.paths] do
    let (c,d') := d.roll s.width
    -- The first two walkers start apart, so the player always has a first choice.
    let c := if p = 1 && starts.contains c then (c+1)%(max 1 s.width) else c
    d := d'
    starts := c :: starts
    let mut a := c
    for i in [0:height-1] do
      let old := links.getD i []
      let can := ([a-1,a,a+1].eraseDups.filter (· < s.width)).filter fun b =>
        !old.any fun (x,y) => (x < a && b < y) || (a < x && y < b)
      let (k,d') := d.roll can.length
      d := d'
      let b := can.getD k a
      unless old.contains (a,b) do links := links.set! i ((a,b) :: old)
      a := b
  let columns (i : Nat) : List Nat := (List.range s.width).filter fun c =>
    if i = 0 then starts.contains c else (links.getD (i-1) []).any (·.2 == c)
  let mut rooms : Array (List (Nat × R)) := #[]
  for i in [0:height] do
    let mut row : List (Nat × R) := []
    for c in columns i do
      if let some (_,r) := s.fixed.find? (·.1 == i) then
        row := row ++ [(c,r)]
        continue
      let parents := if i = 0 then [] else ((links.getD (i-1) []).filter (·.2 == c)).map (·.1)
      let below := (rooms.getD (i-1) []).filterMap fun (x,r) => if i != 0 && parents.contains x then some r else none
      let above := (s.fixed.lookup (i+1)).toList ++ (if i+1 = height then [s.top] else [])
      let siblings := row.filterMap fun (x,r) =>
        if i != 0 && (links.getD (i-1) []).any fun (a,b) => b == x && parents.contains a then some r else none
      let fits := s.rooms.filter fun (r,_) =>
        ((s.after.lookup r).getD 0 ≤ i) && !(s.apart.contains r && (below.contains r || above.contains r))
      let fresh := fits.filter fun (r,_) => !siblings.contains r
      let (r,d') := pick (if fresh.isEmpty then fits else fresh) s.base d
      d := d'
      row := row ++ [(c,r)]
    rooms := rooms.push row
  let floors := (List.range height).map fun i =>
    ((rooms.getD i []).map fun (c,r) =>
      let up := columns (i+1)
      ({room := r,next := if i+1 = height then [0] else
        (List.range up.length).filter fun k => (links.getD i []).contains (c,up.getD k 0)} : Node R)).toArray
  return (⟨floors ++ [#[{room := s.top}]]⟩,d)

/-- Draw up to `tries` maps and take the first one that passes `ok`, such as a limit on `Climb.often`. The answer is `none` if every map fails. Do not hide
such a failure, because the rules and the limits then contradict each other too often. -/
def drawWith (s : Spec R) (ok : Climb R → Bool) (tries : Nat) (dice : Lab.Dice) : Option (Climb R) × Lab.Dice := Id.run do
  let mut d := dice
  for _ in [0:tries] do
    let (m,d') := s.draw d
    d := d'
    if ok m then return (some m,d)
  return (none,d)

end Spec
end Climb
end Gamelib
