import Gamelib.Space.Network

/-! Put parts on a grid of cells: machines and belts, furniture in a room, barns on a farm, houses in a town. Parts can turn, have ports that must join, need free cells in front of them and
lie in layers, such as a rug under a table. Find overlaps, parts outside of the room or on wrong ground, blocked doors, open ports, parts that nobody can reach, cells without cover, and a
layout that has room for a list of parts. The x axis points east and the y axis points south. -/

namespace Gamelib.Placement

abbrev Cell := Int × Int
/-- The next cell. The headings are 0 for east, 1 for south, 2 for west and 3 for north. -/
def ahead (c : Cell) (heading : Nat) : Cell :=
  match heading%4 with | 0 => (c.1+1,c.2) | 1 => (c.1,c.2+1) | 2 => (c.1-1,c.2) | _ => (c.1,c.2-1)
/-- A cell of a part after some quarter turns to the right around the cell (0,0). East becomes south. -/
def turned (c : Cell) (turn : Nat) : Cell := match turn%4 with | 0 => c | 1 => (-c.2,c.1) | 2 => (-c.1,-c.2) | _ => (c.2,-c.1)
/-- All cells of a rectangle, row by row. -/
def box (width height : Nat) (corner : Cell := (0,0)) : List Cell :=
  (List.range height).flatMap fun (y : Nat) => (List.range width).map fun (x : Nat) => (corner.1+x,corner.2+y)
/-- The cell lies in a rectangle. -/
def within (width height : Nat) (corner : Cell) (c : Cell) : Bool := corner.1 ≤ c.1 && c.1 < corner.1+width && corner.2 ≤ c.2 && c.2 < corner.2+height
/-- The steps from one cell to another one, straight along both axes. -/
def steps (a b : Cell) : Nat := (a.1-b.1).natAbs+(a.2-b.2).natAbs
/-- The greater one of the two distances. All cells within `n` form a square. -/
def square (a b : Cell) : Nat := max (a.1-b.1).natAbs (a.2-b.2).natAbs
/-- The cells of a line through corners with the heading of each cell. The last corner gets the heading `last`. Use it for a belt, a pipe or a fence that a player drags. A slanted pair of corners goes east or west first. -/
def trail (corners : List Cell) (last : Nat) : List (Cell × Nat) :=
  ((corners.zip corners.tail).flatMap fun (a,b) =>
    ((List.range (b.1-a.1).natAbs).map fun (i : Nat) => ((a.1+(b.1-a.1).sign*i,a.2),if a.1 < b.1 then 0 else 2)) ++
    (List.range (b.2-a.2).natAbs).map fun (i : Nat) => ((b.1,a.2+(b.2-a.2).sign*i),if a.2 < b.2 then 1 else 3)) ++ corners.getLast?.toList.map (·,last)

/-- An opening of a part: a pipe end, a plug or the side of a belt. `cell` lies in the part, and `side` is the heading out of the part. `gives` marks an output. -/
structure Port (P : Type) where
  name : P
  cell : Cell := (0,0)
  side : Nat := 0
  gives : Bool := true
  deriving Repr, DecidableEq
instance {P : Type} [Inhabited P] : Inhabited (Port P) := ⟨{name := default}⟩

/-- The shape of a kind of part before it turns. `clear` lists cells outside of the part that must stay free, such as the place in front of an oven. Two parts can share a clear cell.
Only parts in one layer can overlap. Give a rug its own layer. A part with `solid := false` does not stop a walker. -/
structure Form (P : Type) where
  cells : List Cell
  clear : List Cell := []
  ports : List (Port P) := []
  layer : Nat := 0
  solid : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- One part at a cell with a number of quarter turns. -/
structure Piece (K : Type) where
  kind : K
  at_ : Cell
  turn : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The rules of a place. `inside` tells which cells belong to the room. `stands` tells whether a kind can stand on a cell, for example a digger only on ore. `joins a b` tells whether the output
`a` can feed the input `b`. `open_ a` allows the port `a` to stay without a partner. -/
structure Rules (K P : Type) where
  form : K → Form P
  inside : Cell → Bool
  stands : K → Cell → Bool := fun _ _ => true
  joins : P → P → Bool := fun _ _ => true
  open_ : Port P → Bool := fun _ => true

inductive Fault where
  /-- Two parts, by their position in the list, share a cell. -/
  | overlap (a b : Nat) (cell : Cell)
  | outside (part : Nat) (cell : Cell)
  /-- The part cannot stand on the ground of this cell. -/
  | ground (part : Nat) (cell : Cell)
  /-- The part `by_` covers a cell that `part` needs free, or the cell lies outside of the room. -/
  | blocked (part : Nat) (by_ : Option Nat) (cell : Cell)
  /-- A port has no partner behind its side. -/
  | loose (part : Nat) (cell : Cell) (side : Nat)
  deriving Repr, DecidableEq

namespace Rules
variable {K P : Type} (r : Rules K P)

def place (p : Piece K) (c : Cell) : Cell := let t := turned c p.turn; (p.at_.1+t.1,p.at_.2+t.2)
/-- The cells of a part in the room. -/
def cells (p : Piece K) : List Cell := (r.form p.kind).cells.map (place p)
/-- The ports of a part in the room. -/
def ports (p : Piece K) : List (Port P) := (r.form p.kind).ports.map fun q => {q with cell := place p q.cell,side := (q.side+p.turn)%4}
/-- Two ports lie side by side, face each other, and the output can feed the input. -/
def meet (a b : Port P) : Bool := a.gives != b.gives && ahead a.cell a.side == b.cell && (a.side+2)%4 == b.side%4 && if a.gives then r.joins a.name b.name else r.joins b.name a.name
def layer (p : Piece K) : Nat := (r.form p.kind).layer
/-- Cells that two parts in one layer share. -/
def shared (a b : Piece K) : List Cell := if r.layer a == r.layer b then (r.cells a).filter (r.cells b).contains else []

/-- The faults of one part against a list of numbered parts. -/
def faultsOf (l : List (Piece K × Nat)) (p : Piece K) (i : Nat) : List Fault :=
  ((l.filter fun q => i < q.2).flatMap fun (q,j) => (r.shared p q).map (.overlap i j)) ++
  ((r.cells p).filter (!r.inside ·)).map (.outside i) ++ ((r.cells p).filter (!r.stands p.kind ·)).map (.ground i) ++
  ((r.form p.kind).clear.map (place p)).flatMap (fun c => (if r.inside c then [] else [.blocked i none c]) ++
    (l.filter fun q => (r.form q.1.kind).solid && (r.cells q.1).contains c).map fun q => .blocked i (some q.2) c) ++
  ((r.ports p).filter fun a => !r.open_ a && !l.any fun q => (r.ports q.1).any (r.meet a)).map fun a => .loose i a.cell a.side
/-- All faults of a layout. A cell that is outside and shared gives both faults. -/
def faults (l : List (Piece K)) : List Fault := l.zipIdx.flatMap fun (p,i) => r.faultsOf l.zipIdx p i

private theorem clean {l : List (Piece K)} (h : r.faults l = []) {i : Nat} {p : Piece K} (hp : l[i]? = some p) : r.faultsOf l.zipIdx p i = [] :=
  List.flatMap_eq_nil_iff.mp h (p,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hp)

/-- Without a fault, no two parts in one layer share a cell. -/
theorem faults_apart {l : List (Piece K)} (h : r.faults l = []) {i j : Nat} {p q : Piece K} (hp : l[i]? = some p) (hq : l[j]? = some q) (lt : i < j)
    (same : r.layer p = r.layer q) {c : Cell} (hc : c ∈ r.cells p) : c ∉ r.cells q := by
  have f := r.clean h hp
  simp only [faultsOf,List.append_eq_nil_iff,List.flatMap_eq_nil_iff,List.map_eq_nil_iff] at f
  have none_ := f.1.1.1.1 (q,j) (by simp [List.mk_mem_zipIdx_iff_getElem?,hq,lt])
  simp only [shared,same,beq_self_eq_true,ite_true,List.filter_eq_nil_iff,List.contains_iff_mem] at none_
  exact none_ c hc

/-- Without a fault, each part lies in the room and on ground where it can stand. -/
theorem faults_inside {l : List (Piece K)} (h : r.faults l = []) {p : Piece K} (hp : p ∈ l) {c : Cell} (hc : c ∈ r.cells p) :
    r.inside c = true ∧ r.stands p.kind c = true := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hp
  have f := r.clean h hi
  simp only [faultsOf,List.append_eq_nil_iff,List.map_eq_nil_iff,List.filter_eq_nil_iff] at f
  exact ⟨by simpa using f.1.1.1.2 c hc,by simpa using f.1.1.2 c hc⟩

/-- Without a fault, each port that must join has a partner. -/
theorem faults_joined {l : List (Piece K)} (h : r.faults l = []) {p : Piece K} (hp : p ∈ l) {a : Port P} (ha : a ∈ r.ports p) (must : r.open_ a = false) :
    ∃ q ∈ l, ∃ b ∈ r.ports q, r.meet a b = true := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hp
  have f := r.clean h hi
  simp only [faultsOf,List.append_eq_nil_iff,List.map_eq_nil_iff,List.filter_eq_nil_iff] at f
  have any_ := f.2 a ha
  simp only [must,Bool.not_false,Bool.true_and,Bool.not_eq_true,Bool.not_eq_false',List.any_eq_true] at any_
  obtain ⟨⟨q,j⟩,mem,b,hb,ok⟩ := any_
  exact ⟨q,List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mem),b,hb,ok⟩

/-! ## Free ways and cover -/

/-- Cells on which a walker can stand. -/
def free (l : List (Piece K)) (c : Cell) : Bool := r.inside c && !l.any fun p => (r.form p.kind).solid && (r.cells p).contains c
/-- The ways of a walker who needs one cell and goes in four directions. -/
def walk (l : List (Piece K)) : Network Cell := ⟨fun c => ((List.range 4).map (ahead c)).filter (r.free l)⟩
/-- The targets that a walker from `door` cannot step on within `limit` steps. With the number of cells in the room as the limit, `Network.mem_unreachable` makes this answer exact. -/
def cutOff (l : List (Piece K)) (door : Cell) (targets : List Cell) (limit : Nat := 400) : List Cell := (r.walk l).unreachableIndexed door targets limit
/-- The positions of the parts that a walker from `door` cannot stand next to. If a part has clear cells, the walker must reach one of these cells. Parts in `skip` are only for looks. -/
def unreached (l : List (Piece K)) (door : Cell) (skip : K → Bool := fun _ => false) (limit : Nat := 400) : List Nat :=
  let near (p : Piece K) : List Cell := let c := (r.form p.kind).clear.map (place p); if c.isEmpty then (r.cells p).flatMap fun c => (List.range 4).map (ahead c) else c
  let far := r.cutOff l door ((l.flatMap near).filter (r.free l)).eraseDups limit
  (l.zipIdx.filter fun (p,_) => !skip p.kind && (near p).all fun c => !r.free l c || far.contains c).map (·.2)

end Rules

/-- Targets without a source within `reach` cells: machines without a pole, fields without a sprinkler, houses without a well. Use `steps` for a diamond and `square` for a square. -/
def uncovered (targets sources : List Cell) (reach : Nat) (far : Cell → Cell → Nat := square) : List Cell := targets.filter fun t => !sources.any fun s => far t s ≤ reach
theorem uncovered_nil {targets sources : List Cell} {reach : Nat} {far : Cell → Cell → Nat} (h : uncovered targets sources reach far = []) {t : Cell} (ht : t ∈ targets) :
    ∃ s ∈ sources, far t s ≤ reach := by
  have := List.filter_eq_nil_iff.mp h t ht
  simpa using this
/-- The cells of `all` that no chain of steps of at most `reach` cells joins to the first one: poles, lamps or stations without a line. -/
def unlinked (all : List Cell) (reach : Nat) (far : Cell → Cell → Nat := square) : List Cell := match all with
  | [] => []
  | a :: _ => (⟨fun c => all.filter fun d => far c d ≤ reach⟩ : Network Cell).unreachable a all all.length

/-! ## Room for all parts -/

namespace Rules
variable {K P : Type} (r : Rules K P)

/-- The positions of the parts without supply: no cell of the part lies within `reach` of a source that is linked to the first source. Two sources link within `wire` cells. Use it for power poles, wells or lamps. `needs` picks the parts that need supply. -/
def unserved (l : List (Piece K)) (sources : List Cell) (reach wire : Nat) (needs : K → Bool := fun _ => true) (far : Cell → Cell → Nat := square) : List Nat :=
  let live := let off := unlinked sources wire far; sources.filter (!off.contains ·)
  (l.zipIdx.filter fun (p,_) => needs p.kind && !(r.cells p).any fun c => live.any fun s => far c s ≤ reach).map (·.2)

/-- Faults that a further part cannot repair. An open port can still get a partner. -/
def Lasting : Fault → Bool | .loose .. => false | _ => true
private def fill (ok : List (Piece K) → Bool) (spots : List Cell) (turns : List Nat) : List K → List (Piece K) → Nat → Option (List (Piece K)) × Nat
  | _, _, 0 => (none,0)
  | [], l, fuel => (if (r.faults l).isEmpty && ok l then some l else none,fuel)
  | k :: rest, l, fuel+1 => Id.run do
    let mut left := fuel
    for t in turns do for c in spots do
      if left != 0 then
        let next := l ++ [⟨k,c,t⟩]
        -- Cheap tests first. The full test follows only for a part that fits.
        if (r.cells ⟨k,c,t⟩).all (fun x => r.inside x && r.stands k x) && !l.any (fun q => !(r.shared ⟨k,c,t⟩ q).isEmpty) then
          if !(r.faults next).any Lasting then
            let (found,n) := fill ok spots turns rest next left
            left := n
            if found.isSome then return (found,n)
          else left := left-1
    return (none,left)
/-- Search for a place for each part of a list, next to the parts in `fixed`. The search tries the spots in their order and gives up after `tries` tested places. The answer has no fault. `none` proves
nothing: the search can end too early. Put the largest parts first, and shuffle the spots for other answers. `ok` can ask for more, such as a free way. -/
def arrange? (parts : List K) (spots : List Cell) (fixed : List (Piece K) := []) (turns : List Nat := [0]) (tries : Nat := 20000) (ok : List (Piece K) → Bool := fun _ => true) :
    Option (List (Piece K)) := ((r.fill ok spots turns parts fixed tries).1).filter fun l => (r.faults l).isEmpty && ok l
/-- A found layout has no fault and passes the extra test. -/
theorem arrange?_sound {parts : List K} {spots : List Cell} {fixed l : List (Piece K)} {turns : List Nat} {tries : Nat} {ok : List (Piece K) → Bool}
    (h : r.arrange? parts spots fixed turns tries ok = some l) : r.faults l = [] ∧ ok l = true := by
  simp only [arrange?,Option.filter_eq_some_iff,Bool.and_eq_true,List.isEmpty_iff] at h
  exact h.2
end Rules

/-! ## Ways for belts, pipes and roads -/

/-- The cells follow each other along their headings, all of them are free, and the ends are right. -/
def leads (free : Cell → Bool) (src dst : Cell) (last : Nat) (l : List (Cell × Nat)) : Bool :=
  (l.head?.map (·.1)) == some src && l.getLast? == some (dst,last) && l.all (fun x => free x.1) && (l.zip l.tail).all fun (a,b) => ahead a.1 a.2 == b.1
/-- A shortest way over free cells, with the heading of each cell and `last` for the last one. The search looks at up to `limit` cells. `none` can also mean that the limit is too low. -/
def route? (free : Cell → Bool) (src dst : Cell) (last : Nat := 0) (limit : Nat := 2000) : Option (List (Cell × Nat)) := Id.run do
  if !free src then return none
  let mut queue := #[src]; let mut came : Std.HashMap Cell Nat := {(src,4)}
  for i in [:limit] do
    let some c := queue[i]? | break
    if c == dst then break
    for h in [0,1,2,3] do
      let d := ahead c h
      if free d && !came.contains d then queue := queue.push d; came := came.insert d h
  let mut c := dst; let mut l := [(dst,last)]
  for _ in [:queue.size] do
    if let some h := came[c]? then
      if h < 4 then c := ahead c (h+2); l := (c,h) :: l
  return some l |>.filter (leads free src dst last)
theorem route?_sound {free : Cell → Bool} {src dst : Cell} {last limit : Nat} {l : List (Cell × Nat)} (h : route? free src dst last limit = some l) : leads free src dst last l = true := by
  unfold route? at h
  simp only [Id.run] at h
  split at h
  · cases h
  · exact (Option.filter_eq_some_iff.mp h).2

/-- How many parts of each kind a layout has, for a price or a comparison. -/
def count {K : Type} [BEq K] (l : List (Piece K)) (kind : K) : Nat := l.countP (·.kind == kind)
end Gamelib.Placement
