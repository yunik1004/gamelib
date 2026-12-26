import Gamelib.Simulation.TileMatch.Fall

/-! Clear the hit cells and matches, make new powers and let the tiles fall, until no match is left. Without new tiles each cascade ends. -/

namespace Gamelib.TileMatch
namespace Engine
variable (e : @& Engine)

/-! ## Clearing -/

def power? (p : Nat) : Option Power := if kindOf p = 0 then none else e.rules.powers[kindOf p-1]?
/-- The tile with this power. A gray power takes the color away. -/
def charge (t p : Nat) : Nat := tile (if ((e.rules.powers[p-1]?).map (·.gray)).getD false then 0 else colorOf t) p
def area (ps : Array Nat) (i : Nat) (a : Area) (color : Option Nat := none) : List Nat := e.grid.area ps i a color

/-- New powers with their cells. The power appears on a cell that the player moved or drew last, on the crossing, or in the middle of the match. A held tile stays in its cell, so the power then takes another cell of the match.
If all tiles of the match are held, no power appears. -/
def births (ps : Array Nat) (ms : List Match) (moved : List Nat) (held : Nat → Bool := fun _ => false) : List (Nat × Nat) := Id.run do
  let give (i p : Nat) : Nat × Nat := (i,e.charge (ps.getD i 0) p)
  let place (m : Match) (first : List Nat := []) : Nat := ((first ++ moved.filter m.cells.contains ++ m.cells.drop (m.cells.length/2) ++ m.cells).find? (!held ·)).getD 0
  let mut rest := ms
  let mut out := []
  for (s,p) in e.rules.births do
    match s with
    | .line n row =>
      let (yes,no) := rest.partition fun m => m.row.isSome && n ≤ m.cells.length && row.all (some · == m.row)
      out := out ++ yes.map fun m => give (place m) p
      rest := no
    | .group n =>
      let (yes,no) := rest.partition fun m => m.row.isNone && n ≤ m.cells.length
      out := out ++ yes.map fun m => give (place m) p
      rest := no
    | .cross =>
      for a in rest do if a.row == some true && rest.contains a then
        for c in rest do if c.row == some false && rest.contains c && rest.contains a then
          if let some i := a.cells.find? c.cells.contains then
            out := out ++ [give (place ⟨a.cells ++ c.cells,none⟩ [i]) p]
            rest := rest.filter fun m => m != a && m != c
  return out

/-- All cells that these hits reach, because a hit power fires too. The second result lists the powers that fire. A held power does not fire. -/
def spread (b : Board) (start : List Nat) : Array Bool × List Nat := Id.run do
  let mut hit := Array.replicate b.piece.size false
  let mut fired := []
  let mut todo := start.toArray
  let mut k := 0
  -- Each cell fires at most once and adds at most all cells.
  for _ in [0:start.length+b.piece.size*b.piece.size] do
    let some i := todo[k]? | break
    k := k+1
    unless hit.getD i true do
      hit := hit.setIfInBounds i true
      if b.clamp.getD i 0 == 0 then
        if let some p := e.power? (b.piece.getD i 0) then
          fired := kindOf (b.piece.getD i 0) :: fired
          for j in e.area b.piece i p.area do
            unless hit.getD j true do todo := todo.push j
  return (hit,fired)

/-- Damage one cell. -/
def _root_.Gamelib.TileMatch.Board.hitCell (b : Board) (i : Nat) : Board :=
  if 0 < b.crate.getD i 0 then
    let c := {b with crate := b.crate.modify i (· - 1)}
    if c.crate.getD i 0 = 0 then c.add .crate else c
  else if 0 < b.clamp.getD i 0 then {b with clamp := b.clamp.modify i (· - 1)}
  else
    let c := if 0 < b.under.getD i 0 then {b with under := b.under.modify i (· - 1)}.add .under else b
    let p := c.piece.getD i 0
    if p = dropPiece ∨ p = 0 then c else
      let c := {c with piece := c.piece.setIfInBounds i 0}.add .tile
      if colorOf p = 0 then c else c.add (.color (colorOf p))

/-- All that a cascade can take away: tiles, and the hits that crates and clamps still need. -/
def _root_.Gamelib.TileMatch.Board.weight (b : Board) : Nat := b.piece.toList.countP (· != 0)+b.crate.toList.sum+b.clamp.toList.sum

/-- Damage all hit cells once. A crate or a clamp takes the hit for its cell. `near` holds the cells of matches, which also damage the crates next to them. -/
def strike (b : Board) (hit : Array Bool) (near : List Nat) : Board :=
  let struck := if e.rules.beside then ((near.flatMap fun i => e.grid.beside i).filter fun j => 0 < b.crate.getD j 0 && !hit.getD j false).eraseDups else []
  (struck ++ (e.grid.cells.toList.filter fun i => hit.getD i false || near.contains i)).foldl Board.hitCell b

/-- A step of a cascade: the tiles that disappeared and the longest way of a tile in cells. -/
structure _root_.Gamelib.TileMatch.Step where
  cleared : Nat
  far : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Hit cells, make the new powers of the matches and count what happened. Nothing falls yet. A step always takes away more than it adds: with rules that turn a match of one tile into a power, that power does not appear. -/
def burst (b : Board) (hits : List Nat) (ms : List Match) (moved : List Nat) : Board :=
  let near := ms.flatMap (·.cells)
  let new := e.births b.piece ms moved fun i => 0 < b.clamp.getD i 0
  let (hit,fired) := e.spread b (hits ++ near)
  let c := e.strike b hit near
  let new := if new.isEmpty then [] else new.take (b.weight-c.weight-1)
  {fired.foldl (fun b p => b.add (.fired p)) c with piece := new.foldl put c.piece}
where
  put (ps : Array Nat) (x : Nat × Nat) : Array Nat := if ps.getD x.1 1 = 0 then ps.setIfInBounds x.1 x.2 else ps

/-- All matches of the present board. -/
def found (b : Board) : List Match := e.grid.matches_ e.rules.find b.piece

structure _root_.Gamelib.TileMatch.Settled where
  board : Board
  steps : List Step
  /-- The cascade came to its end. -/
  calm : Bool
  deriving Repr, Inhabited

/-- Clear matches and let the tiles fall until no match is left, at most `fuel` times. -/
def settle (moved : List Nat) (b : Board) : Nat → Settled
  | 0 => ⟨b,[],(e.found b).isEmpty⟩
  | n+1 =>
    let ms := e.found b
    if ms.isEmpty then ⟨b,[],true⟩ else
      let c := e.burst b [] ms moved
      let (d,far) := e.fall c
      let r := settle [] d n
      {r with steps := ⟨c.count .tile-b.count .tile,far⟩ :: r.steps}

/-- A calm board has no match. -/
theorem settle_calm {moved : List Nat} {b : Board} {n : Nat} (h : (e.settle moved b n).calm = true) :
    e.found (e.settle moved b n).board = [] := by
  induction n generalizing b moved with
  | zero => simpa [settle] using h
  | succ n ih =>
    simp only [settle] at h ⊢
    split
    · rename_i none_; simpa using none_
    · rename_i some_
      simp only [some_] at h
      exact ih h

/-! ## The end of a cascade -/

private theorem sum_modify (l : List Nat) (i : Nat) : (l.modify i (· - 1)).sum ≤ l.sum ∧ (0 < l[i]?.getD 0 → (l.modify i (· - 1)).sum < l.sum) := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have := ih i
      simp only [List.modify_succ_cons,List.sum_cons,List.getElem?_cons_succ]
      omega

private theorem count_set (l : List Nat) (i : Nat) (x : Nat) :
    (l.set i 0).countP (· != 0) ≤ l.countP (· != 0) ∧ (l[i]?.getD 0 ≠ 0 → (l.set i 0).countP (· != 0) < l.countP (· != 0)) ∧ (l.set i x).countP (· != 0) ≤ l.countP (· != 0)+1 := by
  induction l generalizing i with
  | nil => simp
  | cons y l ih =>
    cases i with
    | zero => by_cases h : y = 0 <;> by_cases k : x = 0 <;> simp [h,k] <;> try omega
    | succ i =>
      have := ih i
      simp only [List.set_cons_succ,List.countP_cons,List.getElem?_cons_succ]
      omega

private theorem hitCell_less (b : Board) (i : Nat) :
    ((b.hitCell i).piece = b.piece ∧ (b.hitCell i).crate = b.crate ∧ (b.hitCell i).clamp = b.clamp ∧ colorOf (b.piece.getD i 0) = 0) ∨ (b.hitCell i).weight < b.weight := by
  have cr := sum_modify b.crate.toList i
  have cl := sum_modify b.clamp.toList i
  have pc := count_set b.piece.toList i 0
  have get (a : Array Nat) : a.toList[i]?.getD 0 = a.getD i 0 := by simp [Array.getD_eq_getD_getElem?]
  rw [get] at cr cl pc
  unfold Board.hitCell
  split
  · rename_i h
    right
    simp only
    split <;> simp only [Board.weight,Board.add,Array.toList_modify] <;> omega
  split
  · rename_i h
    right
    simp only [Board.weight,Array.toList_modify]
    omega
  simp only
  have same : (if 0 < b.under.getD i 0 then {b with under := b.under.modify i (· - 1)}.add .under else b).piece = b.piece ∧
      (if 0 < b.under.getD i 0 then {b with under := b.under.modify i (· - 1)}.add .under else b).crate = b.crate ∧
      (if 0 < b.under.getD i 0 then {b with under := b.under.modify i (· - 1)}.add .under else b).clamp = b.clamp := by split <;> simp [Board.add]
  generalize (if 0 < b.under.getD i 0 then {b with under := b.under.modify i (· - 1)}.add .under else b) = c at same ⊢
  obtain ⟨sp,sc,sl⟩ := same
  rw [sp]
  split
  · rename_i h
    left
    refine ⟨sp,sc,sl,?_⟩
    rcases h with h | h <;> rw [h] <;> decide
  · rename_i h
    right
    split <;> simp only [Board.weight,Board.add,Array.toList_setIfInBounds,sc,sl] <;> omega

private theorem hits_less (l : List Nat) (b : Board) :
    ((l.foldl Board.hitCell b).piece = b.piece ∧ (l.foldl Board.hitCell b).crate = b.crate ∧ (l.foldl Board.hitCell b).clamp = b.clamp ∧ ∀ i ∈ l, colorOf (b.piece.getD i 0) = 0) ∨
      (l.foldl Board.hitCell b).weight < b.weight := by
  induction l generalizing b with
  | nil => exact .inl ⟨rfl,rfl,rfl,by simp⟩
  | cons i l ih =>
    rw [List.foldl_cons]
    rcases hitCell_less b i with ⟨p,c,k,z⟩ | h <;> rcases ih (b.hitCell i) with ⟨p',c',k',z'⟩ | h'
    · refine .inl ⟨p'.trans p,c'.trans c,k'.trans k,fun j m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact z
      · rw [← p]; exact z' j m
    · have : (b.hitCell i).weight = b.weight := by simp only [Board.weight,p,c,k]
      exact .inr (by omega)
    · have : (l.foldl Board.hitCell (b.hitCell i)).weight = (b.hitCell i).weight := by simp only [Board.weight,p',c',k']
      exact .inr (by omega)
    · exact .inr (by omega)

private theorem put_weight (l : List (Nat × Nat)) (ps : Array Nat) : (l.foldl burst.put ps).toList.countP (· != 0) ≤ ps.toList.countP (· != 0)+l.length := by
  induction l generalizing ps with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons]
    refine Nat.le_trans (ih _) ?_
    have := (count_set ps.toList x.1 x.2).2.2
    unfold burst.put
    split <;> simp only [Array.toList_setIfInBounds,List.length_cons] <;> omega

/-- A step that clears a tile with a color on an open cell takes away more than it adds. -/
theorem burst_less {b : Board} {ms : List Match} {m : Match} {i : Nat} (mem : m ∈ ms) (here : i ∈ m.cells) (cell : i ∈ e.grid.cells) (color : colorOf (b.piece.getD i 0) ≠ 0)
    (hits moved : List Nat) : (e.burst b hits ms moved).weight < b.weight := by
  have less (hit : Array Bool) : (e.strike b hit (ms.flatMap (·.cells))).weight < b.weight := by
    refine (hits_less _ b).resolve_left fun h => color (h.2.2.2 i ?_)
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr cell,?_⟩)
    have : (ms.flatMap (·.cells)).contains i = true := List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨m,mem,here⟩)
    rw [this,Bool.or_true]
  have fire (l : List Nat) (c : Board) : (l.foldl (fun b p => b.add (.fired p)) c).crate = c.crate ∧ (l.foldl (fun b p => b.add (.fired p)) c).clamp = c.clamp := by
    induction l generalizing c with
    | nil => exact ⟨rfl,rfl⟩
    | cons x l ih => exact ih _
  unfold burst
  simp only
  generalize e.spread b _ = s
  have l := less s.1
  generalize e.strike b s.1 _ = c at l ⊢
  generalize e.births _ _ _ _ = new
  have f := fire s.2 c
  have w := put_weight (if new.isEmpty then [] else new.take (b.weight-c.weight-1)) c.piece
  have n : (if new.isEmpty then [] else new.take (b.weight-c.weight-1)).length ≤ b.weight-c.weight-1 := by
    split
    · exact Nat.zero_le _
    · exact List.length_take_le ..
  simp only [Board.weight,f.1,f.2] at l n w ⊢
  omega

/-- Without new tiles a fall adds nothing. -/
theorem fall_weight (still : e.rules.refill = false) (b : Board) : (e.fall b).1.weight ≤ b.weight := by
  have run (l : List Motion) (ps : Array Nat) (none_ : ∀ m ∈ l, ∀ i t, m ≠ .pour i t) : (l.foldl Motion.run ps).toList.countP (· != 0) ≤ ps.toList.countP (· != 0) := by
    induction l generalizing ps with
    | nil => exact Nat.le_refl _
    | cons m l ih =>
      rw [List.foldl_cons]
      refine Nat.le_trans (ih _ fun m h => none_ m (List.mem_cons_of_mem _ h)) ?_
      cases m with
      | go a b =>
        simp only [Motion.run]
        split
        · unfold Array.swapIfInBounds
          split
          · split
            · exact Nat.le_of_eq ((Array.perm_iff_toList_perm.mp (Array.swap_perm ..)).countP_eq _)
            · exact Nat.le_refl _
          · exact Nat.le_refl _
        · exact Nat.le_refl _
      | pour i t => exact absurd rfl (none_ _ List.mem_cons_self i t)
      | leave i =>
        simp only [Motion.run]
        split
        · rw [Array.toList_setIfInBounds]; exact (count_set _ i 0).1
        · exact Nat.le_refl _
  have w := run (e.way b) b.piece (by
    intro m h i t eq
    subst eq
    simp [way,still] at h)
  simp only [fall,Board.weight,Board.add]
  omega

/-- Each match has a tile with a color on an open cell. -/
theorem found_cell {b : Board} {m : Match} (h : m ∈ e.found b) : ∃ i ∈ m.cells, i ∈ e.grid.cells ∧ colorOf (b.piece.getD i 0) ≠ 0 := by
  unfold found Grid.matches_ at h
  split at h
  · cases h
  · obtain ⟨i,cell,h⟩ := List.mem_flatMap.mp h
    simp only at h
    split at h
    · cases h
    rename_i color
    obtain ⟨⟨d,row⟩,-,h⟩ := List.mem_filterMap.mp h
    simp only at h
    split at h
    · cases h
    split at h
    · cases h
      refine ⟨i,?_,Array.mem_toList_iff.mp cell,by simpa using color⟩
      simp only [Grid.line]
      rw [ite_eq_right color]
      simp
    · cases h
  · rename_i least _
    rw [List.mem_reverse,← Array.foldl_toList] at h
    have all (l : List Nat) (s : List Match × Array Bool) (sub : ∀ i ∈ l, i ∈ e.grid.cells) (ok : ∀ m ∈ s.1, ∃ i ∈ m.cells, i ∈ e.grid.cells ∧ colorOf (b.piece.getD i 0) ≠ 0) :
        ∀ m ∈ (l.foldl (fun (out,seen) i => if seen.getD i true || colorOf (b.piece.getD i 0) == 0 then (out,seen) else
          let l := e.grid.group b.piece i
          (if least ≤ l.length then ⟨i :: l.filter (· != i),none⟩ :: out else out,l.foldl (·.setIfInBounds · true) seen)) s).1,
          ∃ i ∈ m.cells, i ∈ e.grid.cells ∧ colorOf (b.piece.getD i 0) ≠ 0 := by
      induction l generalizing s with
      | nil => exact ok
      | cons i l ih =>
        rw [List.foldl_cons]
        apply ih _ fun j h => sub j (List.mem_cons_of_mem _ h)
        obtain ⟨out,seen⟩ := s
        simp only
        split
        · exact ok
        · rename_i free
          simp only [Bool.or_eq_true,beq_iff_eq,not_or] at free
          simp only
          split
          · intro m h
            rcases List.mem_cons.mp h with rfl | h
            · exact ⟨i,List.mem_cons_self,sub i List.mem_cons_self,free.2⟩
            · exact ok m h
          · exact ok
    exact all _ ([],_) (fun i h => Array.mem_toList_iff.mp h) (by simp) m h

/-- Without new tiles each cascade ends, for any level and any rules. The number of tiles and needed hits is enough fuel. -/
theorem settle_ends (still : e.rules.refill = false) {moved : List Nat} {b : Board} {n : Nat} (enough : b.weight ≤ n) : (e.settle moved b n).calm = true := by
  have step (b : Board) (some_ : e.found b ≠ []) (moved : List Nat) : (e.fall (e.burst b [] (e.found b) moved)).1.weight < b.weight := by
    obtain ⟨m,h⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨i,here,cell,color⟩ := e.found_cell h
    exact Nat.lt_of_le_of_lt (e.fall_weight still _) (e.burst_less h here cell color [] moved)
  induction n generalizing b moved with
  | zero =>
    simp only [settle,List.isEmpty_iff]
    apply Classical.byContradiction
    intro h
    have := step b h moved
    omega
  | succ n ih =>
    simp only [settle]
    split
    · rfl
    · rename_i h
      have := step b (by simpa using h) moved
      exact ih (by omega)

end Engine
end Gamelib.TileMatch
