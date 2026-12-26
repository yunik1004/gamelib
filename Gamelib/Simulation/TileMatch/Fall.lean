import Gamelib.Simulation.TileMatch.Basic

/-! Let the tiles of a board fall. The result lists each motion, so that a picture can show it. A theorem counts each kind of tile before and after the fall. -/

namespace Gamelib.TileMatch
open Lab

/-- One motion of a fall. The list of motions tells an animation which tile goes where. -/
inductive Motion where
  /-- A tile moves into an empty cell. -/
  | go (src dst : Nat)
  /-- A new tile comes into an empty cell. -/
  | pour (cell tile : Nat)
  /-- A drop piece leaves the board. -/
  | leave (cell : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Motion
/-- Do the motion. A motion into a full cell does nothing. -/
def run (ps : Array Nat) : Motion → Array Nat
  | .go a b => if ps.getD b 1 = 0 then ps.swapIfInBounds a b else ps
  | .pour i t => if ps.getD i 1 = 0 then ps.setIfInBounds i t else ps
  | .leave i => if ps.getD i 0 = dropPiece then ps.setIfInBounds i 0 else ps

/-- Tiles of one kind that this motion adds, and tiles that it takes away. -/
def adds (ps : Array Nat) (t : Nat) : Motion → Nat
  | .pour i u => if ps.getD i 1 = 0 ∧ u = t then 1 else 0
  | _ => 0
def takes (ps : Array Nat) (t : Nat) : Motion → Nat
  | .leave i => if ps.getD i 0 = dropPiece ∧ t = dropPiece then 1 else 0
  | _ => 0

private theorem count_swap (ps : Array Nat) (a b t : Nat) : (ps.swapIfInBounds a b).count t = ps.count t := by
  unfold Array.swapIfInBounds
  split
  · split
    · rw [← Array.count_toList,← Array.count_toList]; exact (Array.perm_iff_toList_perm.mp (Array.swap_perm ..)).count_eq t
    · rfl
  · rfl

/-- A motion loses no tile and doubles none. -/
theorem run_count (ps : Array Nat) (m : Motion) {t : Nat} (real : t ≠ 0) :
    (m.run ps).count t + m.takes ps t = ps.count t + m.adds ps t := by
  cases m with
  | go a b => simp only [run,takes,adds]; split <;> simp [count_swap]
  | pour i u =>
    simp only [run,takes,adds]
    by_cases h : ps.getD i 1 = 0
    · have lt : i < ps.size := by
        apply Classical.byContradiction; intro no
        simp [Array.getD,no] at h
      have e : ps[i] = 0 := by simpa [Array.getD,lt] using h
      simp only [h,ite_true,true_and,Array.setIfInBounds,lt,dite_true,Nat.add_zero]
      rw [Array.count_set]
      have : ¬ (ps[i] == t) = true := by simp [e]; omega
      simp [this]
    · simp only [h,ite_false,false_and]
  | leave i =>
    simp only [run,takes,adds]
    by_cases h : ps.getD i 0 = dropPiece
    · have lt : i < ps.size := by
        apply Classical.byContradiction; intro no
        simp [Array.getD,no,dropPiece] at h
      have e : ps[i] = dropPiece := by simpa [Array.getD,lt] using h
      simp only [h,ite_true,true_and,Array.setIfInBounds,lt,dite_true,Nat.add_zero]
      rw [Array.count_set]
      have z : ¬ (0 == t) = true := by simp; omega
      by_cases d : t = dropPiece
      · subst d
        have : 0 < ps.count dropPiece := Array.count_pos_iff.mpr (e ▸ Array.getElem_mem lt)
        simp [e,z]; omega
      · have : ¬ (ps[i] == t) = true := by simp [e]; exact fun h => d h.symm
        simp [this,z,d]
    · simp only [h,ite_false,false_and]

/-- Do a list of motions and count the tiles of one kind that come and leave. -/
def tally (t : Nat) (ps : Array Nat) : List Motion → Nat × Nat
  | [] => (0,0)
  | m :: l => let r := tally t (m.run ps) l; (r.1+m.adds ps t,r.2+m.takes ps t)

/-- A fall keeps all tiles: the tiles after it and those that left are the tiles before it and the new ones. -/
theorem fall_count (ps : Array Nat) (l : List Motion) {t : Nat} (real : t ≠ 0) :
    (l.foldl run ps).count t + (tally t ps l).2 = ps.count t + (tally t ps l).1 := by
  induction l generalizing ps with
  | nil => rfl
  | cons m l ih =>
    have a := ih (m.run ps)
    have b := run_count ps m real
    simp only [List.foldl_cons,tally]
    omega
end Motion

namespace Engine
variable (e : @& Engine)

/-- The motions of a fall, the longest way in cells and the next dice. All tiles first fall straight, column by column from the left, and new tiles fill each column from its lowest empty cell. Then one tile
slides into the lowest empty cell, from the left if possible, and all fall again. Drop pieces leave at the last open cell of a column. -/
def motions (b : Board) : Array Motion × Nat × Dice := Id.run do
  let g := e.grid
  let mut ps := b.piece
  let mut dice := b.dice
  let mut out := #[]
  let mut far := 0
  let stops (i : Nat) : Bool := 0 < b.crate.getD i 0 || 0 < b.clamp.getD i 0
  for _ in [0:(g.cells.size+e.level.drops.length+1)*(e.level.height+2)] do
    for x in [0:g.ends.size] do
      let (top,bottom) := g.ends.getD x (1,0)
      -- `goal` is the lowest cell that may still be empty.
      let mut goal := bottom
      let mut i := bottom
      while top ≤ i do
        if g.open_.getD i false then
          if stops i then goal := i-g.row
          else if ps.getD i 0 != 0 then
            while top < goal && !g.open_.getD goal false do goal := goal-g.row
            if goal != i then
              let m := Motion.go i goal
              ps := m.run ps
              out := out.push m
              far := max far ((goal-i)/g.row)
            goal := goal-g.row
        i := i-g.row
      if e.rules.refill then
        let mut deep := 0
        while top ≤ goal do
          if g.open_.getD goal false then
            let (t,d) := e.next (goal%g.row-1) dice
            dice := d
            let m := Motion.pour goal t
            ps := m.run ps
            out := out.push m
            if deep == 0 then deep := (goal-top)/g.row+1
          goal := goal-g.row
        far := max far deep
    let mut slid := false
    if e.rules.slides then
      for i in g.cells.reverse do
        if !slid && ps.getD i 0 == 0 && b.crate.getD i 0 == 0 then
          for j in [i-g.row-1,i-g.row+1] do
            if !slid && ps.getD j 0 != 0 && b.clamp.getD j 0 == 0 then
              let m := Motion.go j i
              ps := m.run ps
              out := out.push m
              slid := true
    if slid then far := far+1
    else
      let gone := g.ends.filter fun (_,i) => ps.getD i 0 == dropPiece && !stops i
      if gone.isEmpty then break
      for (_,i) in gone do
        ps := (Motion.leave i).run ps
        out := out.push (.leave i)
  return (out,far,dice)

/-- The motions as a list. Without `refill` it holds no new tile. -/
def way (b : Board) : List Motion := if e.rules.refill then (e.motions b).1.toList else (e.motions b).1.toList.filter fun | .pour .. => false | _ => true

/-- Let all tiles fall. The second result is the longest way in cells. -/
def fall (b : Board) : Board × Nat :=
  let l := e.way b
  let r := (e.motions b).2
  ({b with piece := l.foldl Motion.run b.piece,dice := r.2}.add .drop (l.countP fun | Motion.leave _ => true | _ => false),r.1)

/-- The fall keeps all tiles, for any level, any rules and any new tiles. -/
theorem fall_keeps (b : Board) {t : Nat} (real : t ≠ 0) :
    (e.fall b).1.piece.count t + (Motion.tally t b.piece (e.way b)).2 = b.piece.count t + (Motion.tally t b.piece (e.way b)).1 :=
  Motion.fall_count b.piece _ real

end Engine
end Gamelib.TileMatch
