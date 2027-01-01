import Gamelib.Simulation.Dynamics.Reachability
import Std.Data.HashSet

/-! Prove that a player cannot reach a place. The model knows only limits: the speed over the
ground, the speed of a jump at each support and gravity. It covers every sequence of inputs, every
timing and every way to steer that keeps these limits. All numbers are whole, so the proof has no rounding.
An `Ascent` bounds the height alone, without a search. -/

namespace Gamelib

/-- A cell of space: east, north and up. -/
abbrev Envelope.Cell := Int × Int × Int

/-- Limits of a movement in whole units of length per tick. A cell has the edge `cell`. `run` and
`side` limit the movement along the first two axes, `rise` and `fall` the movement along the third.
`gravity` lowers the upward speed in each tick. A player can be in the cells of `free`. In a cell with a
`support` the upward speed can become at most this number. The player can also cross `slip` more units along
the ground until the next support, but at most `jolt` of them in one tick. With zero `side` the second
coordinate never changes.

In a cell of `danger` a hit adds at most `blow` to the upward speed. From the first hit until the next support,
gravity counts only as `fade`. A game can use this for repeated hits if gravity takes more than `blow` between two
of them: choose `fade` so that `gravity - fade` times the ticks between two hits is at least `blow`.

A walking body steps up at once, without a speed. In one tick it gets from a cell of `stand` to another cell of `stand` that lies up to `lift` units higher, if both have a support. -/
structure Envelope where
  cell : Nat
  run : Nat
  side : Nat
  rise : Nat
  fall : Nat
  gravity : Nat
  slip : Nat
  jolt : Nat
  free : Envelope.Cell → Bool
  support : Envelope.Cell → Option Nat
  danger : Envelope.Cell → Bool := fun _ => false
  blow : Nat := 0
  fade : Nat := 1
  stand : Envelope.Cell → Bool := fun _ => false
  lift : Nat := 0

namespace Envelope
variable (e : Envelope)

/-- The place and the upward speed of a player. `spare` is the rest of `slip`.
`hurt` is true from a hit until the next support. -/
structure State where
  x : Int
  y : Int
  z : Int
  w : Int
  spare : Nat := 0
  hurt : Bool := false
  deriving Repr, DecidableEq

def State.at_ (s : State) : Cell := (s.x/e.cell,s.y/e.cell,s.z/e.cell)

/-- The limit along the second axis in one tick. -/
def wide : Nat := if e.side = 0 then 0 else e.side + e.jolt

/-- The speed that one tick takes from the upward speed. -/
def drag (hurt : Bool) : Nat := if hurt then e.fade else e.gravity

/-- Every movement that keeps the limits. `hop` uses a support, `hit` is the first hit after it and `move` is one tick. `climb` is one tick of a walk over a step.
A player on a support that is as good as the present speed must use it, and then `hurt` ends. -/
inductive Motion (start : Cell) : State → Prop where
  | start {s : State} {j : Nat} : s.at_ e = start → e.support start = some j → s.w ≤ j → s.spare ≤ e.slip → s.hurt = false → Motion start s
  | hop {s : State} {j spare : Nat} {w : Int} : Motion start s → e.support (s.at_ e) = some j → w ≤ j → spare ≤ e.slip →
      Motion start {s with w,spare,hurt := false}
  | hit {s : State} {w : Int} : Motion start s → s.hurt = false → e.danger (s.at_ e) = true → w ≤ s.w + e.blow →
      Motion start {s with w,hurt := true}
  | move {s t : State} : Motion start s → t.hurt = s.hurt → (s.hurt = true → ∀ k, e.support (s.at_ e) = some k → k < s.w) →
      t.w ≤ s.w - e.drag s.hurt → t.spare ≤ s.spare → s.spare ≤ t.spare + e.jolt →
      (t.x - s.x).natAbs ≤ e.run + (s.spare - t.spare) →
      (t.y - s.y).natAbs ≤ (if e.side = 0 then 0 else e.side + (s.spare - t.spare)) →
      -e.fall ≤ t.z - s.z → t.z - s.z ≤ e.rise → t.z - s.z ≤ t.w → e.free (t.at_ e) = true →
      Motion start t
  | climb {s t : State} {j : Nat} : Motion start s → e.stand (s.at_ e) = true → e.stand (t.at_ e) = true → e.support (t.at_ e) = some j →
      t.w ≤ j → t.spare ≤ e.slip → t.hurt = false → (t.x - s.x).natAbs ≤ e.run + e.jolt → (t.y - s.y).natAbs ≤ e.wide →
      -e.fall ≤ t.z - s.z → t.z - s.z ≤ e.rise → t.z - s.z ≤ e.lift → e.free (t.at_ e) = true → Motion start t

/-- Twice the greatest height after some ticks, if each tick takes `g` from the speed `j`. -/
def height (g j t : Nat) : Int := 2*j*t - g*(t*(t+1))

/-- The last support of a player, and whether a hit came after it. -/
abbrev Base := Cell × Bool

/-- The greatest upward speed after the last support and the hit. -/
def speed (a : Base) : Option Nat := (e.support a.1).map (· + if a.2 then e.blow else 0)

/-- The least number of ticks for a distance in cells. -/
def ticks (speed : Nat) (d : Int) : Nat :=
  if e.cell*(d.natAbs-1) ≤ e.slip then 0 else (e.cell*(d.natAbs-1) - e.slip)/speed + 1

/-- A flight from a support in cell `a` can touch cell `q`. The test ignores obstacles. -/
def covers (g j : Nat) (a q : Cell) : Bool :=
  2*(e.cell*(q.2.2-a.2.2-1) : Int) <
    height g j (max (max (e.ticks e.run (q.1-a.1)) (e.ticks e.side (q.2.1-a.2.1))) (j/g))

/-- Cells that one tick can cross. -/
def moves : List Cell :=
  let span (n : Nat) : List Int := (List.range (2*(n/e.cell+1)+1)).map fun i : Nat => (i:Int) - (n/e.cell+1 : Nat)
  (span (e.run+e.jolt)).flatMap fun x => (if e.wide = 0 then [0] else span e.wide).flatMap fun y =>
    (List.range (e.fall/e.cell + e.rise/e.cell + 3)).map fun i : Nat => (x,y,(i:Int) - (e.fall/e.cell+1 : Nat))

/-- The present cell has no support that is as good as the last one. Otherwise the search continues
only from the new support. -/
def fresh (a : Base) (q : Cell) : Bool := a == (q,false) || match e.speed a,e.support q with
  | some j,some k => k < j
  | _,_ => true

/-- One step of the search. -/
inductive Act where
  | rest
  | hit
  | go (d : Cell)
  | climb (d : Cell)

/-- The search state holds the last support and the present cell. -/
def step (s : Base × Cell) : Act → Option (Base × Cell)
  | .rest => if (e.support s.2).isSome then some ((s.2,false),s.2) else none
  | .hit => if e.danger s.2 then some ((s.1.1,true),s.2) else none
  | .go d =>
    let q := (s.2.1+d.1,s.2.2.1+d.2.1,s.2.2.2+d.2.2)
    match e.speed s.1 with
    | some j => if e.fresh s.1 s.2 ∧ e.free q ∧ e.covers (e.drag s.1.2) j s.1.1 q ∧ d ∈ e.moves then some (s.1,q) else none
    | none => none
  | .climb d =>
    let q := (s.2.1+d.1,s.2.2.1+d.2.1,s.2.2.2+d.2.2)
    if e.stand s.2 ∧ e.stand q ∧ (e.support q).isSome ∧ e.free q ∧ (e.cell:Int)*(d.2.2-1) ≤ e.lift ∧ d ∈ e.moves then some ((q,false),q) else none

def system (start : Cell) : System (Base × Cell) Act Empty where
  initial := ((start,false),start)
  step s a := (e.step s a).map fun t => ⟨t,[]⟩

/-- All results of `step`. Give `e.moves` as `moves`, so that it is computed once. -/
def nexts (moves : List Cell) (s : Base × Cell) : List (Base × Cell) :=
  let gone := match e.speed s.1 with
    | some j => if e.fresh s.1 s.2 then
        let g := e.drag s.1.2
        moves.filterMap fun d =>
          let q := (s.2.1+d.1,s.2.2.1+d.2.1,s.2.2.2+d.2.2)
          if e.covers g j s.1.1 q && e.free q then some (s.1,q) else none
      else []
    | none => []
  let up := if e.stand s.2 then moves.filterMap fun d =>
      let q := (s.2.1+d.1,s.2.2.1+d.2.1,s.2.2.2+d.2.2)
      if e.stand q && (e.cell:Int)*(d.2.2-1) ≤ e.lift && (e.support q).isSome && e.free q then some ((q,false),q) else none
    else []
  (e.step s .rest).toList ++ (e.step s .hit).toList ++ gone ++ up

/-- `proved` means that no movement within the limits enters the goal. `found` gives a goal cell that the
limits allow. It does not prove that a player can get there. `unsupported` means that the start has no support, so
no movement begins there and the search says nothing. -/
inductive Survey where
  | proved
  | unsupported
  | found (cell : Cell)
  | cutoff
  deriving Repr, DecidableEq

private def explore (moves : List Cell) (start : Cell) (goal : Cell → Bool) (limit : Nat) :
    Std.HashSet (Base × Cell) × Survey := Id.run do
  let mut seen : Std.HashSet (Base × Cell) := {((start,false),start)}
  let mut queue := #[((start,false),start)]
  let mut i := 0
  while h : i < queue.size do
    let s := queue[i]
    if goal s.2 then return (seen,.found s.2)
    if limit < queue.size then return (seen,.cutoff)
    for t in e.nexts moves s do
      if !seen.contains t then
        seen := seen.insert t
        queue := queue.push t
    i := i+1
  return (seen,.proved)

/-- The set holds the start, no goal and each result of a step from its members. -/
private def closed (moves : List Cell) (start : Cell) (goal : Cell → Bool) (seen : Std.HashSet (Base × Cell)) : Bool :=
  seen.contains ((start,false),start) && seen.toList.all fun s => !goal s.2 && (e.nexts moves s).all seen.contains

/-- Search all movements within the limits. The search holds at most about `limit` pairs of cells. A separate check
confirms the answer `proved`. -/
def survey (start : Cell) (goal : Cell → Bool) (limit : Nat := 1000000) : Survey :=
  if (e.support start).isNone then .unsupported else
  let moves := e.moves
  match e.explore moves start goal limit with
  | (seen,.proved) => if 0 < e.cell && 0 < e.fade && e.fade ≤ e.gravity && e.closed moves start goal seen then .proved else .cutoff
  | (_,out) => out

private theorem mem_nexts {s t : Base × Cell} {a : Act} (h : e.step s a = some t) :
    t ∈ e.nexts e.moves s := by
  cases a with
  | rest => simp [nexts,h]
  | hit => simp [nexts,h]
  | go d =>
    simp only [step] at h
    split at h
    · rename_i j speed
      split at h
      · rename_i ok
        cases h
        simp only [nexts,speed,ok.1]
        refine List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨d,ok.2.2.2,?_⟩))
        simp [ok.2.1,ok.2.2.1]
      · cases h
    · cases h
  | climb d =>
    simp only [step] at h
    split at h
    · rename_i ok
      cases h
      simp only [nexts,ok.1]
      refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨d,ok.2.2.2.2.2,?_⟩)
      simp [ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1]
    · cases h

private theorem height_succ (g j t : Nat) : height g j (t+1) = height g j t + 2*(j - g*((t:Int)+1)) := by
  simp only [height]; push_cast; grind

private theorem height_down {g : Nat} (j : Nat) (pos : 0 < g) {s t : Nat} (h : j/g ≤ s) (le : s ≤ t) :
    height g j t ≤ height g j s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact Int.le_refl _
  | succ d ih =>
    generalize eq : s+d = t at ih
    rw [show s+(d+1) = t+1 by omega]
    rw [height_succ]
    have a : j < g*(t+1) := by
      have := (Nat.div_lt_iff_lt_mul pos).mp (show j/g < t+1 by omega)
      rwa [Nat.mul_comm] at this
    have b : (j:Int) < g*((t:Int)+1) := by exact_mod_cast a
    omega

private theorem height_up {g : Nat} (j : Nat) {s t : Nat} (h : t ≤ j/g) (le : s ≤ t) :
    height g j s ≤ height g j t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact Int.le_refl _
  | succ d ih =>
    generalize eq : s+d = t at ih
    rw [show s+(d+1) = t+1 by omega] at h ⊢
    rw [height_succ]
    have a : g*(t+1) ≤ j := Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.mul_div_le ..)
    have b : (g:Int)*((t:Int)+1) ≤ j := by exact_mod_cast a
    have := ih (by omega)
    omega

private theorem height_best {g : Nat} (j : Nat) (pos : 0 < g) {n t : Nat} (h : n ≤ t) :
    height g j t ≤ height g j (max n (j/g)) := by
  by_cases c : j/g ≤ t
  · exact height_down j pos (Nat.le_max_right ..) (by omega)
  · have : max n (j/g) = j/g := by omega
    rw [this]; exact height_up j (Nat.le_refl _) (by omega)

private theorem height_more {g g' j j' : Nat} (a : g' ≤ g) (b : j ≤ j') (t : Nat) : height g j t ≤ height g' j' t := by
  have x : (g':Int)*(t*(t+1)) ≤ g*(t*(t+1)) := by exact_mod_cast Nat.mul_le_mul_right (t*(t+1)) a
  have y : (2:Int)*j*t ≤ 2*j'*t := by exact_mod_cast Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 b)
  simp only [height]; omega

private theorem cell_low (c : Nat) (pos : 0 < c) (x : Int) : (c:Int)*(x/c) ≤ x ∧ x < c*(x/c) + c := by
  have a := Int.mul_ediv_add_emod x c
  have b := Int.emod_nonneg x (show (c:Int) ≠ 0 by omega)
  have d := Int.emod_lt_of_pos x (show (0:Int) < c by omega)
  omega

private theorem ticks_le (pos : 0 < e.cell) (v : Nat) {a b : Int} {t : Nat} (h : (b-a).natAbs ≤ v*t + e.slip) :
    e.ticks v (b/e.cell - a/e.cell) ≤ t := by
  unfold ticks
  split
  · omega
  · rename_i far
    have ha := cell_low e.cell pos a
    have hb := cell_low e.cell pos b
    have key : e.cell*((b/e.cell - a/e.cell).natAbs-1) < v*t + e.slip := by
      rcases Int.le_total (a/e.cell) (b/e.cell) with le | le
      · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b/e.cell - a/e.cell by omega)
        obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := by
          refine ⟨n-1,?_⟩
          have : n ≠ 0 := by rintro rfl; apply far; rw [show (b/e.cell - a/e.cell).natAbs = 0 by omega]; simp
          omega
        have eq : b/e.cell = a/e.cell + (m+1) := by omega
        rw [eq] at hb
        have : (e.cell:Int)*(a/e.cell + (m+1)) = e.cell*(a/e.cell) + e.cell*m + e.cell := by grind
        have c : ((e.cell*m : Nat):Int) = e.cell*m := by push_cast; rfl
        rw [hn]; simp only [Int.natAbs_natCast,Nat.add_sub_cancel]; omega
      · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a/e.cell - b/e.cell by omega)
        obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := by
          refine ⟨n-1,?_⟩
          have : n ≠ 0 := by rintro rfl; apply far; rw [show (b/e.cell - a/e.cell).natAbs = 0 by omega]; simp
          omega
        have eq : a/e.cell = b/e.cell + (m+1) := by omega
        rw [eq] at ha
        have : (e.cell:Int)*(b/e.cell + (m+1)) = e.cell*(b/e.cell) + e.cell*m + e.cell := by grind
        have c : ((e.cell*m : Nat):Int) = e.cell*m := by push_cast; rfl
        have abs : (b/e.cell - a/e.cell).natAbs = m+1 := by omega
        rw [abs]; simp only [Nat.add_sub_cancel]; omega
    have : (e.cell*((b/e.cell - a/e.cell).natAbs-1) - e.slip)/v < t := Nat.div_lt_of_lt_mul (by omega)
    omega

/-- The numbers of cells that one tick changes. -/
private theorem span_le (pos : 0 < e.cell) (v : Nat) {a b : Int} (h : b - a ≤ v) :
    b/e.cell - a/e.cell ≤ (v/e.cell+1 : Nat) := by
  have ha := cell_low e.cell pos a
  have hb := cell_low e.cell pos b
  have hv := Nat.lt_mul_div_succ v pos
  have hv' : (v:Int) < e.cell*((v/e.cell:Nat):Int) + e.cell := by
    have : ((e.cell*(v/e.cell+1) : Nat):Int) = e.cell*((v/e.cell:Nat):Int) + e.cell := by push_cast; grind
    omega
  have lt : (e.cell:Int)*(b/e.cell) < e.cell*(a/e.cell + (v/e.cell:Nat) + 2) := by
    have : (e.cell:Int)*(a/e.cell + (v/e.cell:Nat) + 2) = e.cell*(a/e.cell) + e.cell*((v/e.cell:Nat):Int) + e.cell + e.cell := by grind
    omega
  have := Int.lt_of_mul_lt_mul_left lt (by omega)
  omega

private theorem mem_moves (pos : 0 < e.cell) {s t : State}
    (x : -(e.run+e.jolt) ≤ t.x - s.x) (x' : t.x - s.x ≤ e.run+e.jolt) (y : -e.wide ≤ t.y - s.y) (y' : t.y - s.y ≤ e.wide)
    (z : -e.fall ≤ t.z - s.z) (z' : t.z - s.z ≤ e.rise) :
    (t.x/e.cell - s.x/e.cell,t.y/e.cell - s.y/e.cell,t.z/e.cell - s.z/e.cell) ∈ e.moves := by
  have a := e.span_le pos (e.run+e.jolt) (by push_cast; exact x')
  have a' := e.span_le pos (e.run+e.jolt) (a := t.x) (b := s.x) (by omega)
  have b := e.span_le pos e.wide y'
  have b' := e.span_le pos e.wide (a := t.y) (b := s.y) (by omega)
  have c := e.span_le pos e.rise z'
  have c' := e.span_le pos e.fall (a := t.z) (b := s.z) (by omega)
  simp only [moves,List.mem_flatMap,List.mem_map,List.mem_range]
  refine ⟨t.x/e.cell - s.x/e.cell,⟨(t.x/e.cell - s.x/e.cell + ((e.run+e.jolt)/e.cell+1 : Nat)).toNat,by omega,by omega⟩,
    t.y/e.cell - s.y/e.cell,?_,(t.z/e.cell - s.z/e.cell + (e.fall/e.cell+1 : Nat)).toNat,by omega,?_⟩
  · split
    · have : t.y = s.y := by omega
      simp [this]
    · exact List.mem_map.mpr ⟨(t.y/e.cell - s.y/e.cell + (e.wide/e.cell+1 : Nat)).toNat,List.mem_range.mpr (by omega),by omega⟩
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only; omega

/-- What the last support says about the present state. -/
private def Since (a : Base) (s : State) : Prop := a.2 = s.hurt ∧ ∃ (p : State) (j t : Nat), p.at_ e = a.1 ∧ e.speed a = some j ∧
  (s.x-p.x).natAbs + s.spare ≤ e.run*t + e.slip ∧ (s.y-p.y).natAbs + s.spare ≤ e.side*t + e.slip ∧
  2*(s.z-p.z) ≤ height (e.drag a.2) j t ∧ s.w ≤ j - e.drag a.2*t ∧ s.spare ≤ e.slip

/-- One step of the search follows one tick. -/
private theorem follow (cell : 0 < e.cell) (g : ∀ b, 0 < e.drag b) {start : Cell} {a : Base} {s t : State}
    (r : (e.system start).Reachable (a,s.at_ e)) (new : e.fresh a (s.at_ e) = true) (h : e.Since a t)
    (x : -(e.run+e.jolt) ≤ t.x - s.x) (x' : t.x - s.x ≤ e.run+e.jolt) (y : -e.wide ≤ t.y - s.y) (y' : t.y - s.y ≤ e.wide)
    (z : -e.fall ≤ t.z - s.z) (z' : t.z - s.z ≤ e.rise) (free : e.free (t.at_ e) = true) :
    ∃ a, (e.system start).Reachable (a,t.at_ e) ∧ (t.hurt = false → e.fresh a (t.at_ e) = true) ∧ e.Since a t := by
  have keep := h
  obtain ⟨hurt,p,j,m,hp,sup,hx,hy,hz,hw,hs⟩ := h
  have cov : e.covers (e.drag a.2) j a.1 (t.at_ e) = true := by
    rw [← hp]
    refine decide_eq_true ?_
    simp only [State.at_]
    have best := height_best j (g a.2) (Nat.max_le.mpr
      ⟨e.ticks_le cell e.run (Nat.le_of_add_right_le hx),e.ticks_le cell e.side (Nat.le_of_add_right_le hy)⟩)
    have ha := cell_low e.cell cell p.z
    have hb := cell_low e.cell cell t.z
    have : (e.cell:Int)*(t.z/e.cell - p.z/e.cell - 1) = e.cell*(t.z/e.cell) - e.cell*(p.z/e.cell) - e.cell := by grind
    omega
  have next : (e.system start).Reachable (a,t.at_ e) := by
    refine r.next (a := .go (t.x/e.cell - s.x/e.cell,t.y/e.cell - s.y/e.cell,t.z/e.cell - s.z/e.cell)) (c := ⟨(a,t.at_ e),[]⟩) ?_
    have q : (s.x/e.cell + (t.x/e.cell - s.x/e.cell),s.y/e.cell + (t.y/e.cell - s.y/e.cell),s.z/e.cell + (t.z/e.cell - s.z/e.cell)) = t.at_ e := by
      simp only [State.at_]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega
    have q' : ((s.at_ e).1 + (t.x/e.cell - s.x/e.cell),(s.at_ e).2.1 + (t.y/e.cell - s.y/e.cell),(s.at_ e).2.2 + (t.z/e.cell - s.z/e.cell)) = t.at_ e := q
    simp only [system,step,sup,q']
    simp [e.mem_moves cell x x' y y' z z',cov,free,new]
  by_cases f : e.fresh a (t.at_ e) = true
  · exact ⟨a,next,fun _ => f,keep⟩
  · by_cases hu : t.hurt = true
    · exact ⟨a,next,by simp [hu],keep⟩
    -- The new support is as good, so the search continues from it.
    simp only [fresh,sup] at f
    split at f
    · rename_i j' k same sup'
      obtain rfl : j = j' := Option.some.inj same
      simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,not_or,Nat.not_lt] at f
      refine ⟨(t.at_ e,false),next.next (a := .rest) (c := ⟨((t.at_ e,false),t.at_ e),[]⟩) (by simp [system,step,sup']),
        fun _ => by simp [fresh],by simpa using hu,
        t,k,0,rfl,by simp [speed,sup'],by simpa using hs,by simpa using hs,by simp [height],?_,hs⟩
      have : (0:Int) ≤ e.drag a.2*(m:Int) := by exact_mod_cast Nat.zero_le (e.drag a.2*m)
      simp only [Int.natCast_zero,Int.mul_zero]; omega
    · simp at f

private theorem covered (cell : 0 < e.cell) (g : 0 < e.fade) (le : e.fade ≤ e.gravity) {start : Cell} {s : State} (h : e.Motion start s) :
    ∃ a, (e.system start).Reachable (a,s.at_ e) ∧ (s.hurt = false → e.fresh a (s.at_ e) = true) ∧ e.Since a s := by
  have pos : ∀ b, 0 < e.drag b := by intro b; unfold drag; split <;> omega
  induction h with
  | @start s j at_ sup w spare calm =>
    exact ⟨(start,false),at_ ▸ .start,fun _ => by simp [fresh,at_],calm.symm,_,j,0,at_,by simp [speed,sup],by simpa using spare,by simpa using spare,
      by simp [height],by simpa using w,spare⟩
  | @hop s j k w _ sup le spare ih =>
    obtain ⟨a,r,_⟩ := ih
    refine ⟨(s.at_ e,false),?_,fun _ => by simp [fresh,State.at_],rfl,s,j,0,rfl,by simp [speed,sup],by simpa using spare,by simpa using spare,
      by simp [height],by simpa using le,spare⟩
    exact r.next (a := .rest) (c := ⟨((s.at_ e,false),s.at_ e),[]⟩) (by simp [system,step,sup])
  | @hit s w _ calm risk up ih =>
    obtain ⟨⟨a,b⟩,r,_,same,p,j,n,hp,sup,hx,hy,hz,hw,hs⟩ := ih
    obtain rfl : b = false := same.trans calm
    refine ⟨(a,true),r.next (a := .hit) (c := ⟨((a,true),s.at_ e),[]⟩) (by simp [system,step,risk]),by simp,rfl,
      p,j+e.blow,n,hp,?_,hx,hy,?_,?_,hs⟩
    · simp only [speed,Option.map_eq_some_iff] at sup ⊢
      obtain ⟨k,sup,rfl⟩ := sup
      exact ⟨k,sup,by simp⟩
    · have := height_more le (Nat.le_add_right j e.blow) n
      simp only [drag] at hz ⊢; exact Int.le_trans hz (by simpa using this)
    · have : (e.fade:Int)*n ≤ e.gravity*n := by exact_mod_cast Nat.mul_le_mul_right n le
      simp only [drag] at hw ⊢; simp at hw ⊢; omega
  | @move s t _ same free' w less jolt x y z z' zw free ih =>
    obtain ⟨a,r,new,hurt,p,j,n,hp,sup,hx,hy,hz,hw,hs⟩ := ih
    rw [← hurt] at w
    have nonneg : (0:Int) ≤ e.drag a.2*(n:Int) := by exact_mod_cast Nat.zero_le (e.drag a.2*n)
    have new : e.fresh a (s.at_ e) = true := by
      cases h : s.hurt with
      | false => exact new h
      | true =>
        simp only [fresh,sup]
        split
        · rename_i j' k eq sup'
          obtain rfl : j = j' := Option.some.inj eq
          have := free' h k sup'
          simp only [Bool.or_eq_true,decide_eq_true_eq]; right; omega
        · simp
    have g1 : e.drag a.2*((n+1:Nat):Int) = e.drag a.2*n + e.drag a.2 := by push_cast; grind
    have r1 : e.run*(n+1) = e.run*n + e.run := Nat.mul_succ ..
    have s1 : e.side*(n+1) = e.side*n + e.side := Nat.mul_succ ..
    have y1 : (t.y - s.y).natAbs ≤ e.wide := by unfold wide; split at y <;> simp_all <;> omega
    have y2 : (t.y - s.y).natAbs + t.spare ≤ e.side + s.spare := by split at y <;> omega
    refine e.follow cell pos r new ⟨hurt.trans same.symm,p,j,n+1,hp,sup,by omega,by omega,?_,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) z z' free
    rw [height_succ]
    have : (e.drag a.2:Int)*((n:Int)+1) = e.drag a.2*n + e.drag a.2 := by grind
    omega
  | @climb s t j _ here there sup w spare calm x y z z' up free ih =>
    obtain ⟨a,r,_⟩ := ih
    refine ⟨(t.at_ e,false),?_,fun _ => by simp [fresh],calm.symm,t,j,0,rfl,by simp [speed,sup],by simpa using spare,by simpa using spare,
      by simp [height],by simpa using w,spare⟩
    refine r.next (a := .climb (t.x/e.cell - s.x/e.cell,t.y/e.cell - s.y/e.cell,t.z/e.cell - s.z/e.cell)) (c := ⟨((t.at_ e,false),t.at_ e),[]⟩) ?_
    have q : ((s.at_ e).1 + (t.x/e.cell - s.x/e.cell),(s.at_ e).2.1 + (t.y/e.cell - s.y/e.cell),(s.at_ e).2.2 + (t.z/e.cell - s.z/e.cell)) = t.at_ e := by
      simp only [State.at_]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega
    have near : (e.cell:Int)*(t.z/e.cell - s.z/e.cell - 1) ≤ e.lift := by
      have ha := cell_low e.cell cell s.z
      have hb := cell_low e.cell cell t.z
      have : (e.cell:Int)*(t.z/e.cell - s.z/e.cell - 1) = e.cell*(t.z/e.cell) - e.cell*(s.z/e.cell) - e.cell := by grind
      omega
    simp only [system,step,q]
    simp [here,there,sup,free,near,e.mem_moves cell (s := s) (t := t) (by omega) (by omega) (by omega) (by omega) z z']

/-- The answer `proved` is never empty, because movements begin at the start. -/
theorem survey_supported {start : Cell} {goal : Cell → Bool} {limit : Nat}
    (h : e.survey start goal limit = .proved) : (e.support start).isSome = true := by
  unfold survey at h
  split at h
  · cases h
  · rename_i some_
    simpa [Option.isSome_iff_ne_none] using some_

/-- No movement within the limits enters the goal. -/
theorem survey_proved {start : Cell} {goal : Cell → Bool} {limit : Nat}
    (h : e.survey start goal limit = .proved) {s : State} (motion : e.Motion start s) : goal (s.at_ e) = false := by
  simp only [survey] at h
  split at h
  · cases h
  split at h
  · rename_i seen _
    split at h
    · rename_i ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨cell,g⟩,le⟩,ok⟩ := ok
      simp only [closed,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at ok
      obtain ⟨first,all⟩ := ok
      obtain ⟨a,r,_⟩ := e.covered cell g le motion
      have inv : ∀ p, (e.system start).Reachable p → seen.contains p = true := by
        intro p r
        induction r with
        | start => exact first
        | @next s a c r ok ih =>
          simp only [system,Option.map_eq_some_iff] at ok
          obtain ⟨t,ok,rfl⟩ := ok
          exact (all s (by simpa using ih)).2 t (e.mem_nexts ok)
      exact (all _ (by simpa using inv _ r)).1
    · cases h
  · rename_i no _
    subst h
    exact (no rfl).elim

/-! ## A guard for a game

A game can compare each tick with the limits and send a player who breaks them back to a safe place. Then the theorem holds
for the game itself, whatever its physics does and however it rounds. -/

/-- The player at rest on the support of a cell, or nothing if the cell has no support. -/
def rest (cell : Cell) (x y z : Int) : List State :=
  match e.support cell with
  | some j => if (State.at_ e ⟨x,y,z,j,e.slip,false⟩) = cell then [⟨x,y,z,j,e.slip,false⟩] else []
  | none => []

/-- One state after a tick, if the tick keeps the limits. -/
def next (s : State) (x y z : Int) : Option State :=
  let more := max ((x - s.x).natAbs - e.run) ((y - s.y).natAbs - e.side)
  let t : State := ⟨x,y,z,s.w - e.drag s.hurt,s.spare - more,s.hurt⟩
  if (s.hurt = true → ∀ k ∈ e.support (s.at_ e), (k:Int) < s.w) ∧ more ≤ s.spare ∧ s.spare ≤ t.spare + e.jolt ∧
    (x - s.x).natAbs ≤ e.run + (s.spare - t.spare) ∧
    (y - s.y).natAbs ≤ (if e.side = 0 then 0 else e.side + (s.spare - t.spare)) ∧
    -e.fall ≤ z - s.z ∧ z - s.z ≤ e.rise ∧ z - s.z ≤ t.w ∧ e.free (t.at_ e) = true then some t else none

/-- The state after a step up, if the step keeps the limits. -/
def over (s : State) (x y z : Int) : Option State := (e.support (State.at_ e ⟨x,y,z,0,0,false⟩)).bind fun j =>
  let t : State := ⟨x,y,z,j,e.slip,false⟩
  if e.stand (s.at_ e) = true ∧ e.stand (t.at_ e) = true ∧ (x - s.x).natAbs ≤ e.run + e.jolt ∧ (y - s.y).natAbs ≤ e.wide ∧
    -e.fall ≤ z - s.z ∧ z - s.z ≤ e.rise ∧ z - s.z ≤ e.lift ∧ e.free (t.at_ e) = true then some t else none

/-- All states after a tick to a new place. The player can first use a support and then take a hit. The empty list means that
the tick breaks the limits. -/
def track (states : List State) (hit : Bool) (x y z : Int) : List State :=
  let hop := states ++ states.filterMap fun s => (e.support (s.at_ e)).map fun j => {s with w := j,spare := e.slip,hurt := false}
  let all := hop ++ if hit then hop.filterMap fun s =>
    if s.hurt = false ∧ e.danger (s.at_ e) = true then some {s with w := s.w + e.blow,hurt := true} else none else []
  (all.filterMap (fun s => e.next s x y z) ++ states.filterMap fun s => e.over s x y z).eraseDups

theorem rest_motion {cell : Cell} {x y z : Int} {s : State} (h : s ∈ e.rest cell x y z) :
    e.Motion cell s ∧ s.x = x ∧ s.y = y ∧ s.z = z := by
  unfold rest at h
  split at h
  · rename_i j sup
    split at h
    · rename_i at_
      obtain rfl := List.mem_singleton.mp h
      exact ⟨.start at_ sup (Int.le_refl _) (Nat.le_refl _) rfl,rfl,rfl,rfl⟩
    · cases h
  · cases h

private theorem next_motion {start : Cell} {s t : State} {x y z : Int} (m : e.Motion start s) (h : e.next s x y z = some t) :
    e.Motion start t ∧ t.x = x ∧ t.y = y ∧ t.z = z := by
  simp only [next,Option.ite_none_right_eq_some,Option.some.injEq] at h
  obtain ⟨⟨calm,_,jolt,x,y,z,z',up,free⟩,rfl⟩ := h
  exact ⟨.move m rfl (fun hu k sup => calm hu k sup) (Int.le_refl _) (Nat.sub_le ..) jolt x y z z' up free,rfl,rfl,rfl⟩

private theorem over_motion {start : Cell} {s t : State} {x y z : Int} (m : e.Motion start s) (h : e.over s x y z = some t) :
    e.Motion start t ∧ t.x = x ∧ t.y = y ∧ t.z = z := by
  simp only [over,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,Option.some.injEq] at h
  obtain ⟨j,sup,⟨here,there,x,y,z,z',up,free⟩,rfl⟩ := h
  exact ⟨.climb m here there sup (Int.le_refl _) (Nat.le_refl _) rfl x y z z' up free,rfl,rfl,rfl⟩

/-- Each tracked state is a movement within the limits. -/
theorem track_motion {start : Cell} {states : List State} {hit : Bool} {x y z : Int} (m : ∀ s ∈ states, e.Motion start s)
    {t : State} (h : t ∈ e.track states hit x y z) : e.Motion start t ∧ t.x = x ∧ t.y = y ∧ t.z = z := by
  simp only [track,List.mem_eraseDups,List.mem_append (s := List.filterMap (fun s => e.next s x y z) _),List.mem_filterMap (f := fun s => e.next s x y z),
    List.mem_filterMap (f := fun s => e.over s x y z)] at h
  rcases h with ⟨s,mem,h⟩ | ⟨s,mem,h⟩
  rotate_left
  · exact e.over_motion (m s mem) h
  refine e.next_motion ?_ h
  have hop : ∀ s ∈ states ++ states.filterMap (fun s => (e.support (s.at_ e)).map fun j => {s with w := (j:Int),spare := e.slip,hurt := false}),
      e.Motion start s := by
    intro s mem
    rcases List.mem_append.mp mem with mem | mem
    · exact m s mem
    · obtain ⟨p,old,h⟩ := List.mem_filterMap.mp mem
      obtain ⟨j,sup,rfl⟩ := Option.map_eq_some_iff.mp h
      exact .hop (m p old) sup (Int.le_refl _) (Nat.le_refl _)
  rcases List.mem_append.mp mem with mem | mem
  · exact hop s mem
  · split at mem
    · obtain ⟨p,old,h⟩ := List.mem_filterMap.mp mem
      split at h
      · rename_i ok
        obtain rfl := Option.some.inj h
        exact .hit (hop p old) ok.1 ok.2 (Int.le_refl _)
      · cases h
    · cases mem

end Envelope

/-! ## Height with stamina

An envelope has no stamina. An `Ascent` bounds only the height, but for a player who climbs with stamina and rides the wind. -/

/-- Heights in whole units. No ground lies above `ground`, and no wind lifts a player above `wind`. Between
two contacts with the ground a player climbs at most `climb` and jumps at most `hop`. -/
structure Ascent where
  ground : Int
  wind : Int
  climb : Nat
  hop : Nat

namespace Ascent

/-- The height of a player with the rest of the climb and of the jump. -/
structure State where
  z : Int
  climb : Nat
  hop : Nat

variable (a : Ascent)

/-- Every way to change the height. A step can last any time. -/
inductive Motion : State → Prop where
  | stand {z : Int} : z ≤ a.ground → Motion ⟨z,a.climb,a.hop⟩
  | up {s : State} {climb hop : Nat} : Motion s → climb ≤ s.climb → hop ≤ s.hop →
      Motion ⟨s.z+climb+hop,s.climb-climb,s.hop-hop⟩
  | down {s : State} {z : Int} : Motion s → z ≤ s.z → Motion {s with z}
  | lift {s : State} {z : Int} : Motion s → z ≤ a.wind → Motion {s with z}

/-- Nobody rises above this height. -/
def ceiling : Int := max a.ground a.wind + a.climb + a.hop

theorem below_ceiling {s : State} (h : a.Motion s) : s.z ≤ a.ceiling := by
  have : s.z + s.climb + s.hop ≤ a.ceiling ∧ s.climb ≤ a.climb ∧ s.hop ≤ a.hop := by
    unfold ceiling
    induction h with
    | stand h => simp only; omega
    | up _ _ _ ih => simp only at *; omega
    | down _ _ ih => simp only at *; omega
    | lift _ _ ih => simp only at *; omega
  omega

end Ascent

end Gamelib
