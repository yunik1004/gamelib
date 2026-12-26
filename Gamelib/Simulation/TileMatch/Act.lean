import Gamelib.Simulation.TileMatch.Cascade

/-! The acts of a player and their results, a start board without a match, and a shuffle for a board without a legal act. -/

namespace Gamelib.TileMatch
open Lab
namespace Engine
variable (e : @& Engine)

/-! ## Acts -/

/-- A swap of these two tiles needs no match: two powers, or a gray power and a tile with a color. -/
def special (p q : Nat) : Bool :=
  let gray (p : Nat) : Bool := (e.power? p).any (·.gray)
  (kindOf p != 0 && kindOf q != 0) || (gray p && colorOf q != 0) || (gray q && colorOf p != 0)

private def path (b : Board) (diagonal : Bool) : List Nat → Bool
  | i :: j :: l => (e.grid.beside i diagonal).contains j && colorOf (b.piece.getD i 0) == colorOf (b.piece.getD j 0) && path b diagonal (j :: l)
  | _ => true

/-- The cell in which a tile stops that falls into a column from above, or `none` if the top cell is full. -/
def landing (b : Board) (column : Nat) : Option Nat :=
  let g := e.grid
  let col := g.cells.toList.filter fun i => i%g.row == column+1
  (col.takeWhile fun i => b.piece.getD i 0 == 0 && b.crate.getD i 0 == 0).getLast?

/-- Whether the rules allow an act. -/
def legal (b : Board) : Act → Bool
  | .swap i j => e.rules.control == .swap && [i+1,i+e.grid.row,i-1,i-e.grid.row].contains j && b.loose i && b.loose j &&
    (e.special (b.piece.getD i 0) (b.piece.getD j 0) || let ps := b.piece.swapIfInBounds i j; e.grid.matchedAt e.rules.find ps i || e.grid.matchedAt e.rules.find ps j)
  | .tap i => match e.rules.control with
    | .tap least => b.loose i && ((e.power? (b.piece.getD i 0)).isSome || least ≤ (e.grid.group b.piece i).length)
    | _ => false
  | .draw l => match e.rules.control with
    | .draw least diagonal => least ≤ l.length && l.all (fun i => b.loose i && colorOf (b.piece.getD i 0) != 0) && l.eraseDups.length == l.length && path e b diagonal l
    | _ => false
  | .drop l => match e.rules.control with
    | .drop count => l.length == count && (l.map (·.2)).isPerm b.hand &&
      match l with
      | [(x,_)] => (e.landing b x).isSome
      | [(x,_),(y,_)] => (x == y || x+1 == y || y+1 == x) && (e.landing b y).isSome &&
        (e.landing b x).any fun i => x != y || (e.landing {b with piece := b.piece.setIfInBounds i 1} x).isSome
      | _ => false
    | _ => false

/-- Follow neighbors of one color. The result has all paths of exactly `n` more cells, but at most `most` of them. -/
private def paths (b : Board) (diagonal : Bool) (most : Nat) : Nat → List Nat → List (List Nat)
  | 0,l => [l]
  | n+1,l => ((e.grid.beside (l.headD 0) diagonal).filter fun j => b.loose j && !l.contains j && colorOf (b.piece.getD j 0) == colorOf (b.piece.getD (l.headD 0) 0)).foldl
      (fun out j => if most ≤ out.length then out else out ++ paths b diagonal most n (j :: l)) []

/-- Make a drawn line longer while it can go on. -/
private def extend (b : Board) (diagonal : Bool) : Nat → List Nat → List Nat
  | 0,l => l
  | n+1,l => match (e.grid.beside (l.headD 0) diagonal).find? fun j => b.loose j && !l.contains j && colorOf (b.piece.getD j 0) == colorOf (b.piece.getD (l.headD 0) 0) with
    | some j => extend b diagonal n (j :: l) | none => l

/-- Legal acts of the player. The list is complete for swaps, taps and drops. For drawn lines it holds the first shortest lines from each cell and one long line for each of them. -/
def acts (b : Board) : List Act :=
  let g := e.grid
  let all : List Act := match e.rules.control with
  | .swap => g.cells.toList.flatMap fun i => [.swap i (i+1),.swap i (i+g.row)]
  | .tap _ => g.cells.toList.map .tap
  | .draw least diagonal => (g.cells.toList.flatMap fun i => if colorOf (b.piece.getD i 0) == 0 then [] else
      (paths e b diagonal 4 (least-1) [i]).flatMap fun l => [.draw l.reverse,.draw (extend e b diagonal g.cells.size l).reverse]).eraseDups
  | .drop _ =>
    let columns := List.range e.level.width
    match b.hand with
    | [a] => columns.map fun x => .drop [(x,a)]
    | [a,c] => (columns.flatMap fun x => [.drop [(x,a),(x,c)],.drop [(x,c),(x,a)],.drop [(x,a),(x+1,c)],.drop [(x,c),(x+1,a)]]).eraseDups
    | _ => []
  all.filter (e.legal b)

/-- `acts` lists only legal acts. -/
theorem acts_legal {b : Board} {a : Act} (h : a ∈ e.acts b) : e.legal b a = true := (List.mem_filter.mp h).2

/-- The cells that a swap of a power hits, and the board with the powers that a pair makes. The second piece lies in `j` after the swap. -/
def combine (b : Board) (i j : Nat) : Board × List Nat :=
  let p := b.piece.getD i 0; let q := b.piece.getD j 0
  let clear := (b.piece.setIfInBounds i 0).setIfInBounds j 0
  let own (p : Nat) (color : Option Nat) : List Nat := match e.power? p with | some x => e.area clear j x.area color | none => []
  -- A gray partner has no color, so the most frequent one counts.
  let partner (p : Nat) : Option Nat := if colorOf p == 0 then none else some (colorOf p)
  if kindOf p == 0 || kindOf q == 0 then
    let (t,x) := if kindOf p == 0 then (p,q) else (q,p)
    ({b with piece := clear},i :: j :: own x (some (colorOf t)))
  else
    let b := b.add .pair
    let (lo,hi) := if kindOf p ≤ kindOf q then (p,q) else (q,p)
    let entry : Option Pair := (e.rules.pairs.find? fun k => k.1 == (kindOf lo,kindOf hi) || k.1 == (kindOf hi,kindOf lo)).map (·.2)
    match entry with
    | some (.hit l) => ({b with piece := clear},i :: j :: l.flatMap fun a => e.area clear j a (some (max (colorOf p) (colorOf q))))
    | some (.turn l) =>
      let c := max (colorOf p) (colorOf q)
      let cells := e.grid.ofColor clear c
      ({b with piece := cells.zipIdx.foldl (fun ps (k,n) => ps.setIfInBounds k (tile c (l.getD (n%max 1 l.length) 0))) clear},i :: j :: cells)
    | none => ({b with piece := clear},i :: j :: own p (partner q) ++ own q (partner p))

/-- The first step of a legal act, before anything falls. -/
def first (b : Board) : Act → Board
  | .swap i j =>
    if e.special (b.piece.getD i 0) (b.piece.getD j 0) then
      let (c,hits) := e.combine b i j
      -- The two pieces count as cleared tiles.
      let own := [b.piece.getD i 0,b.piece.getD j 0].foldl (fun b p => let b := b.add .tile; if colorOf p == 0 then b else b.add (.color (colorOf p))) c
      let own := [b.piece.getD i 0,b.piece.getD j 0].foldl (fun b p => if kindOf p == 0 then b else b.add (.fired (kindOf p))) own
      e.burst own hits [] []
    else let c := {b with piece := b.piece.swapIfInBounds i j}; e.burst c [] (e.found c) [j,i]
  | .tap i => if (e.power? (b.piece.getD i 0)).isSome then e.burst b [i] [] [] else e.burst b [] [⟨e.grid.group b.piece i,none⟩] [i]
  | .draw l => e.burst b [] [⟨l,none⟩] l.reverse
  | .drop l => {b with piece := l.foldl (fun ps (x,t) => match e.landing {b with piece := ps} x with | some i => ps.setIfInBounds i t | none => ps) b.piece,hand := []}

/-- New tiles for the hand of a drop game. -/
def deal (b : Board) : Board := match e.rules.control with
  | .drop count => (List.range count).foldl (fun b k => let (t,d) := e.next k b.dice; {b with hand := b.hand ++ [t],dice := d}) {b with hand := []}
  | _ => b

/-- Play an act to its end. An illegal act gives no result. -/
def play? (b : Board) (a : Act) : Option Settled :=
  if e.legal b a then
    let c := e.first b a
    let (d,far) := e.fall c
    -- Without new tiles the cascade can use all the fuel that it needs.
    let r := e.settle [] d (if e.rules.refill then e.rules.most else max e.rules.most d.weight)
    some {board := e.deal r.board,steps := ⟨c.count .tile-b.count .tile,far⟩ :: r.steps,calm := r.calm}
  else none

theorem play?_isSome (b : Board) (a : Act) : (e.play? b a).isSome = e.legal b a := by unfold play?; split <;> simp_all

/-- An act that ends calmly leaves no match. -/
theorem play?_calm {b : Board} {a : Act} {r : Settled} (h : e.play? b a = some r) (calm : r.calm = true) : e.found r.board = [] := by
  unfold play? at h
  split at h
  · cases h
    have := e.settle_calm calm
    unfold deal
    split
    · rename_i count _
      have keep (l : List Nat) (b : Board) : (l.foldl (fun b k => let (t,d) := e.next k b.dice; {b with hand := b.hand ++ [t],dice := d}) b).piece = b.piece := by
        induction l generalizing b with
        | nil => rfl
        | cons x l ih => simp only [List.foldl_cons]; rw [ih]
      simpa [found,keep] using this
    · exact this
  · cases h

/-- Without new tiles each act comes to its end. With new tiles nobody can promise this, so read `calm`. -/
theorem play?_ends (still : e.rules.refill = false) {b : Board} {a : Act} {r : Settled} (h : e.play? b a = some r) : r.calm = true := by
  unfold play? at h
  split at h
  · cases h
    simp only [still]
    exact e.settle_ends still (Nat.le_max_right ..)
  · cases h

/-! ## Start and shuffle -/

/-- A board from which the player can go on: no match lies ready, and an act is legal. -/
def ready (b : Board) : Bool := (e.found b).isEmpty && !(e.acts b).isEmpty

/-- The tile makes a line of three with the two tiles before it, to the left or above. -/
def twin (ps : Array Nat) (i : Nat) : Bool := let c := colorOf (ps.getD i 0)
  c != 0 && [1,e.grid.row].any fun d => colorOf (ps.getD (i-d) 0) == c && colorOf (ps.getD (i-2*d) 0) == c

/-- Give spot `k` a tile by chance from the spots that have none yet, and draw again while it makes a line. -/
def seat (spots : Array Nat) (k : Nat) (ps : Array Nat) (d : Dice) : Nat → Array Nat × Dice
  | 0 => (ps,d)
  | n+1 =>
    let r := d.roll (spots.size-k)
    let qs := ps.swapIfInBounds (spots.getD k 0) (spots.getD (k+r.1) 0)
    if e.twin qs (spots.getD k 0) then seat spots k qs r.2 n else (qs,r.2)

/-- Exchange the listed cells by chance. The cells get their new tiles in the order of the list. -/
def mix (spots : Array Nat) (b : Board) : Board :=
  let r := (List.range spots.size).foldl (fun s k => e.seat spots k s.1 s.2 12) (b.piece,b.dice)
  {b with piece := r.1,dice := r.2}

/-- Mix the loose tiles without a power until the board is ready. `none` says that no order was found in `tries` tries. It does not prove that none exists. -/
def shuffle? (b : Board) (tries : Nat := 100) : Option Board :=
  let spots := e.grid.cells.filter fun i => b.loose i && kindOf (b.piece.getD i 0) == 0 && b.piece.getD i 0 != dropPiece
  go spots b tries
where
  go (spots : Array Nat) (b : Board) : Nat → Option Board
  | 0 => none
  | n+1 => let c := e.mix spots b; if e.ready c then some c else go spots c n

private theorem swap_perm (ps : Array Nat) (i j : Nat) : (ps.swapIfInBounds i j).Perm ps := by
  simp only [Array.swapIfInBounds]
  split
  · split
    · exact Array.swap_perm ..
    · exact Array.Perm.refl _
  · exact Array.Perm.refl _

private theorem seat_perm (spots : Array Nat) (k n : Nat) (ps : Array Nat) (d : Dice) : (e.seat spots k ps d n).1.Perm ps := by
  induction n generalizing ps d with
  | zero => exact Array.Perm.refl _
  | succ n ih =>
    unfold seat
    simp only
    split
    · exact (ih _ _).trans (swap_perm ..)
    · exact swap_perm ..

private theorem mix_perm (spots : Array Nat) (b : Board) : (e.mix spots b).piece.Perm b.piece := by
  suffices h : ∀ (l : List Nat) (s : Array Nat × Dice), (l.foldl (fun s k => e.seat spots k s.1 s.2 12) s).1.Perm s.1 from h _ (b.piece,b.dice)
  intro l
  induction l with
  | nil => exact fun _ => Array.Perm.refl _
  | cons k l ih => exact fun s => (ih _).trans (e.seat_perm ..)

/-- A shuffled board is ready and has the same tiles. -/
theorem shuffle?_ready {b c : Board} {tries : Nat} (h : e.shuffle? b tries = some c) : e.found c = [] ∧ e.acts c ≠ [] ∧ c.piece.Perm b.piece := by
  unfold shuffle? at h
  generalize (e.grid.cells.filter _) = spots at h
  suffices all : ∀ n b, shuffle?.go e spots b n = some c → e.ready c = true ∧ c.piece.Perm b.piece by
    obtain ⟨r,p⟩ := all _ _ h
    simp only [ready,Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff] at r
    exact ⟨r.1,r.2,p⟩
  intro n
  induction n with
  | zero => intro b h; cases h
  | succ n ih =>
    intro b h
    simp only [shuffle?.go] at h
    split at h
    · rename_i ok; cases h; exact ⟨ok,e.mix_perm spots b⟩
    · obtain ⟨r,p⟩ := ih _ h; exact ⟨r,p.trans (e.mix_perm spots b)⟩

/-- Fill the open cells with single tiles, so that no line of three lies ready. -/
def fill (dice : Dice) : Board := Id.run do
  let g := e.grid; let l := e.level
  let layer (zs : List (Zone × Nat)) : Array Nat := (Array.range g.size).map fun i =>
    if g.open_.getD i false then ((zs.find? fun (z,_) => z.has (i%g.row-1) (i/g.row-1)).map (·.2)).getD 0 else 0
  let mut b : Board := {piece := Array.replicate g.size 0,under := layer l.under,crate := layer l.crates,clamp := layer l.clamps,got := Array.replicate (19+e.rules.powers.length) 0,dice}
  for i in g.cells do if b.crate.getD i 0 == 0 && l.bare < i/g.row then
    let twin (d : Nat) : Nat := let c := b.piece.getD (i-d) 0; if c != 0 && b.piece.getD (i-2*d) 0 == c then c else 0
    let mut (t,d) := e.next (i%g.row-1) b.dice
    for _ in [0:30] do
      if t == twin 1 || t == twin g.row then (t,d) := e.next (i%g.row-1) d
    b := {b with piece := b.piece.setIfInBounds i t,dice := d}
  for x in l.drops do
    if let some (top,_) := g.ends.find? fun (a,_) => a%g.row == x+1 then b := {b with piece := b.piece.setIfInBounds top dropPiece}
  -- A clamp needs a tile.
  let clamp := b.clamp.mapIdx fun i n => if b.piece.getD i 0 == 0 then 0 else n
  return e.deal {b with clamp}

/-- The start board for some dice. `none` says that no ready board was found. -/
def start? (dice : Dice) : Option Board := let b := e.fill dice; if e.ready b then some b else e.shuffle? b

/-- A start board has no ready match and at least one legal act. -/
theorem start?_ready {dice : Dice} {b : Board} (h : e.start? dice = some b) : e.found b = [] ∧ e.acts b ≠ [] := by
  unfold start? at h
  simp only at h
  split at h
  · rename_i ok
    cases h
    simp only [ready,Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
    exact ok
  · exact ⟨(e.shuffle?_ready h).1,(e.shuffle?_ready h).2.1⟩

end Engine
end Gamelib.TileMatch
