import Gamelib.Verification.Balance.Strong.Learn

/-! A search for weak spots in a game with roles. A role is a side, a character, a team or an opening. Give a `Roles` with the names, the usual player of each role, its `Knob`s and one game with a
seed. Then ask three questions.

* `Roles.alone` tunes one role against the usual players of the others.
* `Roles.league` tunes all roles in turn against the old and new players of the others.
* `Roles.table` plays all pairs with fixed players.

`sift` and `trade` search among whole choices, such as the members of a team, where no number can go up or down.

All budgets count games and not time, so a result is the same on each computer. All tests use seeds that no search used. A search that finds nothing is not a proof: a greater budget, another knob
or a person can still find a weak spot.

Store the tuned players as data in a design and check only them. A search is too slow for a build. Put searches behind functions, because a compiled program computes all constants at its start in
one thread. -/

namespace Gamelib.Lab
variable {P W A : Type}

/-! ## Makers of knobs -/

/-- A field with a natural number. `low` must not be negative. -/
def Knob.nat (name : String) (low high : Nat) (get : P → Nat) (set : P → Nat → P) : Knob P :=
  {name,low,high,get := fun p => get p,set := fun p x => set p x.toNat}
/-- A field that is on or off. -/
def Knob.flag (name : String) (get : P → Bool) (set : P → Bool → P) : Knob P :=
  {name,low := 0,high := 1,get := fun p => if get p then 1 else 0,set := fun p x => set p (x != 0)}
/-- A field with one of the values `options`. The number of the knob is the place in the list. A value outside the list has the place after the last one, and `outside` names the knob. -/
def Knob.choice [BEq A] (name : String) (options : List A) (get : P → A) (set : P → A → P) : Knob P where
  name
  low := 0
  high := (options.length-1 : Nat)
  get p := options.findIdx (· == get p)
  set p x := (options[x.toNat]?).elim p (set p)
/-- Entry `i` of a list of numbers. An entry that does not exist reads as zero and stays missing. -/
def Knob.entry (name : String) (i : Nat) (low high : Int) (get : P → Array Int) (set : P → Array Int → P) : Knob P :=
  {name,low,high,get := fun p => (get p).getD i 0,set := fun p x => set p ((get p).setIfInBounds i x)}

/-! ## Budgets -/

namespace Practice
/-- The same search with as many rounds as fit in a budget of games. The test is not in the budget. -/
def within (c : Practice) (games : Nat) : Practice := {c with rounds := games/((c.brood+1)*c.runs)}
theorem within_games (c : Practice) (n : Nat) : (c.within n).games ≤ n := by
  unfold within games
  simp only [Nat.mul_assoc]
  exact Nat.div_mul_le_self _ _
/-- The search number `i` of a series. Each one has its own seeds. -/
def part (c : Practice) (i : Nat) : Practice := {c with first := c.first+i*(c.rounds*c.runs)}
/-- The seed of game `k` in round `r` of search `i` is never a seed that comes after `n` searches. -/
theorem part_apart (c : Practice) {n i r k j : Nat} (hi : i < n) (hr : r < c.rounds) (hk : k < c.runs) :
    (c.part i).first+r*c.runs+k ≠ (c.part n).first+j := by
  have a : (r+1)*c.runs ≤ c.rounds*c.runs := Nat.mul_le_mul_right _ hr
  have b : (i+1)*(c.rounds*c.runs) ≤ n*(c.rounds*c.runs) := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at a b
  simp only [part]
  omega
/-- Share the games of a round among `parts` opponents. The answer is the opponent and the seed of the game. All opponents see the same seeds, so a player who changes the seat with the seed plays
both seats against each one. -/
def split (c : Practice) (parts s : Nat) : Nat × Nat := let k := (s-c.first)%c.runs; (k%parts,s-k+k/parts)
/-- The new seed is not greater, so a search with `split` stays before the seeds of the test. -/
theorem split_le (c : Practice) (parts s : Nat) : (c.split parts s).2 ≤ s := by
  have h : (s-c.first)%c.runs ≤ s := Nat.le_trans (Nat.mod_le _ _) (Nat.sub_le _ _)
  have := Nat.div_le_self ((s-c.first)%c.runs) parts
  simp only [split]
  omega
end Practice

/-! ## Results -/

/-- One finished game: the points of the first player, with 1000 for a win and -1000 for a defeat, and whether the clock of the rules ended it. -/
structure Scored where
  points : Int := 0
  clock : Bool := false
  deriving Repr, DecidableEq, Inhabited
/-- `none` is a draw. -/
def Scored.of (won : Option Bool) (clock : Bool := false) : Scored := {points := won.elim 0 fun w => if w then 1000 else -1000,clock}

/-- The points of many games, with the draws and the games that the clock ended. A share near one half can hide a game in which nothing happens, so read all three. -/
structure Showing where
  score : ScoreSum := {}
  draws : Nat := 0
  clocks : Nat := 0
  deriving Repr, DecidableEq, Inhabited
namespace Showing
def add (s : Showing) (x : Option Scored) : Showing :=
  {score := s.score.add (x.map (·.points)),draws := s.draws+if x.any (·.points = 0) then 1 else 0,clocks := s.clocks+if x.any (·.clock) then 1 else 0}
def of (l : List (Option Scored)) : Showing := l.foldl add {}
/-- The share of won games. A draw counts one half. -/
def share (s : Showing) : Rat := s.score.share
/-- The share of draws among the finished games. -/
def drawn (s : Showing) : Rat := (s.draws : Rat)/(max 1 s.score.games : Nat)
/-- The share of games that the clock ended among the finished games. -/
def timed (s : Showing) : Rat := (s.clocks : Rat)/(max 1 s.score.games : Nat)
/-- The share in percent, where a draw counts one half, then the draws, the ends by the clock and the stopped games if there are any. -/
def text (s : Showing) : String :=
  let pc (x : Rat) : String := toString (100*x+1/2).floor
  pc s.share ++ (if s.draws = 0 then "" else s!" draws {pc s.drawn}") ++ (if s.clocks = 0 then "" else s!" clock {pc s.timed}") ++ if s.score.stopped = 0 then "" else s!" stopped {s.score.stopped}"
end Showing

/-! ## Roles -/

/-- A game between two of several roles. The player `P` holds the numbers of a computer player. -/
structure Roles (W P : Type) where
  names : List String
  /-- What all games read and no game changes, such as rules or a ground with its ways. It is made once. -/
  world : W
  /-- The usual player of a role. -/
  start : Nat → P
  knobs : Nat → List (Knob P)
  /-- `play world i p j q seed` is a game of `p` in role `i` against `q` in role `j`, from the view of `p`. Let the seed choose who starts, for example by `seed%2`. A game that the limit stopped
  gives `none`. -/
  play : W → Nat → P → Nat → P → Nat → Option Scored
  /-- The opponents of a role. A list with the role itself includes the mirror. -/
  foes : Nat → List Nat := fun _ => List.range names.length

namespace Roles
variable (g : Roles W P)
def usual : Array P := (Array.range g.names.length).map g.start
/-- One pair of players. -/
def pair (runs i : Nat) (p : P) (j : Nat) (q : P) (first : Nat := 0) (tasks : Nat := 8) : Showing :=
  .of (sweep runs (fun k => g.play g.world i (anew p) j (anew q) (first+k)) tasks)
/-- The results of one player against the players `field` of its foes, with the number of each foe. All foes see the same seeds. -/
def row (runs i : Nat) (p : P) (field : Array P) (first : Nat := 0) (tasks : Nat := 8) : List (Nat × Showing) :=
  (g.foes i).map fun j => (j,g.pair runs i p j (field.getD j (g.start j)) first tasks)
/-- All roles against all their foes. For tuned players, give a `first` behind the seeds of their search. -/
def table (runs : Nat) (field : Array P := g.usual) (first : Nat := 0) (tasks : Nat := 8) : List (List (Nat × Showing)) :=
  (List.range g.names.length).map fun i => g.row runs i (field.getD i (g.start i)) field first tasks

/-- The mean share of a row, where each foe counts the same. An empty row gives one half. -/
def mean (l : List (Nat × Showing)) : Rat := if l.isEmpty then 1/2 else (l.map (·.2.share)).sum/(l.length : Nat)
/-- The hardest foe and the share against it. A player with a worst share above one half beats all foes, so no answer to it exists in this field. -/
def worst (l : List (Nat × Showing)) : Option (Nat × Rat) := (l.map fun (j,s) => (j,s.share)).foldl (init := none) fun b x => if b.any (·.2 ≤ x.2) then b else some x
theorem worst_le {l : List (Nat × Showing)} {j : Nat} {x : Rat} (h : worst l = some (j,x)) : ∀ r ∈ l, x ≤ r.2.share := by
  have go (l : List (Nat × Rat)) (b : Option (Nat × Rat)) {j x} (h : l.foldl (fun b x => if b.any (·.2 ≤ x.2) then b else some x) b = some (j,x)) :
      (∀ y ∈ b, x ≤ y.2) ∧ ∀ y ∈ l, x ≤ y.2 := by
    induction l generalizing b with
    | nil => simp_all
    | cons a l ih =>
      rw [List.foldl_cons] at h
      have ⟨h1,h2⟩ := ih _ h
      split at h1
      · rename_i hb
        obtain ⟨y,rfl,hy⟩ : ∃ y, b = some y ∧ y.2 ≤ a.2 := by cases b <;> simp_all
        have := h1 y rfl
        exact ⟨h1,by intro z hz; rcases List.mem_cons.mp hz with rfl | hz; exact Rat.le_trans this hy; exact h2 z hz⟩
      · rename_i hb
        have ha := h1 a rfl
        refine ⟨?_,by intro z hz; rcases List.mem_cons.mp hz with rfl | hz; exact ha; exact h2 z hz⟩
        intro y hy
        cases hy
        simp only [Option.any_some,decide_eq_true_eq] at hb
        exact Rat.le_trans ha (Rat.le_of_lt (Rat.not_le.mp hb))
  intro r hr
  exact (go _ none h).2 (r.1,r.2.share) (List.mem_map.mpr ⟨r,hr,rfl⟩)

/-- One line for each role with the results against each foe. -/
def text (t : List (List (Nat × Showing))) : List String :=
  t.zipIdx.map fun (l,i) => s!"{g.names.getD i ""}: " ++ ", ".intercalate (l.map fun (j,s) => s!"{g.names.getD j ""} {s.text}")
/-- The knobs of a role that differ from the usual player, with the old and the new value. -/
def changes (i : Nat) (p : P) : List (String × Int × Int) := ((g.knobs i).map fun k => (k.name,k.get (g.start i),k.get p)).filter fun (_,a,b) => a != b

/-- What a tuned player of one role wins. -/
structure Alone (P : Type) where
  best : P
  /-- The usual player and the tuned one against each foe, on the seeds of the test. -/
  before : List (Nat × Showing)
  after : List (Nat × Showing)
  deriving Inhabited
/-- Tune one role while all others stay as they are. The search asks for the greatest mean over the foes, and the test plays `c.check` games against each foe on later seeds. Give `runs` as a
multiple of twice the number of foes. -/
def alone (i : Nat) (c : Practice := {}) (field : Array P := g.usual) : Alone P :=
  let l := (g.foes i).toArray
  let play (p : P) (s : Nat) : Option Int := let (n,s) := c.split l.size s; let j := l.getD n i; (g.play g.world i p j (anew (field.getD j (g.start j))) s).map (·.points)
  let best := if l.isEmpty then g.start i else sharpen (g.knobs i) (g.start i) play c
  {best,before := g.row c.check i (g.start i) field c.fresh c.tasks,after := g.row c.check i best field c.fresh c.tasks}

/-- The players of all roles after some generations. -/
structure Season (P : Type) where
  /-- The players of each role, the newest one first. The usual player is the last one. -/
  pools : Array (List P)
  /-- The table of the newest players at the start and after each generation. All tables use the same seeds, and no search used them. -/
  tables : List (List (List (Nat × Showing)))
  deriving Inhabited
/-- Tune all roles in turn. In each generation each role answers the players that all foes had before it, and the newest one of them counts twice. `memory` is the
greatest number of players of a foe, with the newest one, and at least one. The new player always enters, so read the tables: a share that swings shows roles that answer each other, and a share that
stays shows a gap. Give `runs` as a multiple of twice the foes times `memory+1`. -/
def league (generations : Nat) (c : Practice := {}) (memory : Nat := 3) : Season P :=
  let n := g.names.length
  let test := c.part (generations*n)
  let newest (pools : Array (List P)) : Array P := pools.mapIdx fun i l => l.headD (g.start i)
  let look (pools : Array (List P)) := g.table c.check (newest pools) test.first c.tasks
  let pools := g.usual.map ([·])
  (List.range generations).foldl (init := {pools,tables := [look pools]}) fun s k =>
    let next := s.pools.mapIdx fun i l =>
      let c := c.part (k*n+i)
      let rivals := ((g.foes i).flatMap fun j => let l := (s.pools.getD j []).take (max 1 memory); (l.head?.toList ++ l).map (j,·)).toArray
      let last := l.headD (g.start i)
      let play (p : P) (s : Nat) : Option Int :=
        let (m,s) := c.split rivals.size s
        (rivals[m]?).elim none fun (j,q) => (g.play g.world i p j (anew q) s).map (·.points)
      (if rivals.isEmpty then last else sharpen (g.knobs i) last play c) :: l
    {pools := next,tables := s.tables ++ [look next]}
end Roles

/-! ## Whole choices -/

/-- The budget of `sift`. The first heat gives each candidate `runs` games. Each heat keeps one of `cut` candidates, and the next heat gives them `cut` times as many games. The test plays `check`
games on later seeds. -/
structure Heats where
  runs : Nat := 20
  cut : Nat := 4
  heats : Nat := 3
  check : Nat := 1000
  first : Nat := 0
  tasks : Nat := 8
  deriving Repr, DecidableEq, Inhabited
namespace Heats
/-- The first seed of heat `i`. -/
def start (h : Heats) : Nat → Nat
  | 0 => h.first
  | i+1 => h.start i+h.runs*h.cut^i
/-- The first seed of the test. -/
def fresh (h : Heats) : Nat := h.start h.heats
def next (h : Heats) : Heats := {h with first := h.fresh+h.check}
theorem start_mono (h : Heats) {i j : Nat} (hij : i ≤ j) : h.start i ≤ h.start j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
/-- No game of a heat has a seed of the test. -/
theorem apart (h : Heats) {i k j : Nat} (hi : i < h.heats) (hk : k < h.runs*h.cut^i) : h.start i+k ≠ h.fresh+j := by
  have : h.start (i+1) ≤ h.fresh := h.start_mono hi
  simp only [start] at this
  omega
end Heats

/-- The places of the candidates after all heats, the best one first. -/
private def ranked (cands : Array P) (play : P → Nat → Option Int) (h : Heats) : List Nat :=
  (List.range h.heats).foldl (init := List.range cands.size) fun left i =>
    let l := left.toArray
    let runs := h.runs*h.cut^i
    let first := h.start i
    let points := (sweep (l.size*runs) (fun k => match cands[l.getD (k/runs) 0]? with
      | some p => (play (anew p) (first+k%runs)).getD (-1000)
      | none => -1000) h.tasks).toArray
    let rows := left.zipIdx.map fun (c,n) => (c,(points.extract (n*runs) ((n+1)*runs)).foldl (· + ·) 0)
    -- The sort keeps the order of equal sums, so the earlier candidate wins a tie.
    ((rows.mergeSort fun a b => b.2 ≤ a.2).take ((left.length+h.cut-1)/max 1 h.cut)).map (·.1)

/-- A race among many whole choices, such as teams or openings: a few games for all, and many for the best. The answer has the survivors in the order of the last heat, with their results on new
seeds. The test does not change the order, so the first result is honest. The best candidate can lose by chance in the first heat: more `runs` make this rare. A stopped game counts as a loss. -/
def sift (cands : Array P) (play : P → Nat → Option Int) (h : Heats := {}) : List (P × ScoreSum) :=
  (ranked cands play h).filterMap fun i => cands[i]?.map fun p => (p,.run h.check (play p) h.fresh h.tasks)

/-- Change a whole choice step by step. `near p` lists the choices one step away, for example all teams with one other member. Each step is a race of the neighbours and the present choice, which
stands first. The search stops if the present choice wins, and after `steps` steps. A pair of changes that helps only together stays hidden. -/
def trade (steps : Nat) (start : P) (near : P → Array P) (play : P → Nat → Option Int) (h : Heats := {}) : Found P :=
  let (best,_) := (List.range steps).foldl (init := (start,false)) fun (p,done) k =>
    if done then (p,true) else
    let l := #[p] ++ near p
    match ranked l play {h with first := h.first+k*(h.fresh-h.first)} with
    | [] | 0 :: _ => (p,true)
    | i :: _ => (l.getD i p,false)
  let test := h.first+steps*(h.fresh-h.first)
  {best,before := .run h.check (play start) test h.tasks,after := .run h.check (play best) test h.tasks}

end Gamelib.Lab
