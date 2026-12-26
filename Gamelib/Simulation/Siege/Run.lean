import Gamelib.Simulation.Siege.Tick

/-! Games of `Siege`: a player and the world take turns. Pauses and double speed change nothing, and the events explain each coin. A report gives the result of each wave. -/

namespace Gamelib.Siege
variable {S : Type}

/-! ## Players and runs -/

/-- A player sees the world and has a memory of the type `M`. -/
abbrev Player (S M : Type) := World S → M → List Command × M

/-- A game with everything that has happened. -/
structure Run (S M : Type) where
  world : World S
  mind : M
  deals : Array (Timed Nat Deal) := #[]
  log : Array (Timed Nat Event) := #[]
  deriving Inhabited

variable {M : Type}

/-- One tick: the player acts, and then the world moves. A finished game does not change. -/
def step (g : @& Siege) (r : @& Rules S) (f : Field) (player : Player S M) (x : Run S M) : Run S M :=
  if x.world.over.isSome then x else
  let t := x.world.time
  let (commands,mind) := player x.world x.mind
  let y := commands.foldl (g.command r f) (x.world,#[])
  let z := g.advance r y.1
  let log := z.2.reverse
  {world := {z.1 with gold := y.1.gold+(log.map fun e => e.gain).sum}, mind, deals := x.deals ++ y.2.map fun d => ⟨t,d⟩, log := x.log ++ (log.map fun e => (⟨t,e⟩ : Timed Nat Event)).toArray}

def begin_ (g : @& Siege) (r : @& Rules S) (f : Field) (mind : M) : Run S M := {world := g.start r f, mind}

/-- Play `n` ticks. The loop ends with the game. -/
def run (g : @& Siege) (r : @& Rules S) (f : Field) (player : Player S M) : Nat → Run S M → Run S M
  | 0,x => x
  | n+1,x => if x.world.over.isSome then x else run g r f player n (g.step r f player x)

theorem run_over {g : Siege} {r : Rules S} {f : Field} {player : Player S M} {x : Run S M} (h : x.world.over.isSome) (n : Nat) : g.run r f player n x = x := by
  cases n <;> simp [run,h]

/-- A pause at any tick changes nothing. -/
theorem run_append (g : Siege) (r : Rules S) (f : Field) (player : Player S M) (a b : Nat) (x : Run S M) :
    g.run r f player (a+b) x = g.run r f player b (g.run r f player a x) := by
  induction a generalizing x with
  | zero => simp [run]
  | succ a ih =>
    by_cases h : x.world.over.isSome
    · rw [run_over h,run_over h,run_over h]
    · rw [Nat.succ_add]; simp only [run,h]; exact ih _

/-- A picture can play any number of ticks: none in a pause, one at usual speed and two at double speed. Only the sum counts, if the player gives the same commands in the same ticks. -/
theorem run_frames (g : Siege) (r : Rules S) (f : Field) (player : Player S M) (frames : List Nat) (x : Run S M) :
    frames.foldl (fun x n => g.run r f player n x) x = g.run r f player frames.sum x := by
  induction frames generalizing x with
  | nil => simp [run]
  | cons n l ih => simp only [List.foldl_cons,List.sum_cons,ih,run_append]

/-- The gold of a run that its events explain. -/
def Run.flow (x : Run S M) : Int := (x.deals.toList.map fun d => d.event.gold).sum+(((x.log.toList.map fun e => e.event.gain).sum : Nat) : Int)

private theorem commands_gold (g : Siege) (r : Rules S) (f : Field) (l : List Command) (x : World S × Array Deal) :
    ((l.foldl (g.command r f) x).1.gold : Int)-((l.foldl (g.command r f) x).2.toList.map fun d => d.gold).sum = x.1.gold-(x.2.toList.map fun d => d.gold).sum := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons,ih]
    cases c with
    | order o => have := g.deal_gold r f x.1 o; simp only [command,Array.toList_push,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil]; omega
    | cast => rfl
    | call => rfl

theorem step_account (g : Siege) (r : Rules S) (f : Field) (player : Player S M) (x : Run S M) :
    ((g.step r f player x).world.gold : Int)-(g.step r f player x).flow = x.world.gold-x.flow := by
  unfold step
  split
  · rfl
  · have := commands_gold g r f (player x.world x.mind).1 (x.world,#[])
    simp only [Run.flow,Array.toList_append,Array.toList_map,List.map_append,List.sum_append,List.map_map,Function.comp_def] at this ⊢
    simp only [Int.natCast_add,List.map_nil,List.sum_nil] at this ⊢
    omega

/-- No coin appears or vanishes: the gold is the gold of the start, plus all sales and rewards, minus all prices. -/
theorem account (g : Siege) (r : Rules S) (f : Field) (player : Player S M) (n : Nat) (mind : M) :
    ((g.run r f player n (g.begin_ r f mind)).world.gold : Int) = f.gold+(g.run r f player n (g.begin_ r f mind)).flow := by
  have key : ∀ n (x : Run S M), ((g.run r f player n x).world.gold : Int)-(g.run r f player n x).flow = x.world.gold-x.flow := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      by_cases h : x.world.over.isSome
      · rw [run_over h]
      · simp only [run,h]; exact (ih _).trans (step_account g r f player x)
  have := key n (g.begin_ r f mind)
  have zero : (g.begin_ r f mind).flow = 0 := rfl
  have gold : (g.begin_ r f mind).world.gold = f.gold := rfl
  rw [zero,gold] at this
  omega

/-! ## Results -/

/-- `lost` and `gold` hold the lives and the gold before the reward for each wave that ended, and `times` the ticks from its start. The wave of a defeat has no entry in `gold` and `times`, so do not compare them by position with `lost` in a lost game.
`ended` is false if the limit of ticks stopped the game. Such a game counts as not won, but it is no defeat. -/
structure Report where
  won : Bool
  ended : Bool
  lives : Nat
  stars : Nat := 0
  ticks : Nat
  lost : List Nat := []
  gold : List Nat := []
  times : List Nat := []
  /-- The number of all waves. -/
  waves : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Run.report (x : Run S M) (f : Field) : Report :=
  let (lost,gold,times,now,_) := x.log.foldl (init := (([] : List Nat),([] : List Nat),([] : List Nat),0,0)) fun (lost,gold,times,now,from_) e => match e.event with
    | .began _ => (lost,gold,times,now,e.atTime)
    | .leaked _ c => (lost,gold,times,now+c,from_)
    | .cleared _ g _ => (now :: lost,g :: gold,(e.atTime-from_) :: times,0,from_)
    | .lost => (now :: lost,gold,times,0,from_)
    | _ => (lost,gold,times,now,from_)
  let _ := now
  let won := x.world.over == some true
  {won, ended := x.world.over.isSome, lives := x.world.lives, stars := if won then f.stars.countP (· ≤ x.world.lives) else 0, ticks := x.world.time, lost := lost.reverse, gold := gold.reverse, times := times.reverse, waves := f.waves.length}

/-- Lives lost, and a full set of lives for each wave that did not end. A search can make this number smaller, also in games that are lost. -/
def Report.loss (r : Report) (f : Field) : Nat := (f.lives-r.lives)+f.lives*(r.waves-r.gold.length)

/-- The kinds of towers that the player has built, also those that the player has sold, in rising order. -/
def Run.built (x : Run S M) : List Nat := (x.deals.toList.filterMap fun d => match d.event with | .built _ k _ => some k | _ => none).eraseDups.mergeSort

/-- The damage of each kind of tower, in the order of the first shot. Skills do not count. -/
def Run.dealt (x : Run S M) : List (Nat × Nat) := x.log.foldl (init := []) fun l e => match e.event with
  | .shot _ k _ _ n => if l.any (·.1 = k) then l.map fun p => if p.1 = k then (k,p.2+n) else p else l ++ [(k,n)]
  | _ => l

end Gamelib.Siege
