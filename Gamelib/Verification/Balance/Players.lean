import Gamelib.Verification.Balance.Match

/-! Computer players for any game that goes on in steps. Describe your game once with `Game`: who acts, what each side sees, one step and the end. Then use players that move by chance, take the best
next move, follow one simple idea, look ahead, make mistakes or react late. A player gets a view and never the state, so it cannot use a number that the view does not hold.

A game can have turns, two sides that act at the same time, or one player only. All rates hold for these simple players. They compare versions of a design and do not predict people. -/

namespace Gamelib.Lab

/-! ## The game -/

/-- Who acts in the next step. `first` is also the only player of a game for one. `nobody` lets time pass. -/
inductive Turn where
  | first | second | both | nobody
  deriving Repr, DecidableEq, Inhabited

def Turn.of (first : Bool) : Turn := if first then .first else .second
/-- This side acts. -/
def Turn.asks : Turn → Bool → Bool
  | .first,me => me | .second,me => !me | .both,_ => true | .nobody,_ => false

/-- How a game ended. -/
inductive End where
  | won (first : Bool) | draw
  deriving Repr, DecidableEq, Inhabited

/-- A game in steps. `S` is the whole state, `M` a move or an input, and `V` what one side sees. A side is `true` for the first one.
* `step` gets the move of each side. A side that does not act, or that finds no move, gives `none`. A game can use the dice here or keep its own dice in the state.
* `lead` is the lead of the first side for the course of the game.
* `past late me s` is a view that is `late` steps old. Give it if the state knows its past, because then no old views are stored.
* `mix old now` joins the old view of a late player with the present one, for example an old target with the present own position. -/
structure Game (S M V : Type) where
  turn : S → Turn := fun _ => .first
  view : Bool → S → V
  step : S → Option M → Option M → Dice → S × Dice
  over : S → Option End
  lead : S → Int := fun _ => 0
  past : Option (Nat → Bool → S → V) := none
  mix : V → V → V := fun old _ => old

/-! ## Players -/

/-- The mind of a player during one game: the own dice, the side and some numbers to remember. The dice are not those of the game, so a mistake changes no roll of the game. -/
structure Mind where
  dice : Dice
  first : Bool := true
  note : Array Int := #[]
  deriving Repr, Inhabited

def Mind.roll (m : Mind) (sides : Nat) : Nat × Mind := let (n,dice) := m.dice.roll sides; (n,{m with dice})
/-- New dice for a thought of the player. -/
def Mind.fork (m : Mind) : Dice × Mind := let (n,m) := m.roll (2^53); (.ofSeed n,m)

/-- A computer player. `late` is its reaction time in steps of the game. -/
structure Player (V M : Type) where
  name : String := ""
  choose : V → Mind → Option M × Mind
  late : Nat := 0

variable {S M V : Type}

/-- The entry with the greatest value. The first one wins a tie. Entries below `least` do not count. -/
def best? (l : Array M) (value : M → Int) (least : Option Int := none) : Option M :=
  (l.foldl (init := (none : Option (M × Int))) fun best x =>
    let v := value x
    if best.all (·.2 < v) && least.all (· ≤ v) then some (x,v) else best).map (·.1)

/-- The answer is an entry of the array, and it has at least the value `least`. -/
theorem best?_sound {l : Array M} {value : M → Int} {least : Option Int} {x : M} (h : best? l value least = some x) : x ∈ l ∧ ∀ n ∈ least, n ≤ value x := by
  obtain ⟨p,hp,rfl⟩ : ∃ p, l.foldl (init := (none : Option (M × Int)))
      (fun best x => let v := value x; if best.all (·.2 < v) && least.all (· ≤ v) then some (x,v) else best) = some p ∧ p.1 = x := by
    simpa [best?] using h
  refine Array.foldl_induction (motive := fun _ (b : Option (M × Int)) => ∀ p, b = some p → p.1 ∈ l ∧ ∀ n ∈ least, n ≤ value p.1) ?_ ?_ p hp
  · simp
  · intro i b ih p h
    dsimp only at h
    split at h
    · rename_i good
      cases h
      cases least <;> simp_all
    · exact ih p h

namespace Player

/-- Always the answer of one function. Use it for players with one simple idea. -/
def rule (name : String) (f : V → Option M) : Player V M := {name,choose := fun v m => (f v,m)}
/-- Each move with the same chance. -/
def chance (moves : V → Array M) (name : String := "chance") : Player V M := {name,choose := fun v m => let l := moves v; let (k,m) := m.roll l.size; (l[k]?,m)}
/-- The move with the greatest value, and the first one of equal moves. -/
def greedy (moves : V → Array M) (value : V → M → Int) (name : String := "greedy") (least : Option Int := none) : Player V M := {name,choose := fun v m => (best? (moves v) (value v) least,m)}
/-- A move by chance, in proportion to the weights. Without a positive weight there is no move. -/
def weighted (f : V → List (Nat × M)) (name : String := "weights") : Player V M := {name,choose := fun v m =>
  let l := f v
  let (k,m) := m.roll (l.foldl (· + ·.1) 0)
  (pick l k,m)}
where
  /-- The entry at the ticket `k`. -/
  pick : List (Nat × M) → Nat → Option M
    | [],_ => none
    | (w,x) :: l,k => if k < w then some x else pick l (k-w)

/-- In `percent` of 100 choices, the player chooses as `slip` does. -/
def errs (p : Player V M) (percent : Nat) (slip : Player V M) : Player V M :=
  let choose (v : V) (m : Mind) := let (k,m) := m.roll 100; if k < percent then slip.choose v m else p.choose v m
  {p with choose}
/-- Mistakes: in `percent` of 100 choices, take one of the moves by chance. -/
def slips (p : Player V M) (percent : Nat) (moves : V → Array M) : Player V M := p.errs percent (chance moves)
/-- The player sees each view with an error, such as a wrong place of a target. -/
def blurs (p : Player V M) (blur : V → Dice → V × Dice) : Player V M := {p with choose := fun v m => let (v,dice) := blur v m.dice; p.choose v {m with dice}}
/-- React `steps` steps late. -/
def reacts (p : Player V M) (steps : Nat) : Player V M := {p with late := steps}
def named (p : Player V M) (name : String) : Player V M := {p with name}
end Player

/-! ## One game -/

/-- A game that has ended, or that a limit stopped. -/
structure Run (S : Type) where
  state : S
  dice : Dice
  /-- The end, or `none` if the limit or `stop` came first. -/
  result : Option End
  steps : Nat
  /-- How often a side had to act and gave no move. -/
  empty : Nat := 0
  leads : Array Int := #[]
  /-- The first player of this record had the first seat of the game. -/
  began : Bool := true
  deriving Repr, Inhabited

namespace Run
variable {S T : Type}

/-- Change the state. Use `fun _ => ()` to drop large states before you keep many games. -/
def map (f : S → T) (r : Run S) : Run T := {state := f r.state,dice := r.dice,result := r.result,steps := r.steps,empty := r.empty,leads := r.leads,began := r.began}
def won (r : Run S) : Option Bool := match r.result with | some (.won first) => some first | _ => none
/-- The same game with the names of both players exchanged. -/
def mirror (r : Run S) : Run S := {r with result := r.result.map fun | .won first => .won !first | .draw => .draw,leads := r.leads.map (-·),began := !r.began}
end Run

/-- `Lab.rate` counts a stopped game as one half, like a draw. Read `Tally.stopped` too, because many stopped games look fair. `Lab.openers` gives the rate of the first seat. -/
instance {S : Type} : Match (Run S) := {won := Run.won,began := (·.began),course := fun r => ⟨r.leads.toList,r.won⟩}

/-- Write the present view into the ring of a late player and read the old one. Before `late` steps have passed, the player sees the start. -/
private def glance (g : Game S M V) (late : Nat) (me : Bool) (s : S) (t : Nat) (ring : Array V) : V × Array V :=
  let now := g.view me s
  if late = 0 then (now,ring) else
  match g.past with
  | some f => (g.mix (f late me s) now,ring)
  | none =>
    let size := late+1
    let ring := if ring.size < size then ring.push now else ring.setIfInBounds (t%size) now
    let old := ring.getD (if t < late then 0 else (t+1)%size) now
    (g.mix old now,ring)

/-- Play from a state until the end, until `stop` or for at most `limit` steps. `every` is the distance of two entries of the course in steps, and zero keeps no course. A late player stores `late+1`
views. -/
def Game.run (g : Game S M V) (a b : Player V M) (limit : Nat) (s : S) (dice : Dice) (one two : Mind) (every : Nat := 0) (stop : S → Bool := fun _ => false) : Run S := Id.run do
  let mut s := s
  let mut dice := dice
  let mut one := one
  let mut two := two
  let mut seenA : Array V := #[]
  let mut seenB : Array V := #[]
  let mut empty := 0
  let mut leads : Array Int := #[]
  for t in [0:limit] do
    let result := g.over s
    if result.isSome then return {state := s,dice,result,steps := t,empty,leads}
    if stop s then return {state := s,dice,result := none,steps := t,empty,leads}
    let turn := g.turn s
    let mut x : Option M := none
    let mut y : Option M := none
    -- A late player looks at each step, also while the other side acts.
    if turn.asks true || (0 < a.late && g.past.isNone) then
      let (v,ring) := glance g a.late true s t seenA
      seenA := ring
      if turn.asks true then
        let (move,mind) := a.choose v one
        x := move
        one := mind
        if x.isNone then empty := empty+1
    if turn.asks false || (0 < b.late && g.past.isNone) then
      let (v,ring) := glance g b.late false s t seenB
      seenB := ring
      if turn.asks false then
        let (move,mind) := b.choose v two
        y := move
        two := mind
        if y.isNone then empty := empty+1
    let (next,d) := g.step s x y dice
    s := next
    dice := d
    if every != 0 && (t+1)%every = 0 then leads := leads.push (g.lead s)
  return {state := s,dice,result := g.over s,steps := limit,empty,leads}

/-- Minds for both sides. Their dice depend on the seed of the game but are other dice. -/
def minds (dice : Dice) : Mind × Mind := ({dice := ⟨scramble (dice.state + 0x51AFD7ED558CCD)⟩},{dice := ⟨scramble (dice.state + 0x24B8F1E6D3C5A9)⟩,first := false})

/-! ## Look ahead -/

/-- What a player needs to think about later steps. `imagine` makes a whole state from a view. It fills the hidden parts and all dice of the state by chance, because the player must not know them.
`value first s` rates a state for a side. A won game counts `win`, and a lost game counts the same below zero. The default is far above usual values, so the player takes each chance to win now, also
a small one. If a plan can end the game early with a small chance, set `win` on the scale of `value`. -/
structure Model (S M V : Type) where
  game : Game S M V
  imagine : V → Dice → S × Dice
  value : Bool → S → Int
  win : Int := 10^12

namespace Model
variable (m : Model S M V)

/-- The worth of a state for a side. -/
def rate (me : Bool) (s : S) : Int := match m.game.over s with
  | some (.won first) => if first == me then m.win else -m.win
  | _ => m.value me s

/-- `samples` states that fit the view, each with its dice. All moves and plans meet the same ones, so luck does not decide between them. -/
def worlds (v : V) (samples : Nat) (mind : Mind) : Array (S × Dice) × Mind := Id.run do
  let mut mind := mind
  let mut out := #[]
  for _ in [0:samples] do
    let (dice,next) := mind.fork
    mind := next
    out := out.push (m.imagine v dice)
  return (out,mind)

/-- The state after at most `depth` steps from an imagined one. `opening` is the first move of the side that thinks, and then it plays on as `mine`. The game stops early if `stop start now` holds.
Each delay starts again. -/
def after (me : Bool) (mine foe : Player V M) (depth : Nat) (stop : S → S → Bool) (world : S × Dice) (opening : Option M := none) : S :=
  let (s,dice) := world
  let (one,two) := minds dice
  let (a,b) := if me then (mine,foe) else (foe,mine)
  match opening with
  | none => (m.game.run a b depth s dice one two 0 (stop s)).state
  | some x =>
    if depth = 0 || (m.game.over s).isSome then s else
    -- The other side can act in the same step.
    let (y,one,two) : Option M × Mind × Mind := if (m.game.turn s).asks !me then
        let (y,mind) := foe.choose (m.game.view (!me) s) (if me then two else one)
        (y,if me then (one,mind) else (mind,two))
      else (none,one,two)
    let (t,dice) := if me then m.game.step s (some x) y dice else m.game.step s y (some x) dice
    (m.game.run a b (depth-1) t dice one two 0 (stop s)).state

/-- Look ahead: try each move in `samples` imagined states, play on with `mine` and `foe`, and take the move with the greatest sum of values. The cost is moves times `samples` times `depth` steps.
With `depth` one, the player looks only at the state after the move. -/
def ahead (moves : V → Array M) (mine foe : Player V M) (depth : Nat := 1) (samples : Nat := 1) (stop : S → S → Bool := fun _ _ => false) (name : String := "ahead") :
    Player V M := {name,choose := fun v mind =>
  let l := moves v
  -- One move needs no thought.
  if l.size ≤ 1 then (l[0]?,mind) else
  let (worlds,mind) := m.worlds v (max 1 samples) mind
  (best? l fun x => worlds.foldl (init := 0) fun n w => n + m.rate mind.first (m.after mind.first mine foe depth stop w (some x)),mind)}

/-- Choose a plan: play each player of `plans` against `foe` in the same imagined states, and act as the best one. Without `key` the player thinks again at each choice. With `key` it keeps its plan
until the key of the view changes, for example the number of the turn. The first plan wins a tie. -/
def plans (plans : Array (Player V M)) (foe : Player V M) (depth : Nat) (samples : Nat := 1) (stop : S → S → Bool := fun _ _ => false) (key : Option (V → Int) := none)
    (name : String := "plans") : Player V M := {name,choose := fun v mind =>
  -- The end of the notes holds the key and the number of the plan. The rest belongs to the plan.
  let now := key.map (· v)
  let kept := if now.isSome && mind.note[mind.note.size-2]? == now then mind.note.back? else none
  let own := mind.note.extract 0 (mind.note.size-2)
  let (i,note,mind) : Nat × Array Int × Mind := match kept with
    | some i => (i.toNat,own,mind)
    | none =>
      let (worlds,mind) := m.worlds v (max 1 samples) mind
      let value (i : Nat) : Int := match plans[i]? with
        | some p => worlds.foldl (init := 0) fun n w => n + m.rate mind.first (m.after mind.first p foe depth stop w)
        | none => 0
      ((best? (Array.range plans.size) value).getD 0,#[],mind)
  match plans[i]? with
  | none => (none,mind)
  | some p =>
    let (x,mind) := p.choose v {mind with note}
    (x,{mind with note := (mind.note.push (now.getD 0)).push i})}
end Model

/-! ## Many games -/

/-- The results of many games. Each game counts once. -/
structure Tally where
  won : Nat := 0
  lost : Nat := 0
  draws : Nat := 0
  /-- Games that the limit of steps stopped. They are no losses and no draws. -/
  stopped : Nat := 0
  /-- Choices without a move, in all games. -/
  empty : Nat := 0
  /-- Steps in all games. -/
  steps : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Tally
def add (t : Tally) (r : Run S) : Tally :=
  let t := {t with empty := t.empty + r.empty,steps := t.steps + r.steps}
  match r.result with
  | none => {t with stopped := t.stopped+1}
  | some .draw => {t with draws := t.draws+1}
  | some (.won true) => {t with won := t.won+1}
  | some (.won false) => {t with lost := t.lost+1}
def of (l : List (Run S)) : Tally := l.foldl add {}
def games (t : Tally) : Nat := t.won + t.lost + t.draws + t.stopped
/-- The rate of the first player. A draw counts one half. The answer is `none` without a finished game, or if the limit stopped more than `most` percent of the games. -/
def rate? (t : Tally) (most : Nat := 0) : Option Rat :=
  let ended := t.won + t.lost + t.draws
  if ended = 0 || most*t.games < 100*t.stopped then none else some (tieRate t.won t.draws ended)

private theorem games_add (t : Tally) (r : Run S) : (t.add r).games = t.games + 1 := by
  unfold add games
  rcases r.result with _ | ⟨_ | _⟩ | _ <;> simp <;> omega

/-- No game gets lost: each one is won, lost, a draw or stopped. -/
theorem games_of (l : List (Run S)) : (of l).games = l.length := by
  have all (l : List (Run S)) (t : Tally) : (l.foldl add t).games = t.games + l.length := by
    induction l generalizing t with
    | nil => rfl
    | cons a l ih => simp only [List.foldl_cons,ih,games_add,List.length_cons]; omega
  simpa [of,games] using all l {}
end Tally

/-- A game with its start and its limit of steps. `start` makes the first state and can use chance. `every` is the distance of the entries of the course in steps, and zero keeps no course. -/
structure Arena (S M V : Type) where
  game : Game S M V
  start : Dice → S × Dice
  limit : Nat
  every : Nat := 0

namespace Arena
variable (g : Arena S M V)

/-- One game with its last state. `a` has the first seat. -/
def play (a b : Player V M) (seed : Dice) : Run S :=
  let (one,two) := minds seed
  let (s,dice) := g.start seed
  g.game.run a b g.limit s dice one two g.every

/-- One game without its state. With `swap`, `b` has the first seat, and the record still names `a` first. -/
def seat (a b : Player V M) (seed : Nat) (swap : Bool := false) : Run Unit :=
  if swap then ((g.play b a (.ofSeed seed)).map fun _ => ()).mirror else (g.play a b (.ofSeed seed)).map fun _ => ()

/-! The functions below pass their arguments on as expressions, and each game evaluates them again (`macro_inline`). This matters for a game or a player that is defined in a test file. Workers that
share one object wait for each other, and the interpreter starts again at each call from compiled code. So name a definition or write the player in the call. A local variable gives the same results,
but the workers share it and are slower. -/

/-- Games of `a` in the first seat against `b`, for the seeds from `first` on, without their states. -/
@[macro_inline] def many (g : Arena S M V) (a b : Player V M) (runs : Nat) (first : Nat := 0) (tasks : Nat := 8) : List (Run Unit) := sweep runs (fun k => g.seat a b (first+k)) tasks
/-- Games of `a` against `b` with a change of seats after each game. The records name `a` first in both seats. -/
@[macro_inline] def versus (g : Arena S M V) (a b : Player V M) (runs : Nat) (first : Nat := 0) (tasks : Nat := 8) : List (Run Unit) := sweep runs (fun k => g.seat a b (first+k) (k%2 = 1)) tasks
/-- Games for one player. -/
@[macro_inline] def solo (g : Arena S M V) (a : Player V M) (runs : Nat) (first : Nat := 0) (tasks : Nat := 8) : List (Run Unit) :=
  sweep runs (fun k => g.seat a (.rule "nobody" fun _ => none) (first+k)) tasks
/-- Everybody against everybody, with a change of seats. `Pairs.rate` counts a stopped game as one half, so look at `Pairs.stops`. -/
@[macro_inline] def table (g : Arena S M V) (l : Array (Player V M)) (runs : Nat) (first : Nat := 0) (tasks : Nat := 8) : Pairs (Run Unit) :=
  .of l.size runs (fun i j start => sweep runs (fun k => g.seat (l.getD i (.rule "nobody" fun _ => none)) (l.getD j (.rule "nobody" fun _ => none)) (start+k) (k%2 = 1)) tasks) first
/-- The games of each player with one simple idea against the sensible player. Each idea has seeds of its own. -/
@[macro_inline] def ideas (g : Arena S M V) (sensible : Player V M) (l : List (Player V M)) (runs : Nat) (first : Nat := 0) (tasks : Nat := 8) : List (String × Tally) :=
  (l.map (·.name)).zipIdx.map fun (name,i) => (name,.of (sweep runs (fun k => g.seat (l.getD i sensible) sensible (first+i*runs+k) (k%2 = 1)) tasks))
end Arena

/-- The pairs with more than `most` percent of stopped games. -/
def Pairs.stops (t : Pairs (Run S)) (most : Nat := 0) : List (Nat × Nat) := t.rows.filterMap fun (p,l) => let x := Tally.of l; if most*x.games < 100*x.stopped then some p else none

/-- The simple ideas that win more than `limit` against the sensible player, or whose games give no rate because the limit stopped too many. An empty answer for enough games means that no idea of the
list beats the player. Other ideas can still beat it. -/
def beaters (l : List (String × Tally)) (limit : Rat := 1/2) (most : Nat := 0) : List (String × Option Rat) :=
  l.filterMap fun (name,t) => let r := t.rate? most; if r.all (limit < ·) then some (name,r) else none

end Gamelib.Lab
