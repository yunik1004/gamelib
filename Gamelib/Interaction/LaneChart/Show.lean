import Gamelib.Interaction.LaneChart.Judge
import Gamelib.Verification.Balance.Stages

/-! Play a chart with simulated players, a team of cards, a life bar and other players.

A simulated player is a timing spread, a limit for the load of each second and a tendency to get tired. These numbers are assumptions until records of real players replace them. A held note counts as one note at its
start. The simulation does not judge the release. -/

namespace Gamelib.LaneChart

/-! ## Rules and cards -/

/-- `windows` holds the greatest error of each grade in milliseconds, the best grade first. A greater error is a miss. `worth` holds percent of the points and `harm` the lost life for each grade, with the miss last. Grades below `keeps` keep
the combo. `chain` holds pairs of a combo and a percentage of the points from that combo on, in rising order. A full life bar holds `life`. -/
structure Rules where
  windows : List Nat
  worth : List Nat
  harm : List Nat
  keeps : Nat
  chain : List (Nat × Nat) := []
  life : Nat := 1000
  deriving Repr, DecidableEq, Inhabited

/-- For `time` milliseconds the skill adds `bonus` percent to the points of each note. `heal` acts once at the start. With `guard`, no note takes life in this time. -/
structure Skill where
  bonus : Nat := 0
  heal : Nat := 0
  guard : Bool := false
  time : Nat := 5000
  deriving Repr, DecidableEq, Inhabited

structure Card where
  name : String
  power : Nat
  skill : Skill
  deriving Repr, DecidableEq, Inhabited

/-- `fell` is the time at which the life bar was empty. The show ends there. `raw` is the score before the power of the team, and a division happens only in `score`. -/
structure Result where
  raw : Nat := 0
  score : Nat := 0
  life : Nat
  fell : Option Nat := none
  combo : Nat := 0
  best : Nat := 0
  full : Bool := true
  deriving Repr, DecidableEq, Inhabited

def Rules.chained (r : Rules) (combo : Nat) : Nat := ((r.chain.filter (·.1 ≤ combo)).getLast?.map (·.2)).getD 100

/-- The skills that run at a time. `cues` holds the start of each skill, and the cards start in the order of the list. -/
def running (team : List Card) (cues : List Nat) (now : Nat) : List Skill :=
  (cues.zip team).filterMap fun (t,c) => if t ≤ now && now < t+c.skill.time then some c.skill else none

/-- Count a show. `starts` holds the time of each note and `grades` its grade, the best as zero. A perfect show without a skill and without a chain gives a score of `scale` for each point of power. If several skills
run, their bonuses add up. -/
def tally (r : Rules) (team : List Card) (cues : List Nat) (starts grades : List Nat) (scale : Nat := 3) : Result := Id.run do
  let power := (team.map (·.power)).sum
  let mut s : Result := {life := r.life}
  let mut wait := cues.zip team
  for (t,g) in starts.zip grades do
    while (wait.head?).any (·.1 ≤ t) do
      s := {s with life := min r.life (s.life + (wait.head!).2.skill.heal)}
      wait := wait.tail
    let on := running team cues t
    let harm := if on.any (·.guard) then 0 else r.harm.getD g 0
    let combo := if g < r.keeps then s.combo+1 else 0
    s := {s with
      raw := s.raw + r.worth.getD g 0 * r.chained combo * (100 + (on.map (·.bonus)).sum)
      life := s.life-harm, combo, best := max s.best combo, full := s.full && g < r.keeps}
    if s.life = 0 then
      s := {s with fell := some t, full := false}
      break
  return {s with score := power*scale*s.raw/(1000000*max 1 starts.length)}

/-- The share of the points of a perfect show that falls into the window of each skill, for skills of `time` milliseconds. The bonus is not included. -/
def shares (r : Rules) (cues starts : List Nat) (time : Nat) : List Rat :=
  let points := starts.zipIdx.map fun (t,i) => (t,r.worth.getD 0 0 * r.chained (i+1))
  let all := (points.map (·.2)).sum
  cues.map fun c => (((points.filter fun (t,_) => c ≤ t && t < c+time).map (·.2)).sum : Rat)/all

/-! ## Teams -/

/-- All ways to take `k` entries in the order of the list. -/
def choose {A : Type} : Nat → List A → List (List A)
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,a :: l => (choose k l).map (a :: ·) ++ choose (k+1) l

theorem mem_choose {A : Type} {k : Nat} {l s : List A} : s ∈ choose k l ↔ s.Sublist l ∧ s.length = k := by
  induction l generalizing k s with
  | nil => cases k <;> simp [choose]; rintro rfl; simp
  | cons a l ih =>
    cases k with
    | zero => simp [choose]; rintro rfl; simp
    | succ k =>
      simp only [choose,List.mem_append,List.mem_map,ih]
      constructor
      · rintro (⟨t,⟨h,e⟩,rfl⟩ | ⟨h,e⟩)
        · exact ⟨h.cons_cons a,by simp [e]⟩
        · exact ⟨h.cons a,e⟩
      · rintro ⟨h,e⟩
        cases h with
        | cons _ h => exact .inr ⟨h,e⟩
        | cons_cons _ h => exact .inl ⟨_,⟨h,by simpa using e⟩,rfl⟩

/-- The team of `k` cards with the greatest value. The search tries all of them, so 20 cards and five places need 15504 values. The first of equal teams wins. -/
def bestTeam? (value : List Card → Nat) (k : Nat) (cards : List Card) : Option (List Card × Nat) :=
  (choose k cards).foldl (fun best t => let v := value t; match best with | some (_,w) => if w < v then some (t,v) else best | none => some (t,v)) none

private theorem fold_most (value : List Card → Nat) (l : List (List Card)) (o : Option (List Card × Nat)) {t : List Card} {v : Nat}
    (h : l.foldl (fun best t => let v := value t; match best with | some (_,w) => if w < v then some (t,v) else best | none => some (t,v)) o = some (t,v)) :
    (some (t,v) = o ∨ t ∈ l ∧ v = value t) ∧ (∀ s ∈ l, value s ≤ v) ∧ ∀ s w, o = some (s,w) → w ≤ v := by
  induction l generalizing o with
  | nil => simp only [List.foldl_nil] at h; subst h; simp
  | cons a l ih =>
    have g := ih _ h
    clear h
    rcases o with _ | ⟨s,w⟩
    · simp only at g
      refine ⟨.inr ?_,?_,by simp⟩
      · rcases g.1 with e | ⟨m,e⟩
        · cases e; exact ⟨List.mem_cons_self,rfl⟩
        · exact ⟨List.mem_cons_of_mem _ m,e⟩
      · intro s m
        rcases List.mem_cons.mp m with rfl | m
        · exact g.2.2 _ _ rfl
        · exact g.2.1 s m
    · simp only at g
      split at g
      · refine ⟨.inr ?_,?_,?_⟩
        · rcases g.1 with e | ⟨m,e⟩
          · cases e; exact ⟨List.mem_cons_self,rfl⟩
          · exact ⟨List.mem_cons_of_mem _ m,e⟩
        · intro s m
          rcases List.mem_cons.mp m with rfl | m
          · exact g.2.2 _ _ rfl
          · exact g.2.1 s m
        · rintro _ _ ⟨⟩; have := g.2.2 _ _ rfl; omega
      · refine ⟨g.1.imp id fun ⟨m,e⟩ => ⟨List.mem_cons_of_mem _ m,e⟩,?_,?_⟩
        · intro x m
          rcases List.mem_cons.mp m with rfl | m
          · have := g.2.2 _ _ rfl; omega
          · exact g.2.1 x m
        · rintro _ _ ⟨⟩; exact g.2.2 _ _ rfl

/-- No other team of `k` cards is worth more. -/
theorem bestTeam?_most {value : List Card → Nat} {k : Nat} {cards t : List Card} {v : Nat} (h : bestTeam? value k cards = some (t,v)) :
    (t.Sublist cards ∧ t.length = k ∧ v = value t) ∧ ∀ s : List Card, s.Sublist cards → s.length = k → value s ≤ v := by
  have h := fold_most value _ _ h
  obtain ⟨m,e⟩ := h.1.resolve_left (by simp)
  exact ⟨⟨(mem_choose.mp m).1,(mem_choose.mp m).2,e⟩,fun s a b => h.2.1 s (mem_choose.mpr ⟨a,b⟩)⟩

/-- All orders of a list. -/
def orders {A : Type} : List A → List (List A)
  | [] => [[]]
  | a :: l => (orders l).flatMap fun t => (List.range (t.length+1)).map fun i => t.take i ++ a :: t.drop i

/-- What a perfect show gives before the cards count. `all` is the sum of the points of all notes. `covered` holds the points in the windows of all cues for each length of a skill. Build it once for a chart. -/
structure Ground where
  notes : Nat
  cues : Nat
  all : Nat
  covered : List (Nat × Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `lengths` lists the lengths of the skills in milliseconds. -/
def ground (r : Rules) (cues starts lengths : List Nat) : Ground :=
  let points := starts.zipIdx.map fun (t,i) => (t,r.worth.getD 0 0 * r.chained (i+1))
  {notes := starts.length,cues := cues.length,all := (points.map (·.2)).sum
   covered := lengths.eraseDups.map fun time => (time,(cues.map fun c => ((points.filter fun (t,_) => c ≤ t && t < c+time).map (·.2)).sum).sum)}

/-- The mean score of a perfect show over all orders of the skills, computed without trying the orders. Each card stands at each cue equally often. There must be one cue for each card. The result is rounded down.
A skill with a length that is missing in the ground counts without a bonus. -/
def Ground.mean (g : Ground) (scale : Nat) (team : List Card) : Nat :=
  let power := (team.map (·.power)).sum
  let k := max 1 g.cues
  let extra := (team.map fun c => c.skill.bonus*(g.covered.lookup c.skill.time).getD 0).sum
  power*scale*(100*g.all*k + extra)/(1000000*k*max 1 g.notes)

/-! ## Simulated players -/

/-- `spread` is the standard deviation of the touches in milliseconds at ease and `lean` their mean error. `limit` is the load in one second that the player can follow. `slip` counts missed notes among 10000 at ease. A minute at the
limit takes `tire` thousandths of the limit, and a second without a note gives `mend` thousandths back. -/
structure Player where
  name : String
  spread : Nat
  lean : Int := 0
  limit : Nat
  slip : Nat
  tire : Nat := 60
  mend : Nat := 10
  deriving Repr, DecidableEq, Inhabited

/-- A random error with this standard deviation: the sum of four even ones. It never passes three and a half deviations. -/
def wobble (spread : Nat) (d : Lab.Dice) : Int × Lab.Dice := Id.run do
  let a := spread*866/1000
  let mut d := d
  let mut sum := 0
  for _ in [0:4] do
    let (x,d') := d.roll (2*a+1)
    sum := sum+x
    d := d'
  return ((sum : Int)-4*a,d)

/-- Play all notes of a chart: the error of each touch, or `none` for a note without a touch. `loads` holds the time and the load of each note. Above 60 percent of the limit the touches spread wider, and above the
limit the player misses notes: a tenth of a percent at 103 percent, a quarter at 150 percent and nearly all at 200 percent. The device adds an even error from `shift` to `shift+blur`. -/
def Player.perform (p : Player) (loads : Array (Nat × Nat)) (dice : Lab.Dice) (shift : Int := 0) (blur : Nat := 0) : List (Option Int) := Id.run do
  let mut d := dice
  let mut out := #[]
  let mut first := 0
  let mut sum := 0
  -- Tiredness in millionths of the limit.
  let mut tired := 0
  let mut last := ((loads[0]?).map (·.1)).getD 0
  for (t,x) in loads do
    if last+1000 ≤ t then tired := tired - p.mend*(t-last)
    last := t
    sum := sum+x
    while first < loads.size && (loads[first]!).1+1000 ≤ t do
      sum := sum-(loads[first]!).2
      first := first+1
    let limit := max 1 (p.limit*(1000000-min 900000 tired)/1000000)
    let press := 100*sum/limit
    let miss := min 9500 (p.slip + (press-100)*(press-100))
    let (n,d') := d.roll 10000
    let (e,d') := wobble (p.spread*(100+(press-60))/100) d'
    let (b,d') := d'.roll (blur+1)
    d := d'
    tired := tired + x*p.tire*1000/(60*max 1 p.limit)
    out := out.push (if n < miss then none else some (e+p.lean+shift+b))
  return out.toList

def Rules.grades (r : Rules) (errors : List (Option Int)) : List Nat := errors.map fun | some e => grade r.windows e | none => r.windows.length

/-! ## Shows with others -/

/-- What happens to the goal of a group after a player has left. -/
inductive Absence where
  /-- The goal stays, and the others must bring all points. -/
  | keep
  /-- The goal of a player who has left counts only for the time before. -/
  | shrink
  /-- A recorded player with this percentage of the own goal takes the place. -/
  | stand (percent : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- One player of a group: the score until the end or until the player left, and the share of the show that the player stayed. -/
structure Seat where
  score : Nat
  stayed : Rat := 1
  deriving Repr, DecidableEq, Inhabited

/-- The points of a group as a share of its goal. `goal` is the goal of one player. The answer is zero for a goal of zero. -/
def Absence.reached (a : Absence) (goal : Nat) (seats : List Seat) : Rat :=
  let points : Rat := ((seats.map (·.score)).sum : Nat)
  match a with
  | .keep => points/((goal*seats.length : Nat) : Rat)
  | .shrink => points/((goal : Rat)*(seats.map (·.stayed)).sum)
  | .stand p => (points + (seats.map fun s => (1-s.stayed)*(goal : Rat)*(p : Rat)/100).sum)/((goal*seats.length : Nat) : Rat)

/-- The number of rewards of a group. `borders` holds rising shares of the goal. -/
def rewards (borders : List Rat) (reached : Rat) : Nat := borders.countP (· ≤ reached)
end Gamelib.LaneChart
