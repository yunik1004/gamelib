import Gamelib.Verification.Balance.Claim
import Gamelib.Verification.Balance.Dial

/-! Judge shares of won games and means of numbers, and keep the results of long trials. A fixed seed makes a build stable, but it does not make a claim true: a small sample can pass by luck on each
build. Ask for a clear verdict. If the games do not decide, `issue?` says how many more games can. `Claim.clearly` asks for a clear verdict in the build and leaves out the games that cannot change the
answer.

A trial that is too slow for the build can run outside of it. `StoredTrials` keeps its counts. The build compares a mark of the design, plays the first games of each trial again and compares the
answer of each game. So a change of a rule or a player that changes one of these answers makes the result old. `StoredMeans` does the same for a number of each game, such as deaths, coins or seconds.

The verdicts use `z` standard deviations, 2.5 without another number. With this number, one look at a true rate on the limit gives a wrong clear answer in about one of 160 cases on each side, also for
a few games and for a rate near zero or one. For this, each verdict adds a reserve for the steps of a count and for rare games. Some differences of small samples reach one of 130 cases. Choose the
number of games before the trial. If you add games until the verdict is clear, luck passes more often. A design with many claims makes many looks, so one of them can still pass by luck. -/

namespace Gamelib.Lab
variable {S : Type}

/-- A rate as text: `0.575` is `57.5 of 100`. The digit after the point rounds down. -/
def of100 (x : Rat) : String :=
  let n := (x.abs*1000).floor.toNat
  s!"{if x < 0 then "-" else ""}{n/10}.{n%10} of 100"

/-- A number as text with two digits after the point. They round to zero. -/
def decimal (x : Rat) : String :=
  let n := (x.abs*100).floor.toNat
  s!"{if x < 0 then "-" else ""}{n/100}.{n/10%10}{n%10}"

/-- The number of further games, as text for an issue. The first number counts the games so far, the second one all games that are necessary. -/
private def more (games : Nat) : Option Nat → String
  | none => "The value lies on a limit, so more games do not help. Change the design or the claim."
  | some n => s!"If the value stays the same, about {n-games} more games decide."

private def rootFrom (n : Nat) : Nat → Nat → Nat
  | 0,r => r
  | k+1,r => let next := (r+n/r)/2; if r ≤ next then r else rootFrom n k next
/-- The square root, rounded up to nine digits after the point. -/
private def root (x : Rat) : Rat :=
  let one := 1000000000
  let n := (x*(one*one : Nat)).ceil.toNat
  if n = 0 then 0 else
  let r := rootFrom n 200 (2^(n.log2/2+1))
  ((if r*r = n then r else r+1 : Nat) : Rat)/one

/-- The squared deviation `noise` with a reserve of `far` for the steps of a count and for rare games. At 2.5 deviations the verdict keeps exactly this distance more. -/
private def widened (noise far : Rat) : Rat := let r := root noise+2/5*far; r*r

/-- The least number of games for which `z` deviations and the reserve are less than the distance `x`, or `none` for a distance of zero. `part` is the squared deviation of one game, and `far` the
reserve of a sample with one game. -/
private def needed (part x z : Rat) (far : Rat := 0) : Option Nat :=
  if x = 0 then none else
  let s := (z*root part+root (z*z*part+4*x.abs*far))/(2*x.abs)
  some ((s*s).floor.toNat+1)

/-- The most games that one of the open ends needs. If one of them has no answer, the result has none. -/
private def most (l : List (Option Nat)) : Option Nat := l.foldl (fun a b => return max (← a) (← b)) (some 0)

/-! ## One share -/

/-- Won games of a sample. Its games must be independent, such as games with different seeds. Without a draw the lost games are the rest. With draws, count the games that are not lost in a second
sample. -/
structure Wins where
  won : Nat
  games : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Wins
def of (t : Trial) : Wins := ⟨t.won,t.runs⟩
/-- The share of won games, or zero without a game. -/
def rate (w : Wins) : Rat := (w.won : Rat)/w.games
/-- The distance that a share keeps from a limit, in games and besides the standard deviations: a half game for the step of the count, and more for a rare result. -/
private def reserve (p z : Rat) : Rat := 1/2+max 0 (z*z-1)/6*max 0 (1-2*p)
/-- `won` of `games` is clearly more than the share `p` gives. The deviation is the one at the limit and not the one of the sample, so a sample with only won or only lost games keeps its noise. -/
private def past (won games p z : Rat) : Bool :=
  decide (games*p < won) && (decide (p ≤ 0) || let d := won-games*p-reserve p z; decide (0 < d) && decide (z*z*games*(p*(1-p)) < d*d))
/-- A sample with games, and with at most as many won ones. -/
private def real (w : Wins) : Bool := w.games != 0 && decide (w.won ≤ w.games)
/-- The share is clearly greater than `p`. -/
def above (w : Wins) (p : Rat) (z : Rat := 5/2) : Bool := w.real && past w.won w.games p z
/-- The share is clearly less than `p`. -/
def below (w : Wins) (p : Rat) (z : Rat := 5/2) : Bool := w.real && past ((w.games : Rat)-w.won) w.games (1-p) z
/-- Compare the share with a target. A lower limit of zero and an upper limit of one are always met. -/
def judge (w : Wins) (b : Band) (z : Rat := 5/2) : Verdict :=
  if !w.real then .unsure else if w.below b.low z then .below else if w.above b.high z then .above else
  if (decide (b.low ≤ 0) || w.above b.low z) && (decide (1 ≤ b.high) || w.below b.high z) then .inside else .unsure
/-- The share is clearly between two limits. A lower limit of zero and an upper limit of one are always met. -/
def between (w : Wins) (low high : Rat) (z : Rat := 5/2) : Bool := w.judge ⟨low,high⟩ z == .inside

/-- The number of games, and not only of further ones, that gives a clear verdict if the share stays the same. `none`: the share lies on a limit, or there is no game yet. -/
def needs (w : Wins) (b : Band) (z : Rat := 5/2) : Option Nat :=
  if w.games = 0 then none else
  let r := w.rate
  let to (p : Rat) := needed (p*(1-p)) (r-p) z (reserve (if p < r then p else 1-p) z)
  if r < b.low then to b.low else if b.high < r then to b.high else
  most ((if b.low ≤ 0 then [] else [to b.low]) ++ if 1 ≤ b.high then [] else [to b.high])

/-- Why the sample does not show that the share lies in the target. -/
def issue? (w : Wins) (name : String) (b : Band) (z : Rat := 5/2) : Option String :=
  let text := s!"{name}: {w.won} of {w.games} games are {of100 w.rate}, and the target is {of100 b.low} to {of100 b.high}."
  match w.judge b z with
  | .inside => none
  | .below => some (text ++ " The share is clearly below.")
  | .above => some (text ++ " The share is clearly above.")
  | .unsure => some (if w.games = 0 then s!"{name}: no game was played." else s!"{text} This can be luck. {more w.games (w.needs b z)}")

/-- A share is never clearly above and clearly below the same limit. -/
theorem above_not_below {w : Wins} {p z y : Rat} (h : w.above p z = true) : w.below p y = false := by
  have up : (w.games : Rat)*p < w.won := by
    simp only [above,past,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2.1
  cases e : w.below p y with
  | false => rfl
  | true =>
    simp only [below,past,Bool.and_eq_true,decide_eq_true_eq] at e
    have := e.2.1
    grind
end Wins

/-- A claim that needs a clear verdict about `n` games, such as `.clearly 2000 play (·.above (1/2))`. The number of games is fixed, and the early end gives the verdict of all of them, so it is no
second look. The luck of one look stays: see the start of this file. Give `verdict` blocks of about a twentieth of `n`, because each block asks the test for all results that are still possible. -/
def Claim.clearly (n : Nat) (play : Nat → Bool) (test : Wins → Bool) : Claim where
  n := n
  play k := if play k then 1 else 0
  holds won := test ⟨won,n⟩

/-- The early end gives the verdict of all `n` games. -/
theorem Claim.clearly_eq (n : Nat) (play : Nat → Bool) (test : Wins → Bool) (block tasks : Nat) :
    (clearly n play test).verdict block tasks = test ⟨(List.range n).countP play,n⟩ := by
  rw [verdict_eq _ (by intro k _; simp only [clearly]; split <;> omega)]
  have all (l : List Nat) : (l.map fun k => if play k then 1 else 0).sum = l.countP play := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,List.sum_cons,ih,List.countP_cons]; omega
  simp only [whole,points,clearly,all]

/-! ## The difference of two shares -/

/-- How much greater the first of two shares is. -/
structure Gap where
  /-- The games of each side, or of the smaller side. -/
  games : Nat
  value : Rat
  /-- The squared standard deviation of `value`, with a reserve for the steps of a count and for rare games. -/
  noise : Rat
  deriving Repr, DecidableEq, Inhabited

namespace Gap
/-- Two samples that share no luck. The noise is the one of `Dial.counted` and a reserve, so two small samples with only won and only lost games are no proof. Without a game on one side no verdict is
clear. If two versions play the same seeds and the same luck helps both, this noise is too large. A clear verdict is still right then, but `paired` needs fewer games. -/
def apart (a b : Wins) : Gap :=
  let d := Dial.counted [(0,a.won,a.games),(1,b.won,b.games)]
  let side (x y : Rat) : Rat := (1/2+2*max 0 (2*x-1))/a.games+(1/2+2*max 0 (1-2*y))/b.games
  let far := max (side a.rate b.rate) (side (1-a.rate) (1-b.rate))
  ⟨if a.won ≤ a.games && b.won ≤ b.games then min a.games b.games else 0,d.mean 0-d.mean 1,widened (d.spread 0 1) far⟩

/-- Two versions on the same seeds. `gained` counts the seeds that only the first one wins, and `lost` those that only the second one wins. Seeds with the same result for both versions add no
noise. The noise counts one more seed of each kind and a reserve, so four gains of four seeds are not clear. -/
def paired (gained lost games : Nat) : Gap :=
  let n : Rat := (games+2 : Nat)
  let d : Rat := ((gained : Rat)-lost)/n
  let value : Rat := ((gained : Rat)-lost)/games
  ⟨if gained+lost ≤ games then games else 0,value,widened (((gained+lost+2 : Nat)/n-d*d)/games) ((3+2*value.abs)/games)⟩

/-- `paired` for two trials with the same seeds. Two trials of different lengths have no games in common. -/
def ofTrials (a b : Trial) : Gap := if a.runs = b.runs then let (x,y) := a.flips b; paired x.length y.length a.runs else ⟨0,0,0⟩

/-- `z` standard deviations do not explain the distance to `x`. -/
def clear (g : Gap) (x : Rat) (z : Rat := 5/2) : Bool := g.games != 0 && decide (z*z*g.noise < (g.value-x)*(g.value-x))
/-- The difference is clearly greater than `x`. Use a negative `x` to show that a version is not much worse. -/
def above (g : Gap) (x : Rat := 0) (z : Rat := 5/2) : Bool := decide (x < g.value) && g.clear x z
/-- The difference is clearly less than `x`. -/
def below (g : Gap) (x : Rat := 0) (z : Rat := 5/2) : Bool := decide (g.value < x) && g.clear x z
/-- The difference is clearly between two limits. -/
def between (g : Gap) (low high : Rat) (z : Rat := 5/2) : Bool := g.above low z && g.below high z

/-- The number of games for each side that gives a clear verdict for all `limits` if the shares stay the same. `none`: the difference lies on a limit, or there is no game yet. -/
def needs (g : Gap) (limits : List Rat) (z : Rat := 5/2) : Option Nat :=
  if g.games = 0 then none else most (limits.map fun x => needed (g.noise*g.games) (g.value-x) z)

/-- Why the samples do not show that the difference is greater than `low` and, with a second limit, less than `high`. Use `decimal` as `text` for the difference of two means. -/
def issue? (g : Gap) (name : String) (low : Rat := 0) (high : Option Rat := none) (z : Rat := 5/2) (text : Rat → String := of100) : Option String :=
  if g.above low z && high.all (g.below · z) then none else
  if g.games = 0 then some s!"{name}: no game was played." else
  let top := match high with | none => "" | some h => s!" and less than {text h}"
  let line := s!"{name}: the difference is {text g.value} after {g.games} games of each side. It must be greater than {text low}{top}."
  if g.below low z then some (line ++ " It is clearly less.") else
  if high.any (g.above · z) then some (line ++ " It is clearly too great.") else
  let wrong := if g.value < low then [low] else match high with
    | some h => if h < g.value then [h] else [low,h]
    | none => [low]
  some s!"{line} This can be luck. {more g.games (g.needs wrong z)}"

theorem above_value {g : Gap} {x z : Rat} (h : g.above x z = true) : x < g.value := by simp [above] at h; exact h.1
/-- A difference is never clearly above and clearly below the same limit. -/
theorem above_not_below {g : Gap} {x z y : Rat} (h : g.above x z = true) : g.below x y = false := by
  have up := above_value h
  have : ¬ g.value < x := by grind
  simp [below,this]
end Gap

/-! ## A mean and the difference of two means -/

/-- A number for each game of a sample, such as deaths, lost health, coins or seconds: how many, their sum and the sum of their squares. All numbers are exact. The games must be independent. -/
structure Mean where
  games : Nat
  sum : Rat
  squares : Rat
  /-- The distance from the least to the greatest number that a game can give by its rules, such as 10 for a game with 0 to 10 deaths. It is not the greatest number of the sample. A sample cannot show
  how great its missing rare numbers are, so without this distance no verdict is clear. -/
  range : Option Rat := none
  deriving Repr, DecidableEq, Inhabited

namespace Mean
def of (l : List Rat) (range : Option Rat := none) : Mean := {games := l.length,sum := l.sum,squares := (l.map fun x => x*x).sum,range}
/-- The mean, or zero without a game. -/
def value (m : Mean) : Rat := m.sum/m.games
/-- The squared standard deviation of the mean. It comes from the spread in the sample, one more game at the far end of `range`, and a reserve for rare great numbers. So equal numbers keep some noise.
-/
def noise (m : Mean) : Rat :=
  let far := m.range.getD 0
  widened ((m.squares-m.sum*m.sum/m.games+far*far)/(m.games*(m.games-1 : Nat))) (9/4*far/m.games)
/-- With fewer games no verdict is clear. -/
def least : Nat := 30
/-- The sample can give a clear verdict: it has a range and enough games, and its numbers fit into the range. The greatest possible sum of squared distances from the mean is a quarter of the squared
range for each game. -/
def ready (m : Mean) : Bool := decide (least ≤ m.games) && m.range.any fun r => decide (0 < r) && decide (4*(m.squares-m.sum*m.sum/m.games) ≤ m.games*(r*r))
/-- The mean as the distance from zero, for the verdicts of `Gap`. -/
def level (m : Mean) : Gap := if m.ready then ⟨m.games,m.value,m.noise⟩ else ⟨0,m.value,0⟩
/-- The mean is clearly greater than `x`. -/
def above (m : Mean) (x : Rat) (z : Rat := 5/2) : Bool := m.level.above x z
/-- The mean is clearly less than `x`. -/
def below (m : Mean) (x : Rat) (z : Rat := 5/2) : Bool := m.level.below x z
/-- The mean is clearly between two limits. -/
def between (m : Mean) (low high : Rat) (z : Rat := 5/2) : Bool := m.level.between low high z
/-- The number of games that gives a clear verdict for all `limits` if the mean and the spread stay the same. See `Gap.needs`. -/
def needs (m : Mean) (limits : List Rat) (z : Rat := 5/2) : Option Nat := (m.level.needs limits z).map (max least)

/-- How much greater the mean of the first sample is, for two samples that share no luck. The games of the two samples can differ in number. -/
def apart (a b : Mean) : Gap := if a.ready && b.ready then ⟨min a.games b.games,a.value-b.value,a.noise+b.noise⟩ else ⟨0,a.value-b.value,0⟩
/-- How much greater the mean of the first list is, if both lists hold the numbers of the same seeds in the same order. Lists of different lengths have no games in common. `range` is the one of a
single number, and a difference has twice this range. For a stored trial, let one game play both versions and give the difference, and judge its mean with `above 0`. -/
def paired (a b : List Rat) (range : Option Rat := none) : Gap := if a.length = b.length then (of (List.zipWith (· - ·) a b) (range.map (2*·))).level else ⟨0,0,0⟩

/-- Why the sample does not show that the mean is greater than `low` and less than `high`. -/
def issue? (m : Mean) (name : String) (low high : Option Rat := none) (z : Rat := 5/2) : Option String :=
  let g := m.level
  if low.all (g.above · z) && high.all (g.below · z) then none else
  let target := " and ".intercalate ((low.map (s!"greater than {decimal ·}")).toList ++ (high.map (s!"less than {decimal ·}")).toList)
  let line := s!"{name}: the mean is {decimal m.value} after {m.games} games. It must be {target}."
  if m.games < least then some s!"{line} Fewer than {least} games decide nothing." else
  if m.range.isNone then some s!"{line} State the range of the numbers that one game can give. Without it, a rare great number can be missing." else
  if !m.ready then some s!"{line} The range is too small for these numbers." else
  if low.any (g.below · z) then some (line ++ " It is clearly less.") else
  if high.any (g.above · z) then some (line ++ " It is clearly too great.") else
  some s!"{line} This can be luck. {more m.games (m.needs (low.toList ++ high.toList) z)}"
end Mean

/-! ## Trials outside of the build -/

/-- The answers of some games as one number: a digit one, and then a binary digit for each game in order, one for a won game. So it differs from each count of these games. -/
def answers (l : List Bool) : Nat := l.foldl (fun n b => 2*n+b.toNat) 1
/-- The won games of the first `n` ones, from `answers` or from a count. -/
private def headWon (n head : Nat) : Nat := if head < 2^n then head else ((List.range n).filter head.testBit).length
/-- One number for the numbers of some games in order. -/
def digest (l : List Rat) : Nat := (hash (l.map fun x => (x.num,x.den))).toNat

/-- The result of a long trial. `setup` holds all that the trial changes, such as the rules and the players. The games have the seeds from `first` on. `head` holds the answer
of each of the first games, which the build plays again. `Lab.answers` writes it as one number, and `StoredTrials.measure` gives it. An old trial can have the count of these won games in its place.
The build still compares the count, but a changed rule keeps it by luck in about one of eight cases. `StoredTrials.counted` names such trials and gives the new number. -/
structure Stored (S : Type) where
  name : String
  setup : S
  first : Nat := 0
  games : Nat
  won : Nat
  head : Nat
  deriving Repr, Inhabited
def Stored.wins (s : Stored S) : Wins := ⟨s.won,s.games⟩

/-- The rules of a replay for both kinds of stored trials. A row holds its name, its games, whether its numbers are possible, and the stored and the present result of the first games. -/
private def replay (mark now : String) (look : Nat) (rows : List (String × Nat × Bool × String × String)) : List String :=
  let names := rows.map (·.1)
  (if now == mark then [] else [s!"The design has the mark {now}, and the trials have {mark}. Play the trials again."]) ++
  (if look = 0 then ["The build plays no game again."] else []) ++
  (names.eraseDups.filter fun n => 1 < names.count n).map (s!"{·}: two trials have this name.") ++
  rows.filterMap fun (name,games,possible,old,new) =>
    if games = 0 || !possible then some s!"{name}: the counts are impossible." else
    if old == new then none else some s!"{name}: the first {min look games} games give {new}, and the trial had {old}. Play the trial again."
/-- The results of the first `look` games of each trial. A trial with fewer games gives fewer results. -/
@[inline] private def heads {T : Type} (rows : List (S × Nat × Nat)) (look : Nat) (play : S → Nat → T) (tasks : Nat) : List (List T) :=
  let jobs := rows.map fun (_,_,games) => min look games
  let all := (rows.zip jobs).toArray.flatMap fun ((s,first,_),n) => (Array.range n).map fun k => (s,first+k)
  let l := sweep all.size (fun k => all[k]?.map fun (s,seed) => play s seed) tasks
  (jobs.foldl (init := (l,[])) fun (l,out) n => (l.drop n,(l.take n).filterMap id :: out)).2.reverse

/-- Long trials of one design. -/
structure StoredTrials (S : Type) where
  rows : List (Stored S)
  /-- The mark of the design and of `setups` at the time of the trials. -/
  mark : String
  /-- The number of games of each trial that the build plays again. -/
  look : Nat := 40

namespace StoredTrials
variable (t : StoredTrials S)

/-- What the trials played, without the results. Compute the mark from this list and from all tables of the design that the setups do not hold, such as
`Brief.version (rules,map,StoredTrials.setups rows)`. A mark cannot see a changed function. The replay sees it if it changes the answer of one of the first games. -/
def setups (rows : List (Stored S)) : List (String × S × Nat × Nat) := rows.map fun r => (r.name,r.setup,r.first,r.games)

/-- Play the trials. The result holds the name, `won` and `head` of each row. Use a compiled program outside of the build, and copy the numbers. -/
@[inline] def measure (rows : List (Stored S)) (play : S → Nat → Bool) (look : Nat := 40) (tasks : Nat := 16) : List (String × Nat × Nat) :=
  rows.map fun r => let l := sweep r.games (fun k => play r.setup (r.first+k)) tasks; (r.name,l.countP id,answers (l.take look))

/-- Why the stored results are not valid for the present design. `now` is the present mark, and `play` tells whether a game with this seed is won. Each row plays its first `look` games. -/
@[inline] def issues (now : String) (play : S → Nat → Bool) (tasks : Nat := 16) : List String :=
  let l := heads (t.rows.map fun r => (r.setup,r.first,r.games)) t.look play tasks
  replay t.mark now t.look ((t.rows.zip l).map fun (r,x) =>
    let n := min t.look r.games
    let part := headWon n r.head
    let show_ (won head : Nat) : String := if r.head < 2^n then s!"{won} won" else s!"{won} won with the answers {head}"
    (r.name,r.games,r.won ≤ r.games && part ≤ r.won && r.won-part ≤ r.games-n && r.head < 2^(n+1),show_ part r.head,show_ (x.countP id) (answers x)))

/-- The trials that keep only a count of the first won games, with the number that must take its place. Use it once for old trials. It is no issue, so old trials still pass, but their replay is
weaker. -/
@[inline] def counted (play : S → Nat → Bool) (tasks : Nat := 16) : List String :=
  let old := t.rows.filter fun r => r.head < 2^(min t.look r.games)
  let l := heads (old.map fun r => (r.setup,r.first,r.games)) t.look play tasks
  (old.zip l).map fun (r,x) =>
    if x.countP id = r.head then s!"{r.name}: the head {r.head} is only a count. Store {answers x}." else
    s!"{r.name}: the head {r.head} is only a count, and the games give {x.countP id}. Play the trial again."

/-- A test of the trials with these names, in this order. A name without a trial makes it false, and so does an empty list. -/
def holds (names : List String) (test : List Wins → Bool) : Bool :=
  let l := names.filterMap fun n => (t.rows.find? (·.name == n)).map (·.wins)
  !names.isEmpty && l.length == names.length && test l
end StoredTrials

/-- The result of a long trial that gives a number for each game. See `Stored`. `head` is the `Lab.digest` of the numbers of the first games, which the build plays again. -/
structure StoredMean (S : Type) where
  name : String
  setup : S
  first : Nat := 0
  games : Nat
  sum : Rat
  squares : Rat
  head : Nat
  /-- See `Mean.range`. -/
  range : Option Rat := none
  deriving Repr, Inhabited
def StoredMean.mean (s : StoredMean S) : Mean := ⟨s.games,s.sum,s.squares,s.range⟩

/-- `StoredTrials` for numbers. Compute with `Nat`, `Int` or `Rat`, or round a `Float` to a fixed part of a unit, such as thousandths of a second, so the sums stay exact. -/
structure StoredMeans (S : Type) where
  rows : List (StoredMean S)
  /-- See `StoredTrials.mark`. -/
  mark : String
  /-- The number of games of each trial that the build plays again. -/
  look : Nat := 40

namespace StoredMeans
variable (t : StoredMeans S)

/-- What the trials played, without the results. See `StoredTrials.setups`. -/
def setups (rows : List (StoredMean S)) : List (String × S × Nat × Nat) := rows.map fun r => (r.name,r.setup,r.first,r.games)

/-- Play the trials. The result holds the name, `sum`, `squares` and `head` of each row. Use a compiled program outside of the build, and copy the numbers. -/
@[inline] def measure (rows : List (StoredMean S)) (play : S → Nat → Rat) (look : Nat := 40) (tasks : Nat := 16) : List (String × Rat × Rat × Nat) :=
  rows.map fun r => let l := sweep r.games (fun k => play r.setup (r.first+k)) tasks; let m := Mean.of l; (r.name,m.sum,m.squares,digest (l.take look))

/-- Why the stored results are not valid for the present design. See `StoredTrials.issues`. -/
@[inline] def issues (now : String) (play : S → Nat → Rat) (tasks : Nat := 16) : List String :=
  let l := heads (t.rows.map fun r => (r.setup,r.first,r.games)) t.look play tasks
  replay t.mark now t.look ((t.rows.zip l).map fun (r,x) =>
    (r.name,r.games,decide (r.sum*r.sum ≤ r.games*r.squares) && (t.look < r.games || (r.sum == x.sum && r.squares == (Mean.of x).squares) || r.head != digest x),
      s!"the number {r.head}",s!"the number {digest x}"))

/-- A test of the means with these names, in this order. A name without a trial makes it false, and so does an empty list. -/
def holds (names : List String) (test : List Mean → Bool) : Bool :=
  let l := names.filterMap fun n => (t.rows.find? (·.name == n)).map (·.mean)
  !names.isEmpty && l.length == names.length && test l
end StoredMeans
end Gamelib.Lab
