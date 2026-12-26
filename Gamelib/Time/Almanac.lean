import Gamelib.Core.NatRange
import Gamelib.Verification.Balance.Lab

/-! The calendar of a game world: seasons, weekdays, festivals, hours and weather. Write a condition once with `Almanac.When`, and use it for shops, fish, crops, events, music and the
timetables of people. Ask for the next day on which something is possible, for days that no rule covers, and for the earliest day on which a player can hold a thing.

Days count from zero, and day zero is the first day of the first season and the first weekday. A minute counts from midnight. A game day can end after midnight, so a minute can be 1560 for two o'clock.
Weather is a type of the game. One weather belongs to a whole day, and the days are independent of each other. -/

namespace Gamelib

/-- A season with its length. `sky` gives the kinds of weather with their weights. A weight of zero means that the weather does not occur. -/
structure Almanac.Season (W : Type) where
  name : String
  days : Nat
  sky : List (W × Nat) := []
  deriving Repr, Inhabited, DecidableEq

/-- The calendar. A game with months lists them as seasons. A game without seasons has one long one. `week` is the number of weekdays. -/
structure Almanac (W : Type) where
  seasons : List (Almanac.Season W)
  week : Nat := 7
  deriving Repr, Inhabited, DecidableEq

namespace Almanac

/-- When something is possible. An empty list allows everything, and all parts must hold. `dates` counts the days of a season from zero, and `yearDays` the days of a year. `first` and `last` are
days since the start of the game, for example for a shop that opens later. The hours run from `from_` to just before `to`. -/
structure When (W : Type) where
  seasons : List Nat := []
  weekdays : List Nat := []
  dates : List Nat := []
  yearDays : List Nat := []
  sky : List W := []
  first : Nat := 0
  last : Option Nat := none
  from_ : Nat := 0
  to : Nat := 1440
  deriving Repr, Inhabited, DecidableEq

section Dates
variable {W : Type} (c : Almanac W)

def yearLength : Nat := max 1 (c.seasons.map (·.days)).sum
def weekLength : Nat := max 1 c.week
/-- After this number of days, seasons and weekdays repeat together. -/
def period : Nat := Nat.lcm c.yearLength c.weekLength

private def seek : List (Season W) → Nat → Nat → Nat × Nat
  | [],i,d => (i,d)
  | s :: l,i,d => if d < s.days then (i,d) else seek l (i+1) (d-s.days)
/-- The number of the season and the day in it, both from zero. -/
def place (day : Nat) : Nat × Nat := seek c.seasons 0 (day % c.yearLength)
def season (day : Nat) : Nat := (c.place day).1
def date (day : Nat) : Nat := (c.place day).2
def yearDay (day : Nat) : Nat := day % c.yearLength
def year (day : Nat) : Nat := day / c.yearLength
def weekday (day : Nat) : Nat := day % c.weekLength
/-- The day since the start of the game. -/
def dayOf (season date : Nat) (year : Nat := 0) : Nat := year*c.yearLength + ((c.seasons.take season).map (·.days)).sum + date
def seasonName (day : Nat) : String := ((c.seasons[c.season day]?).map (·.name)).getD ""
/-- The kinds of weather that a day can have. -/
def skies (day : Nat) : List W := ((c.seasons[c.season day]?).map fun s => (s.sky.filter (0 < ·.2)).map (·.1)).getD []
/-- The weather of a day by chance. It is `none` for a season without weather. -/
def roll (day : Nat) (dice : Lab.Dice) : Option W × Lab.Dice :=
  let sky := ((c.seasons[c.season day]?).map (·.sky)).getD []
  let (n,dice) := dice.roll (sky.map (·.2)).sum
  let rec pick : List (W × Nat) → Nat → Option W
    | [],_ => none
    | (w,k) :: l,n => if n < k then some w else pick l (n-k)
  (pick sky n,dice)

theorem season_period (day k : Nat) : c.place (day + k*c.period) = c.place day := by
  obtain ⟨m,h⟩ : c.yearLength ∣ c.period := Nat.dvd_lcm_left ..
  simp [place,h,show k*(c.yearLength*m) = c.yearLength*(m*k) by rw [Nat.mul_comm k,Nat.mul_assoc]]
theorem yearDay_period (day k : Nat) : c.yearDay (day + k*c.period) = c.yearDay day := by
  obtain ⟨m,h⟩ : c.yearLength ∣ c.period := Nat.dvd_lcm_left ..
  simp [yearDay,h,show k*(c.yearLength*m) = c.yearLength*(m*k) by rw [Nat.mul_comm k,Nat.mul_assoc]]
theorem weekday_period (day k : Nat) : c.weekday (day + k*c.period) = c.weekday day := by
  obtain ⟨m,h⟩ : c.weekLength ∣ c.period := Nat.dvd_lcm_right ..
  simp [weekday,h,show k*(c.weekLength*m) = c.weekLength*(m*k) by rw [Nat.mul_comm k,Nat.mul_assoc]]
theorem period_pos : 0 < c.period := Nat.lcm_pos (by simp [yearLength]; omega) (by simp [weekLength]; omega)
end Dates

section Conditions
variable {W : Type} [DecidableEq W] (c : Almanac W)

private def allows (l : List Nat) (n : Nat) : Bool := l.isEmpty || l.contains n
/-- The part of the condition that repeats: season, weekday and dates. -/
def When.turns (w : When W) (day : Nat) : Bool :=
  allows w.seasons (c.season day) && allows w.weekdays (c.weekday day) && allows w.dates (c.date day) && allows w.yearDays (c.yearDay day)
/-- The day fits, whatever the weather is. -/
def When.dated (w : When W) (day : Nat) : Bool := w.first ≤ day && w.last.all (day ≤ ·) && w.turns c day
/-- The day fits with this weather. -/
def When.on (w : When W) (day : Nat) (sky : Option W) : Bool := w.dated c day && (w.sky.isEmpty || sky.any w.sky.contains)
/-- The condition holds in this minute. -/
def When.at_ (w : When W) (day : Nat) (sky : Option W) (minute : Nat) : Bool := w.on c day sky && w.from_ ≤ minute && minute < w.to
/-- Some weather of the season allows the day, and the hours are not empty. -/
def When.may (w : When W) (day : Nat) : Bool := w.dated c day && w.from_ < w.to && (w.sky.isEmpty || (c.skies day).any w.sky.contains)

omit [DecidableEq W] in
theorem When.turns_period (w : When W) (day k : Nat) : w.turns c (day + k*c.period) = w.turns c day := by
  simp [turns,season,date,season_period,weekday_period,yearDay_period]

/-! ## The next possible day -/

/-- The first day from `start` on that passes, for a test that repeats with the calendar after the day `first`. -/
private def nextOf (test : Nat → Bool) (first start : Nat) : Option Nat := NatRange.find? test (max start first) c.period

omit [DecidableEq W] in
private theorem nextOf_spec {test : Nat → Bool} {first start : Nat} (early : ∀ d, test d → first ≤ d)
    (back : ∀ d k, first ≤ d → test (d + k*c.period) → test d) :
    match c.nextOf test first start with
    | some d => test d ∧ start ≤ d ∧ ∀ e, start ≤ e → test e → d ≤ e
    | none => ∀ e, start ≤ e → test e = false := by
  -- Each later day has a twin in the searched time.
  have twin (e : Nat) (he : start ≤ e) (ok : test e) : ∃ d, d ∈ List.range' (max start first) c.period ∧ test d ∧ d ≤ e := by
    have fe := early e ok
    have pos := c.period_pos
    refine ⟨max start first + (e - max start first) % c.period,?_,?_,?_⟩
    · exact List.mem_range'_1.mpr ⟨by omega,by have := Nat.mod_lt (e - max start first) pos; omega⟩
    · refine back _ ((e - max start first)/c.period) (by omega) ?_
      have := Nat.mod_add_div (e - max start first) c.period
      rw [Nat.mul_comm] at this
      rwa [show max start first + (e - max start first) % c.period + (e - max start first)/c.period*c.period = e by omega]
    · have := Nat.mod_le (e - max start first) c.period; omega
  unfold nextOf
  rw [NatRange.find_eq]
  cases h : (List.range' (max start first) c.period).find? test with
  | none =>
    intro e he
    cases ok : test e with
    | false => rfl
    | true =>
      obtain ⟨d,mem,td,_⟩ := twin e he ok
      exact absurd td (List.find?_eq_none.mp h d mem)
  | some d =>
    have hit := List.find?_some h
    have mem := List.mem_range'_1.mp (List.mem_of_find?_eq_some h)
    refine ⟨hit,by omega,fun e he ok => ?_⟩
    obtain ⟨x,mx,tx,le⟩ := twin e he ok
    refine Nat.le_trans (Nat.le_of_not_gt fun lt => ?_) le
    have := (List.find?_range'_eq_some.mp h).2.2 x (List.mem_range'_1.mp mx).1 lt
    simp [tx] at this

/-- The first day from `start` on at which the condition can hold with some weather. -/
def When.next? (w : When W) (start : Nat) : Option Nat := c.nextOf (w.may c) w.first start

private theorem When.may_spec (w : When W) (start : Nat) :
    match w.next? c start with
    | some d => w.may c d ∧ start ≤ d ∧ ∀ e, start ≤ e → w.may c e → d ≤ e
    | none => ∀ e, start ≤ e → w.may c e = false := by
  refine c.nextOf_spec ?_ ?_
  · intro d h; simp [may,dated] at h; exact h.1.1.1.1
  · intro d k f h
    simp only [may,dated,Bool.and_eq_true,decide_eq_true_eq,turns_period,skies,season,season_period] at h ⊢
    obtain ⟨⟨⟨⟨_,l⟩,t⟩,o⟩,s⟩ := h
    refine ⟨⟨⟨⟨f,?_⟩,t⟩,o⟩,s⟩
    cases hl : w.last with
    | none => rfl
    | some x => rw [hl] at l; simp at l ⊢; omega

/-- The answer is possible, and no earlier day is. -/
theorem When.next?_some {w : When W} {start d : Nat} (h : w.next? c start = some d) :
    w.may c d ∧ start ≤ d ∧ ∀ e, start ≤ e → w.may c e → d ≤ e := by
  have := w.may_spec c start; rwa [h] at this
/-- The answer `none` covers all later days and not only a searched part. -/
theorem When.next?_none {w : When W} {start : Nat} (h : w.next? c start = none) {e : Nat} (le : start ≤ e) : w.may c e = false := by
  have := w.may_spec c start; rw [h] at this; exact this e le

/-! ## Lists of rules. The first rule that fits decides, so write a festival before a weekday. -/

/-- What the first fitting rule says. -/
def choose? {A : Type} (rules : List (When W × A)) (day : Nat) (sky : Option W) : Option A := (rules.find? (·.1.on c day sky)).map (·.2)
/-- Every kind of day: each day with each weather that it can have. The days go on until all rules have started and the calendar repeats. Days after the end of a rule with `last` count too. -/
def kinds (rules : List (When W)) : List (Nat × Option W) :=
  let far := (rules.map fun w => max w.first (w.last.elim 0 (·+1))).foldl max 0
  (List.range (far + c.period)).flatMap fun d => match c.skies d with | [] => [(d,none)] | l => l.map (d,some ·)
/-- The numbers of the rules that never decide a day. An earlier rule hides them, or their condition cannot hold. -/
def idleRules {A : Type} (rules : List (When W × A)) : List Nat :=
  let used := (c.kinds (rules.map (·.1))).filterMap fun (d,s) => rules.findIdx? (·.1.on c d s)
  (List.range rules.length).filter (!used.contains ·)
/-- Days, with their weather, that no rule covers. -/
def uncovered {A : Type} (rules : List (When W × A)) : List (Nat × Option W) := (c.kinds (rules.map (·.1))).filter fun (d,s) => !rules.any (·.1.on c d s)
/-- The first day, weather and minute between two hours at which the number of conditions that hold is not from `low` to `high`. Ask it for music (one theme at a time), for shops (somebody is
always open) or for fish (always something to catch). The number changes only at the start and the end of the hours, so only these minutes are tested. -/
def uneven? (l : List (When W)) (from_ to : Nat) (low : Nat := 1) (high : Nat := low) : Option (Nat × Option W × Nat) :=
  let minutes := (from_ :: l.flatMap fun w => [w.from_,w.to]).eraseDups.filter fun m => from_ ≤ m && m < to
  (c.kinds l).findSome? fun (d,s) =>
    let today := l.filter (·.on c d s)
    (minutes.find? fun m => let n := today.countP fun w => w.from_ ≤ m && m < w.to; n < low || high < n).map (d,s,·)

/-- The exact chance of at least `n` days in a row with weather that passes `hit`, somewhere in `days` days from the day `from_` on. -/
def runChance (hit : W → Bool) (n from_ days : Nat) : Rat :=
  if n = 0 then 1 else
  -- The entry with the number k holds the chance of a present run of k days. The last value is the chance that a full run has happened.
  let (_,done) := (List.range days).foldl (init := (((1 : Rat) :: List.replicate (n-1) 0),(0 : Rat))) fun (now,done) i =>
    let sky := ((c.seasons[c.season (from_+i)]?).map (·.sky)).getD []
    let p : Rat := (((sky.filter fun x => hit x.1).map (·.2)).sum : Nat)/(max 1 (sky.map (·.2)).sum : Nat)
    (now.sum*(1-p) :: (now.take (n-1)).map (·*p),done + (now.getLast?.getD 0)*p)
  done
end Conditions

/-! ## Things and their sources -/

/-- One way to a thing. The player starts on a day that `when_` allows and has the thing `days` days later. The things in `needs` must be there at the start, and they do not spoil.
With `grows` the season and the dates must fit on each day until the thing is ready, for example for a crop that dies at the end of its season. The weather counts only at the start.
Several sources can give one thing. The model has no amounts and no prices. -/
structure Source (K W : Type) where
  thing : K
  when_ : When W := {}
  needs : List K := []
  days : Nat := 0
  grows : Bool := false
  deriving Repr, Inhabited, DecidableEq

section Sources
variable {K W : Type} [DecidableEq K] [DecidableEq W] (c : Almanac W)

/-- The player can start this way on the day. -/
def Source.opens (s : Source K W) (day : Nat) : Bool := s.when_.may c day && (!s.grows || (List.range (s.days+1)).all fun i => s.when_.dated c (day+i))
/-- The first day from `start` on at which the player can start. -/
def Source.next? (s : Source K W) (start : Nat) : Option Nat := c.nextOf (s.opens c) s.when_.first start
/-- The last day in one turn of the calendar on which the player can start: the last day for a seed. The search begins on the day `from_`. -/
def Source.last? (s : Source K W) (from_ : Nat := 0) : Option Nat := NatRange.findRev? (s.opens c) from_ c.period

omit [DecidableEq K] in
private theorem Source.opens_spec (s : Source K W) (start : Nat) :
    match s.next? c start with
    | some d => s.opens c d ∧ start ≤ d ∧ ∀ e, start ≤ e → s.opens c e → d ≤ e
    | none => ∀ e, start ≤ e → s.opens c e = false := by
  have shift (w : When W) (d k : Nat) (f : w.first ≤ d) (h : w.dated c (d + k*c.period)) : w.dated c d := by
    simp only [When.dated,Bool.and_eq_true,decide_eq_true_eq,When.turns_period] at h ⊢
    obtain ⟨⟨_,l⟩,t⟩ := h
    refine ⟨⟨f,?_⟩,t⟩
    cases hl : w.last with
    | none => rfl
    | some x => rw [hl] at l; simp at l ⊢; omega
  refine c.nextOf_spec ?_ ?_
  · intro d h; simp [opens,When.may,When.dated] at h; exact h.1.1.1.1.1
  · intro d k f h
    simp only [opens,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    obtain ⟨a,b⟩ := h
    constructor
    · simp only [When.may,Bool.and_eq_true] at a ⊢
      exact ⟨⟨shift _ d k f a.1.1,a.1.2⟩,by simpa [skies,season,season_period] using a.2⟩
    · refine b.imp id fun b => List.all_eq_true.mpr fun i mem => ?_
      have := List.all_eq_true.mp b i mem
      exact shift _ (d+i) k (by omega) (by rwa [show d + i + k*c.period = d + k*c.period + i by omega])

private def latest (start : Nat) : List (Option Nat) → Option Nat
  | [] => some start
  | none :: _ => none
  | some d :: l => (latest start l).map (max d)

/-- The earliest day on which a player who begins on the day `start` can hold the thing. `depth` limits the length of a chain of needs, so raise it for long recipes. The player does
everything that is possible at once. A real player is later. -/
def earliest (sources : List (Source K W)) (start : Nat) : (depth : Nat) → K → Option Nat
  | 0,_ => none
  | n+1,k => ((sources.filter (·.thing = k)).filterMap fun s =>
      (latest start (s.needs.map (earliest sources start n))).bind fun r => (s.next? c r).map (·+s.days)).min?

/-- A player who begins on the day `start` holds the thing on the day `d`, with chains of at most `depth` steps. -/
def Obtains (sources : List (Source K W)) (start : Nat) : (depth : Nat) → K → Nat → Prop
  | 0,_,_ => False
  | n+1,k,d => ∃ s ∈ sources, s.thing = k ∧ ∃ day, start ≤ day ∧ s.opens c day = true ∧ d = day + s.days ∧ ∀ m ∈ s.needs, ∃ e, e ≤ day ∧ Obtains sources start n m e

private theorem latest_some {start r : Nat} {l : List (Option Nat)} (h : latest start l = some r) : start ≤ r ∧ ∀ x ∈ l, ∃ d, x = some d ∧ d ≤ r := by
  induction l generalizing r with
  | nil => simp [latest] at h; simp [h]
  | cons x l ih =>
    cases x with
    | none => simp [latest] at h
    | some d =>
      simp only [latest,Option.map_eq_some_iff] at h
      obtain ⟨q,hq,rfl⟩ := h
      obtain ⟨a,b⟩ := ih hq
      refine ⟨by omega,fun x mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨d,rfl,by omega⟩
      · obtain ⟨e,he,le⟩ := b x mem
        exact ⟨e,he,by omega⟩

private theorem latest_le {start day : Nat} {l : List (Option Nat)} (hs : start ≤ day) (h : ∀ x ∈ l, ∃ d, x = some d ∧ d ≤ day) : ∃ r, latest start l = some r ∧ r ≤ day := by
  induction l with
  | nil => exact ⟨start,rfl,hs⟩
  | cons x l ih =>
    obtain ⟨d,rfl,le⟩ := h x (by simp)
    obtain ⟨r,hr,lr⟩ := ih fun y my => h y (by simp [my])
    exact ⟨max d r,by simp [latest,hr],by omega⟩

/-- The answer is a real way to the thing. -/
theorem earliest_sound {sources : List (Source K W)} {start n d : Nat} {k : K} (h : c.earliest sources start n k = some d) : c.Obtains sources start n k d := by
  induction n generalizing k d with
  | zero => simp [earliest] at h
  | succ n ih =>
    have mem := List.min?_mem h
    obtain ⟨s,ms,hs⟩ := List.mem_filterMap.mp mem
    obtain ⟨ms,same⟩ := List.mem_filter.mp ms
    obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨day,hd,rfl⟩ := Option.map_eq_some_iff.mp hs
    have spec := s.opens_spec c r
    rw [hd] at spec
    obtain ⟨sr,all⟩ := latest_some hr
    refine ⟨s,ms,by simpa using same,day,by omega,spec.1,rfl,fun m mm => ?_⟩
    obtain ⟨e,he,le⟩ := all _ (List.mem_map_of_mem mm)
    exact ⟨e,by omega,ih he⟩

/-- No way with chains of this length is faster. So `none` means that no such way exists on any later day. -/
theorem earliest_least {sources : List (Source K W)} {start n d : Nat} {k : K} (h : c.Obtains sources start n k d) : ∃ e, c.earliest sources start n k = some e ∧ e ≤ d := by
  induction n generalizing k d with
  | zero => exact h.elim
  | succ n ih =>
    obtain ⟨s,ms,rfl,day,sd,op,rfl,needs⟩ := h
    obtain ⟨r,hr,rd⟩ := latest_le (l := s.needs.map (c.earliest sources start n)) sd fun x mx => by
      obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mx
      obtain ⟨e,le,ob⟩ := needs m mm
      obtain ⟨f,hf,lf⟩ := ih ob
      exact ⟨f,hf,by omega⟩
    have spec := s.opens_spec c r
    cases hx : s.next? c r with
    | none => rw [hx] at spec; simp [spec day rd] at op
    | some x =>
      rw [hx] at spec
      have low := spec.2.2 day rd op
      have mem : x + s.days ∈ (sources.filter (·.thing = s.thing)).filterMap fun s =>
          (latest start (s.needs.map (c.earliest sources start n))).bind fun r => (s.next? c r).map (·+s.days) :=
        List.mem_filterMap.mpr ⟨s,List.mem_filter.mpr ⟨ms,by simp⟩,by simp [hr,hx]⟩
      cases hm : List.min? ((sources.filter (·.thing = s.thing)).filterMap fun s =>
          (latest start (s.needs.map (c.earliest sources start n))).bind fun r => (s.next? c r).map (·+s.days)) with
      | none => rw [List.min?_eq_none_iff] at hm; rw [hm] at mem; cases mem
      | some e =>
        have := (List.min?_eq_some_iff.mp hm).2 _ mem
        exact ⟨e,by rw [earliest]; exact hm,by omega⟩

/-- The longest wait for a thing, over all days on which a player can begin or miss it: `count` days from `start` on. It is `none` if the thing never comes back from some day on. -/
def longestWait? (sources : List (Source K W)) (k : K) (start count : Nat) (depth : Nat := 6) : Option Nat :=
  (List.range count).foldl (init := some 0) fun out i => do return max (← out) ((← c.earliest sources (start+i) depth k)-(start+i))

/-- A player who collects the things one by one: always the first one that is there, and at most one in `rest` days. The answer lists each thing with its day, or gives `none` if a thing has no
source. The player begins work on the next thing only after the last one, so long crops in a row take long. With `rest = 0` the player still waits for each thing. -/
def collect? (sources : List (Source K W)) (rest start : Nat) (depth : Nat := 6) (things : List K) : Option (List (K × Nat)) := go things.length start things
where go : Nat → Nat → List K → Option (List (K × Nat))
  | 0,_,_ => some []
  | n+1,day,open_ => do
    let rows ← open_.mapM fun k => (c.earliest sources day depth k).map (k,·)
    let first ← rows.foldl (init := (none : Option (K × Nat))) fun b x => if b.all (x.2 < ·.2) then some x else b
    return first :: (← go n (first.2+rest) (open_.erase first.1))
end Sources

end Almanac
end Gamelib
