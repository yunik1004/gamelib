import Gamelib.Simulation.Grower

/-! Play a life in days. Each day has an amount of energy and a clock, and the player spends both: work in a field, feed animals, fish, talk, buy, sell, build, craft. Things can take some days until
they are there. Growers of `Gamelib.Simulation.Grower` grow in the night. Use it for a farm, an inn, a student life or a survivor in a camp.

Everything that the player can do is data. Money is a thing like all others, so a sale uses fish and gives coins. A machine is a thing that an act uses and gives back some days later. An act that takes a
tool away and brings back a better one works in the same way. Rules that need a function are in `DayLife`, for example the energy of a better tool.

The engine is exact and repeats with the same seed. The computer players are functions of the game. Their results do not predict people. -/

namespace Gamelib

/-- One thing that the player can do. It needs `energy` and `minutes`, uses `uses` and gives `gains` after `after` days. With `odds` below 100 it fails sometimes, and then it gives nothing. It
needs the things in `with_`, which stay. `most` limits the number for each day. `at_` is the place of the act, and an empty text allows every place. -/
structure DayLife.Act (W : Type) where
  name : String
  energy : Nat := 0
  minutes : Nat := 0
  uses : List (String × Nat) := []
  gains : List (String × Nat) := []
  after : Nat := 0
  odds : Nat := 100
  with_ : List String := []
  most : Option Nat := none
  at_ : String := ""
  when_ : Almanac.When W := {}
  deriving Repr, Inhabited, DecidableEq

/-- The things of the player. Each name occurs once. -/
abbrev DayLife.Store := List (String × Nat)

/-- The state during a day. `fed` holds the numbers of the groups that got their care today, `coming` holds things with the day on which they arrive, and `did` the acts of today. -/
structure DayLife.State (W : Type) where
  day : Nat := 0
  sky : Option W := none
  minute : Nat
  energy : Nat
  place : String := ""
  store : DayLife.Store := []
  groups : List (Grower.Group W) := []
  fed : List Nat := []
  coming : List (Nat × String × Nat) := []
  did : List (String × Nat) := []
  /-- Units that died, by the name of the grower. -/
  lost : DayLife.Store := []
  dice : Lab.Dice := .ofSeed 0
  deriving Repr, Inhabited

/-- The rules of the game. A day runs from `dawn` to `dusk`, in minutes. The clock stops the player at `dusk`.
* `coin` is the thing that pays the price of a grower.
* `tune` changes an act for the things that the player owns, for example a better hoe.
* `care` gives the energy and the minutes to care for `n` units of a grower.
* `helpers` is the number of units in the space of a grower that get care without the player on each day, for example from pipes. They serve the groups in their order, and the player cares for the rest.
* `room` is the greatest number of units in the space of a grower. Growers with the same `pool` share both numbers.
* `way` gives the minutes between two places. It is `none` without a way.
* `rest` gives the energy of the next morning. It can read how late it is, where the player is and what is left. -/
structure DayLife (W : Type) where
  calendar : Almanac W
  acts : List (DayLife.Act W)
  growers : List (Grower W) := []
  coin : String := "coin"
  energy : Nat := 100
  dawn : Nat := 360
  dusk : Nat := 1440
  tune : (String → Nat) → DayLife.Act W → DayLife.Act W := fun _ a => a
  care : (String → Nat) → Grower W → Nat → Nat × Nat := fun _ g n => (n*g.work,n)
  helpers : (String → Nat) → Grower W → Nat := fun _ _ => 0
  room : (String → Nat) → Grower W → Nat := fun _ _ => 1000
  way : String → String → Option Nat := fun _ _ => some 0
  rest : DayLife.State W → Nat := fun _ => energy

namespace DayLife
def Store.amount (s : Store) (k : String) : Nat := (s.lookup k).getD 0
def Store.set (s : Store) (k : String) (n : Nat) : Store := match s with
  | [] => [(k,n)]
  | x :: l => if x.1 == k then (k,n) :: l else x :: Store.set l k n
def Store.add (s : Store) (l : List (String × Nat)) (times : Nat := 1) : Store := l.foldl (fun s (k,n) => s.set k (s.amount k+times*n)) s
/-- Pay a list of things, or give `none` if one of them does not suffice. -/
def Store.pay? (s : Store) (l : List (String × Nat)) (times : Nat := 1) : Option Store :=
  l.foldlM (fun s (k,n) => if times*n ≤ s.amount k then some (s.set k (s.amount k-times*n)) else none) s

/-- What a player does next. Numbers of groups count from zero. -/
inductive Do where
  /-- Do an act several times. Each time counts for energy, minutes and `most`. -/
  | act (name : String) (times : Nat := 1)
  | go (place : String)
  /-- Let the clock run to this minute, for example until a shop opens. -/
  | wait (minute : Nat)
  /-- Buy and start units of a grower. -/
  | start (grower : String) (count : Nat)
  /-- Care for a whole group. The feed for all units comes from the store. The energy counts only for units without a helper. -/
  | tend (group : Nat)
  | reap (group : Nat)
  | sleep
  deriving Repr, DecidableEq, Inhabited

/-- Why the game refuses. -/
inductive No where
  | unknown | closed | time | energy | goods | tool | limit | room | elsewhere | nothing
  deriving Repr, DecidableEq, Inhabited

variable {W : Type} [DecidableEq W] (r : DayLife W)

def grower? (name : String) : Option (Grower W) := r.growers.find? (·.name == name)
/-- The act as it is with the things of the player. -/
def act? (s : State W) (name : String) : Option (Act W) := (r.acts.find? (·.name == name)).map (r.tune s.store.amount)
omit [DecidableEq W] in
/-- The number of units in a space: a `pool`, or the name of a grower without one. -/
def units (s : State W) (space : String) : Nat := ((s.groups.filter (·.kind.space == space)).map (·.count)).sum

/-- Spend energy and minutes. -/
def spend (s : State W) (energy minutes : Nat) : Except No (State W) :=
  if s.energy < energy then .error .energy else if r.dusk < s.minute+minutes then .error .time else .ok {s with energy := s.energy-energy,minute := s.minute+minutes}
omit [DecidableEq W] in
theorem spend_ok {s t : State W} {e m : Nat} (h : r.spend s e m = .ok t) : t.energy + e = s.energy ∧ t.minute = s.minute + m ∧ t.minute ≤ r.dusk ∧ t.store = s.store := by
  unfold spend at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact ⟨by simp only []; omega,rfl,by simp only []; omega,rfl⟩

/-- How many of `n` tries work. -/
private def tries (odds : Nat) : Nat → Lab.Dice → Nat × Lab.Dice
  | 0,d => (0,d)
  | n+1,d => if 100 ≤ odds then (n+1,d) else let (ok,d) := d.chance odds; let (k,d) := tries odds n d; (if ok then k+1 else k,d)

private def tidy (s : State W) (sky : Option W) (tended : List Nat) : List (Option (Grower.Group W)) × Store :=
  let groups := s.groups.zipIdx.map fun (g,i) => (g,g.night r.calendar sky (tended.contains i) (s.day+1))
  (groups.map (·.2),groups.foldl (fun l (g,x) => if x.isNone then l.add [(g.kind.name,g.count)] else l) s.lost)

omit [DecidableEq W] in
/-- For each group, the units that the helpers serve today. The first groups come first. -/
def helped (s : State W) : List Nat :=
  (s.groups.foldl (init := (([] : List Nat),([] : Store))) fun (out,used) g =>
    let before := Store.amount used g.kind.space
    let n := min g.count (r.helpers s.store.amount g.kind-before)
    (n :: out,Store.set used g.kind.space (before+n))).1.reverse
omit [DecidableEq W] in
/-- The numbers of the groups that need no care from the player today: the player did it, or the helpers serve all units. -/
def content (s : State W) : List Nat :=
  let helped := r.helped s
  (s.groups.zipIdx.filter fun (g,i) => s.fed.contains i || g.count ≤ helped.getD i 0).map (·.2)

/-- The night: growth, weather, arrivals and new energy. -/
def night (s : State W) : State W :=
  let (groups,lost) := r.tidy s s.sky (r.content s)
  let (sky,dice) := r.calendar.roll (s.day+1) s.dice
  let (now,later) := s.coming.partition (·.1 ≤ s.day+1)
  {s with day := s.day+1,sky,dice,minute := r.dawn,energy := r.rest s,groups := groups.filterMap id,lost,fed := [],did := [],coming := later,store := s.store.add (now.map (·.2))}

/-- One step of the player, or the reason of a refusal. -/
def step (s : State W) : Do → Except No (State W)
  | .sleep => .ok (r.night s)
  | .go p => if p == s.place then .error .nothing else match r.way s.place p with
    | none => .error .elsewhere
    | some m => (r.spend s 0 m).map ({· with place := p})
  | .wait m => if m ≤ s.minute then .error .nothing else if r.dusk < m then .error .time else .ok {s with minute := m}
  | .act name n => do
    let some a := r.act? s name | .error .unknown
    if n = 0 then .error .nothing
    if a.at_ != "" && a.at_ != s.place then .error .elsewhere
    unless a.when_.at_ r.calendar s.day s.sky s.minute do .error .closed
    unless a.with_.all fun k => 0 < s.store.amount k do .error .tool
    let done := (s.did.lookup name).getD 0
    if a.most.any (· < done+n) then .error .limit
    let some store := s.store.pay? a.uses n | .error .goods
    let t ← r.spend s (n*a.energy) (n*a.minutes)
    let (k,dice) := tries a.odds n s.dice
    let did := Store.set s.did name (done+n)
    if a.after = 0 then return {t with store := store.add a.gains k,dice,did}
    else return {t with store,dice,did,coming := s.coming ++ if k = 0 then [] else a.gains.map fun (x,m) => (s.day+a.after,x,k*m)}
  | .start name n => do
    let some g := r.grower? name | .error .unknown
    if n = 0 then .error .nothing
    if g.at_ != "" && g.at_ != s.place then .error .elsewhere
    unless g.when_.at_ r.calendar s.day s.sky s.minute do .error .closed
    if r.room s.store.amount g < units s g.space+n then .error .room
    let some store := s.store.pay? [(r.coin,g.price)] n | .error .goods
    let t ← r.spend s (n*g.setup) n
    return {t with store,groups := s.groups ++ [g.plant n s.day]}
  | .tend i => do
    let some g := s.groups[i]? | .error .unknown
    if s.fed.contains i then .error .nothing
    if g.kind.at_ != "" && g.kind.at_ != s.place then .error .elsewhere
    let some store := s.store.pay? g.kind.feed g.count | .error .goods
    let (e,m) := r.care s.store.amount g.kind (g.count-(r.helped s).getD i 0)
    let t ← r.spend s e m
    return {t with store,fed := i :: s.fed}
  | .reap i => do
    let some g := s.groups[i]? | .error .unknown
    unless g.ripe do .error .nothing
    if g.kind.at_ != "" && g.kind.at_ != s.place then .error .elsewhere
    let t ← r.spend s 0 g.count
    let (things,left) := g.reap
    match left with
    | some x => return {t with store := s.store.add things,groups := s.groups.set i x}
    -- The later groups move up by one, and their marks move with them.
    | none => return {t with store := s.store.add things,groups := s.groups.eraseIdx i,fed := s.fed.filterMap fun j => if j = i then none else some (if i < j then j-1 else j)}

/-- The first morning. -/
def begin_ (store : Store) (place : String := "") (dice : Lab.Dice := .ofSeed 0) (day : Nat := 0) : State W :=
  let (sky,dice) := r.calendar.roll day dice
  {day,sky,dice,minute := r.dawn,energy := r.energy,store,place}

/-- A player with a list of wishes for each moment, the most important one first. The player takes the first one that the game accepts. -/
def wishing (wishes : State W → List Do) (s : State W) : Option Do := (wishes s).find? fun d => match r.step s d with | .ok _ => true | .error _ => false
/-- The step of such a player is always accepted. -/
theorem wishing_ok {wishes : State W → List Do} {s : State W} {d : Do} (h : r.wishing wishes s = some d) : ∃ t, r.step s d = .ok t := by
  have := List.find?_some h
  split at this
  · exact ⟨_,by assumption⟩
  · cases this

/-- A player with errands: places with the steps to try there, the most important errand first. The player goes to a place only if one of its steps will be accepted there. An empty name means any place. -/
def errands (list : State W → List (String × List Do)) (s : State W) : Option Do :=
  let ok (s : State W) (d : Do) : Bool := match r.step s d with | .ok _ => true | .error _ => false
  (list s).findSome? fun (p,l) => if p == "" || p == s.place then l.find? (ok s) else match r.step s (.go p) with
    | .ok t => if l.any (ok t) then some (.go p) else none
    | .error _ => none

/-- One day of a player. `player` names the next step. The day ends with `none`, with `sleep`, with a refused step or after `most` steps. The answer holds the last state before the night. -/
def day (player : State W → Option Do) (s : State W) : (most : Nat := 200) → State W
  | 0 => s
  | n+1 => match player s with
    | none | some .sleep => s
    | some d => match r.step s d with
      | .error _ => s
      | .ok t => day player t n
/-- The evening of each day. -/
def live (player : State W → Option Do) (s : State W) (days : Nat) (most : Nat := 200) : List (State W) := match days with
  | 0 => []
  | n+1 => let t := r.day player s most; t :: live player (r.night t) n most
/-- A walk without energy is always possible, if the time suffices. So a tired player gets home. -/
theorem go_free {s : State W} {p : String} {m : Nat} (ne : (p == s.place) = false) (way : r.way s.place p = some m) (time : s.minute+m ≤ r.dusk) :
    ∃ t, r.step s (.go p) = .ok t ∧ t.place = p ∧ t.energy = s.energy := by
  refine ⟨{s with minute := s.minute+m,place := p},?_,rfl,rfl⟩
  simp [step,ne,way,spend,Nat.not_lt.mpr time,Except.map]

/-- Follow a fixed list. Give the state and the refused steps with their number in the list. Use it for a planned first day. -/
def follow (s : State W) (l : List Do) : State W × List (Nat × No) :=
  let (s,out) := l.zipIdx.foldl (init := (s,([] : List (Nat × No)))) fun (s,out) (d,i) => match r.step s d with | .ok t => (t,out) | .error e => (s,(i,e) :: out)
  (s,out.reverse)

end DayLife
end Gamelib
