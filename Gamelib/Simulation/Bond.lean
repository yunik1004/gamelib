import Gamelib.Core.NatRange

/-! Meters that rise and fall each day: friendship, mood, hunger, trust in a town, the reputation of a shop. Deeds change the points, limits stop a player who repeats one deed, and the meter
fades on days without care. Ask on which day a habit reaches a level, and find habits that never do.

Days count from zero. All points are whole numbers. The model does not know why a deed happens. If the points of a gift depend on the taste of a person, use one deed for each taste. -/

namespace Gamelib

/-- Something that changes the points once. `points` can be negative. A deed with `cares` stops the fading of this day. -/
structure Bond.Deed where
  name : String
  points : Int
  cares : Bool := true
  deriving Repr, Inhabited, DecidableEq

/-- At most `most` of these deeds count in each block of `days` days. The blocks begin on day zero, so a limit of a week starts again on the first weekday. Deeds above the limit do nothing. -/
structure Bond.Limit where
  deeds : List String
  most : Nat
  days : Nat := 1
  deriving Repr, Inhabited, DecidableEq

/-- The rules of one meter. The points stay from `low` to `high`. A day without care takes `fade` points, and `wear` points go away on every day. `levels` holds the points of each level in rising
order, for example hearts. With `keeps` the points never fall below a level that the meter has reached. -/
structure Bond where
  low : Int := 0
  high : Int
  start : Int := 0
  deeds : List Bond.Deed
  limits : List Bond.Limit := []
  fade : Nat := 0
  wear : Nat := 0
  levels : List Int := []
  keeps : Bool := false
  deriving Repr, Inhabited, DecidableEq

namespace Bond
variable (b : Bond)

inductive Issue where
  /-- The start or a level lies outside of the meter, or the ends are in the wrong order. -/
  | outside
  /-- The levels do not rise. -/
  | order
  | repeated (deed : String)
  /-- A limit names an unknown deed, allows nothing or has no days. -/
  | limit (number : Nat)
  deriving Repr, DecidableEq

def issues : List Issue :=
  (if b.low ≤ b.start && b.start ≤ b.high && b.levels.all (fun x => b.low < x && x ≤ b.high) then [] else [.outside]) ++
  (if (b.levels.zip (b.levels.drop 1)).all (fun (x,y) => x < y) then [] else [.order]) ++
  ((b.deeds.map (·.name)).eraseDups.filterMap fun n => if 1 < b.deeds.countP (·.name == n) then some (.repeated n) else none) ++
  b.limits.zipIdx.filterMap fun (l,i) => if l.most = 0 || l.days = 0 || l.deeds.isEmpty || !l.deeds.all fun d => b.deeds.any (·.name == d) then some (.limit i) else none

/-- The meter between two days. `day` is the number of the next day, and `used` counts the deeds of the running block for each limit. -/
structure State where
  points : Int
  day : Nat := 0
  used : List Nat := []
  /-- The highest level so far. -/
  best : Nat := 0
  deriving Repr, Inhabited, DecidableEq

/-- The number of levels that the points reach. -/
def level (points : Int) : Nat := (b.levels.takeWhile (· ≤ points)).length
def clamp (x : Int) : Int := max b.low (min b.high x)
def begin_ : State := {points := b.clamp b.start,used := b.limits.map fun _ => 0,best := b.level (b.clamp b.start)}

/-- One deed. The answer is `none` for an unknown deed and for a deed above a limit. -/
def deed? (used : List Nat) (name : String) : Option (Deed × List Nat) := do
  let d ← b.deeds.find? (·.name == name)
  let rows := b.limits.zip used
  if rows.any fun (l,n) => l.deeds.contains name && l.most ≤ n then none else
    some (d,rows.map fun (l,n) => if l.deeds.contains name then n+1 else n)

/-- The counts of the deeds at the start of a day. A limit whose block begins on this day starts again. -/
def fresh (s : State) : List Nat := (b.limits.zip s.used).map fun (l,n) => if s.day % max 1 l.days = 0 then 0 else n

/-- One day with its deeds in their order. The fading comes first, so a deed of the day can bring the meter back to its top. A level that `keeps` counts as reached at the end of the day. -/
def step (s : State) (deeds : List String) : State :=
  let (sum,used,cared) := deeds.foldl (init := ((0 : Int),b.fresh s,false)) fun (sum,used,cared) name => match b.deed? used name with
    | none => (sum,used,cared)
    | some (d,used) => (sum+d.points,used,cared || d.cares)
  let faded := max b.low (s.points - (b.wear : Int) - if cared then 0 else (b.fade : Int))
  let floor := if b.keeps && 0 < s.best then (b.levels[s.best-1]?).getD b.low else b.low
  let points := b.clamp (max floor (faded+sum))
  ⟨points,s.day+1,used,max s.best (b.level points)⟩

/-- The meter after each day of a habit. `habit` gives the deeds that the player tries on a day. -/
def run (habit : Nat → List String) (days : Nat) (s : State := b.begin_) : List State := match days with
  | 0 => []
  | n+1 => let t := b.step s (habit s.day); t :: run habit n t

/-- The points never leave the meter. -/
theorem step_bounds (h : b.low ≤ b.high) (s : State) (deeds : List String) : b.low ≤ (b.step s deeds).points ∧ (b.step s deeds).points ≤ b.high := by
  simp only [step,clamp]; omega
theorem run_length (habit : Nat → List String) (days : Nat) (s : State) : (b.run habit days s).length = days := by
  induction days generalizing s with
  | zero => rfl
  | succ n ih => simp [run,ih]

/-- The number of days until a habit reaches a level, counted from one. Level one is the first of `levels`. It is `none` if `most` days do not suffice. -/
def daysTo? (habit : Nat → List String) (level : Nat) (most : Nat := 1000) : Option Nat := ((b.run habit most).findIdx? (level ≤ ·.best)).map (·+1)
/-- The days to each level for one habit. -/
def pace (habit : Nat → List String) (most : Nat := 1000) : List (Option Nat) :=
  let l := b.run habit most
  (List.range b.levels.length).map fun k => (l.findIdx? (k+1 ≤ ·.best)).map (·+1)
/-- The first day, counted from one, at which the meter is at its low end or at another limit. Use it for hunger or for a plant that dries out. -/
def emptyAt? (habit : Nat → List String) (most : Nat := 1000) (limit : Int := b.low) : Option Nat := ((b.run habit most).findIdx? (·.points ≤ limit)).map (·+1)
/-- The deeds that the limits refuse in a habit, with their day from zero. A player who tries them loses the thing or the time, so the game should say no before. -/
def refused (habit : Nat → List String) (days : Nat) : List (Nat × String) :=
  let states := b.begin_ :: b.run habit days
  (states.take days).flatMap fun s =>
    ((habit s.day).foldl (init := (([] : List (Nat × String)),b.fresh s)) fun (out,used) name => match b.deed? used name with
      | none => ((s.day,name) :: out,used)
      | some (_,used) => (out,used)).1.reverse
/-- A habit that repeats after `turn` days and gains nothing in the last of `turns` turns, below the top level. The player works without an end and gets no nearer. `turn` must be a whole
multiple of the days of each limit. -/
def stalls (habit : Nat → List String) (turn : Nat) (turns : Nat := 50) : Bool :=
  let l := b.run habit (turn*(turns+1))
  match l[turn*turns-1]?,l.getLast? with
  | some x,some y => y.points ≤ x.points && y.best < b.levels.length
  | _,_ => false

end Bond
end Gamelib
