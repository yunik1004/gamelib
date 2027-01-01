import Gamelib.World.Rules.ContestField

/-! Seasons, leagues, cups and careers over the results of any contest. The tool only asks for a function that plays one meeting: a run of a world with a judge, a quick guess from strengths, or a
board game.

A member of a league is of any type `C`, so a caller puts squads, money, form and age into it. `rest` and `between` change members after a round and after a season, for recovery, training, sales and
retirement. The rule `standings` writes points of a league into the world, for a season that goes on in one world.

Limits: a meeting of two sides is a round robin. For contests with more sides, all members meet in each round. -/

namespace Gamelib.World.Rules.Contest

/-- What a meeting gives: the places of its sides in their order, zero for the first, and the scores. Sides with a tie have the same place. -/
structure Outcome where
  places : List Nat
  scores : List Int := []
  deriving Repr, BEq, Inhabited

/-- The places that scores give. With `low` a small score is better. -/
def Outcome.of (scores : List Int) (low : Bool := false) : Outcome := ⟨scores.map fun x => scores.countP fun y => if low then y < x else x < y,scores⟩

/-- All pairs of `n` members in rounds, so that each one plays at most once in a round. In each second leg the home side changes. -/
def pairs (n : Nat) (legs : Nat := 2) : List (List (Nat × Nat)) :=
  let m := n + n%2
  if n < 2 then [] else
  (List.range legs).flatMap fun leg => (List.range (m-1)).map fun r => (List.range (m/2)).filterMap fun k =>
    -- One member stays, and the others move on a circle.
    let a := if k == 0 then m-1 else (r + k) % (m-1)
    let b := (r + (m-1) - k) % (m-1)
    let (a,b) := if (if k == 0 then r else k) % 2 == 0 then (a,b) else (b,a)
    if n ≤ a || n ≤ b then none else some (if leg % 2 == 0 then (a,b) else (b,a))

/-- Everybody meets each other one in each leg, nobody meets themselves, and nobody plays twice in a round. -/
def fair (n legs : Nat) : Bool :=
  let l := pairs n legs
  let all := l.flatten
  l.all (fun r => let p := r.flatMap fun (a,b) => [a,b]; p.eraseDups.length == p.length) &&
  (List.range n).all fun a => (List.range n).all fun b => all.countP (fun p => p == (a,b) || p == (b,a)) == if a == b then 0 else legs
/-- Up to ten members meet each other equally often. -/
theorem pairs_fair : ∀ n ∈ List.range 11, ∀ legs ∈ [1,2], fair n legs = true := by decide +kernel

/-- One line of a table. `plus` and `minus` are the sums of the own scores and of the best other scores. `gained` holds the
points from the meetings with each other member. -/
structure Standing where
  who : Nat
  points : Nat := 0
  won : Nat := 0
  level : Nat := 0
  lost : Nat := 0
  plus : Int := 0
  minus : Int := 0
  places : List Nat := []
  gained : List (Nat × Nat) := []
  deriving Repr, BEq, Inhabited

/-- How the table breaks equal points: the difference of scores, the sum of the own scores, the number of wins, the better place in the latest
round that separates them, or the points from the meetings `between` the members with equal points. -/
inductive Breaker where | difference | plus | wins | latest | between deriving Repr, DecidableEq, Inhabited

/-- The laws of a league. `points` holds the points of each place, and `level` those of all who share the first place. Without `level` they get the points of the place. In the last round all points
count `boost` times. With `field` all members meet in each of `rounds` rounds, and else there are `legs` round robins. The best `finals` of the table play for the title in knock-out rounds of up to
`best` meetings. -/
structure League (C : Type) where
  play : List C → Nat → List C × Outcome
  rest : C → C := id
  between : Array C → List Nat → Nat → Array C := fun l _ _ => l
  points : List Nat := [3,0]
  level : Option Nat := some 1
  boost : Nat := 1
  legs : Nat := 2
  field : Bool := false
  rounds : Nat := 10
  breakers : List Breaker := [.difference,.plus]
  finals : Nat := 0
  best : Nat := 1

/-- What a season gives: the members after it, the table, the champion, the number of rounds after which nobody could pass the first one any more, and the results of all rounds. -/
structure Report (C : Type) where
  members : Array C
  table : List Standing
  champion : Option Nat
  settled : Nat
  rounds : Nat
  log : List (Nat × List Nat × Outcome)
  deriving Inhabited

namespace League
variable {C : Type} [Inhabited C] (l : League C)

/-- The points of a place in a meeting. -/
def gives (o : Outcome) (place : Nat) : Nat := match l.level with
  | some n => if place == 0 && 1 < o.places.countP (· == 0) then n else l.points.getD place 0
  | none => l.points.getD place 0

private def better (t : List Standing) (a b : Standing) : Breaker → Option Bool
  | .difference => let x := a.plus - a.minus; let y := b.plus - b.minus; if x == y then none else some (y < x)
  | .plus => if a.plus == b.plus then none else some (b.plus < a.plus)
  | .wins => if a.won == b.won then none else some (b.won < a.won)
  | .latest => ((a.places.zip b.places).find? fun (x,y) => x != y).map fun (x,y) => x < y
  | .between =>
    let level := (t.filter (·.points == a.points)).map (·.who)
    let sum (s : Standing) : Nat := s.gained.foldl (fun n (j,x) => if level.contains j then n + x else n) 0
    if sum a == sum b then none else some (sum b < sum a)
/-- The table in order. Members without any difference keep their order, so shuffle the members before a season. -/
def sort (t : List Standing) : List Standing := t.mergeSort fun a b =>
  if a.points != b.points then b.points < a.points else match l.breakers.findSome? (better t a b) with | some x => x | none => a.who ≤ b.who

/-- The meetings of each round. -/
def plan (n : Nat) : List (List (List Nat)) := if l.field then List.replicate l.rounds [List.range n] else (pairs n l.legs).map (·.map fun (a,b) => [a,b])

/-- Mistakes in the laws. -/
def issues (n : Nat) : List String :=
  (if n < 2 then ["a league needs two members"] else []) ++
  (if l.points.length < 2 || l.points.getD 0 0 ≤ l.points.getD 1 0 then ["the first place gets no more than the second"] else []) ++
  (if l.level.any (l.points.getD 0 0 ≤ ·) then ["a tie gives as much as a win"] else []) ++
  (if n < l.finals then ["more members in the finals than in the league"] else []) ++
  (if l.best % 2 == 0 then ["an even number of meetings can end level"] else [])

private def note (o : Outcome) (who : List Nat) (k boost : Nat) (s : Standing) : Standing :=
  let place := o.places.getD k 0
  let level := place == 0 && 1 < o.places.countP (· == 0)
  let other := (o.scores.zipIdx.filter (·.2 != k)).foldl (fun m (x,_) => max m x) (if o.scores.isEmpty then 0 else -1000000)
  {s with points := s.points + boost*l.gives o place,won := s.won + if place == 0 && !level then 1 else 0,level := s.level + if level then 1 else 0,lost := s.lost + if place != 0 then 1 else 0
          plus := s.plus + o.scores.getD k 0,minus := s.minus + other,places := place :: s.places
          gained := who.foldl (init := s.gained) fun g j => if j == s.who then g else match g.find? (·.1 == j) with
            | some (_,x) => (j,x + boost*l.gives o place) :: g.filter (·.1 != j)
            | none => (j,boost*l.gives o place) :: g}

/-- A series between two members. The better one of the table wins if it ends level. -/
private def series (members : Array C) (a b : Nat) (dice : Lab.Dice) : Array C × Nat × Lab.Dice := Id.run do
  let mut m := members
  let mut d := dice
  let mut x := 0
  let mut y := 0
  for k in [0:max 1 l.best] do
    if l.best < 2*x + 1 || l.best < 2*y + 1 then break
    let (seed,d') := d.roll 1000000007
    d := d'
    -- The home side changes.
    let (p,q) := if k % 2 == 0 then (a,b) else (b,a)
    let (r,o) := l.play [m[p]!,m[q]!] seed
    m := (m.set! p (r.getD 0 m[p]!)).set! q (r.getD 1 m[q]!)
    let first := o.places.getD 0 0
    let second := o.places.getD 1 0
    if (first < second && p == a) || (second < first && p == b) then x := x + 1
    if (first < second && p == b) || (second < first && p == a) then y := y + 1
  return (m,if x < y then b else a,d)

/-- The winner of knock-out rounds. The best one meets the last one. With a number that is no power of two, the best ones wait for the next round. -/
def knockout (members : Array C) (order : List Nat) (seed : Nat) : Array C × Option Nat := Id.run do
  let mut m := members
  let mut left := order
  let mut d := Lab.Dice.ofSeed seed
  for _ in [0:order.length] do
    let n := left.length
    if n ≤ 1 then break
    let mut full := 1
    while full < n do full := 2*full
    let free := full - n
    let mut next := left.take free
    let play := (left.drop free).toArray
    for k in [0:play.size/2] do
      let (m',i,d') := l.series m play[k]! play[play.size-1-k]! d
      m := m'
      d := d'
      next := next ++ [i]
    left := next.mergeSort fun a b => order.idxOf a ≤ order.idxOf b
  return (m,left.head?)

/-- Play one season. -/
def season (members : Array C) (seed : Nat) : Report C := Id.run do
  let n := members.size
  let plan := l.plan n
  let rounds := plan.length
  let top := l.points.foldl max (l.level.getD 0)
  let mut m := members
  let mut t : Array Standing := (Array.range n).map fun who => {who}
  let mut d := Lab.Dice.ofSeed seed
  let mut log := []
  let mut settled := rounds
  for (r,k) in plan.zipIdx do
    let boost := if k + 1 == rounds then l.boost else 1
    for who in r do
      let (s,d') := d.roll 1000000007
      d := d'
      let (after,o) := l.play (who.map (m[·]!)) s
      for (i,j) in who.zipIdx do
        m := m.set! i (after.getD j m[i]!)
        t := t.modify i (l.note o who j boost)
      log := (k,who,o) :: log
    m := m.map l.rest
    -- The most that somebody can still get.
    let rest (i : Nat) : Nat := ((plan.zipIdx.drop (k+1)).map fun (r,j) => r.countP (·.contains i)*top*(if j + 1 == rounds then l.boost else 1)).foldl (· + ·) 0
    if settled == rounds && k + 1 < rounds then
      let table := l.sort t.toList
      if (table.head?).any fun a => table.tail.all fun b => b.points + rest b.who < a.points then settled := k + 1
  let table := l.sort t.toList
  let order := table.map (·.who)
  let (s,_) := d.roll 1000000007
  let (after,champion) := if l.finals < 2 then (m,order.head?) else l.knockout m (order.take l.finals) s
  return {members := after,table,champion,settled,rounds,log := log.reverse}

/-- Several seasons one after the other. `between` gets the members, the order of the last table and a seed. The answer has the champions and the members at the end. -/
def career (members : Array C) (seasons seed : Nat) : List (Option Nat) × Array C := Id.run do
  let mut m := members
  let mut out := []
  for k in [0:seasons] do
    let r := l.season m (seed + 7919*k)
    out := r.champion :: out
    m := l.between r.members (r.table.map (·.who)) (seed + 7919*k + 1)
  return (out.reverse,m)

/-- The members who can still have the most points at the end, if they win all that is left and the others get nothing. `left` holds the meetings that each one still has. -/
def hopeful (table : List Standing) (left : Nat → Nat) : List Nat :=
  let top := l.points.foldl max (l.level.getD 0)
  let best := table.foldl (fun m s => max m s.points) 0
  table.filterMap fun s => if best ≤ s.points + left s.who*top then some s.who else none

end League

/-- A quick meeting for members with a strength, without a world. Each side scores `mean` on the average, times or divided by a factor that grows with the gap to the mean of the others. `home` adds
to the strength of the first side. The scores have steps of `unit`, and `tries` is the number of chances. -/
def quick (strength : List Float) (mean : Float := 1.4) (home : Float := 0) (tries : Nat := 20) (unit : Int := 1) (seed : Nat := 0) : Outcome := Id.run do
  let l := strength.toArray.mapIdx fun i x => if i == 0 then x + home else x
  let all := l.foldl (· + ·) 0
  let mut d := Lab.Dice.ofSeed seed
  let mut out := #[]
  for x in l do
    let gap := x - (all - x)/max 1 (l.size.real - 1)
    let p := min 0.95 (mean*(gap/2).exp/max 1 tries.real)
    let mut n : Int := 0
    for _ in [0:tries] do
      let (b,d') := luck d p
      d := d'
      if b then n := n + unit
    out := out.push n
  return .of out.toList

/-! ## The story of one contest -/

/-- What a designer asks about one contest or one season: the winner, the number of scores, the share of them after which the leader never changed (zero is at once), the changes of the only leader,
the largest lead that the winner made up, and whether the last score decided. -/
structure Story where
  winner : Option Nat := none
  scores : Nat := 0
  settled : Float := 0
  turns : Nat := 0
  behind : Nat := 0
  close : Bool := false
  deriving Repr, BEq, Inhabited

/-- Tell the story from the scores in their order: who scored and how much. With `low` fewer is better, as with strokes. -/
def story (sides : Nat) (scores : List (Nat × Nat)) (low : Bool := false) : Story := Id.run do
  let head (l : Array Nat) : Option Nat := (List.range sides).find? fun i => (List.range sides).all fun j => i == j || if low then l[i]! < l[j]! else l[j]! < l[i]!
  let mut sum := Array.replicate sides 0
  let mut heads : Array (Option Nat) := #[none]
  let mut sums := #[sum]
  for (i,n) in scores do
    sum := sum.modify i (· + n)
    sums := sums.push sum
    heads := heads.push (head sum)
  let winner := head sum
  let n := scores.length
  let real := (heads.toList.filterMap id)
  let turns := (real.zip (real.drop 1)).countP fun (a,b) => a != b
  let same := (heads.toList.reverse.takeWhile (· == winner)).length
  let behind := winner.elim 0 fun i => sums.foldl (init := 0) fun m l => (List.range sides).foldl (init := m) fun m j => max m (if low then l[i]! - l[j]! else l[j]! - l[i]!)
  return {winner,scores := n,settled := if n == 0 then 0 else (n + 1 - same).real/n.real,turns,behind,close := winner.isSome && 0 < n && heads[n-1]! != winner}

/-- The scores of a recorded contest, from the events `point` with this good. `sides` are the numbers of the things of the sides. -/
def scored (log : Array (Float × Event)) (sides : List Id) (good : String := "point") : List (Nat × Nat) :=
  (log.filterMap fun (_,e) => if e.kind != "point" || e.what != good then none else (e.whom.bind (sides.idxOf? ·)).map (·,e.amount.toUInt64.toNat)).toList

/-- A season inside a world. When a contest ends, the event `over` names each side and its place. The thing of the side gets the points of this place as the good `good`, or `level` if sides share
the first place. Sides of one contest share the first place if nobody has won. `contest` is the name of the table, and an empty name means all judges. A game of turns has no thing in `whom`, so it
never counts. -/
def standings (points : List Nat := [3,0]) (level : Nat := 1) (good : String := "league") (contest : String := "") : Rule Unit := .of "standings" fun w => w.events.filterMap fun e => do
  if e.kind != "over" then none else
  let i ← e.who
  if contest != "" && e.what != contest || e.whom.isNone then none else
  let first := w.events.filter fun o => o.kind == "over" && o.whom == e.whom && o.what == e.what && o.amount == 0
  let n := if e.amount == 0 && 1 < first.size then level else points.getD e.amount.toUInt64.toNat 0
  if n == 0 then none else some (.deal [⟨none,some i,good,n⟩])

end Gamelib.World.Rules.Contest
