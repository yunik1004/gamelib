import Gamelib.Simulation.Pitch.Kit

/-! Find mistakes in the data of a match, and read many matches at once: the spread of the scores, the chance of the weaker team, comebacks, the causes of scores and tables of tactics. -/

namespace Gamelib.Pitch
open Lab

/-- A mistake in the data. A side is `true` for the first team, and numbers are positions. -/
inductive Issue where
  | noTeam
  | shortSquad (first : Bool)
  /-- The shape or the guard of the tactic has no spot for a slot. -/
  | shortShape (first : Bool) (tactic : String)
  | spotOutside (first : Bool) (tactic : String) (slot : Nat)
  /-- The field has no goal and no net. -/
  | noGoal
  | goalOutside (goal : Nat)
  /-- Neither the clock nor a race ends the match. -/
  | noEnd
  /-- The players have no way to pass the ball. -/
  | noPass
  /-- Nobody can score with a shot from any place, and no zone exists. -/
  | noShot (first : Bool)
  | rating (first : Bool) (player : Nat)
  /-- The player cannot run or cannot reach the ball. -/
  | stiff (first : Bool) (player : Nat)
  | unknownPower (first : Bool) (player power : Nat)
  /-- No player has this power. -/
  | unusedPower (power : String)
  /-- The power costs more than a full store of energy, or it does nothing. -/
  | emptyPower (power : String)
  | restartOutside (why : Stop)
  | restartTaker (why : Stop)
  /-- Play must start with a shot, but no goal takes shots. -/
  | restartShot (why : Stop)
  /-- An attack must end before a player can think once. -/
  | shortClock
  | padOutside (pad : Nat)
  /-- A keeper needs a goal with a mouth. -/
  | idleKeeper
  /-- Fouls or cards send players off, but no try is a foul. -/
  | noFoul
  /-- With contact, the player has no body or no weight. -/
  | noBody (first : Bool) (player : Nat)
  /-- Each touch is a hard hit, or a hit sends a player out before it is hard. -/
  | badContact
  /-- A tactic hunts opponents, but the rules have no contact. -/
  | idleHunt (first : Bool) (tactic : String)
  /-- No player can reach a ball above the net. -/
  | lowBlock (first : Bool)
  deriving Repr, DecidableEq

/-- Check the data before a match. An empty list does not prove that the game is good. Play a trial and use `Match.faults` too. -/
def Match.issues (g : Match) : List Issue := Id.run do
  let r := g.rules
  let f := r.field
  let mut out := []
  if r.team = 0 then out := .noTeam :: out
  let shots := f.net.isSome || f.goals.any fun x => !(x.frame matches .zone _)
  if f.goals.isEmpty && f.net.isNone then out := .noGoal :: out
  for h : i in [0:f.goals.size] do
    let x := f.goals[i]
    let bad : Bool := match x.frame with
      | .mouth half height => half = 0 || height = 0 || f.wide < x.y.natAbs+half
      | .hoop height => height = 0 || f.wide < x.y.natAbs
      | .zone d => d = 0 || f.long < d
    if bad || f.long ≤ x.inside || x.worth = 0 then out := .goalOutside i :: out
  if r.timer.length = 0 && r.races.isEmpty then out := .noEnd :: out
  if r.kick.roll.isNone && r.kick.arc.isNone && 1 < r.team && f.net.all (1 < ·.touches) then out := .noPass :: out
  if r.keeper && !(f.goals.any fun x => x.frame matches .mouth ..) then out := .idleKeeper :: out
  for h : i in [0:f.pads.size] do if !f.holds f.pads[i].at_ then out := .padOutside i :: out
  for s in Stop.all do
    let x := r.restart s
    let outside : Bool := match x.place with | .own d | .mark d => 2*f.long < d | _ => false
    if outside then out := .restartOutside s :: out
    if x.taker.any (r.team ≤ ·) then out := .restartTaker s :: out
    if x.opening == .shot && !shots then out := .restartShot s :: out
  if let some t := r.tackle then
    let fouls := (g.one.squad ++ g.two.squad).any fun p => 0 < r.odds.foul {who := p,foe := some p}
    if (0 < t.fouls || 0 < t.cards) && !fouls && !(r.contact.any (·.clean.isSome)) then out := .noFoul :: out
  if let some c := r.contact then if c.hard = 0 || c.wreck.any (·.1 < c.hard) then out := .badContact :: out
  for first in [true,false] do
    let t := g.team first
    if let some {height,block := some b,..} := f.net then
      if t.squad.all fun p => p.tall+b.jump < height then out := .lowBlock first :: out
    if t.squad.size < r.team then out := .shortSquad first :: out
    let c := t.coach
    if min ((r.timer.shot).getD 1000000) ((r.timer.hold).getD 1000000) ≤ c.wits.react && !out.contains .shortClock then out := .shortClock :: out
    let plans := match c.plan with | none => [c.tactic] | some p => [p 0 0,p 1 900,p (-1) 900]
    for x in plans do
      if 0 < x.hunt && r.contact.isNone then out := .idleHunt first x.name :: out
      if x.shape.size < r.team || (!x.guard.isEmpty && x.guard.size < r.team) then out := .shortShape first x.name :: out
      for i in [0:r.team] do
        if [x.shape,x.guard].any fun a => a[i]?.any fun p => 1000 < p.x.natAbs || 1000 < p.y.natAbs then out := .spotOutside first x.name i :: out
    if shots && f.net.isNone then
      let far := (f.goals.toList.flatMap fun x => [1,2,4,8].map fun k => (x,f.long*k/8))
      if !(t.squad.any fun p => far.any fun (x,d) => 0 < r.odds.shot {who := p,far := d}*r.value d*x.worth) then
        if !(f.goals.any fun x => x.frame matches .zone _) then out := .noShot first :: out
    for h : i in [0:t.squad.size] do
      let p := t.squad[i]
      if [p.pass,p.shoot,p.touch,p.tackle,p.keep,p.lungs].any (100 < ·) then out := .rating first i :: out
      if p.pace = 0 || p.burst = 0 || p.reach = 0 || p.tall = 0 then out := .stiff first i :: out
      if r.contact.isSome && (p.girth = 0 || p.mass = 0) then out := .noBody first i :: out
      for n in p.powers do if r.powers.size ≤ n then out := .unknownPower first i n :: out
  for h : i in [0:r.powers.size] do
    let p := r.powers[i]
    if 1000 < p.cost || p.deeds.isEmpty then out := .emptyPower p.name :: out
    if !((g.one.squad ++ g.two.squad).any (·.powers.contains i)) then out := .unusedPower p.name :: out
  return out.reverse

/-! ## Many matches -/

/-- A problem that only a trial shows. -/
inductive Fault where
  /-- The limit stopped this many matches. -/
  | endless (matches_ : Nat)
  | scoreless
  /-- No player used the power. -/
  | silentPower (power : String)
  /-- The ball waited until the engine stopped play, at least once in each second match. -/
  | stuck (times : Nat)
  /-- Stops of this kind take more than half of all stops, without starts and scores. -/
  | flood (why : Stop)
  deriving Repr, DecidableEq

section Trials
variable (l : List Match.Report)

/-- The mean of a number of the report. -/
def average (f : Match.Report → Nat) : Rat := ((l.map f).sum : Nat)/(max 1 l.length : Nat)
/-- The mean of a number of a side over both sides, for each match and side. -/
def each (f : Tally → Nat) : Rat := average l (fun r => f r.one+f r.two)/2
def share_ (p : Match.Report → Bool) : Rat := (l.countP p : Nat)/(max 1 l.length : Nat)
def stops (s : Stop) : Nat := (l.map fun r => [r.one,r.two].foldl (fun n t => n+(t.stops[Stop.all.idxOf s]?).getD 0) 0).sum
/-- The share of draws. -/
def draws : Rat := share_ l fun r => r.ended && r.winner.isNone
/-- The share of matches that end with at most this lead. -/
def close (margin : Nat) : Rat := share_ l fun r => (r.one.score-r.two.score : Int).natAbs ≤ margin
/-- The share of matches whose winner was behind by at least this much. -/
def turned (by_ : Nat := 1) : Rat := share_ l fun r => by_ ≤ r.comeback
/-- How often each number of points of one side occurs, from zero on. -/
def spread : List Nat :=
  let all := l.flatMap fun r => [r.one.score,r.two.score]
  (List.range ((all.foldl max 0)+1)).map fun n => all.count n
/-- The causes of scores with their numbers, the most frequent one first. -/
def causes : List (Source × Nat) :=
  let all := l.flatMap fun r => r.scores.toList.map (·.source)
  (all.eraseDups.map fun s => (s,all.count s)).mergeSort fun a b => b.2 ≤ a.2
/-- The points of each player of one squad. -/
def scorers (first : Bool) (squad : Nat) : List Nat :=
  let all := l.flatMap fun r => r.scores.toList.filterMap fun s => if s.first = first then s.scorer.bind fun k => (r.men[k]?).map fun m => (m.2,s.points) else none
  (List.range squad).map fun i => ((all.filter (·.1 = i)).map (·.2)).sum
/-- The share of points that follow a use of this power within forty ticks. -/
def powered (n : Nat) : Rat :=
  let all := l.flatMap (·.scores.toList)
  (all.countP (·.power == some n) : Nat)/(max 1 all.length : Nat)
/-- Real points of all shots for one expected point. A value near one says that the players judge shots well. Without an expected point, as in a game with a net, the answer is zero. -/
def finish : Rat :=
  let hope := (l.map fun r => r.one.hope+r.two.hope).sum
  if hope = 0 then 0 else (1000*(l.map fun r => ((r.scores.toList.filter fun s => s.scorer.isSome && 0 < s.far).map (·.points)).sum).sum : Nat)/(hope : Rat)
/-- Passes from one zone to another one with the share that arrives, for one side. A zone is a position in the list of `Rules.zone`. -/
def passMap (first : Bool) (zones : Nat) : List ((Nat × Nat) × Nat × Nat) :=
  (List.range (zones*zones)).filterMap fun k =>
    let sum (f : Tally → Array Nat) := (l.map fun r => ((f (r.tally first))[k]?).getD 0).sum
    let n := sum (·.passes)
    if n = 0 then none else some ((k/max 1 zones,k%max 1 zones),n,sum (·.good))

end Trials

/-- Problems in the results of a trial. -/
def Match.faults (g : Match) (l : List Match.Report) : List Fault :=
  let open_ := l.countP (!·.ended)
  let halts := Stop.all.filter fun s => !([.start,.scored].contains s)
  let all := (halts.map (stops l)).sum
  (if 0 < open_ then [.endless open_] else []) ++
  (if l.all (·.total = 0) then [.scoreless] else []) ++
  (g.rules.powers.toList.zipIdx.filterMap fun (p,i) => if l.all fun r => [r.one,r.two].all fun t => (t.used[i]?).getD 0 = 0 then some (.silentPower p.name) else none) ++
  (if l.length ≤ 2*stops l .stuck && 0 < stops l .stuck then [.stuck (stops l .stuck)] else []) ++
  (halts.filterMap fun s => if 2*l.length < stops l s && all < 2*stops l s && s != .side then some (.flood s) else none)

/-- Play every tactic against every other one with the same players on both sides. -/
def Match.duels (g : Match) (tactics : Array Tactic) (runs : Nat) (first : Nat := 0) : Pairs Match.Report :=
  Pairs.of tactics.size runs (fun i j start => ({g with one := g.one.with_ tactics[i]!,two := g.one.with_ tactics[j]!} : Match).trial runs start) first

/-- Tactics that at most beat nobody and tactics that nobody beats, by more than `margin`. Both lists are empty in a good circle. -/
def unanswered (t : Pairs Match.Report) (margin : Rat := 0) : List Nat × List Nat :=
  let a := t.rates
  let beats (i j : Nat) : Bool := i != j && 1/2+margin < Lab.look a i j
  (t.all.filter fun i => !(t.all.any (beats i ·)),t.all.filter fun i => !(t.all.any (beats · i)))

end Gamelib.Pitch
