import Gamelib.Simulation.OnlineWorld.Day
import Gamelib.Verification.Balance.Stages

/-! Questions about a group battle and about a world. `Raid.issues` and `OnlineWorld.issues` find mistakes in the data before any trial. The other functions read trials: who a battle depends on,
what a class is worth, prices, pay, waiting times,
and how long the battles last for each kind of player. They compare versions of a design and do not predict people. -/

namespace Gamelib.OnlineWorld

/-! ## Battles -/

inductive RaidIssue where
  /-- Two classes, enemies or skills of one class share this name. -/
  | repeated (name : String)
  | unknown (name : String)
  /-- No class has this role, but a battle needs it. -/
  | noRole (role : Role)
  /-- The class has no skill without a cost and without a rest, so it can stand still for a long time. -/
  | noFiller (cls : String)
  /-- A player with this reaction cannot leave the circle or the slice before the harm. -/
  | trap (foe move : String)
  /-- A move has `stops`, but no class can stop it. -/
  | unstoppable (foe move : String)
  /-- The first or the last phase of the move never comes. -/
  | never (foe move : String)
  /-- Nobody can stand up again although the battle allows it. -/
  | noRaise (fight : String)
  deriving Repr, DecidableEq

private def twice (l : List String) : List String := l.eraseDups.filter (1 < l.count ·)

/-- Mistakes in the classes, the enemies and the battles. `react` is the reaction of the players for whom each warning must be fair. The longest way out of a circle is its radius, and the check
uses the slowest class. -/
def _root_.Gamelib.OnlineWorld.Raid.issues (r : Raid) (fights : List Fight) (react : Nat) : List RaidIssue :=
  let classes := r.classes.toList
  let kinds := r.kinds.toList
  let slow := max 1 (classes.foldl (fun n c => min n c.speed) 1000000)
  let skill (p : Skill → Bool) := classes.any fun c => c.skills.any p
  ((twice (classes.map (·.name)) ++ twice (kinds.map (·.name)) ++ classes.flatMap fun c => twice (c.skills.toList.map (·.name))).map .repeated) ++
  ((fights.flatMap (·.foes) ++ kinds.flatMap fun k => k.moves.toList.flatMap fun m => m.calls.map (·.1)).eraseDups.filter fun n => !kinds.any (·.name == n)).map .unknown ++
  (Role.all.filter fun role => fights.any (0 < ·.need role) && !classes.any (·.role == role)).map .noRole ++
  (classes.filter fun c => !c.skills.any fun s => s.cost = 0 && s.rest ≤ s.hold && !s.stops && !s.taunts).map (.noFiller ·.name) ++
  (kinds.flatMap fun k => k.moves.toList.flatMap fun m =>
    let way := match m.shape with | .mark | .around | .carry => m.radius | .front => m.radius*m.width/3600+m.radius/4 | _ => 0
    (if way != 0 && m.warn < react+(way+slow-1)/slow then [.trap k.name m.name] else []) ++ (if m.stops && !skill (·.stops) then [.unstoppable k.name m.name] else []) ++
    if m.phases.2 < m.phases.1 || k.phases.size < m.phases.1 then [.never k.name m.name] else []) ++
  (fights.filter fun f => f.raises != 0 && !skill (·.aim == .fallen)).map (.noRaise ·.name)

/-- The wins of 100 battles of a group in which one player after the other changes to other habits. With a weak player, a low number shows a seat that carries the battle. With a strong player in a
weak group, a high number shows
that one person can win for all. -/
def _root_.Gamelib.OnlineWorld.Raid.swaps (r : Raid) (f : Fight) (team : Array Seat) (h : Habits) (n : Nat) (first : Nat := 0) : List Rat :=
  (Lab.parallel (List.range team.size) fun i => r.rate f (team.modify i fun s => {s with habits := h}) n first 1)

/-- The wins without the players of one role. The most frequent other role takes their seats. -/
def _root_.Gamelib.OnlineWorld.Raid.lacking (r : Raid) (f : Fight) (gear : Nat) (h : Habits) (role : Role) (n : Nat) (first : Nat := 0) : Rat :=
  let (d,m,x) := f.seats
  let g := match role with | .defend => {f with seats := (0,m,x+d)} | .heal => {f with seats := (d,0,x+m)} | .harm => {f with seats := (d+x/2,m+(x+1)/2,0)}
  wins (Lab.sweep n fun k => r.play f (r.team g gear h k) (.ofSeed (first+k)))

/-- For a class, the wins of groups that have only this class in its role, and of groups that have none of it. The groups are equal apart from this role. -/
def _root_.Gamelib.OnlineWorld.Raid.worth (r : Raid) (f : Fight) (gear : Nat) (h : Habits) (cls : String) (n : Nat) (first : Nat := 0) : Rat × Rat :=
  let role := ((r.classes.find? (·.name == cls)).map (·.role)).getD .harm
  let go (allow : Class → Bool) := wins (Lab.sweep n fun k => r.play f (r.team f gear h k allow) (.ofSeed (first+k)))
  (go fun c => c.role != role || c.name == cls,go fun c => c.name != cls)

/-- What killed the players: the name of the move or of the enemy, with the number of falls, the most frequent one first. `early` counts only the first falls of each battle, because later ones
follow from them. -/
def causes (l : List Outcome) (early : Nat := 1000) : List (String × Nat) :=
  let all := l.flatMap fun o => (o.falls.toList.take early).map (·.cause)
  (all.eraseDups.map fun c => (c,all.count c)).mergeSort fun a b => b.2 ≤ a.2

/-! ## Mistakes in a world -/

inductive Issue where
  | repeated (name : String)
  /-- A work, a battle or a kind of player names something that does not exist. -/
  | unknown (at_ name : String)
  /-- Players use the good, but nobody makes or sells it. -/
  | noSource (good : String)
  /-- Nobody needs the good, and no vendor buys it. -/
  | noUse (good : String)
  /-- A work with goods from the shop gives more coins at the vendor than it costs, or the vendor pays more than the shop asks. More players make endless coins. -/
  | loop (name : String)
  /-- Nobody can reach the gear for this battle from the pieces of the battles and the works before it. -/
  | closed (content : String)
  /-- The table of chances is empty, or its rows do not fit. -/
  | noOdds (content : String)
  /-- A trade without a work. -/
  | idle (trade : String)
  /-- A number that makes the simulation senseless: no player, no minutes for a work, or shares above 100. -/
  | number (name : String)
  deriving Repr, DecidableEq

/-- Mistakes in the names and the numbers of a world. An empty list does not mean that the world is balanced. -/
def _root_.Gamelib.OnlineWorld.issues (w : OnlineWorld) : List Issue := Id.run do
  let goods := w.goods.toList
  let works := w.works.toList
  let contents := w.contents.toList
  let kinds := w.kinds.toList
  let known (n : String) := goods.any (·.name == n)
  let mut out := (twice (goods.map (·.name)) ++ twice (works.map (·.name)) ++ twice (contents.map (·.name)) ++ twice (kinds.map (·.name)) ++ twice (w.trades.map (·.1))).map Issue.repeated
  for x in works do
    out := out ++ ((x.takes ++ x.gives).filter fun a => !known a.1).map fun a => .unknown x.name a.1
    if let some t := x.trade then if !w.trades.any (·.1 == t) then out := out ++ [.unknown x.name t]
    if x.minutes = 0 then out := out ++ [.number x.name]
    -- The best price of the vendor against the price of the shop.
    let find (n : String) := (goods.find? (·.name == n)).getD {name := n}
    if x.takes.all (fun a => (find a.1).shop.isSome) && !x.takes.isEmpty then
      let cost := (x.takes.map fun a => a.2*((find a.1).shop.getD 0)).sum+x.fee
      if cost < (x.gives.map fun a => a.2*(find a.1).vendor).sum then out := out ++ [.loop x.name]
  for c in contents do
    out := out ++ ((c.uses ++ c.scraps).filter fun a => !known a.1).map fun a => .unknown c.name a.1
    if c.odds.gears.isEmpty || c.odds.gears.size != c.odds.cells.size || c.odds.cells.any (·.isEmpty) then out := out ++ [.noOdds c.name]
  for k in kinds do
    out := out ++ (k.likes.filter fun a => !works.any (·.name == a.1)).map fun a => .unknown k.name a.1
    if 100 < k.raids || 100 < k.second || 100 < k.blur || k.minutes.size != 7 || k.skill.2 < k.skill.1 ||
        k.joins.2 < k.joins.1 || k.roles.1+k.roles.2.1+k.roles.2.2 = 0 then out := out ++ [.number k.name]
  if kinds.all (·.count = 0) || 100 < w.cut || w.slots = 0 || (w.trades.map (·.2)).sum = 0 then out := out ++ [.number "world"]
  for g in goods do
    let made := g.shop.isSome || works.any (·.gives.any (·.1 == g.name)) || contents.any (·.scraps.any (·.1 == g.name))
    let used := g.wears.isSome || works.any (·.takes.any (·.1 == g.name)) || contents.any (·.uses.any (·.1 == g.name))
    if used && !made then out := out ++ [.noSource g.name]
    if !used && g.vendor = 0 then out := out ++ [.noUse g.name]
    if g.shop.any (· < g.vendor) then out := out ++ [.loop g.name]
  out := out ++ (w.trades.filter fun t => !works.any (·.trade == some t.1)).map (.idle ·.1)
  -- The gear that opens one battle after the other.
  let mut gear := goods.foldl (fun n g => max n (g.wears.getD 0)) w.gear
  let mut rest := contents
  for _ in contents do
    let (now,later) := rest.partition fun c => c.flat.isSome || c.gear ≤ gear
    gear := now.foldl (fun n c => max n c.loot) gear
    rest := later
  return out ++ rest.map (.closed ·.name)

/-! ## The records of a world -/

namespace State

/-- No coin comes from nowhere: the coins of all players and bids are the new coins without the lost ones. -/
def balanced (s : State) : Bool := s.days.all fun d => d.coins+d.burned = d.minted

/-- The mean price of a good in a week, from the week zero. -/
def price (s : State) (good week : Nat) : Nat := let l := s.days.extract (7*week) (7*week+7); (l.map fun d => d.prices.getD good 0).sum/max 1 l.size
/-- The units that players traded in a week. -/
def volume (s : State) (good week : Nat) : Nat := ((s.days.extract (7*week) (7*week+7)).map fun d => d.volumes.getD good 0).sum
/-- The price of the basket in one week for 100 coins in another one: the mean over the goods that players make. The shop fixes the others. -/
def index (w : OnlineWorld) (s : State) (from_ to : Nat) : Nat :=
  let l := (List.range w.goods.size).filter fun g => (w.goods[g]!).shop.isNone
  (l.map fun g => 100*s.price g to/max 1 (s.price g from_)).sum/max 1 l.length
/-- The coins of one player in the mean, at the end of each week. -/
def purse (s : State) : List Nat := (List.range (s.days.size/7)).map fun k => let d := s.days[7*k+6]!; d.coins/max 1 d.heads
/-- Goods whose mean price from week `from_` on is below `low` percent of the expected price of the design, or that players trade less than `few` times in a week. The first number is the percent,
the second one the trades of a week. -/
def collapsed (w : OnlineWorld) (s : State) (from_ low few : Nat) : List (String × Nat × Nat) :=
  let weeks := (List.range (s.days.size/7)).drop from_
  let mean (f : Nat → Nat) := (weeks.map f).sum/max 1 weeks.length
  (List.range w.goods.size).filterMap fun g =>
    let good := w.goods[g]!
    if good.shop.isSome then none else
    let (part,trades) := (100*mean (s.price g)/max 1 good.guess,mean (s.volume g))
    if part < low || trades < few then some (good.name,part,trades) else none

/-- What each work paid for 100 minutes, over all days, with its minutes. A work that nobody did pays zero. -/
def wages (w : OnlineWorld) (s : State) : List (String × Nat × Nat) := (List.range w.works.size).map fun k => ((w.works[k]!).name,100*s.value[k]!/max 1 s.minutes[k]!,s.minutes[k]!)
/-- The number of a kind of player. -/
def kindOf (w : OnlineWorld) (name : String) : Nat := (w.kinds.findIdx? (·.name == name)).getD 1000
/-- The sums of a kind in one week. -/
def weekOf (w : OnlineWorld) (s : State) (kind : String) (week : Nat) : Week := (s.weeks.getD week #[]).getD (kindOf w kind) {}
/-- The mean gear of a kind at the end of a week. -/
def gearOf (w : OnlineWorld) (s : State) (kind : String) (week : Nat) : Nat := let x := s.weekOf w kind week; x.gear/max 1 (x.heads*w.slots)
/-- The pay of a kind for 100 minutes from week `from_` on, in coins. -/
def payOf (w : OnlineWorld) (s : State) (kind : String) (from_ : Nat) : Nat :=
  let l := ((List.range s.weeks.size).drop from_).map (s.weekOf w kind)
  100*(l.map (·.earned)).sum/max 1 (l.map (·.worked)).sum

/-- For a battle and a role, the mean minutes in the queue and the percent of the sign-ups that got no group on that day. -/
def queue (s : State) (content : Nat) (role : Role) : Nat × Nat := let x := s.waits.getD (3*content+role.index) {}; (x.minutes/max 1 x.found,100*x.missed/max 1 (x.found+x.missed))
/-- The queue of a battle and a role in one week: the mean minutes, the percent of the sign-ups without a group, and the players who found one. -/
def line (s : State) (content : Nat) (role : Role) (week : Nat) : Nat × Nat × Nat :=
  let read (k : Nat) : Wait := (s.lines.getD k #[]).getD (3*content+role.index) {}
  let (a,b) := (if week = 0 then {} else read (week-1),read week)
  let (found,missed) := (b.found-a.found,b.missed-a.missed)
  ((b.minutes-a.minutes)/max 1 found,100*missed/max 1 (found+missed),found)
/-- For a kind, the minutes of play before the first group: the value that `percent` of the players with a group do not pass, and the percent who never had a group. -/
def first (w : OnlineWorld) (s : State) (kind : String) (percent : Nat := 50) : Nat × Nat :=
  let l := s.people.toList.filter (·.kind = kindOf w kind)
  let met := l.filterMap (·.met)
  ((Lab.quantile percent met).getD 0,100*(l.length-met.length)/max 1 l.length)
/-- The percent of a kind who have the lasting thing of a battle. -/
def holds (w : OnlineWorld) (s : State) (kind : String) (content : Nat) : Nat :=
  let l := s.people.toList.filter (·.kind = kindOf w kind)
  100*l.countP (fun p => (w.contents[content]!).lasting.any (·.2 ≤ p.marks[content]!))/max 1 l.length
/-- The percent of the groups that won a battle. -/
def cleared (s : State) (content : Nat) : Nat := let (a,b) := s.groups.getD content (0,0); 100*b/max 1 a

/-- For a kind, the percent of players who had nothing left to win, the days until this moment for the median of them, and the percent who left. -/
def finish (w : OnlineWorld) (s : State) (kind : String) : Nat × Nat × Nat :=
  let l := s.people.toList.filter (·.kind = kindOf w kind)
  let days := l.filterMap fun p => p.done.map (·-p.born)
  (100*days.length/max 1 l.length,(Lab.quantile 50 days).getD 0,100*l.countP (·.gone.isSome)/max 1 l.length)

end State

/-- Play some versions of a world at the same time. -/
def plays (l : List (OnlineWorld × Nat)) (tasks : Nat := 8) : List State := Lab.parallel l (fun (w,seed) => w.play seed) tasks

end Gamelib.OnlineWorld
