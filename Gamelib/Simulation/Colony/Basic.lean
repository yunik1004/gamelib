import Gamelib.Simulation.Supply
import Gamelib.Verification.Balance.Lab

/-! The data of a management game: a place that the player builds, and people with needs who live and work in it.

A designer writes goods, needs, buildings, people, events and goals as data with names. A few small functions of the present `World` give the odds of an event, the number of new people and the end of the game.
`Colony.game` turns the names into numbers. A name that does not exist gets a number that no list has, so it never works, and `Colony.issues` names it.

One tick can be ten minutes, an hour or a day, because `span` tells how many minutes a tick has. All numbers are whole numbers. -/

namespace Gamelib.Colony

/-- A place on the ground in cells. -/
abbrev Spot := Int × Int
/-- The way along the two axes. -/
def Spot.far (a b : Spot) : Nat := (a.1-b.1).natAbs+(a.2-b.2).natAbs

export Supply (Bill get add afford afford_ok lack?)

/-! ## The state of a game -/

/-- All names of a game in their order. A number of the engine is a position in one of these lists. -/
structure Names where
  goods : Array String := #[]
  needs : Array String := #[]
  kinds : Array String := #[]
  techs : Array String := #[]
  jobs : Array String := #[]
  phases : Array String := #[]
  ails : Array String := #[]
  events : Array String := #[]
  shields : Array String := #[]
  tags : Array String := #[]
  deposits : Array String := #[]
  levers : Array String := #[]
  deriving Repr, Inhabited

/-- The position of a name, or the size of the list for an unknown name. -/
def at? (l : Array String) (s : String) : Nat := (l.findIdx? (· == s)).getD l.size

/-- A sort of people. With `count` over one, it is a group that acts as one, such as a household. `N` is `String` for the designer.
* `works` is false for guests and children. `skills` gives a percent for each job, and `other` counts for all jobs without an entry. Zero means that the person cannot do the job. `learns` is the percent that a thousand minutes of one job add, up to 100.
* `needs` changes how fast a need falls, in percent. Zero means that the person does not have this need.
* `likes` gives points for services with a tag. `thrift` is the points that one coin of the price costs, and `haste` the points that ten minutes cost.
* `leaves` is the mood below which the person goes away after `patience` ticks. `stays` limits the ticks of a visit. A visitor needs no home.
* Below the mood `breaks`, the person does no work.
* `shields` helps against events, such as a raid. A trait of a person is a function that changes this record. -/
structure People (N : Type := String) where
  name : String
  count : Nat := 1
  health : Nat := 100
  works : Bool := true
  skills : Bill N := []
  other : Nat := 100
  learns : Nat := 0
  needs : Bill N := []
  likes : List (N × Int) := []
  thrift : Nat := 1
  haste : Nat := 1
  purse : Nat := 0
  leaves : Option Nat := none
  patience : Nat := 3
  stays : Option Nat := none
  visitor : Bool := false
  breaks : Nat := 0
  shields : Bill N := []
  deriving Repr, Inhabited

/-- A living person or group. The arrays hold one number for each need or job. `level` counts from zero to the `most` of the need. `debt` is the time that a long way or a long queue takes from the next ticks. `wounds` counts the lost health for each cause: first the needs, then the ailments and then the events. -/
structure Folk where
  kin : People Nat
  count : Nat
  health : Nat
  level : Array Nat
  falls : Array Nat
  skill : Array Nat
  practice : Array Nat
  own : List (Nat × Nat) := []
  mood : Nat := 50
  purse : Nat := 0
  at_ : Spot := (0,0)
  home : Option Nat := none
  debt : Nat := 0
  since : Nat := 0
  sad : Nat := 0
  ills : List (Nat × Nat) := []
  cheers : List (Int × Nat) := []
  wounds : Array Nat := #[]
  deriving Repr, Inhabited

/-- A building. `work` is the labor that its construction still needs, and `broken` the labor of its repair. `bank` holds labor for the next run of a recipe and `staff` labor for services. `queue` is the waiting time in minutes. `off` holds the good that is missing for the upkeep. `sated` tells that a free person found nothing to do here in this tick. -/
structure Building where
  kind : Nat
  site : Nat
  at_ : Spot
  work : Nat := 0
  broken : Nat := 0
  bank : Nat := 0
  staff : Nat := 0
  queue : Nat := 0
  off : Option Nat := none
  closed : Bool := false
  recipe : Option Nat := none
  pile : Array Nat := #[]
  hands : Nat := 0
  did : Bool := false
  sated : Bool := false
  gone : Bool := false
  since : Nat := 0
  deriving Repr, Inhabited
def Building.ready (b : Building) : Bool := !b.gone && b.work = 0 && b.broken = 0 && !b.closed && b.off.isNone

/-- What happened, for the report. -/
inductive Note where
  | died (who cause : String) (count : Nat)
  | left (who reason : String) (count : Nat)
  | came (who : String) (count : Nat)
  /-- `share` is the percent of the event that the shields did not stop. -/
  | event (name : String) (share : Nat)
  | warned (name : String) (due : Nat)
  | built (kind : String)
  | broke (kind : String)
  | learned (tech : String)
  | refused (order reason : String)
  deriving Repr, DecidableEq, Inhabited

/-- The counters of one period of some ticks.
* `time` holds the person-minutes of work, ways, waiting, services and idle time.
* `blocks` holds for each kind of building the ticks of each `Block`.
* `empty` counts for each need the persons at level zero, once in each tick. `missed` counts for each need why nobody served it.
* `stock`, `heads` and `mood` are the numbers at the end of the period. -/
structure Page where
  from_ : Nat := 0
  time : Array Nat := #[]
  made : Array Nat := #[]
  used : Array Nat := #[]
  blocks : Array Nat := #[]
  empty : Array Nat := #[]
  missed : Array Nat := #[]
  stock : Array Nat := #[]
  heads : Nat := 0
  mood : Nat := 0
  deriving Repr, Inhabited

/-- Counters for the report. `danger` is the last tick in which somebody lost health, died or left in a bad mood. -/
structure Stats where
  period : Nat := 10
  page : Page := {}
  pages : Array Page := #[]
  wasted : Array Nat := #[]
  danger : Nat := 0
  deaths : Nat := 0
  lost : Nat := 0
  came : Nat := 0
  most : Nat := 0
  deriving Repr, Inhabited

/-- What the player sees. It holds no dice, and an event appears in `coming` only after its warning. -/
structure World where
  names : Names
  time : Nat := 0
  stock : Array Nat
  /-- The limit of each stock with all present buildings. -/
  limit : Array (Option Nat)
  /-- The amount at which the player stops the making of a good. -/
  ceiling : Array (Option Nat)
  folk : Array Folk
  buildings : Array Building := #[]
  /-- The building on each site. -/
  taken : Array (Option Nat)
  deposits : Array (Array Nat)
  techs : Array Bool
  levers : Array Nat
  prio : Array Nat
  phases : Array Bool
  coming : List (Nat × Nat × Nat) := []
  running : List (Nat × Nat) := []
  /-- For each event the tick of its last start plus one, and how often it started. -/
  fired : Array (Nat × Nat)
  debt : Nat := 0
  /-- Ticks in a row with a bill that the coins did not pay. -/
  arrears : Nat := 0
  short : Bool := false
  /-- From 0 to 1000. The mood of people who leave moves it. -/
  fame : Nat := 500
  deals : Nat := 0
  notes : Array (Nat × Note) := #[]
  /-- For speed: the labor that each building can use, as far as it is known, and the goods that changed since then. -/
  asked : Array (Option Nat) := #[]
  dirty : List Nat := []
  stats : Stats := {}
  over : Option (Except String Unit) := none
  deriving Inhabited

namespace World
variable (w : World)
/-- The stock of a good. An unknown name gives zero, as in all functions of this section. -/
def have_ (good : String) : Nat := w.stock.getD (at? w.names.goods good) 0
/-- The finished buildings of a kind. -/
def count (kind : String) : Nat := let k := at? w.names.kinds kind; w.buildings.countP fun b => b.kind = k && !b.gone && b.work = 0
/-- The buildings of a kind with those under construction. -/
def planned (kind : String) : Nat := let k := at? w.names.kinds kind; w.buildings.countP fun b => b.kind = k && !b.gone
def heads : Nat := w.folk.foldl (fun n f => n+f.count) 0
/-- The number of people of one sort. -/
def headsOf (name : String) : Nat := w.folk.foldl (fun n f => if f.kin.name == name then n+f.count else n) 0
/-- The mean level of a need. Nobody gives zero. -/
def level (need : String) : Nat := let k := at? w.names.needs need; (w.folk.foldl (fun n f => n+f.level.getD k 0*f.count) 0)/max 1 w.heads
/-- The mean mood, from 0 to 100. -/
def mood : Nat := (w.folk.foldl (fun n f => n+f.mood*f.count) 0)/max 1 w.heads
/-- The part of the year or the event with this name is now. -/
def now (phase : String) : Bool := w.phases.getD (at? w.names.phases phase) false
def knows (tech : String) : Bool := w.techs.getD (at? w.names.techs tech) false
def lever (name : String) : Nat := w.levers.getD (at? w.names.levers name) 0
/-- Ticks until an event that has its warning. -/
def due (event : String) : Option Nat := let k := at? w.names.events event; (w.coming.find? (·.2.1 = k)).map (·.1-w.time)
def deaths : Nat := w.stats.deaths
end World

/-! ## Data of a game -/

/-- A stock or a pool. Without `limit` there is no end, and buildings can add to the limit with `holds`. Nobody makes more of a full good. A `flow` such as power has no such stop. The part over its limit is lost at the end of each tick. `rots` is the part of 1000 that is lost in each tick. A `carried` good lies at the building that made it until a porter brings it to a store. -/
structure Good where
  name : String
  limit : Option Nat := none
  flow : Bool := false
  rots : Nat := 0
  carried : Bool := false
  deriving Repr, Inhabited

/-- A need falls by `falls` in each tick, and `rates` changes this in percent for each phase of the calendar and for each event that lasts. Below `seek` the person looks for a service before the work. At zero it takes `harm` health in each tick, and `sickens` gives an ailment with a chance of 1000.
A full need adds `weight` to the mood of 50, and an empty one subtracts it. -/
structure Need (N : Type := String) where
  name : String
  most : Nat := 100
  start : Nat := 100
  falls : Nat
  seek : Nat := 50
  harm : Nat := 0
  weight : Nat := 10
  rates : Bill N := []
  sickens : Option (N × Nat) := none
  deriving Repr, Inhabited

/-- One run needs `minutes` of labor, `takes` goods and `digs` things from the ground of the site. `rates` changes the speed in percent for each phase. -/
structure Recipe (N : Type := String) where
  name : String := ""
  takes : Bill N := []
  gives : Bill N := []
  digs : Bill N := []
  minutes : Nat := 60
  rates : Bill N := []
  needs : List N := []
  deriving Repr, Inhabited

/-- What a person can get at a building. `fills` raises needs, `uses` takes goods for each person and `price` goes from the purse to the treasury. `seats` people can get it at the same time, and zero means no limit. `labor` is the time of the staff for each person.
`reach` limits the way in cells. With `home` only the people who live there get it. `cures` ends ailments. -/
structure Service (N : Type := String) where
  name : String := ""
  fills : Bill N := []
  uses : Bill N := []
  price : Nat := 0
  minutes : Nat := 0
  seats : Nat := 0
  labor : Nat := 0
  reach : Option Nat := none
  home : Bool := false
  tag : Option N := none
  cures : List N := []
  needs : List N := []
  deriving Repr, Inhabited

/-- A kind of building. The player pays `cost` at once, and then `labor` minutes of the job `build` finish it.
* `on` names the ground that it needs, and `over` the kind that it replaces, for an upgrade. `needs` lists technologies.
* A kind with `slots` works only with people, who do the job `job`. A kind without slots works by itself for all minutes of each tick.
* `upkeep` is paid in each tick. Without it the building stands still for this tick.
* `wage` is paid for a full tick of work. With `outside`, somebody else pays it, and the treasury gets only the tax.
* `homes` counts people, `holds` adds to limits, and `shields` stops a part of events.
* `charm` changes the mood of all people whose home is at most `reach` cells away. A noisy factory has a number below zero.
* `porters` is the load of each worker who carries goods. `store` is a place to which porters bring goods. `pile` is the room for each carried good at this building.
* In each tick it breaks with a chance of `wear` in 1000. The repair needs `mend` minutes of the job `mend`. -/
structure Kind (N : Type := String) where
  name : String
  cost : Bill N := []
  labor : Nat := 0
  on : Option N := none
  over : Option N := none
  most : Option Nat := none
  needs : List N := []
  slots : Nat := 0
  job : String := "work"
  recipes : List (Recipe N) := []
  serves : List (Service N) := []
  upkeep : Bill N := []
  wage : Nat := 0
  outside : Bool := false
  homes : Nat := 0
  holds : Bill N := []
  shields : Bill N := []
  charm : Int := 0
  reach : Nat := 0
  porters : Nat := 0
  store : Bool := false
  pile : Nat := 10
  wear : Nat := 0
  mend : Nat := 60
  deriving Repr, Inhabited

/-- A technology costs goods, for example knowledge from a school. -/
structure Tech (N : Type := String) where
  name : String
  cost : Bill N := []
  needs : List N := []
  deriving Repr, Inhabited

/-- An ailment takes `harm` health in each tick for `lasts` ticks and leaves `work` percent of the speed. Each ill person or group gives it to each other one with a chance of `spreads` in 1000 for each tick. -/
structure Ail where
  name : String
  harm : Nat := 0
  lasts : Nat := 5
  work : Nat := 50
  spreads : Nat := 0
  deriving Repr, Inhabited

/-- What an event does. Numbers become smaller if shields stop a part of the event. `hurt` takes health from people by chance, at most 40 from one person at a time. `cheer` changes the mood of all people for some ticks. `drain` lowers a need of all people. -/
inductive Act (N : Type := String) where
  | gain (good : N) (n : Nat)
  | lose (good : N) (n : Nat)
  | hurt (n : Nat)
  | breaks (n : Nat)
  | ill (ail : N) (n : Nat)
  | cheer (mood : Int) (ticks : Nat)
  | drain (need : N) (n : Nat)
  | come (who : People N)
  deriving Repr, Inhabited

/-! Rules that a designer leaves out. They have names, because a default without a name is copied into each design and runs slowly there. -/
def Rule.zero (_ : World) : Nat := 0
def Rule.one (_ : World) : Nat := 1
def Rule.calm (_ : Nat) : Int := 0
def Rule.never (_ : World) : Bool := false
def Rule.safe (_ : World) : Option String := none

/-- `odds` is the chance in 1000 for each tick from the tick `from_` on. A storyteller is a function `odds` that looks at the world, for example at the wealth or at the last deaths.
`gap` ticks lie between two starts at least, and `most` limits their number. The player sees the event `warn` ticks before it acts. An event with `lasts` is a phase of the calendar for that time, so it can change needs and recipes.
With a `shield`, its `power` minus all shields of this name, as a part of the power, scales the acts. -/
structure Event (N : Type := String) where
  name : String
  odds : World → Nat := Rule.zero
  from_ : Nat := 0
  gap : Nat := 0
  most : Option Nat := none
  warn : Nat := 0
  lasts : Nat := 0
  shield : Option N := none
  power : World → Nat := Rule.zero
  acts : List (Act N) := []
  deriving Inhabited

/-- New people. In each tick, `count` groups come with a chance of `odds` in 1000. Without `free`, a group comes only if a home has room for it. With `called` the group comes only after an order `invite` and costs `price`. -/
structure Arrival (N : Type := String) where
  name : String
  who : People N
  odds : World → Nat := Rule.zero
  count : World → Nat := Rule.one
  free : Bool := false
  called : Bool := false
  price : Bill N := []
  deriving Inhabited

/-- What a lever of the player changes: a percent of the wages, of all prices or of the time that people may work. `other` changes only the mood and what the functions of the design read. -/
inductive Pull where | tax | prices | hours | other deriving Repr, DecidableEq, Inhabited
structure Lever where
  name : String
  pull : Pull := .other
  start : Nat
  low : Nat := 0
  high : Nat := 100
  mood : Nat → Int := Rule.calm
  deriving Inhabited

/-- A place for one building. `tags` name the ground, `holds` what lies in it, and `grows` what comes back in each tick up to the first amount. -/
structure Site where
  at_ : Spot
  tags : List String := []
  holds : Bill := []
  grows : Bill := []
  deriving Repr, Inhabited
/-- Sites in rows, `gap` cells apart. -/
def grid (width height : Nat) (gap : Nat := 1) (tags : List String := []) (from_ : Spot := (0,0)) : List Site :=
  (List.range height).flatMap fun y => (List.range width).map fun x => {at_ := (from_.1+(x*gap : Nat),from_.2+(y*gap : Nat)),tags}

end Colony

open Colony in
/-- A whole game.
* `span` is the minutes of a tick and `pace` the minutes for one cell. With `daily`, each way starts at the home and goes back to it. Without it, a person stays where the last activity was.
* `cycles` holds calendars that run side by side, such as day and night beside the seasons. Each phase has a length in ticks.
* `anywhere` lists services without a place. One with zero minutes, such as air, also reaches people who sleep or walk. `deals` are trades that the player can do, at most `trades` in one tick.
* `coin` is the good that pays wages, prices, taxes and loans. The player can borrow up to `credit`, and `interest` is the part of 1000 for each tick. After `grace` ticks in a row with an unpaid bill, the game is lost.
* `heal` is the health that comes back in a tick without harm. `grief` changes the mood of all after a death for ten ticks, and `rough` the mood of a person without a home. At most `crew` people build at one place.
* The game is won as soon as `wins` holds and lost if `loses` gives a reason or if nobody is left. After `limit` ticks it stops, and then `survive` decides.
* `after` is an extra rule at the end of each tick. -/
structure Colony where
  goods : List Good
  needs : List Need := []
  kinds : List Kind
  techs : List Tech := []
  ails : List Ail := []
  events : List Event := []
  cycles : List Bill := []
  sites : List Site
  people : List People
  arrivals : List Arrival := []
  stock : Bill := []
  built : List (String × Nat) := []
  anywhere : List Service := []
  deals : List Recipe := []
  trades : Nat := 1
  levers : List Lever := []
  coin : String := ""
  credit : Nat := 0
  interest : Nat := 0
  grace : Nat := 10
  span : Nat := 60
  pace : Nat := 1
  daily : Bool := false
  far : Spot → Spot → Nat := Spot.far
  heal : Nat := 2
  grief : Int := -10
  rough : Int := -10
  crew : Nat := 4
  limit : Nat := 1000
  wins : World → Bool := Rule.never
  loses : World → Option String := Rule.safe
  survive : Bool := true
  after : World → World := id
  period : Nat := 10
  deriving Inhabited

namespace Colony

/-! ## From names to numbers -/

/-- The names of all lists. The jobs `build` and `mend` always exist. An event that lasts is a phase. -/
def names (c : Colony) : Names :=
  let deal := c.events.flatMap fun e => e.acts.filterMap fun | .come p => some p | _ => none
  let people := c.people ++ c.arrivals.map (·.who) ++ deal
  { goods := (c.goods.map (·.name)).toArray, needs := (c.needs.map (·.name)).toArray, kinds := (c.kinds.map (·.name)).toArray, techs := (c.techs.map (·.name)).toArray
    jobs := (["build","mend"] ++ (c.kinds.filter (0 < ·.slots)).map (·.job)).eraseDups.toArray
    phases := ((c.cycles.flatMap fun l => l.map (·.1)) ++ (c.events.filter (0 < ·.lasts)).map (·.name)).eraseDups.toArray
    ails := (c.ails.map (·.name)).toArray, events := (c.events.map (·.name)).toArray
    shields := (c.events.filterMap (·.shield)).eraseDups.toArray
    tags := ((people.flatMap fun p => p.likes.map (·.1)) ++ (c.kinds.flatMap (·.serves) ++ c.anywhere).filterMap (·.tag)).eraseDups.toArray
    deposits := (c.sites.flatMap fun s => s.holds.map (·.1)).eraseDups.toArray, levers := (c.levers.map (·.name)).toArray }

namespace Names
variable (n : Names)
def good (l : Bill) : Bill Nat := l.map fun (s,k) => (at? n.goods s,k)
def phase (l : Bill) : Bill Nat := l.map fun (s,k) => (at? n.phases s,k)
def tech (l : List String) : List Nat := l.map (at? n.techs)
def person (p : People) : People Nat := {p with
  skills := p.skills.map fun (s,k) => (at? n.jobs s,k), needs := p.needs.map fun (s,k) => (at? n.needs s,k), likes := p.likes.map fun (s,k) => (at? n.tags s,k)
  shields := p.shields.map fun (s,k) => (at? n.shields s,k)}
def need (x : Need) : Need Nat := {x with rates := n.phase x.rates, sickens := x.sickens.map fun (s,k) => (at? n.ails s,k)}
def recipe (r : Recipe) : Recipe Nat := {r with takes := n.good r.takes, gives := n.good r.gives, digs := r.digs.map fun (s,k) => (at? n.deposits s,k), rates := n.phase r.rates, needs := n.tech r.needs}
def service (s : Service) : Service Nat := {s with
  fills := s.fills.map fun (x,k) => (at? n.needs x,k), uses := n.good s.uses, tag := s.tag.map (at? n.tags), cures := s.cures.map (at? n.ails), needs := n.tech s.needs}
def kind (k : Kind) : Kind Nat := {k with
  cost := n.good k.cost, over := k.over.map (at? n.kinds), on := none, needs := n.tech k.needs, recipes := k.recipes.map n.recipe, serves := k.serves.map n.service, upkeep := n.good k.upkeep
  holds := n.good k.holds, shields := k.shields.map fun (s,x) => (at? n.shields s,x)}
def act : Act → Act Nat
  | .gain g k => .gain (at? n.goods g) k | .lose g k => .lose (at? n.goods g) k | .hurt k => .hurt k | .breaks k => .breaks k | .ill a k => .ill (at? n.ails a) k
  | .cheer m t => .cheer m t | .drain x k => .drain (at? n.needs x) k | .come p => .come (n.person p)
end Names

/-- The game with numbers. Make it once with `Colony.game` and play it many times. -/
structure Game where
  rules : Colony
  names : Names
  goods : Array Good
  needs : Array (Need Nat)
  kinds : Array (Kind Nat)
  /-- The number of the job of each kind. -/
  jobs : Array Nat
  /-- For each good the kinds whose recipes take or give it. -/
  users : Array (Array Nat)
  /-- The sites on which each kind can stand. -/
  grounds : Array (Array Bool)
  techs : Array (Tech Nat)
  ails : Array Ail
  events : Array (Event Nat)
  arrivals : Array (Arrival Nat)
  anywhere : Array (Service Nat)
  deals : Array (Recipe Nat)
  sites : Array Site
  cycles : List (Bill Nat)
  coin : Nat
  tax : Option Nat
  prices : Option Nat
  hours : Option Nat
  deriving Inhabited

def game (c : Colony) : Game :=
  let n := c.names
  let pull (p : Pull) := c.levers.findIdx? (·.pull = p)
  { rules := c, names := n, goods := c.goods.toArray, needs := (c.needs.map n.need).toArray, kinds := (c.kinds.map n.kind).toArray
    jobs := (c.kinds.map fun k => at? n.jobs k.job).toArray
    users := (c.goods.map fun x => ((c.kinds.zipIdx.filter fun (k,_) => k.recipes.any fun r => (r.takes ++ r.gives).any (·.1 == x.name)).map (·.2)).toArray).toArray
    grounds := (c.kinds.map fun k => (c.sites.map fun s => k.on.all s.tags.contains).toArray).toArray
    techs := (c.techs.map fun t => {t with cost := n.good t.cost, needs := n.tech t.needs}).toArray, ails := c.ails.toArray
    events := (c.events.map fun e => {e with shield := e.shield.map (at? n.shields), acts := e.acts.map n.act}).toArray
    arrivals := (c.arrivals.map fun a => {a with who := n.person a.who, price := n.good a.price}).toArray
    anywhere := (c.anywhere.map n.service).toArray, deals := (c.deals.map n.recipe).toArray, sites := c.sites.toArray, cycles := c.cycles.map n.phase
    coin := at? n.goods c.coin, tax := pull .tax, prices := pull .prices, hours := pull .hours }

end Gamelib.Colony
