import Gamelib.Simulation.Colony.Tick
import Gamelib.Simulation.Turns
import Gamelib.Verification.Balance.Party

/-! Whole games of a `Colony` and their report: who died and why, which buildings waited for what, where the time went, and shortages that cause each other.

The player is a function from the world to orders. It sees the world and never the dice. -/

namespace Gamelib.Colony

/-- A player looks at the world each `every` ticks. The dice belong to the player, so a mistake of the player changes no event. -/
structure Player where
  name : String := ""
  every : Nat := 1
  think : World → Lab.Dice → List Order × Lab.Dice
  deriving Inhabited

structure Run where
  world : World
  dice : Lab.Dice
  mind : Lab.Dice
  deriving Inhabited

def Game.begin_ (g : @& Game) (seed : Nat) : Run := let d := Lab.Dice.ofSeed seed; {world := start g, dice := d, mind := ⟨Lab.scramble (d.state+0x51AFD7ED558CCD)⟩}

/-- One tick. A finished game does not change. -/
def Game.step (g : @& Game) (p : Player) (x : Run) : Run :=
  if x.world.over.isSome then x else
  let (orders,mind) := if x.world.time%max 1 p.every = 0 then p.think x.world x.mind else ([],x.mind)
  let (world,dice) := tick g x.world orders x.dice
  {world,dice,mind}

/-- The player of a colony for `Game.party`. -/
def Player.lab (p : Player) : Lab.Player World (List Order) := {name := p.name, choose := fun w m => let (l,dice) := p.think w m.dice; (some l,{m with dice})}
/-- The colony as a `Lab.Party` with one seat. Use it for a player of your own, or to add rules around a tick: `{g.party with step := ...}`. The player is asked each `every` ticks. A colony that fails has no winner. -/
def Game.party (g : Game) (every : Nat := 1) : Lab.Party Run (List Order) World := {
  seats := 1, asks := fun x _ => x.world.time%max 1 every = 0, view := fun _ x => x.world
  step := fun x moves => if x.world.over.isSome then x else let (world,dice) := tick g x.world ((moves[0]?).join.getD []) x.dice; {x with world,dice}
  over := fun x => x.world.over.map fun | .ok _ => [0] | .error _ => []
  worth := fun x _ => (x.world.heads : Nat)}

/-- At most `n` ticks. -/
def Game.run (g : @& Game) (p : Player) (n : Nat) (x : Run) : Run := Turns.run (·.world.over.isSome) (g.step p) n x
theorem Game.run_over {g : Game} {p : Player} {x : Run} (h : x.world.over.isSome) (n : Nat) : g.run p n x = x := Turns.run_over (over := fun x : Run => x.world.over.isSome) h n
/-- A pause or another speed of the picture changes nothing. -/
theorem Game.run_append (g : Game) (p : Player) (a b : Nat) (x : Run) : g.run p (a+b) x = g.run p b (g.run p a x) := Turns.run_add ..

/-! ## Report -/

/-- The result of a game. `ticks` is its length and `calm` the last tick in which somebody lost health, died or left in a bad mood. `built` counts the buildings that were finished after the start. -/
structure Report where
  won : Bool
  reason : String := ""
  ticks : Nat
  heads : Nat
  most : Nat
  came : Nat
  deaths : Nat
  lost : Nat
  calm : Nat
  fame : Nat
  mood : Nat
  stock : Array Nat
  notes : Array (Nat × Note)
  pages : Array Page
  wasted : Array Nat
  built : List (String × Nat)
  techs : List String
  names : Names
  deriving Repr, Inhabited

def tally (l : List String) : List (String × Nat) := l.foldl (fun out s => if out.any (·.1 == s) then out.map fun (t,n) => if t == s then (t,n+1) else (t,n) else out ++ [(s,1)]) []

def World.report (w : World) : Report :=
  { won := w.over matches some (.ok _), reason := match w.over with | some (.error e) => e | some _ => "" | none => "not finished"
    ticks := w.time, heads := w.heads, most := w.stats.most, came := w.stats.came, deaths := w.stats.deaths, lost := w.stats.lost, calm := w.stats.danger, fame := w.fame, mood := w.mood
    stock := w.stock, notes := w.notes, pages := if w.over.isNone && w.time%max 1 w.stats.period ≠ 0 then w.stats.pages.push (closePage w) else w.stats.pages, wasted := w.stats.wasted, names := w.names
    built := tally (w.notes.toList.filterMap fun (_,n) => match n with | .built k => some k | _ => none)
    techs := w.notes.toList.filterMap fun (_,n) => match n with | .learned t => some t | _ => none }

/-- Play one game to its end. The limit of the colony stops it. -/
def Game.play (g : @& Game) (p : Player) (seed : Nat) : Report := (g.run p g.rules.limit (g.begin_ seed)).world.report

namespace Report
variable (r : Report)

/-- Deaths with their tick, person and cause. -/
def dead : List (Nat × String × String) := r.notes.toList.filterMap fun (t,n) => match n with | .died who cause _ => some (t,who,cause) | _ => none
def causes : List (String × Nat) := tally (r.dead.map (·.2.2))
/-- Why people left, without the visits that ended. -/
def leaving : List (String × Nat) := tally (r.notes.toList.filterMap fun (_,n) => match n with | .left _ why _ => if why == "end of the visit" || why == "dismissed" then none else some why | _ => none)
/-- Orders that the game refused, with their reasons. -/
def refused : List (String × Nat) := tally (r.notes.toList.filterMap fun (_,n) => match n with | .refused _ why => some why | _ => none)
/-- The mean percent of each event that came through the shields. -/
def through (event : String) : Option Rat :=
  let l := r.notes.toList.filterMap fun (_,n) => match n with | .event e s => if e == event then some (s : Rat) else none | _ => none
  if l.isEmpty then none else some (l.sum/l.length)

def sum (f : Page → Array Nat) (k : Nat) : Nat := r.pages.foldl (fun n p => n+get (f p) k) 0
def made (good : String) : Nat := r.sum (·.made) (at? r.names.goods good)
def used (good : String) : Nat := r.sum (·.used) (at? r.names.goods good)
def rest (good : String) : Nat := get r.stock (at? r.names.goods good)
def waste (good : String) : Nat := get r.wasted (at? r.names.goods good)
/-- The percent of all person-minutes for work, ways, waiting, services and idle time. -/
def time : List (String × Rat) :=
  let l := (List.range 5).map (r.sum (·.time))
  ["work","ways","waiting","services","idle"].zip (l.map fun (n : Nat) => 100*(n : Rat)/(max 1 l.sum : Nat))
def part (name : String) : Rat := (r.time.lookup name).getD 0
/-- Person-ticks at level zero of a need. -/
def empty (need : String) : Nat := r.sum (·.empty) (at? r.names.needs need)

def _root_.Gamelib.Colony.Block.text (n : Names) : Block → String
  | .works => "works" | .hands => "no hands" | .broken => "broken" | .closed => "closed" | .season => "season" | .ground => "empty ground" | .sated => "nothing to do"
  | .missing g => "no " ++ n.goods.getD g "?" | .full g => "full of " ++ n.goods.getD g "?" | .upkeep g => "no " ++ n.goods.getD g "?" ++ " for the upkeep"

/-- What the buildings of one kind did, in building-ticks, the most frequent first. -/
def blocks (kind : String) : List (Block × Nat) :=
  let size := Block.size r.names.goods.size
  let k := at? r.names.kinds kind
  if k = r.names.kinds.size then [] else
  (((List.range size).map fun c => (Block.of r.names.goods.size c,r.sum (·.blocks) (k*size+c))).filter (0 < ·.2)).mergeSort fun a b => b.2 ≤ a.2
/-- The percent of its time in which a kind did its work. -/
def busy (kind : String) : Rat := let l := r.blocks kind; 100*((l.lookup .works).getD 0 : Nat)/(max 1 (l.map (·.2)).sum : Nat)

/-- The reason of a page that held up the most buildings of one kind: hands, a missing good, a repair or empty ground. -/
def _root_.Gamelib.Colony.Page.worst (n : Names) (p : Page) (only : Nat → Bool := fun _ => true) : Option (Nat × Block × Nat) :=
  let size := Block.size n.goods.size
  (List.range p.blocks.size).foldl (init := none) fun best i =>
    let v := get p.blocks i
    if v = 0 || !only (i/size) then best else match Block.of n.goods.size (i%size) with
      | .works | .closed | .season | .sated | .full _ => best
      | b => if best.all (·.2.2 < v) then some (i/size,b,v) else best
/-- The bottleneck of each period: its first tick, the kind of building and what it missed. -/
def bottlenecks : List (Nat × String × String) := r.pages.toList.filterMap fun p => (p.worst r.names).map fun (k,b,_) => (p.from_,r.names.kinds.getD k "?",b.text r.names)

/-- A part of a chain of shortages. -/
inductive Lack where | need (n : Nat) | good (g : Nat) | hands | other (why : String) deriving DecidableEq, Repr, Inhabited
def Lack.text (n : Names) : Lack → String
  | .need k => n.needs.getD k "?" | .good g => n.goods.getD g "?" | .hands => "hands" | .other s => s

/-- What caused a shortage in this period, as far as the counters show it: a need misses a good, a good misses an input or hands, and hands are missing because of a need. -/
def cause (g : Game) (p : Page) : Lack → Option Lack
  | .need n =>
    let size := g.goods.size+2
    let l := (Array.range size).map fun i => get p.missed (n*size+i)
    let k := greatest l
    if get l k = 0 then none else if k < g.goods.size then some (.good k) else some (.other (if k = g.goods.size then "no place for " ++ g.names.needs.getD n "?" else "no staff for " ++ g.names.needs.getD n "?"))
  | .good x =>
    let makes (k : Nat) := ((g.kinds[k]?).map (·.recipes)).getD [] |>.any fun r => r.gives.any (·.1 = x)
    match p.worst g.names makes with
    | some (_,.missing y,_) | some (_,.upkeep y,_) => some (.good y)
    | some (_,.hands,_) => some .hands
    | some (_,b,_) => some (.other (b.text g.names))
    | none => if (List.range g.kinds.size).any fun k => makes k && (List.range (Block.size g.goods.size)).any fun c => 0 < get p.blocks (k*(Block.size g.goods.size)+c) then none else some (.other ("nobody makes " ++ g.names.goods.getD x "?"))
  | .hands => let k := greatest p.empty; if get p.empty k = 0 then none else some (.need k)
  | .other _ => none

/-- Follow a shortage back through its causes, from the page `page` to earlier ones. The second part is true if the chain comes back to one of its parts. Then the shortage feeds itself. -/
def trace (g : Game) (page : Nat) (from_ : Lack) : List Lack × Bool := go 12 page from_ [from_]
where go : Nat → Nat → Lack → List Lack → List Lack × Bool
  | 0,_,_,out => (out.reverse,false)
  | n+1,p,x,out =>
    let here (q : Nat) := (r.pages[q]?).bind fun y => cause g y x
    match here p with
    | some y => if out.contains y then ((y :: out).reverse,true) else go n p y (y :: out)
    | none => if p = 0 then (out.reverse,false) else match here (p-1) with
      | some y => if out.contains y then ((y :: out).reverse,true) else go n (p-1) y (y :: out)
      | none => (out.reverse,false)

/-- The chain behind the first death, such as cold, firewood, hands, hunger. -/
def why (g : Game) : Option (List String × Bool) := do
  let (t,_,c) ← r.dead.head?
  let n := at? g.names.needs c
  if n = g.names.needs.size then return ([c],false)
  let (l,loop) := r.trace g ((r.pages.findIdx? fun p => t < p.from_+max 1 g.rules.period).getD (r.pages.size-1)) (.need n)
  return (l.map (·.text g.names),loop)
/-- The chains that come back to one of their parts, with the first tick of their period. Each set of parts occurs once. -/
def spirals (g : Game) : List (Nat × List String) :=
  let all := r.pages.toList.zipIdx.flatMap fun (p,i) => (List.range g.needs.size).filterMap fun n =>
    if get p.empty n = 0 then none else let (l,loop) := r.trace g i (.need n); if loop then some (p.from_,l.map (·.text g.names)) else none
  all.foldl (fun out x => if out.any (·.2 == x.2) then out else out ++ [x]) []
/-- The percent of the game after which nobody was in danger any more. A low number means that the end of the game is no test. -/
def calmAt : Rat := 100*(r.calm : Rat)/(max 1 r.ticks : Nat)
end Report

/-! ## Many games -/

/-- Reports of the seeds from `first` on. -/
def Game.sample (g : Game) (p : Player) (count : Nat) (first : Nat := 0) (tasks : Nat := 8) : List Report := Lab.sweep count (fun k => g.play p (first+k)) tasks
def victories (l : List Report) : Nat := l.countP (·.won)
/-- The percent of won games. -/
def rate (l : List Report) : Rat := 100*(victories l : Rat)/(max 1 l.length : Nat)
def mean (l : List Report) (f : Report → Nat) : Rat := ((l.map f).sum : Nat)/(max 1 l.length : Nat)
/-- The causes of all deaths, the most frequent first. -/
def causes (l : List Report) : List (String × Nat) := (tally (l.flatMap fun r => r.dead.map (·.2.2))).mergeSort fun a b => b.2 ≤ a.2
def reasons (l : List Report) : List (String × Nat) := (tally ((l.filter (!·.won)).map (·.reason))).mergeSort fun a b => b.2 ≤ a.2

/-! ## Changes of a game -/

/-- The game without a kind of building, for a test of its worth. The player cannot build it, and a building of the start disappears. -/
def _root_.Gamelib.Colony.without (c : Colony) (kind : String) : Colony := {c with kinds := c.kinds.map fun k => if k.name == kind then {k with most := some 0} else k, built := c.built.filter (·.1 != kind)}
def _root_.Gamelib.Colony.withoutEvent (c : Colony) (event : String) : Colony := {c with events := c.events.map fun e => if e.name == event then {e with odds := Rule.zero} else e}
def _root_.Gamelib.Colony.withoutTech (c : Colony) (tech : String) : Colony := {c with techs := c.techs.map fun t => if t.name == tech then {t with needs := [""]} else t}

/-- Play as one player up to a tick and then as another one, who looks at the world at once. Both see the same world. -/
def Player.until_ (bad good : Player) (tick : Nat) : Player :=
  {name := s!"{bad.name} until {tick}", every := 1, think := fun w d => let (p,t) := if w.time < tick then (bad,w.time) else (good,w.time-tick); if t%max 1 p.every = 0 then p.think w d else ([],d)}
/-- For each tick the percent of won games if the player makes a mistake up to this tick and then plays well. The last tick with a good rate tells how long the mistake can be repaired. -/
def Game.repair (g : Game) (bad good : Player) (ticks : List Nat) (count : Nat) (first : Nat := 0) : List (Nat × Rat) := ticks.map fun t => (t,rate (g.sample (bad.until_ good t) count first))

end Gamelib.Colony
