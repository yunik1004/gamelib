import Gamelib.World.Check.Pace
import Gamelib.World.Rules.PeopleMarket

/-! Questions about runs with people: lines that come too often or never, prices and money over a long time, and groups without one of their roles. This file has no rule, and it reads games and
tapes of `World.Check`. The answers hold for the runs that were played. -/

namespace Gamelib.World.Rules.People
open Check (Game Tape)

/-! ## Lines that people say -/

private def isLine (e : Event) : Bool := e.kind == "line"
/-- The times of each text. `hears` chooses the events that count, for example only those near a player. -/
def linesOf (t : Tape) (hears : Event → Bool := isLine) : List (String × Float) := (t.events.toList.filter fun (_,e) => hears e).map fun (s,e) => (e.what,s)
/-- Each text that comes again sooner than `apart` seconds after the same text, with its time and the seconds between them. It does not matter who says it, because the player hears both. -/
def echoes (t : Tape) (apart : Float) (hears : Event → Bool := isLine) : List (String × Float × Float) :=
  ((linesOf t hears).foldl (init := (([] : List (String × Float)),([] : List (String × Float × Float)))) fun (last,out) (x,s) =>
    ((x,s) :: last.filter (·.1 != x),match last.lookup x with | some a => if s - a < apart then (x,s,s-a) :: out else out | none => out)).2.reverse
/-- The texts that never came in any of the tapes. -/
def unsaid (l : List Tape) (texts : List String) (hears : Event → Bool := isLine) : List String :=
  let said := (l.flatMap (linesOf · hears)).foldl (fun s x => s.insert x.1) ({} : Std.HashSet String)
  texts.eraseDups.filter (!said.contains ·)
/-- The time at which somebody has heard every text at least one time. After it, nothing is new. -/
def heardAll? (t : Tape) (texts : List String) (hears : Event → Bool := isLine) : Option Float :=
  let l := linesOf t hears
  (texts.mapM fun x => (l.find? (·.1 == x)).map (·.2)).map (·.foldl max 0)
/-- All problems of a pool of lines in plain words. A text can come again sooner than `apart` seconds at most `most` times in all tapes together. `fresh` is the least time before the player has heard
everything. -/
def lineFaults (l : List Tape) (texts : List String) (apart : Float) (most : Nat := 0) (fresh : Float := 0) (hears : Event → Bool := isLine) : List String :=
  let again := l.flatMap (echoes · apart hears)
  ((again.map (·.1)).eraseDups.filterMap fun x =>
    let these := again.filter (·.1 == x)
    if these.length ≤ most then none else some s!"line {x}: comes again too soon {these.length} times, once after {these.foldl (fun m y => min m y.2.2) 1e18} seconds") ++
  (unsaid l texts hears).map (s!"line {·}: never comes") ++
  l.filterMap fun t => (heardAll? t texts hears).bind fun s => if s < fresh then some s!"all lines: heard after {s} seconds" else none

/-! ## Prices over time -/

/-- Play one game to its end or its limit, and read a number each `every` seconds: a price, all coins of the world, or the gear of a player. -/
def courseOf (g : Game σ) (seed : Nat) (every : Float) (read : World → Float) : Array Float := Id.run do
  let (w₀,s₀) := g.both seed
  let mut w := w₀
  let mut s := s₀
  let mut out := #[]
  let each := max 1 (w.ticks every)
  for k in [0:w.ticks g.limit + 1] do
    if k % each == 0 then out := out.push (read w)
    if (g.over w).isSome then return out
    (w,s) := step g.rules w s
  return out
/-- The price of a good at the thing with this name, or zero without a price. -/
def priceOf (market good : String) (w : World) : Float := ((w.find? market).bind (priceAt w · good)).getD 0
/-- All units of a good in the world, for example the coins. -/
def stockOf (good : String) (w : World) : Float := w.things.foldl (fun n t => if t.gone then n else n + (t.count good).toFloat) 0

private def mean (l : Array Float) : Float := l.foldl (· + ·) 0/max 1 l.size.toFloat
/-- How a number grows over the run: the mean of its last quarter divided by the mean of its first quarter. A price with 1 is stable, and 2 means twice as high. -/
def growth? (l : Array Float) : Option Float :=
  let n := max 1 (l.size/4)
  let a := mean (l.extract 0 n)
  if l.isEmpty || a ≤ 0 then none else some (mean (l.extract (l.size-n) l.size)/a)
/-- The price of a basket at the end for 100 coins at the start: the mean growth of its goods, each with the same weight. -/
def basket (l : List (Array Float)) : Float := let g := l.filterMap growth?; 100*mean g.toArray
/-- The units of a good that changed hands in the events `sold` between two times. `units` reads them from an event, because a sale tells its price and not its count. Without it each sale counts
one. -/
def salesOf (t : Tape) (good : String) (from_ : Float := 0) (to : Float := 1e18) (units : Event → Float := fun _ => 1) : Float :=
  t.events.foldl (fun n (s,e) => if e.kind == "sold" && e.what == good && from_ ≤ s && s < to then n + units e else n) 0
/-- Goods whose price leaves the bounds: it grows by more than the factor `most`, falls below the factor `least`, or never was there. -/
def priceFaults (l : List (String × Array Float)) (most : Float := 2) (least : Float := 0.5) : List String := l.filterMap fun (g,c) => match growth? c with
  | none => some s!"price {g}: none at the start"
  | some x => if most < x then some s!"price {g}: {x} times as high at the end" else if x < least then some s!"price {g}: falls to the part {x}" else none

/-! ## Groups without a role -/

/-- Each role of a team with the games of `n` that the team wins without it. The most frequent other role takes the empty seats. The first entry, with an empty name, is the whole team. A role whose
loss changes nothing is not needed. -/
def lackingOf (wins : List String → Nat → Bool) (team : List String) (n : Nat) (first : Nat := 0) : List (String × Nat) :=
  let rate (t : List String) : Nat := (Lab.sweep n fun k => wins t (first+k)).countP id
  ("",rate team) :: team.eraseDups.filterMap fun r =>
    let others := team.filter (· != r)
    (others.foldl (init := none) fun b x => if b.all fun y => others.count y < others.count x then some x else b).map fun x => (r,rate (team.map fun y => if y == r then x else y))

end Gamelib.World.Rules.People
