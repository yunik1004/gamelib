import Gamelib.Core.Depot

/-! Growth by purchases in a factory, a farm or an idle (incremental) game: earn, choose what to buy, produce more. Machines, fields, seeds, animals, technologies, upgrades and sales are all offers with a
price. A buying rule plays the game, so you learn when the player buys what, how long the player waits, which build order is fast and what an upgrade is worth. The players are rules and no people. -/

namespace Gamelib.Expansion

/-- Something that the player can buy again and again. Items and offers are numbers, and lists hold pairs of a number and an amount.
* `price` depends on how many units the player owns now.
* `needs` lists other offers and how many of them the player must own, such as a technology.
* `most` limits the owned units. A technology has 1.
* `grants` comes at once. So a sale is an offer that costs wheat and grants coins.
* Each unit turns `takes` into `gives` after every `every` ticks. Without enough items for all units, only some of them work.
* `life` is the number of cycles after which a unit is gone. A crop has life 1. Units with a life count their cycles from the purchase. All others share one clock and wait for its next cycle, unless the purchase falls on the start of one.
* `sold` and `works` tell at which ticks the shop sells it and the unit works, such as in a season. A unit with a life dies at the first tick at which it does not work. All others pause.
* `room` is the space of one unit, and `busy` the ticks in which the player can buy nothing else that needs time.
* `lifts` multiplies the output of other offers for each owned unit: the offer, a numerator and a denominator. -/
structure Offer where
  name : String
  price : Nat → List (Nat × Nat)
  needs : List (Nat × Nat) := []
  most : Option Nat := none
  grants : List (Nat × Nat) := []
  takes : List (Nat × Nat) := []
  gives : List (Nat × Nat) := []
  every : Nat := 1
  life : Option Nat := none
  sold : Nat → Bool := fun _ => true
  works : Nat → Bool := fun _ => true
  room : Nat := 0
  busy : Nat := 0
  lifts : List (Nat × Nat × Nat) := []
instance : Inhabited Offer := ⟨{name := "",price := fun _ => []}⟩

/-- A price that grows by `percent` with each owned unit, rounded down. Use it for idle games. -/
def rising (item base percent : Nat) (owned : Nat) : List (Nat × Nat) := [(item,base*(100+percent)^owned/100^owned)]

/-- A game. `items` names all things that the player can own, `hand` is the income of each tick without any unit, and `room` limits the space of all units together. -/
structure _root_.Gamelib.Expansion where
  items : List String
  offers : Array Offer
  hand : List (Nat × Nat) := []
  start : List (Nat × Nat) := []
  room : Option Nat := none

/-- A unit with a life: the offer, the tick of its purchase and the cycles that it still has. -/
structure Batch where
  offer : Nat
  since : Nat
  left : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A moment of the game. `awake` counts the units that work, without those that wait for the next cycle. `log` lists all purchases with their ticks, the last one first. -/
structure State (n : Nat) where
  depot : Depot 1 n
  owned : Array Nat
  awake : Array Nat
  batches : List Batch := []
  log : List (Nat × Nat) := []
  now : Nat := 0
  free : Nat := 0

variable (e : Expansion)
abbrev Now := State e.items.length

variable {e} in
/-- The stock of one item. -/
def State.stock (s : Now e) (k : Nat) : Nat := s.depot.count 0 k
variable {e} in
def State.units (s : Now e) (i : Nat) : Nat := s.owned.getD i 0

def offer (i : Nat) : Offer := e.offers.getD i default
def begin_ : Now e := let z := e.offers.map fun _ => 0; {depot := (Depot.empty 1 _).addAll 0 e.start,owned := z,awake := z}
def used (s : Now e) : Nat := ((List.range e.offers.size).map fun i => (e.offer i).room*s.units i).sum
/-- The shop sells the offer to this player now, whatever it costs. -/
def isOpen (s : Now e) (i : Nat) : Bool :=
  let o := e.offer i
  i < e.offers.size && o.sold s.now && o.needs.all (fun (j,n) => n ≤ s.units j) && o.most.all (s.units i < ·) && (o.busy == 0 || s.free ≤ s.now) && e.room.all (e.used s+o.room ≤ ·)
def pays (s : Now e) (i : Nat) : Bool := s.depot.has 0 ((e.offer i).price (s.units i))
/-- Buy one unit. The answer is `none` if the offer is closed or the player cannot pay. -/
def buy? (s : Now e) (i : Nat) : Option (Now e) :=
  if e.isOpen s i then
    let o := e.offer i
    (s.depot.useAll? 0 (o.price (s.units i))).map fun d => {s with
      depot := d.addAll 0 o.grants, owned := s.owned.modify i (·+1), awake := if s.now%(max 1 o.every) == 0 then s.awake.modify i (·+1) else s.awake, log := (s.now,i) :: s.log
      batches := match o.life with | some n => s.batches ++ [⟨i,s.now,n⟩] | none => s.batches
      free := if o.busy == 0 then s.free else s.now+o.busy}
  else none

/-- A purchase respects the shop: the needs, the limit and the room. -/
theorem buy?_open {s t : Now e} {i : Nat} (h : e.buy? s i = some t) : e.isOpen s i = true := by
  unfold buy? at h; split at h
  · assumption
  · cases h
/-- Each purchase is in the log. -/
theorem buy?_log {s t : Now e} {i : Nat} (h : e.buy? s i = some t) : t.log = (s.now,i) :: s.log := by
  unfold buy? at h; split at h
  · obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · cases h
/-- Nothing is lost or doubled: at each moment, all items that came into the game are spent or in stock. The type of the depot holds the proof, so this is true for each rule and each game. -/
theorem nothing_lost (s : Now e) {k : Nat} (h : k < e.items.length) : s.stock k + s.depot.used.getD k 0 = s.depot.made.getD k 0 := by
  simpa [State.stock,Depot.count,h,Depot.sum,Depot.total] using s.depot.nothing_lost h

/-- The factor of all owned upgrades on the output of an offer. -/
def lift (s : Now e) (i : Nat) : Nat × Nat := (List.range e.offers.size).foldl (fun f j => let n := s.units j
  if n == 0 then f else (e.offer j).lifts.foldl (fun (a,b) (k,x,y) => if k == i then (a*x^n,b*y^n) else (a,b)) f) (1,1)
/-- Let up to `n` units finish one cycle. -/
private def work (s : Now e) (i n : Nat) : Now e :=
  let o := e.offer i
  let m := o.takes.foldl (fun m (k,q) => if q == 0 then m else min m (s.stock k/q)) n
  if m == 0 then s else
    let (a,b) := e.lift s i
    match s.depot.useAll? 0 (o.takes.map fun (k,q) => (k,q*m)) with
    | some d => {s with depot := d.addAll 0 (o.gives.map fun (k,q) => (k,q*m*a/b))}
    | none => s
/-- One tick: income, work, then purchases. -/
def produce (s : Now e) : Now e := Id.run do
  let mut s := {s with now := s.now+1,depot := s.depot.addAll 0 e.hand}
  for o in e.offers, i in [:e.offers.size] do
    if o.life.isNone && s.now%(max 1 o.every) == 0 then
      if o.works s.now then s := e.work s i (s.awake.getD i 0)
      s := {s with awake := s.awake.setIfInBounds i (s.units i)}
  let all := s.batches
  let mut keep := []
  for b in all do
    let o := e.offer b.offer
    if !o.works s.now || b.left == 0 then s := {s with owned := s.owned.modify b.offer (·-1)}
    else if s.now != b.since && (s.now-b.since)%(max 1 o.every) == 0 then
      s := e.work s b.offer 1
      if b.left ≤ 1 then s := {s with owned := s.owned.modify b.offer (·-1)} else keep := {b with left := b.left-1} :: keep
    else keep := b :: keep
  return {s with batches := keep.reverse}

/-- What the player wants next. The player saves for this offer and buys nothing else in this tick. `none` buys nothing. -/
abbrev Rule := Now e → Option Nat
/-- Buy what the rule wants until the player cannot, at most `n` times in one tick. -/
def shop (rule : Rule e) (s : Now e) : Nat → Now e
  | 0 => s
  | n+1 => match (rule s).bind (e.buy? s) with | some t => shop rule t n | none => s
/-- Play until `done` is true or the ticks are over. -/
def play (rule : Rule e) (done : Now e → Bool := fun _ => false) (most : Nat := 50) (s : Now e) : Nat → Now e
  | 0 => s
  | n+1 => if done s then s else play rule done most (e.shop rule (e.produce s) most) n
/-- Play a new game. -/
def run (rule : Rule e) (ticks : Nat) (done : Now e → Bool := fun _ => false) : Now e := e.play rule done 50 (e.shop rule e.begin_ 50) ticks

/-! ## Players -/

namespace Rule
variable {e}
/-- Buy the offers of a list in this order. After the list the player buys nothing. `count` tells which offers belong to the list, so that other purchases do not move it. -/
def follow (plan : List Nat) (count : Nat → Bool := fun _ => true) : Rule e := let a := plan.toArray; fun s => a[s.log.countP (count ·.2)]?
/-- The first wish that the player can buy now. If there is none, the player saves for the first wish. -/
def first (l : List (Rule e)) : Rule e := fun s => let w := l.filterMap (· s); (w.find? fun i => e.isOpen s i && e.pays s i) <|> w.head?
/-- The value of a list, with a worth for each item. -/
def value (worth : Nat → Rat) (l : List (Nat × Nat)) : Rat := (l.map fun (k,n) => worth k*n).sum
private def least (l : List Nat) (f : Nat → Rat) : Option Nat := (l.foldl (fun (b : Option (Nat × Rat)) i => let x := f i; match b with | some (_,y) => if x < y then some (i,x) else b | none => some (i,x)) none).map (·.1)
/-- The cheapest open offer of a list. -/
def cheapest (offers : List Nat) (worth : Nat → Rat := fun _ => 1) : Rule e := fun s => least (offers.filter (e.isOpen s)) fun i => value worth ((e.offer i).price (s.units i))
/-- What one unit earns in one tick, with all upgrades that the player owns. The price does not count, and neither does the end of a life. -/
def earns (worth : Nat → Rat) (s : Now e) (i : Nat) : Rat := let o := e.offer i; let (a,b) := e.lift s i; ((a : Rat)/b*value worth o.gives-value worth o.takes)/(max 1 o.every : Nat)
/-- What one more unit adds in one tick: its own work and the upgrades for the units that work now. -/
def adds (worth : Nat → Rat) (s : Now e) (i : Nat) : Rat := earns worth s i + ((e.offer i).lifts.map fun (j,x,y) => let (a,b) := e.lift s j
  ((x : Rat)/y-1)*(a : Rat)/b*value worth (e.offer j).gives*(s.units j)/(max 1 (e.offer j).every : Nat)).sum
/-- The open offer that earns its price back in the shortest time. This is the usual greedy player of an idle game. Offers that add nothing are never bought. -/
def payback (offers : List Nat) (worth : Nat → Rat := fun _ => 1) : Rule e := fun s => least (offers.filter fun i => e.isOpen s i && 0 < adds worth s i) fun i => value worth ((e.offer i).price (s.units i))/adds worth s i
/-- Buy only below a limit for each offer, for example six fields and one barn. -/
def upTo (limits : List (Nat × Nat)) : Rule e := fun s => (limits.find? fun (i,n) => s.units i < n && e.isOpen s i).map (·.1)
/-- Keep a reserve: buy only if the stock of an item stays at `least` or more. -/
def keeping (item least : Nat) (r : Rule e) : Rule e := fun s => (r s).filter fun i => least+(((e.offer i).price (s.units i)).lookup item).getD 0 ≤ s.stock item
end Rule

/-! ## Answers -/

namespace State
variable {e}
/-- The tick of the `n`-th purchase of an offer, counted from one. -/
def when? (s : Now e) (i : Nat) (n : Nat := 1) : Option Nat := if n == 0 then none else ((s.log.reverse.filter (·.2 == i))[n-1]?).map (·.1)
/-- Ticks between two news. A purchase in `news` is new for the player, such as a technology or the first machine of its kind. The time from the last one to the end counts too. -/
def waits (s : Now e) (news : Nat → Bool := fun _ => true) : List Nat := let l := 0 :: (s.log.reverse.filter fun x => news x.2).map (·.1); (l.zip (l.tail ++ [s.now])).map fun (a,b) => b-a
def longestWait (s : Now e) (news : Nat → Bool := fun _ => true) : Nat := (s.waits news).foldl max 0
/-- First purchases only: the tick and the offer. -/
def debuts (s : Now e) : List (Nat × Nat) := s.log.reverse.foldl (fun l x => if l.any (·.2 == x.2) then l else l ++ [x]) []
/-- All offers that the player never bought. A shop item that no player buys has no use. -/
def never (s : Now e) : List Nat := (List.range e.offers.size).filter fun i => !s.log.any (·.2 == i)
end State

/-- The stocks of an item at every `step` ticks, for curves of growth. -/
def curve (rule : Rule e) (item step samples : Nat) : List Nat := ((List.range samples).foldl (fun (s,l) _ => let t := e.play rule (fun _ => false) 50 s step; (t,t.stock item :: l)) (e.shop rule e.begin_ 50,[])).2.reverse
/-- Items and offers that a player can ever have, without regard to amounts and seasons. -/
def reachable : List Nat × List Nat := (List.range (e.offers.size+1)).foldl (fun (items,offers) _ =>
  let offers := (List.range e.offers.size).filter fun i => let o := e.offer i; (o.price 0).all (fun (k,n) => n == 0 || items.contains k) && o.needs.all fun (j,n) => n == 0 || offers.contains j && (e.offer j).most.all (n ≤ ·)
  let made := offers.flatMap fun i => let o := e.offer i; o.grants ++ if o.takes.all fun (k,n) => n == 0 || items.contains k then o.gives else []
  ((items ++ made.map (·.1)).eraseDups,offers)) ((e.start ++ e.hand).map (·.1),[])
/-- Offers that no player can ever buy: an unknown need, needs in a circle, or a price in an item that nothing makes. This finds a tree of technologies that locks itself. -/
def closed : List Nat := (List.range e.offers.size).filter (!e.reachable.2.contains ·)
/-- The ticks that a build order needs to reach `done`, or `ticks+1` if it does not get there. For a search for a fast build order, write a definition of your own that plays one order, and give it to `Lab.PlanSpace.climb` as the loss.
The found order is real. The search never shows that no faster one exists. -/
def ticksFor (rule : Rule e) (done : Now e → Bool) (ticks : Nat) : Nat := let s := e.run rule ticks done; if done s then s.now else ticks+1
end Gamelib.Expansion
