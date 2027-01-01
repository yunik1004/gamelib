import Gamelib.Simulation.ClockDuel
import Gamelib.Verification.Balance.Players

open Gamelib Lab

namespace BalancePlayersTest

/-! ## A new game for all tools: bids for prizes

Each side has the cards 1 to 6. Each round shows one prize, and both sides lay a card at the same time. The greater card takes the prize. The order of the later prizes is hidden. -/
namespace Bids
structure State where
  prizes : List Nat
  hands : Array Nat × Array Nat := (#[1,2,3,4,5,6],#[1,2,3,4,5,6])
  lead : Int := 0
  deriving Repr, Inhabited
structure View where
  /-- The seat of the side that looks. A model needs it to put the hands on the right sides. -/
  first : Bool
  prize : Nat
  later : Nat
  mine : Array Nat
  theirs : Array Nat
  lead : Int
  deriving Repr, DecidableEq, Inhabited

def game : Game State Nat View where
  turn _ := .both
  view first s :=
    let (a,b) := if first then s.hands else (s.hands.2,s.hands.1)
    -- The set of the later prizes is public, so the view holds it as bits. The order stays hidden.
    ⟨first,s.prizes.headD 0,(s.prizes.drop 1).foldl (· + 2^·) 0,a,b,if first then s.lead else -s.lead⟩
  step s x y dice :=
    let (x,y) := (x.getD 0,y.getD 0)
    ({prizes := s.prizes.drop 1,hands := (s.hands.1.erase x,s.hands.2.erase y),lead := s.lead + (if y < x then 1 else if x < y then -1 else 0)*(s.prizes.headD 0 : Int)},dice)
  over s := if s.prizes.isEmpty then some (if s.lead = 0 then .draw else .won (0 < s.lead)) else none
  lead s := s.lead
def arena : Arena State Nat View := {game,start := fun d => let (l,d) := d.shuffle #[1,2,3,4,5,6]; ({prizes := l.toList},d),limit := 6,every := 1}
/-- The least card that is at least `n`, or the lowest card. -/
def near (n : Nat) (v : View) : Option Nat := best? v.mine fun c => if n ≤ c then -(c : Int) else -100 - c
def match_ : Player View Nat := .rule "bid the prize" fun v => near v.prize v
def over_ : Player View Nat := .rule "bid one more" fun v => near (v.prize+1) v
def model : Model State Nat View where
  game
  imagine v d :=
    let (l,d) := d.shuffle ((Array.range 7).filter fun n => v.later.testBit n)
    let (hands,lead) := if v.first then ((v.mine,v.theirs),v.lead) else ((v.theirs,v.mine),-v.lead)
    ({prizes := v.prize :: l.toList,hands,lead},d)
  value first s := if first then s.lead else -s.lead
/-- Look ahead to the end. The player expects an opponent who bids the prize and makes a mistake in half of the rounds. Without the mistakes, somebody who lays the highest card first beats it. -/
def ahead (m : Model State Nat View) : Player View Nat := m.ahead (·.mine) over_ (match_.slips 50 (·.mine)) 6 8
def sensible : Player View Nat := ahead model
def ideas : List (Player View Nat) := [match_,over_,.chance (·.mine),.greedy (·.mine) (fun _ c => c) "highest first",.greedy (·.mine) (fun _ c => -(c : Int)) "lowest first"]
end Bids

/-! ## Small choices -/
#guard best? #[3,5,5,1] (fun n => (n : Int)) == some 5
-- The first one of two equal entries wins.
#guard best? #["a","b","c"] (fun s => if s = "a" then 0 else 1) == some "b"
#guard best? #[1,2] (fun n => (n : Int)) (some 3) == none
#guard best? #[1,2] (fun n => (n : Int)) (some 2) == some 2
#guard best? (#[] : Array Nat) (fun _ => 0) == none
#guard (List.range 5).map (Player.weighted.pick [(1,"a"),(0,"b"),(3,"c")]) == [some "a",some "c",some "c",some "c",none]
def mind : Mind := {dice := .ofSeed 5}
/-- The moves of one player for many choices with the same view. -/
def choices (p : Player Nat Nat) (n : Nat) (v : Nat := 0) : List Nat := ((List.range n).foldl (init := ([],mind)) fun (l,m) _ => let (x,m) := p.choose v m; (x.getD 99 :: l,m)).1
def moves (_ : Nat) : Array Nat := #[0,1,2,3]
def five : Player Nat Nat := .rule "five" fun _ => some 5
def counts (p : Player Nat Nat) (n : Nat := 4000) : List Nat := let l := choices p n; (List.range 6).map l.count
#guard (counts (.chance moves)).take 4 |>.all fun n => 900 < n && n < 1100
#guard choices (.chance fun _ => #[]) 3 == [99,99,99]
#guard let l := counts (.weighted fun _ => [(1,0),(0,1),(3,2)]); 900 < l[0]! && l[0]! < 1100 && l[1]! = 0 && l[0]! + l[2]! = 4000
#guard choices (.weighted fun _ => [(0,1)]) 2 == [99,99]
#guard counts (five.slips 0 moves) == [0,0,0,0,0,4000]
#guard (counts (five.slips 100 moves))[5]! == 0
#guard let n := (counts (five.slips 20 moves))[5]!; 3100 < n && n < 3300
#guard (choices ((Player.rule "" some).blurs fun v d => let (n,d) := d.roll 3; (v+n,d)) 100 10).eraseDups.length == 3

/-! ## A game in ticks: two sides act at once, and each gives the tick that it sees -/
def ticks : Game (Nat × Int) Nat Nat where
  turn _ := .both
  view _ s := s.1
  step s x y dice := ((s.1+1,s.2 + (x.getD 0 : Nat) - (y.getD 0 : Nat)),dice)
  over _ := none
  lead s := s.2
def echo : Player Nat Nat := .rule "echo" some
def race (g : Game (Nat × Int) Nat Nat) (a b : Player Nat Nat) (n : Nat) : Run (Nat × Int) := let (x,y) := minds (.ofSeed 1); g.run a b n (0,0) (.ofSeed 0) x y 1
#guard (race ticks echo echo 5).leads == #[0,0,0,0,0]
-- Three steps late: the player sees the start for the first three steps.
#guard (race ticks (echo.reacts 3) echo 6).leads == #[0,-1,-3,-6,-9,-12]
#guard (race ticks echo (echo.reacts 3) 6).leads == #[0,1,3,6,9,12]
-- A game that knows its past gives the same.
def pastTicks : Game (Nat × Int) Nat Nat := {ticks with past := some fun late _ s => s.1-late}
#guard (List.range 8).all fun late => (race ticks (echo.reacts late) echo 30).leads == (race pastTicks (echo.reacts late) echo 30).leads
-- `mix` joins the old view with the present one.
#guard (race {ticks with mix := fun _ now => now} (echo.reacts 3) echo 6).leads == #[0,0,0,0,0,0]
-- A late player looks at each step, also while the other side acts.
#guard (race {ticks with turn := fun s => .of (s.1%2 = 0)} (echo.reacts 1) (.rule "" fun _ => some 0) 6).leads == #[0,0,1,1,4,4]
#guard (race {ticks with turn := fun _ => .nobody} echo echo 3).leads == #[0,0,0]

/-! ## The limit. A stopped game is no loss. -/
def until_ (n : Nat) : Game (Nat × Int) Nat Nat := {ticks with over := fun s => if s.1 = n then some (.won false) else none}
#guard (race (until_ 5) echo echo 5).result == some (.won false)
#guard (race (until_ 5) echo echo 4).result == none
#guard (race (until_ 0) echo echo 4).steps == 0
#guard (race ticks (.rule "" fun _ => none) echo 4).empty == 4
def clock (limit : Nat) : Arena (Nat × Int) Nat Nat := {game := {until_ 5 with turn := fun _ => .first},start := fun d => let (n,d) := d.roll 2; ((n,0),d),limit}
#guard (Tally.of ((clock 5).solo echo 100)).lost == 100
#guard let t := Tally.of ((clock 4).solo echo 100); 0 < t.stopped && t.lost + t.stopped = 100 && t.rate? == none && t.rate? 99 == some 0
#guard ({} : Tally).rate? 100 == none
#guard ({won := 9,stopped := 1} : Tally).rate? 10 == some 1 && ({won := 9,stopped := 1} : Tally).rate? 9 == none
-- An idea whose games do not end is in the answer.
#guard beaters [("a",{won := 6,lost := 4}),("b",{won := 5,lost := 5}),("c",{lost := 9,stopped := 1})] == [("a",some (3/5)),("c",none)]

/-! ## The bids: rates, seats and simple ideas -/
def bid (n : Nat) : List (String × Tally) := Bids.arena.ideas Bids.sensible Bids.ideas n 1000
def bidTable : Pairs (Run Unit) := Bids.arena.table Bids.ideas.toArray 300 50000

-- Another order of the later prizes gives the same view, so no choice can depend on it.
#guard Bids.game.view true {prizes := [3,1,5]} == Bids.game.view true {prizes := [3,5,1]}
#guard Bids.game.view true {prizes := [3,1,5]} != Bids.game.view true {prizes := [3,5,2]}
-- An imagined state gives the same view again, in both seats. An `imagine` that always takes the first seat plays the second one with the wrong hand.
def imagined (m : Model Bids.State Nat Bids.View) (first : Bool) : Bool := (List.range 20).all fun k =>
  let v := Bids.game.view first {prizes := [3,1,5],hands := (#[1,2,4],#[3,5,6]),lead := 2}
  Bids.game.view first (m.imagine v (.ofSeed k)).1 == v
#guard [true,false].all (imagined Bids.model)
def oneSided : Model Bids.State Nat Bids.View := {Bids.model with imagine := fun v d => Bids.model.imagine {v with first := true} d}
#guard imagined oneSided true && !imagined oneSided false
-- So the player that looks ahead wins as often in the second seat. A one-sided one does not.
#guard 9/10 ≤ rate (Bids.arena.many Bids.sensible Bids.match_ 300) && rate (Bids.arena.many Bids.match_ Bids.sensible 300) ≤ 1/10
#guard 1/3 < rate (Bids.arena.many Bids.match_ (Bids.ahead oneSided) 300)
#guard (bid 300).all fun (_,t) => t.games = 300 && t.stopped = 0 && t.empty = 0 && t.steps = 1800
-- No simple idea of the list beats the player that looks ahead.
#guard beaters (bid 300) == []
-- The same check finds that one more than the prize always beats the prize.
#guard beaters (Bids.arena.ideas Bids.match_ Bids.ideas 300) == [("bid one more",some 1)]
#guard bidTable.rate 1 0 == 1 && bidTable.rate 0 1 == 0 && bidTable.thin 300 == [] && bidTable.stops == []
#guard (bidTable.rows.all fun (_,l) => l.all fun r => r.leads.size = 6)
-- Both seats: `versus` changes the seat after each game, and the records still name the first player.
#guard ((Bids.arena.versus Bids.over_ Bids.match_ 4).map fun r => (r.won,r.began)) == [(some true,true),(some true,false),(some true,true),(some true,false)]
#guard openers (Bids.arena.versus Bids.over_ Bids.match_ 4) == 1/2

/-! ## Many choices in one turn: roll again or keep the points. A one loses the points of the turn. -/
namespace Pig
structure State where
  first : Bool := true
  totals : Nat × Nat := (0,0)
  pot : Nat := 0
  turn : Nat := 0
  deriving Repr, DecidableEq, Inhabited
def game : Game State Bool State where
  turn s := .of s.first
  view _ s := s
  step s x y dice :=
    if ((if s.first then x else y).getD false) then
      let (n,dice) := dice.roll 6
      (if n = 0 then {s with first := !s.first,pot := 0,turn := s.turn+1} else {s with pot := s.pot+n+1},dice)
    else ({first := !s.first,totals := if s.first then (s.totals.1+s.pot,s.totals.2) else (s.totals.1,s.totals.2+s.pot),turn := s.turn+1},dice)
  over s := if 60 ≤ s.totals.1 then some (.won true) else if 60 ≤ s.totals.2 then some (.won false) else none
  lead s := (s.totals.1 : Int) - s.totals.2
def hold (n : Nat) : Player State Bool := .rule s!"hold {n}" fun s => some (s.pot < n && (if s.first then s.totals.1 else s.totals.2) + s.pot < 60)
def model : Model State Bool State := {game,imagine := fun s d => (s,d),value := fun first s => if first then game.lead s else -game.lead s,win := 60}
def plans (samples : Nat) (key : Bool := true) : Player State Bool := model.plans #[hold 1,hold 18,hold 60] (hold 18) 60 samples (fun s t => s.turn != t.turn) (if key then some fun s => (s.turn : Int) else none)
def arena (limit : Nat := 2000) : Arena State Bool State := {game,start := fun d => ({},d),limit}
end Pig
def pig (a b : Player Pig.State Bool) (n : Nat := 1000) (limit : Nat := 2000) : Tally := .of ((Pig.arena limit).versus a b n)

def tuples (t : Tally) := (t.won,t.lost,t.draws,t.stopped)
-- With one plan only, the player is that plan, game for game.
#guard pig (Pig.model.plans #[Pig.hold 18] (Pig.hold 1) 60 3) (Pig.hold 1) 200 == pig (Pig.hold 18) (Pig.hold 1) 200
#guard pig (Pig.model.plans #[Pig.hold 18] (Pig.hold 1) 60 3 (key := some fun _ => 0)) (Pig.hold 60) 200 == pig (Pig.hold 18) (Pig.hold 60) 200
-- With three plans it beats the best one of them.
#guard beaters [("plans",pig (Pig.plans 100) (Pig.hold 18) 300)] != []
#guard pig (Pig.model.plans #[] (Pig.hold 1) 60) (Pig.hold 1) 20 |>.empty |> (0 < ·)
#guard (pig (Pig.hold 1) (Pig.hold 1) 100 10).stopped == 100

/-! ## Look ahead in a game without chance: take one to three stones, and the last stone wins -/
namespace Stones
def moves (s : Nat × Bool) : Array Nat := (#[3,2,1] : Array Nat).filter (· ≤ s.1)
def game : Game (Nat × Bool) Nat (Nat × Bool) where
  turn s := .of s.2
  view _ s := s
  step s x y dice := ((s.1 - ((if s.2 then x else y).getD 0),!s.2),dice)
  over s := if s.1 = 0 then some (.won !s.2) else none
def model : Model (Nat × Bool) Nat (Nat × Bool) := {game,imagine := fun s d => (s,d),value := fun _ _ => 0}
def grab : Player (Nat × Bool) Nat := .greedy moves fun _ x => x
def pick (depth n : Nat) (first : Bool := true) : Option Nat := ((model.ahead moves grab grab depth).choose (n,first) {mind with first}).1
end Stones
#guard [1,2,3].map (Stones.pick 1) == [some 1,some 2,some 3]
-- One step sees no difference between the moves of five stones. Two steps see that the other side would take the last ones.
#guard Stones.pick 1 5 == some 3 && Stones.pick 2 5 == some 1 && Stones.pick 2 5 false == some 1 && Stones.pick 2 6 == some 2
#guard Stones.pick 5 0 == none

/-! ## The general player and an engine choose the same

The play phase of a clock battle: the general player takes the best play, and the reference is the written-out search of the engine before it used `best?`. -/
namespace Same
open ClockDuel
def cards : Array Card := #[
  {name := "Boy",power := 2000,soul := 1},{name := "Man",level := 1,power := 5000,soul := 1,combo := some ("Bell",[.draw 1])},
  {name := "Lord",level := 2,cost := 1,color := 1,power := 9000,soul := 2,trigger := [.soul]},{name := "Bell",kind := .climax,power := 1000,soul := 1,trigger := [.draw]},
  {name := "Song",kind := .event,level := 1,color := 1,enter := [.heal 1]},{name := "Page",power := 500,assist := 500,cost := 1,enter := [.draw 1]}]
def rules : Rules := {cards,copies := 20}
def side (d : Dice) : Side × Dice :=
  let (l,d) := d.shuffle ((Deck.list [(0,12),(1,12),(2,8),(3,8),(4,4),(5,6)]).toArray)
  let (level,d) := d.roll 3
  ({deck := l.extract 20 50,hand := l.extract 0 7,clock := l.extract 7 10,levels := (l.extract 10 (10+level)).toList,stock := (l.extract 13 17).toList,used := l.extract 17 20,front := .replicate 3 none,back := .replicate 2 none},d)
def start (seed : Nat) : ClockDuel.State := let (one,d) := side (.ofSeed seed); let (two,dice) := side d; {one,two,dice}
def reference (v : ClockDuel.View) : Option Play := ((plays rules v).foldl (init := (none : Option (Play × Int))) fun best x =>
  let y := playValue rules v x
  if 0 ≤ y && best.all (·.2 < y) then some (x,y) else best).map (·.1)
/-- The plays of one turn and the last state, from the loop of the engine. -/
def byHand (seed : Nat) : List Play × ClockDuel.State := Id.run do
  let mut s := start seed
  let mut out := []
  for _ in [0:12] do
    if s.one.dead rules || s.two.dead rules then break
    let some a := reference (view s.one s.two) | break
    s := s.enact rules true a
    out := a :: out
  return (out,s)
structure Phase where
  state : ClockDuel.State
  done : List Play := []
  ended : Bool := false
def phase : Game Phase Play ClockDuel.View where
  view _ s := view s.state.one s.state.two
  step s x _ dice := match x with
    | some a => ({s with state := s.state.enact rules true a,done := a :: s.done},dice)
    | none => ({s with ended := true},dice)
  over s := if s.ended || s.state.one.dead rules || s.state.two.dead rules then some .draw else none
def general (p : Player ClockDuel.View Play) (seed : Nat) : List Play × ClockDuel.State :=
  let s := (phase.run p (.rule "" fun _ => none) 12 {state := start seed} (.ofSeed 0) (minds (.ofSeed seed)).1 (minds (.ofSeed seed)).2).state
  (s.done,s.state)
def best : Player ClockDuel.View Play := .greedy (fun v => (plays rules v).toArray) (playValue rules) "engine" (some 0)
def same (p : Player ClockDuel.View Play) (n : Nat) : Nat := (List.range n).countP fun seed => reprStr (general p seed) == reprStr (byHand seed)
#guard same best 300 == 300
#guard 900 < ((List.range 300).map fun s => (byHand s).1.length).sum
-- The same check finds a player with mistakes, and one that also takes plays below zero.
#guard same (best.slips 10 fun v => (plays rules v).toArray) 300 < 250
-- The order of the moves decides between equal plays.
#guard same (.greedy (fun v => (plays rules v).toArray.reverse) (playValue rules) (least := some 0)) 300 < 250
end Same
end BalancePlayersTest
