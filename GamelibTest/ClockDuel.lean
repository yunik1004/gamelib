import Gamelib.Simulation.ClockDuel

open Gamelib Lab ClockDuel

namespace ClockDuelTest

def cards : Array Card := #[
  {name := "Boy",power := 2000,soul := 1},{name := "Man",level := 1,power := 5000,soul := 1,combo := some ("Bell",[.draw 1])},
  {name := "Lord",level := 2,cost := 1,color := 1,power := 9000,soul := 2,trigger := [.soul]},{name := "Bell",kind := .climax,power := 1000,soul := 1,trigger := [.draw]},
  {name := "Song",kind := .event,level := 1,color := 1,enter := [.heal 1]}]
def rules : Rules := {cards,copies := 20}
def deck : Deck := [(0,18),(1,14),(2,6),(3,8),(4,4)]

/-! ## Tables -/
#guard rules.issues [("a",deck)] == []
#guard rules.issues [("a",[(0,20),(1,20),(3,9)])] == [.size "a" 49,.climaxes "a" 9]
#guard rules.issues [("a",[(0,20),(1,20),(4,10)])] == [.lonely "a" "Man"]
#guard rules.issues [("a",[(0,21),(2,20),(7,9)])] == [.copies "a" "Boy" 21,.unknown "a" 7]
#guard ({rules with cards := #[{name := "",kind := .climax}]} : Rules).issues [] == [.badCard ""]
#guard rules.pile [0,3,3,1] == ⟨2,2⟩

/-! ## Single steps -/
def side (deck used : List Nat) (clock : List Nat := []) (levels : List Nat := []) : Side :=
  {deck := deck.toArray,used := used.toArray,clock := clock.toArray,levels,front := .replicate 3 none,back := .replicate 2 none}
def state (s : Side) : State := {one := s,two := side (List.replicate 9 0) [],dice := .ofSeed 1}
/-- The damage that counts, the clock and the used cards after an attack on the first side. -/
def attack (s : Side) (n : Nat) : Nat × List Nat × List Nat := let (k,t) := (state s).hurt rules true n; (k,t.one.clock.toList,t.one.used.toList)
#guard attack (side [0,0,0,1,2] []) 2 == (2,[2,1],[])
-- The climax card stops the whole attack.
#guard attack (side [0,0,3,1,2] []) 3 == (0,[],[2,1,3])
#guard attack (side [0,0,3,1,2] []) 2 == (2,[2,1],[])
-- The seventh card gives a level. The other six cards are used cards.
def risen : State := ((state (side [0,0,0,1] [] [0,0,0,0,0,0])).hurt rules true 2).2
#guard risen.one.level == 1 && risen.one.clock == #[0] && risen.one.used.size == 6
-- An empty deck starts again and costs one point.
def again : State := ((state (side [1] [0,0,0,0])).hurt rules true 1).2
#guard again.one.renewed == 1 && again.one.clock.size == 2 && again.one.deck.size == 3 && again.one.shares == [(0,4)]
#guard (((state (side [1] [0,0,0,0])).hurt {rules with penalty := 0} true 1).2).one.clock.size == 1
-- Without any card the side loses.
#guard ((state (side [] [])).draw rules true 1).one.dead rules
#guard ((state (side [0,0] [] [1,2,3])).act rules true none (.heal 2)).one.clock == #[1]
#guard ((state (side [0,1] [3,3,0,1,1])).act rules true none (.recycle 1)).one.deck.size == 5
#guard ((state (side [0,0,2] [])).act rules true none (.search 2)).one.hand == #[2]

/-! ## Legal plays -/
def open_ (clock levels : List Nat) (stock : Nat) : Open := ((side [] [] clock levels).shown |> fun o => {o with stock})
#guard blocked rules (open_ [] [] 0) 0 == .none
#guard blocked rules (open_ [] [] 0) 1 == .level
#guard blocked rules (open_ [1] [1,1] 5) 2 == .color
#guard blocked rules (open_ [2] [1,1] 0) 2 == .stock
#guard blocked rules (open_ [2] [1,1] 1) 2 == .none
#guard colorOk rules #[] [] 0 && !colorOk rules #[] [] 3 && colorOk rules #[0] [] 3

/-! ## Open cards and steady attacks -/

/-- A side that knows its deck: the climax cards and all cards of the last new deck without the open ones. -/
def known (deck used : List Nat) : Side := {side deck used with dealt := (deck.countP (· = 3),deck.length)}
-- A card that everybody sees leaves the count. A drawn card stays in it, because nobody has seen it.
#guard ((state (known [0,0,3,1] [])).hurt rules true 1).2.one.dealt == (1,3)
#guard ((state (known [0,0,1,3] [])).hurt rules true 1).2.one.dealt == (0,3)
#guard ((state (known [0,0,1,3] [])).draw rules true 1).one.dealt == (1,4)
-- A new deck starts a new count.
#guard ((state (known [1] [0,3,0,3])).draw rules true 1).one.dealt.1 == 2
#guard ((state (known [0,1] [3,3,0,1,1])).act rules true none (.recycle 1)).one.dealt == (2,5)
-- A steady attack has half the points, rounded down. The climax cards count as points and stop nothing.
#guard [2,3,4,5].map half == [1,1,2,2]
#guard let (n,t) := (state (side [0,0,3,1,2] [])).hurt rules true 3 true; n == 3 && t.one.clock == #[2,1,3]
#guard let (n,t) := (state (side [0,0,3,1,2] [])).hurt rules true 3; n == 0 && t.one.clock == #[]

def steadyRules : Rules := {rules with steady := true}
/-- The choice of a player with these odds, for an attack on a deck with `climax` of `cards` cards left. The whole deck has eight climax cards. -/
def steady? (p : Pilot) (climax cards soul : Nat) (r : Rules := steadyRules) : Bool :=
  chooseSteady r p 8 (view (side [] []) {side (List.replicate cards 0) [] with dealt := (climax,cards)}) soul
-- Against a full deck three points take the risk. Against many climax cards the steady attack is better, and without a climax card it never is.
#guard !steady? {} 8 50 3 && steady? {} 8 20 3 && !steady? {} 0 20 5
-- A player who trusts the full deck makes the same choice each time, and a blind player always wants the greatest number.
#guard !steady? {odds := .usual} 8 20 3 && !steady? {odds := .blind} 8 20 3
#guard steady? {steady := some true} 0 20 2 && !steady? {steady := some false} 8 20 3
-- One point has no half, and without the rule there is no choice.
#guard !steady? {steady := some true} 8 20 1 && !steady? {steady := some true} 8 20 3 rules

/-! ## Battles -/
def games : List Record := many rules deck deck ({},{}) 200
-- The seeds decide everything, and `first` moves them.
def key (l : List Record) : List (Option Bool × Nat × List Int) := l.map fun x => (x.won,x.turns,x.course.lead)
#guard key (many rules deck deck ({},{}) 5 7) == key ((games.drop 7).take 5)
#guard games.all fun x => x.won.isSome && x.damage.1 ≤ 4*7+7
#guard games.all fun x => (x.hands.1).length == 5
#guard Forecast.fits (forecasts games)
-- An attack counts in full or not at all.
#guard games.all fun x => x.blows.all fun b => b.done = 0 || b.done = b.soul
-- The state before an attack never has more cards than the deck of the design.
#guard games.all fun x => x.blows.all fun b => b.state.size ≤ 50 && b.state.cancels ≤ 8
-- The first player has one attack in the first turn.
#guard games.all fun x => (x.blows.countP (·.turn = 0)) ≤ 1
#guard rate (many rules deck deck ({},{slip := 90,swap := false}) 200) > 6/10
#guard (many {rules with turns := 2} deck deck ({},{}) 5).all (·.won.isNone)

/-- Battles with steady attacks, and battles in which climax cards weaken the attack of their own player. -/
def calm : List Record := many steadyRules deck deck ({},{}) 200
#guard calm.all fun x => x.blows.all fun b => if b.sure then b.done = b.soul && b.chance == 1 else b.done = 0 || b.done = b.soul
#guard calm.any (fun x => 0 < x.steady.1.1) && calm.all fun x => x.steady.1.1 ≤ x.steady.1.2 && x.blows.countP (fun b => b.first && b.sure) = x.steady.1.1
#guard games.all fun x => x.steady == ((0,0),(0,0))
#guard Forecast.fits (forecasts calm)
-- No fixed choice is good everywhere: full attacks fail against many climax cards, and steady attacks fail against few.
def dense : Deck := [(0,14),(1,14),(2,6),(3,16)]
#guard rate (many {steadyRules with climaxes := 16} dense dense ({},{steady := some false}) 400) > 6/10
#guard rate (many steadyRules deck deck ({},{steady := some true}) 400) > 6/10
def heavy : Rules := {rules with cards := cards.map fun c => if c.kind = .climax then {c with trigger := [.drag,.drag,.drag]} else c}
-- With this trigger some attacks lose all their points.
#guard (many heavy deck deck ({},{}) 20).any fun x => x.blows.any (·.soul = 0)
#guard games.all fun x => x.blows.all (0 < ·.soul)

example (a b : Side) (mine theirs hand : Array Nat) (stock : List Nat) (h1 : mine.size = a.deck.size) (h2 : theirs.size = b.deck.size) (h3 : hand.size = b.hand.size) (h4 : stock.length = b.stock.length) :
    view {a with deck := mine} {b with deck := theirs,hand,stock} = view a b := view_hidden a b mine theirs hand stock h1 h2 h3 h4

end ClockDuelTest
