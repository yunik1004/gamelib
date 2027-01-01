import Gamelib.Simulation.CardDuel.Review

/-! Tables of duels, short facts about one duel, the worth of cards, the search for a deck, wins in one turn, texts, lessons, broken tables and turns without an end. -/
namespace GamelibTest.CardDuelField
open Gamelib Gamelib.CardDuel Lab

def cards : Array Card := #[
  {name := "Pawn",kind := .unit,cost := 1,attack := 1,health := 2},{name := "Knight",kind := .unit,cost := 2,attack := 2,health := 3},
  {name := "Ogre",kind := .unit,cost := 4,attack := 4,health := 5},{name := "Bolt",kind := .spell,cost := 1,abilities := [Ability.onPlay [.hurt 3] .any]},
  {name := "Titan",kind := .unit,cost := 1,attack := 9,health := 9},{name := "Dust",kind := .unit,cost := 6,attack := 0,health := 1},
  {name := "Blast",kind := .spell,cost := 2,abilities := [Ability.onPlay [.burn 10]]}]
def r : Rules := {cards,life := 20,hand := 3,second := 4,firstDraw := true}
def copies (l : List (Nat × Nat)) : List Nat := l.flatMap fun (c,n) => List.replicate n c
def fair : Entry := ⟨{name := "fair",cards := copies [(0,3),(1,3),(2,3),(3,3)]},{}⟩
def weak : Entry := ⟨{name := "weak",cards := copies [(0,3),(1,3),(5,3),(3,3)]},{}⟩

/-! Rates -/
def yes : Report := {won := some true,began := true,log := []}
#guard rate ([] : List Report) == 1/2 && rate [yes] == 1 && rate [yes,{yes with won := none}] == 3/4 && rate [{yes with won := some false}] == 0
#guard openers [yes,{yes with began := false}] == 1/2 && openers [{yes with won := some false,began := false}] == 1
-- Each entry begins once on each seed, so an entry against itself wins exactly half.
#guard rate (versus r fair fair 40 7) == 1/2 && ((versus r fair weak 10).countP (·.began)) == 5
def t : Table := table r [fair,weak] 60 100
#guard t.rate 0 0 == 1/2 && t.rate 0 1 + t.rate 1 0 == 1 && 1/2 < t.rate 0 1 && t.mean 0 == t.rate 0 1 && look t.rates 0 1 == t.rate 0 1 && look t.rates 7 7 == 1/2
#guard t.of_ 0 == t.reports && rate (t.of_ 1) == t.rate 1 0 && (table r [fair] 10).reports == []
-- A weak card in place of a good one loses duels on ten of ten seed sets.
#guard (List.range 10).all fun s => against r weak [fair] 60 (1000*s) < 1/2

/-! One duel in short. The side `false` begins, and `lead` is positive for this side. -/
def turn (side : Side) (lead : Int) (moves chances : Nat := 1) : Turn := {side,moves,chances,life := (1,1),lead}
def back : Report := {won := some true,began := true,log := [turn false 3,turn true (-9) 4,turn false (-6) 2,turn true (-2) 0 0,turn false 5]}
#guard back.turns == 5 && back.longest == 4 && back.moves == 8 && back.seconds 2 10 == 66
#guard back.side? == some false && back.comeback 6 && !back.comeback 7 && back.by 5 && !back.by 4 && !{back with won := none}.by 9
#guard !back.settled 1 && back.settled 5 && !back.settled 4
#guard back.nongame 2 5 && !back.nongame 2 4 && back.heard && back.heard true && !{back with won := some false}.heard && {back with won := some false}.heard true
#guard share [back,{back with won := none}] (·.comeback 6) == 1/2 && share ([] : List Report) (·.by 9) == 0

/-! Cards -/
-- Dust in place of any card costs duels. An Ogre in place of the dust of the weak deck gains duels, so the worth of the dust is negative.
#guard (cardWorth r fair [fair] (fun _ => 5) 100).all fun (_,x) => 1/20 < x
#guard ((cardWorth r weak [fair] (fun _ => 2) 100).lookup 5).any (· < -1/4)
#guard let l := drawnWorth (versus r {fair with deck := {fair.deck with cards := copies [(0,4),(1,4),(3,3),(4,1)]}} fair 400) [0,1,3,4]; ((l.lookup 4).getD 0) == (l.map (·.2)).foldl max 0 && (l.map (·.2)).sum == 0
#guard cards[1]!.points {effect := fun _ _ => 0} [] == 5 && cards[3]!.points {effect := fun e _ => if e == .hurt 3 then 3 else 0} ["guard"] == 4
#guard (weak.swap 5 2).deck.cards.count 2 == 3 && (weak.swap 5 2).deck.cards.count 5 == 0

/-! Lists and searches -/
#guard fair.deck.issues r 12 == [] && (fair.deck.issues r 13).length == 1 && (fair.deck.issues r 12 [(2,2)]).length == 1
#guard ({name := "x",cards := [0,99]} : Deck).issues r 2 != [] && ({name := "x",cards := [0],vault := [1]} : Deck).issues r 1 != []
-- The search finds a card that is far too strong, on ten of ten seed sets. It never breaks the number of copies.
#guard (List.range 10).all fun s =>
  let e := improve r fair [fair] (List.range 7) 4 12 20 (5000*s)
  e.deck.issues r 12 == [] && (e.deck.cards.contains 4 || e.deck.cards.contains 6) && 6/10 < against r e [fair] 100 (900000+s)
#guard (improve r fair [fair] [4,6] 3 8 10 0 [(4,0),(6,0)]).deck == fair.deck
-- `refit` touches each card once. It finds the strong card on ten of ten seed sets, keeps the size and the copies, and obeys a limit list.
#guard (List.range 10).all fun s => let e := refit r fair [fair] (List.range 7) [0,1] 10 (7000*s); e.deck.issues r 12 == [] && (e.deck.cards.contains 4 || e.deck.cards.contains 6)
#guard refit r fair [fair] [4] [0,1] 10 0 [(4,0)] == fair && refit r fair [fair] [5] [2] 20 == fair && refit r fair [fair] [4] [] 10 == fair
#guard let (e,g) := slotIn r fair [fair] 4 2 [0,1] 20; e.deck.cards.count 4 == 2 && e.deck.cards.length == 12 && 1/10 < g
#guard let (_,g) := slotIn r fair [fair] 5 3 [2] 40; g < 0
-- A card that the deck lacks cannot leave it, so the list stays.
#guard (slotIn r fair [fair] 4 2 [5] 10) == (fair,0)
#guard knockouts r [6,6,6] [] 3 10 == [[6,6]] && knockouts r [6,6] [] 2 3 == [] && knockouts {r with life := 10} [6,3] [] 2 10 == [[6]]

/-! The order of a deck list -/
-- A search costs nothing here, and it can bring a Titan or dust.
def finders : Rules := {r with cards := cards.push {name := "Finder",kind := .spell,abilities := [Ability.onPlay [.take] (.card .deck {kind := some .unit})]}}
def hunter : Entry := ⟨{name := "hunter",cards := copies [(4,2),(1,4),(0,3),(5,4),(7,5)]},{}⟩
/-- This player takes what stands first in the list of its deck. -/
def firstCard (r : Rules) (_ : Style) (d : CardDuel) : Move :=
  let place (m : Move) : Nat := match m with
    | .play 7 (.card c _) _ => 100+(d.seat d.turnOf).deck.idxOf c | .play c .. => 200+c | .attack .. => 300 | .pass => 1000 | _ => 500
  (legal r d).foldl (fun a b => if place b < place a then b else a) .pass
def firstDuel (r : Rules) (x y : Entry) (dice : Dice) : CardDuel := Id.run do
  let mut d := start r x.deck y.deck (fun _ => true) (fun _ => true) dice
  for _ in [0:2000] do
    if d.over then break
    d := d.step r (firstCard r {} d)
  return d
#guard (hunter.deck.reorder 0) == hunter.deck && (hunter.deck.reorder 1).cards == hunter.deck.cards.reverse &&
  (List.range 6).all fun k => (hunter.deck.reorder k).cards.mergeSort == hunter.deck.cards.mergeSort && (k < 2 || (hunter.deck.reorder k).cards != hunter.deck.cards)
-- The computer player makes the same moves if all lists are turned around. A player who takes the first card does not, in 3 of 12 duels or more.
#guard (List.range 12).all fun k => (torn finders hunter fair (Dice.ofSeed k)).isEmpty
#guard 3 ≤ (List.range 12).countP fun k => !(torn finders hunter fair (Dice.ofSeed k) firstCard).isEmpty
-- The results say the same. The test finds the wrong player on ten of ten seed sets, and it accepts the right one there.
#guard (List.range 10).all fun s => let of_ (f : Rules → Entry → Entry → Dice → CardDuel) := orderFaults (orderRates finders hunter [fair] [0,1,2] 200 (100000*s) f)
  of_ play == [] && (of_ firstDuel).any (·.1 = 1)
-- Single duels of a long trial: each seed gives one duel, and every second one begins with the entry itself.
#guard (List.range 40).all fun k =>
  let d := if k%2 = 0 then play r fair weak (.ofSeed k) else play r weak fair (.ofSeed k)
  wonAt r fair [weak] k == match d.result with | some (.won s) => (s = 0) = (k%2 = 0) | _ => k%2 = 0
#guard wonAt {r with turns := 1} fair [weak] 0 && !wonAt {r with turns := 1} fair [weak] 1
-- The best card comes from the search, wherever it stands.
#guard (List.range 4).all fun k => let d : CardDuel := {turn := 3,a := {life := 20,mana := 1,most := 1,hand := [7],deck := (hunter.deck.reorder k).cards},b := {life := 20,deck := [0]}}
  firstMove finders {} d == .play 7 (.card 4)
#guard orderFaults [(0,50,100),(1,52,100)] == [] && orderFaults [(0,50,100),(1,90,100)] == [(0,1/2,9/10),(1,9/10,1/2)] && orderFaults [(0,50,100)] == []
#guard let g : Design := .of finders [hunter,fair] (runs := 200); g.orderless && !g.listReader.orderless && g.ordered == []

/-! A whole game as one value -/
def g : Design := .of r [fair,weak] [weak,weak] #[cards[4]!,cards[5]!] (seed := 100) (runs := 60)
#guard g.reports == t.reports && g.rates == t.rates && g.who == [0,1] && g.others 0 == [weak] && g.n 500 == 60
-- A change plays the duels again, and the same seeds give the same duels.
#guard (g.change ({· with decks := [fair,fair]})).reports != g.reports && (g.again 100 60).reports == g.reports && (g.again 7 10).reports.length == 10
#guard g.unused == [4,6] && g.everywhere == [0,1,3] && Design.pool r 0 == List.range 7
-- The first new card is a Titan and the second one is dust. Equal decks leave room for both answers.
#guard let l := (g.change ({· with decks := [fair,fair]})).creep 2 2; 2/5 < l.getD 0 0 && l.getD 1 1 < -1/5
#guard g.ladders.get.all (·.complete) && g.poor == g.ladders.get.map fun x => (x.results.getD 1 []).getD 0 0
-- A careful player with the weak deck passes no careless player if no move is random, because then both play alike.
#guard (g.change ({· with slip := 0})).slips == [1/2,1/2] && g.slips.all (· < 1/2)
#guard (g.change ({· with slip := 0})).ladders.get.all fun x => x.results.getD 0 [] == x.results.getD 1 []

/-! A choice of an amount in a deck -/
#guard Design.points [yes,{yes with won := some false},yes,{yes with won := none}] == [1/2,3/4] && Design.points [yes] == []
/-- `n` Titans in place of the first cards. -/
def titans (e : Entry) (n : Int) : Entry := {e with deck := {e.deck with cards := List.replicate n.toNat 4 ++ e.deck.cards.drop n.toNat}}
-- A stronger card is best at the greatest amount. The mean of a dial is the rate of the same duels.
#guard let l := g.dials 1 [0,2,4] titans; l.length == 1 && (l.map (·.mean 0)) == [against r weak [fair] 60 100] && (Dial.mix l).verdict (1/50) 2 == .most
-- An amount that changes nothing gives equal results on equal seeds.
#guard (Dial.mix (g.dials 0 [0,1,2] fun e _ => e)).verdict (1/50) == .flat

def clumsy (e : Entry) (n : Int) : Entry := {e with style := {e.style with slip := 20*n.toNat}}
-- The duels of the deck itself come from the table, and the other amounts are played. Fewer duels for one amount give more noise.
#guard let d := g.dialBeside 0 0 [0,2,4] clumsy; d.mean 0 == g.duels.get.mean 0 && d.verdict (1/50) 2 == .least && d.spread 0 2 < (g.dialBeside 0 0 [0,2,4] clumsy fun a => if a = 4 then 10 else 60).spread 0 2
-- The mean of all decks in the table is one half without noise. A habit that costs duels falls below it.
#guard (g.who.map g.duels.get.mean).sum/2 == 1/2 && (let d := g.dialField 0 [0,2,4] clumsy; d.mean 0 == 1/2 && d.spread 0 0 == 0 && d.beats 0 2 0 2)
#guard g.gainOf r 1 weak 60 == 0 && 1/5 < g.gainOf r 1 (titans weak 4) 60 && g.gainOf r 0 weak 60 < -1/20

/-! The review of a whole game: each check passes for a good game or a wide limit, and fails for a fault or a narrow limit -/
def clans : Rules := {r with cards := #[{cards[0]! with clan := 1},{cards[1]! with clan := 2},cards[2]!]}
def list (cards : List Nat) (vault : List Nat := []) : Deck := {name := "x",cards,vault}
#guard (list [2,0,0]).clans clans == [1] && (list [2]).clans clans == [] && (list [0] [1]).clans clans == [1,2] && (list [0,99]).clans clans == [1]
#guard (list [0,2]).legal clans 2 && !(list [0,2]).legal clans 3 && !(list [0,1]).legal clans 2 && !(list [0,2] [2]).legal clans 2
#guard g.legal 12 && !g.legal 11 && !(g.change ({· with starters := [⟨list [0],{}⟩]})).legal 12
#guard g.limited && !(g.change ({· with rules := {r with cards := cards.push {name := "Well",kind := .spell,abilities := [{Ability.onPlay [.draw 1] with source := .hand}]}}})).limited
#guard g.clear && !(g.change ({· with rules := {r with cards := #[{name := "a",kind := .spell,abilities := [Ability.onPlay [.take] (.card .deck {clan := 1})]},{name := "b",kind := .spell,abilities := [Ability.onPlay [.take] (.card .deck {clan := 2})]}]}})).clear
#guard g.gentle [[0],[1]] 0 && g.gentle [[3]] 1 && !g.gentle [[3]] 0
#guard g.calm 99 && !g.calm 0 && g.seconds.length == g.reports.length && (g.seconds.zip g.waits).all fun (all,wait) => wait ≤ all
#guard g.fairStart ⟨0,1⟩ && !g.fairStart ⟨0,1/10⟩ && !(g.again 100 1).fairStart ⟨45/100,55/100⟩
#guard g.fairPairs ⟨0,1⟩ && !g.fairPairs ⟨49/100,51/100⟩ && g.fairDecks ⟨0,1⟩ && !g.fairDecks ⟨49/100,51/100⟩
#guard g.skillFirst 0 && !g.skillFirst 2 && (g.firstDuels 10).length == (table r (g.starters.map g.careless) 10 100).reports.length
#guard g.results == [("first",openers g.reports),("fair",g.duels.get.mean 0),("weak",g.duels.get.mean 1)]
-- The faulty design plays with the seeds and the number of duels of its row.
#guard Design.fails [⟨"a",(fun d => d.seed == 5 && d.runs == 3),g,3⟩,⟨"b",(·.legal 11),g,1⟩] 5 == [("a",true),("b",false)]

/-! Texts -/
#guard cards[3]!.text r {mana := "coal"} == ["3 damage to an enemy unit or the enemy."]
#guard cards[0]!.text r == [] && cards[0]!.words r == 0 && 0 < cards[3]!.words r && cards[3]!.lines r 1000 == 1 && cards[3]!.lines r 8 > 1
-- Clans without a name give equal words to cards that search different clans.
def seek (clan : Nat) (name : String) : Card := {name,kind := .spell,abilities := [Ability.onPlay [.take] (.card .deck {clan})]}
#guard ({r with cards := #[seek 1 "a",seek 2 "b"]} : Rules).unclear {clans := [(1,"Red"),(2,"Blue")]} == []
#guard ({r with cards := #[seek 1 "a",seek 2 "b"]} : Rules).unclear {clans := [(1,"Red"),(2,"Red")]} == [("a","b")]
#guard ({either := [0,3]} : Filter).text r {} == "Pawn or Bolt"
#guard newIdeas r [[0,1],[3],[3,6]] == [[],[.effect "damage"],[]]

/-! Broken tables -/
def fault (c : Card) : Bool := ({r with cards := cards.push c} : Rules).issues != []
#guard r.issues == []
#guard [{name := "a",kind := .unit,health := 0},{name := "b",kind := .spell},{name := "c",kind := .trap},{name := "d",kind := .unit,cost := 11},{name := "e",kind := .unit,plain := false},
  {name := "f",kind := .spell,abilities := [Ability.onPlay [.hurt 1]]},{name := "g",kind := .spell,abilities := [Ability.onPlay [.draw 1] .cover]},{name := "h",kind := .spell,abilities := [Ability.onPlay [.take] (.unit .own)]},
  {name := "i",kind := .spell,abilities := [Ability.onPlay [.make 3]]},{name := "Pawn",kind := .unit},{name := "j",kind := .spell,abilities := [Ability.onPlay []]}].all fault
#guard !fault {name := "k",kind := .spell,abilities := [Ability.onPlay [.make 0]]} && ({r with gift := [9]} : Rules).issues != []

/-! Turns without an end -/
#guard (r.turnLimit? [0,1,2,3]).isSome && r.loops [0,1,2,3] == []
def well : Card := {name := "Well",kind := .spell,cost := 1,abilities := [Ability.onPlay [.draw 1,.mana 1]]}
def spring : Card := {name := "Spring",kind := .unit,abilities := [{moment := .act,does := [.draw 1]}]}
-- A spell that pays for itself and draws another one has no limit in the model. One use in each turn repairs it.
#guard let r := {r with cards := cards.push well}; r.turnLimit? [7] == none && r.loops [7] == ["Well"]
#guard let r := {r with cards := cards.push {well with abilities := [{Ability.onPlay [.draw 1,.mana 1] with once := true}]}}; (r.turnLimit? [7]).isSome && r.loops [7] == []
#guard let r := {r with cards := cards.push spring}; r.turnLimit? [7] == none && r.loops [7] != []
-- Each simulated turn stays below the limit of the model.
#guard (r.turnLimit? (List.range 7)).any fun n => t.reports.all (·.longest ≤ n)

end GamelibTest.CardDuelField
