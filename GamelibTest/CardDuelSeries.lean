import Gamelib.Simulation.CardDuel.Series

/-! Matches of more than one duel: who begins the next duel, when a match ends, changes from a side deck, broken kits and the search for a plan. -/
namespace GamelibTest.CardDuelSeries
open Gamelib Gamelib.CardDuel Lab

def text (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}
def cards : Array Card := #[
  {name := "Pawn",kind := .unit,cost := 1,attack := 1,health := 2},{name := "Knight",kind := .unit,cost := 2,attack := 2,health := 3},{name := "Ogre",kind := .unit,cost := 4,attack := 4,health := 5},
  {name := "Bolt",kind := .spell,cost := 1,abilities := [text [.hurt 3] .any]},{name := "Dust",kind := .unit,cost := 6,attack := 0,health := 1},{name := "Sweep",kind := .spell,cost := 3,abilities := [text [.hurtAll .foe 3]]},
  {name := "Idol",kind := .unit,vault := true,attack := 1,copies := 1},{name := "Totem",kind := .unit,vault := true,attack := 2,copies := 1}]
def r : Rules := {cards,life := 20,firstDraw := true}
def copies (l : List (Nat × Nat)) : List Nat := l.flatMap fun (c,n) => List.replicate n c
def fair : Entry := ⟨{name := "fair",cards := copies [(0,3),(1,3),(2,3),(3,3)]},{}⟩
def small : Entry := ⟨{name := "small",cards := copies [(0,3),(1,3),(3,3),(4,3)],vault := [6]},{}⟩
def plan : Siding := {versus := "fair",out := [4,4,4],into := [2,2,2]}
def kit : Kit := {entry := small,side := [2,2,2,5,5,7],plans := [plan]}
def plain : Kit := {entry := fair}

/-! ## Changes between the duels -/

#guard kit.issues r 12 == [] && (plan.use r small).deck.cards.count 2 == 3 && (plan.use r small).deck.cards.count 4 == 0 && (kit.before r "fair" true).deck.cards.length == 12
#guard kit.before r "other" true == small && let k := {kit with plans := [{plan with begins := some false}]}; k.before r "fair" true == small && k.before r "fair" false != small
-- A card of the vault changes places with a card of the vault.
#guard let e := ({versus := "fair",out := [6],into := [7]} : Siding).use r small; e.deck.vault == [7] && e.deck.cards == small.deck.cards
def broken (f : Kit → Kit) : Bool := (f kit).issues r 12 != []
#guard broken ({· with side := [0]}) && broken ({· with plans := [{plan with out := [5,4,4]}]}) && broken ({· with plans := [{plan with into := [3,2,2]}]}) && broken ({· with plans := [{plan with out := [4]}]}) &&
  broken ({· with plans := [{versus := "fair",out := [4],into := [7]}]}) && (kit.issues r 12 5) != []

/-! ## The course of a match -/

def series : List (Series Report) := versusSeries r kit plain 60
def points (x : Series Report) : Nat × Nat := (x.games.countP (·.won == some true),x.games.countP (·.won == some false))
-- A match ends with the second won duel, and not before it.
#guard series.all fun x => (x.won == some true) == ((points x).1 == 2) && (x.won == some false) == ((points x).2 == 2) && 2 ≤ x.games.length && x.games.length ≤ 3
#guard (series.map (·.began)).countP id == 30 && (series.zipIdx.all fun (x,k) => (x.games.head?).any (·.began == (k % 2 == 0)))
-- The loser begins the next duel, or lets the other player begin.
def pairs (x : Series Report) : List (Report × Report) := x.games.zip x.games.tail
#guard series.all fun x => (pairs x).all fun (a,b) => a.won.all fun w => b.began == !w
#guard (versusSeries r {kit with first := false} {plain with first := false} 20).all fun x => (pairs x).all fun (a,b) => a.won.all fun w => b.began == w
-- One duel is a match too, and the leads count won duels.
#guard (versusSeries r kit plain 10 1).all fun x => x.games.length == 1 && x.won == (x.games.head?).bind (·.won)
#guard series.all fun x => ((Match.course x).lead.getLast?).any fun n => n == ((points x).1 : Int) - (points x).2

/-! ## The worth of a side deck -/

-- With the plan the weak deck wins more matches. The stronger player wins more often in a match than in one duel.
#guard rate (versusSeries r {kit with plans := []} plain 300) + 1/20 < rate (versusSeries r kit plain 300)
def mild : Entry := ⟨{name := "mild",cards := copies [(0,3),(1,3),(2,2),(3,3),(4,1)]},{}⟩
#guard rate (versusSeries r {entry := mild} plain 1000) + 1/50 < rate (versus r mild fair 1000)
-- The search finds the heavy unit in place of the dust, and never more cards than the deck holds.
#guard let (x,g) := kit.plan r fair [4,0] 60; x.out.count 4 == 3 && x.into.count 2 == 3 && 1/20 < g && ({kit with plans := [x]} : Kit).issues r 12 == []
#guard let (x,g) := ({kit with side := []} : Kit).plan r fair [4,0] 20; x.out == [] && g == 0

end GamelibTest.CardDuelSeries
