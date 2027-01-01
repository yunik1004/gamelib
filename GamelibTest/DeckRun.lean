import Gamelib.Simulation.DeckRun

/-! Offers, shops, events, routes and the end of a run. -/
namespace GamelibTest.DeckRun
open Gamelib DeckRun

def rules : CardFight.Rules := {
  cards := #[{name := "Cut",cost := 1,effects := [.hit 6],rank := 9,up := some 1},{name := "Cut+",cost := 1,effects := [.hit 9],rank := 9},
    {name := "Wall",cost := 1,effects := [.block 5],rank := 0},{name := "Axe",cost := 1,effects := [.hit 12],rank := 1}]
  kinds := #[{name := "Rat",low := 8,high := 9,moves := #[{damage := 4}]},{name := "King",low := 40,high := 40,moves := #[{damage := 8}]}]
  relics := #[{name := "Bread",mend := 4},{name := "Purse",gold := 50}]}
def tower : Climb.Spec Room := {floors := 5,width := 3,paths := 3,top := .boss,base := .fight,rooms := [(.fight,3),(.shop,1),(.rest,1)],fixed := [(0,.fight)]}
def t : DeckRun := {
  rules,map := tower,deck := [0,0,0,0,0,2,2,2],health := 40,gold := 100,fights := [(0,[[0]]),(2,[[0,0]])],elites := [(0,[[0,0]])],bosses := [[1]]
  ranks := [3,1],prices := [40,80],relicPrice := 60,shopRelics := 1,fightGold := (10,10)
  events := [{name := "Well",deals := [{text := "Pay",gold := -50,relics := 1},{text := "Jump",health := -5,improve := 1},{text := "Leave"}]}]}
def p : Player := {cards := [(3,50),(2,30),(0,-5),(1,45)],relics := [(0,9),(1,5)]}
def s : State := {health := 40,most := 40,gold := 100,deck := t.deck}
#guard t.issues == []

/-! Offers hold different cards of the ranks with a weight. Rank 9 has none. -/
#guard (List.range 50).all fun k => let l := (t.offer 2 (.ofSeed k)).1; l.length == 2 && l.contains 2 && l.contains 3
#guard (t.offer 5 (.ofSeed 1)).1.length == 2 && (({t with ranks := []} : DeckRun).offer 3 (.ofSeed 1)).1 == [] && (t.offer 0 (.ofSeed 1)).1 == []
#guard let n := (List.range 400).countP fun k => (t.offer 1 (.ofSeed k)).1 == [3]; 70 < n && n < 130
#guard (t.newRelics {s with relics := [0]} 5 (.ofSeed 1)).1 == [1] && (t.newRelics {s with relics := [0,1]} 1 (.ofSeed 1)).1 == []

/-! Cards. A player skips a card below the need, and more copies lower its rating. -/
#guard (pickCard t p s [2,3] (.ofSeed 0)).1.deck.head? == some 3 && (pickCard t {p with least := 60} s [2,3] (.ofSeed 0)).1.deck == s.deck
#guard p.rate [3,3] 3 == 20 && p.need t (s.deck ++ [3,3]) == 22
#guard (removeCard p s (.ofSeed 0)).1.deck == [0,0,0,0,2,2,2] && (removeCard p {s with deck := [0]} (.ofSeed 0)).1.deck == [0]
#guard (improveCard t p s (.ofSeed 0)).1.deck.count 1 == 1 && (improveCard t p {s with deck := [2]} (.ofSeed 0)).1.deck == [2]

/-! The worth of an improvement: the difference of the ratings, by the draws in this deck for each draw in the first one. -/
#guard t.drawn p false 8 == 25/8 && t.drawn p true 8 == 1 && t.drawn p true 50 == 1/2
#guard t.gain p s.deck 0 1 == 50 && t.gain p (s.deck ++ s.deck) 0 1 == 25 && t.gains p [0,2,0] 3 == 2*133 && t.gains p [2,3] 2 == 0
-- A player without a rating for the improved card sees no gain and no loss.
#guard t.gain {p with cards := [(0,30)]} s.deck 0 1 == 0 && t.gain {p with cards := [(1,30)]} s.deck 0 1 == 30
-- A card that acts once in a fight loses nothing in a deck of twice the size.
def early : DeckRun := {t with rules := {rules with cards := rules.cards.map fun c => {c with once := c.name == "Cut"}}}
#guard early.gain p (s.deck ++ s.deck) 0 1 == 50
/-- The score before: each improvement had the same fixed worth. -/
def oldScore (p : Player) (s : State) (d : Deal) : Int := ({d with improve := 0} : Deal).score t p s + 50*(d.improve : Int)
def jump : Deal := {text := "Jump",health := -5,improve := 1}
def leave : Deal := {text := "Leave"}
def smith : Deal := {text := "Smith",gold := -60,improve := 1}
-- Without a card that can improve, the old score pays health for nothing. In a small deck it misses a great gain.
#guard let s := {s with deck := [2,2,3]}; oldScore p s leave < oldScore p s jump && jump.score t p s < leave.score t p s
#guard let s := {s with deck := [0,2,2]}; oldScore p s smith < oldScore p s leave && leave.score t p s < smith.score t p s
-- Health above the greatest health is worth nothing.
def bath : Deal := {text := "Bathe",health := 10}
#guard bath.score t p s == 0 && bath.score t p {s with health := 36} == 16 && bath.score t p {s with health := 20} == 40 && ({bath with most := 3} : Deal).score t p s == 24
-- The greatest gain counts, not the best card.
def two : DeckRun := {t with rules := {rules with cards := #[{name := "A",cost := 1,effects := [.hit 9],up := some 1},{name := "A+",cost := 1,effects := [.hit 10]},
  {name := "B",cost := 1,effects := [.hit 4],up := some 3},{name := "B+",cost := 1,effects := [.hit 8]}]}}
#guard (improveCard two {cards := [(0,90),(1,95),(2,10),(3,40)]} {s with deck := [0,2]} (.ofSeed 0)).1.deck == [3,0]

/-! A shop: a relic for 60 leaves 40, which is enough for a wall and too little for a removal. Nobody pays more than the own gold. -/
#guard let g := (t.shop {p with copy := 0} s (.ofSeed 3)).1; g.relics.length == 1 && g.gold == 0 && g.spent == 100 && g.deck.count 2 == 4
#guard let g := (t.shop p {s with gold := 39} (.ofSeed 3)).1; g.spent == 0 && g.deck == s.deck
#guard let g := (t.shop p {s with gold := 75,relics := [0,1]} (.ofSeed 3)).1; g.removed == 1 && g.deck.count 0 == 4 && g.gold == 0
#guard (t.shop p {s with gold := 75,relics := [0,1],removed := 1} (.ofSeed 3)).1.removed == 1
-- The last card stays, so nobody pays for its removal.
#guard let one := {s with gold := 75,relics := [0,1],deck := [0]}; let g := ({t with shopCards := 0} : DeckRun).shop p one (.ofSeed 3) |>.1; g == one
#guard (List.range 40).all fun k => let g := (t.shop {p with blind := true} {s with gold := 300} (.ofSeed k)).1; g.gold + g.spent == 300

/-! Events. An answer that costs too much is no choice, and a wounded player does not jump. -/
#guard (t.event p s (.ofSeed 0)).1.relics.length == 1 && (t.event p {s with gold := 49} (.ofSeed 0)).1.health == 35
#guard (t.event p {s with gold := 0,health := 12} (.ofSeed 0)).1 == {s with gold := 0,health := 12}
#guard (({text := "Feast",health := 30,most := 5} : Deal).apply t p {s with health := 30} (.ofSeed 0)).1.health == 45
#guard (({text := "Trap",health := -50} : Deal).apply t p s (.ofSeed 0)).1.health == 0
-- Gold and health from relics after a fight.
#guard let g := (t.reward p {s with health := 30,relics := [0,1]} false (.ofSeed 0)).1; g.gold == 115 && g.health == 34

/-! Runs -/
def map : Climb Room := (tower.draw (.ofSeed 1)).1
def result := t.play p map (.ofSeed 5)
#guard result == t.play p map (.ofSeed 5) && result.visits.length ≤ 5 && (result.visits.map (·.floor)) == List.range result.visits.length
#guard (List.range 40).all fun k => let r := t.run p (fun _ => true) (.ofSeed k); (r.won == r.fell.isNone) && (!r.won || (r.visits.getLast?).any (·.room == .boss))
-- An event can kill, and the run ends there.
#guard let r := ({t with events := [{name := "Pit",deals := [{text := "Fall",health := -99}]}]} : DeckRun).play p ⟨[#[⟨.event,[0]⟩],#[⟨.boss,[]⟩]]⟩ (.ofSeed 0)
  !r.won && r.fell == some 0
-- A dead end is no win. A map that the rules never give is a lost run without a visit.
#guard !(t.play p ⟨[#[⟨.rest,[]⟩],#[⟨.boss,[]⟩]]⟩ (.ofSeed 0)).won && !(t.play p ⟨[]⟩ (.ofSeed 0)).won
#guard let r := t.run p (fun _ => false) (.ofSeed 0); !r.won && r.visits == [] && r.fell == none
-- A fight without an end is a loss with its own mark.
#guard let r := ({t with rules := {rules with turns := 1}} : DeckRun).play p ⟨[#[⟨.boss,[]⟩]]⟩ (.ofSeed 0); r.stalled && !r.won
-- The taste of the player selects the room, and a wounded player can have another taste.
def fork : Climb Room := ⟨[#[⟨.rest,[0]⟩,⟨.shop,[0]⟩],#[⟨.boss,[]⟩]]⟩
def first (p : Player) (t : DeckRun := t) : Option Room := ((t.play p fork (.ofSeed 0)).visits.head?).map (·.room)
#guard first {p with taste := [(.shop,5)]} == some .shop && first {p with taste := [(.rest,5)]} == some .rest
#guard first {p with taste := [(.shop,5)],careful := [(.rest,5)],fear := 101} == some .rest && first {p with taste := [(.shop,5)],careful := [(.rest,5)],fear := 100} == some .shop
-- A gift can give a card before a floor.
#guard (t.play p ⟨[#[⟨.chest,[]⟩]]⟩ (.ofSeed 0) fun _ s => {s with deck := 3 :: s.deck}).state.deck.count 3 == 1

/-! Broken tables -/
#guard ({t with deck := [9],bosses := [],events := [{name := "Toll",deals := [{text := "Pay",gold := -5}]}],prices := [1]} : DeckRun).issues ==
  ["the deck names an unknown card","a boss has no enemy","no fight uses enemy 'King'","event 'Toll' has no free answer","a card rank has no price"]
#guard ({t with fights := [(2,[[0]]),(0,[[7]])],health := 0} : DeckRun).issues ==
  ["the player starts without health","a fight names an unknown enemy","the groups of the fight are not in the order of the floors"]
end GamelibTest.DeckRun
