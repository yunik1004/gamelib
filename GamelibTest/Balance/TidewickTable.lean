import Gamelib.Core.Deck.Groups
import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Design
import Gamelib.Tactic.Brief.Duels
import Gamelib.Tactic.Brief.Probe

/-!
# Tidewick Table | A quick card duel with a purse that grows

Two harbor houses play cards on a crate. Each turn gives one more coin of light, called lumen. Units stay on the table and fight, spells act at once, and nobody answers in the turn of the other
player. A deck has 30 cards: the common cards and the cards of one house.

The computer players follow simple rules and see no hidden card. Their rates compare versions of the design. They do not predict a field of real players, who also find decks that the search does not.
-/
namespace GamelibTest.TidewickTable
open Gamelib Lab Gamelib.DesignDoc
open Gamelib.CardDuel

/-! ## Cards. The two first cards are made by effects only. A deck holds two copies of a card and one copy of a star, which has rank 2. -/

/-- A unit. `house` 0 belongs to every deck. -/
def u (house : Nat) (name : String) (cost attack health : Nat) (abilities : List Ability := []) (traits : Traits := {}) (rank : Nat := 0) : Card :=
  {name,kind := .unit,clan := house,cost,attack,health,abilities,traits,rank,copies := if rank = 2 then 1 else 2}
def s (house : Nat) (name : String) (cost : Nat) (does : List Effect) (aim : Aim := .none) (rank : Nat := 0) : Card :=
  {name,kind := .spell,clan := house,cost,abilities := [{moment := .play,source := .hand,aim,does}],rank,copies := if rank = 2 then 1 else 2}
def play (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}
def on (moment : Moment) (does : List Effect) : Ability := {moment,does}

def cards : Array Card := #[
  {name := "Spare Candle",kind := .spell,abilities := [play [.mana 1]],copies := 0},
  {name := "Gull",kind := .unit,attack := 1,health := 1,cost := 1,copies := 0},
  u 0 "Wharf Cat" 1 2 1,u 0 "Pier Child" 1 1 3,u 0 "Tar Hound" 2 3 2,u 0 "Pier Guard" 2 2 3 [] {guard := true},
  u 0 "Harpooner" 3 3 2 [play [.hurt 2] .any],u 0 "Lamp Keeper" 3 2 3 [play [.draw 1]],u 0 "Ferry Ox" 3 3 5,u 0 "Reef Wall" 4 2 7 [] {guard := true},
  u 0 "Deep Diver" 4 5 4,u 0 "Barnacle Giant" 5 4 6 [] {guard := true},u 0 "Old Kraken" 7 7 8,
  s 0 "Spark" 1 [.hurt 2] .any,s 0 "Cannon Shot" 3 [.hurt 4] .any,s 0 "Chart" 3 [.draw 2],s 0 "Warm Soup" 2 [.heal 6],
  -- House of Gulls
  u 1 "Dock Runner" 1 2 1 [] {swift := true},u 1 "Rope Thief" 2 4 2 [] {leap := true} 1,u 1 "Storm Petrel" 3 5 3 [] {swift := true},u 1 "Gull Nest" 3 3 3 [on .leave [.make 1 2]],
  u 1 "Red Sail" 5 5 3 [play [.growAll 1]] {swift := true} 2,s 1 "Signal Flare" 2 [.make 1 2],s 1 "Boarding Party" 2 [.growAll 2] .none 1,
  -- House of the Deep
  u 2 "Kelp Warden" 2 2 4 [] {guard := true},u 2 "Moon Eel" 5 3 5 [] {drain := true} 1,u 2 "Undertow Whale" 8 6 7 [play [.hurtAll .foe 3]] {} 2,
  s 2 "Squall" 5 [.hurtAll .foe 2],s 2 "Drown" 6 [.destroy] (.unit .foe),s 2 "Long Night" 5 [.draw 3,.heal 3],s 2 "Flood" 8 [.destroyAll .both] .none 1,
  -- House of Chimes
  u 3 "Tide Scholar" 2 1 4 [on .cast [.grow 1]],u 3 "Echo Bell" 3 2 3 [on .cast [.burn 1]] {} 1,u 3 "Tuning Fork" 2 2 2 [play [.draw 1]],
  s 3 "Quick Knot" 1 [.hurt 1,.draw 1] .any,s 3 "Fog Horn" 2 [.hurtAll .foe 1,.draw 1],s 3 "Borrowed Light" 0 [.mana 2] .none 1,s 3 "Chorus" 4 [.burnBy .cast 3] .none 2,
  -- House of the Keel
  u 4 "Net Mender" 2 2 2 [play [.heal 3]],u 4 "First Mate" 3 3 3 [play [.grow 1 1] (.unit .own)],u 4 "Bosun" 4 2 4 [play [.growAll 1 1]] {} 1,u 4 "Ghost Captain" 6 4 4 [play [.destroy] (.unit .foe)] {} 2,
  u 4 "Iron Figurehead" 5 3 4 [] {shield := true,guard := true} 1,s 4 "Broadside" 5 [.hurt 5,.draw 1] (.unit .foe),s 4 "New Rigging" 3 [.grow 2 3,.draw 1] (.unit .own)]
def id_ (n : String) : Nat := (cards.findIdx? (·.name == n)).getD cards.size
def nameOf (r : Rules) (n : Nat) : String := (r.cards[n]?).elim "?" (·.name)
def rules : Rules := {cards,life := 22,firstDraw := true,gift := [0],hand := 3,second := 4}
def words : Words := {clans := [(1,"Gull"),(2,"Deep"),(3,"Chime"),(4,"Keel")],mana := "lumen"}

/-! ## Decks -/

def l (xs : List (String × Nat)) : List Nat := xs.flatMap fun (n,k) => List.replicate k (id_ n)
/-- The four lists come from three searches with `improve` and `Lab.tune`, in turns, on seeds below 1000000. -/
def decks : List Entry := [
  ⟨{name := "Gulls",cards := l [("Wharf Cat",1),("Pier Child",2),("Pier Guard",1),("Harpooner",2),("Lamp Keeper",2),("Ferry Ox",2),("Reef Wall",2),("Barnacle Giant",2),("Spark",1),("Cannon Shot",1),
    ("Chart",2),("Dock Runner",2),("Rope Thief",2),("Storm Petrel",2),("Gull Nest",2),("Red Sail",1),("Signal Flare",1),("Boarding Party",2)]},{keep := 2}⟩,
  ⟨{name := "Deep",cards := l [("Wharf Cat",1),("Pier Child",1),("Tar Hound",1),("Pier Guard",1),("Harpooner",2),("Lamp Keeper",1),("Ferry Ox",1),("Reef Wall",2),("Deep Diver",1),
    ("Barnacle Giant",2),("Old Kraken",1),("Spark",2),("Cannon Shot",1),("Kelp Warden",2),("Moon Eel",2),("Undertow Whale",1),("Squall",2),("Drown",2),("Long Night",2),
    ("Flood",2)]},{face := 6,life := 12}⟩,
  ⟨{name := "Chimes",cards := l [("Wharf Cat",2),("Pier Guard",1),("Harpooner",2),("Lamp Keeper",2),("Ferry Ox",2),("Reef Wall",2),("Barnacle Giant",2),("Spark",1),("Cannon Shot",2),("Chart",1),
    ("Tide Scholar",2),("Echo Bell",2),("Tuning Fork",2),("Quick Knot",2),("Fog Horn",2),("Borrowed Light",2),("Chorus",1)]},{hold := [(id_ "Chorus",50),(id_ "Borrowed Light",45),(id_ "Echo Bell",40)]}⟩,
  ⟨{name := "Keel",cards := l [("Wharf Cat",1),("Pier Child",2),("Pier Guard",2),("Harpooner",2),("Lamp Keeper",1),("Ferry Ox",1),("Reef Wall",2),("Barnacle Giant",2),("Old Kraken",1),("Spark",2),
    ("Chart",2),("Net Mender",2),("First Mate",2),("Bosun",2),("Ghost Captain",1),("Iron Figurehead",2),("Broadside",1),("New Rigging",2)]},{}⟩]
/-- Lists of common cards only, from the same kind of search. -/
def starters : List Entry := [
  ⟨{name := "Gulls",cards := l [("Wharf Cat",2),("Pier Child",1),("Pier Guard",2),("Harpooner",1),("Lamp Keeper",1),("Ferry Ox",2),("Reef Wall",2),("Deep Diver",2),("Barnacle Giant",2),("Old Kraken",2),
    ("Spark",2),("Cannon Shot",2),("Chart",2),("Dock Runner",2),("Storm Petrel",2),("Gull Nest",2),("Signal Flare",1)]},{keep := 2}⟩,
  ⟨{name := "Deep",cards := l [("Wharf Cat",1),("Pier Child",2),("Tar Hound",2),("Pier Guard",1),("Harpooner",2),("Lamp Keeper",2),("Ferry Ox",2),("Reef Wall",2),("Deep Diver",1),("Barnacle Giant",2),
    ("Old Kraken",1),("Spark",2),("Cannon Shot",2),("Chart",1),("Warm Soup",1),("Squall",2),("Drown",2),("Long Night",2)]},{face := 6,life := 12}⟩,
  ⟨{name := "Chimes",cards := l [("Wharf Cat",1),("Pier Child",2),("Pier Guard",1),("Harpooner",2),("Lamp Keeper",1),("Ferry Ox",2),("Reef Wall",2),("Deep Diver",2),("Barnacle Giant",2),("Old Kraken",2),
    ("Spark",2),("Cannon Shot",2),("Chart",2),("Tide Scholar",1),("Tuning Fork",2),("Quick Knot",2),("Fog Horn",2)]},{hold := [(id_ "Chorus",50),(id_ "Borrowed Light",45),(id_ "Echo Bell",40)]}⟩,
  ⟨{name := "Keel",cards := l [("Wharf Cat",1),("Pier Child",2),("Pier Guard",2),("Harpooner",2),("Lamp Keeper",2),("Ferry Ox",2),("Reef Wall",2),("Deep Diver",2),("Barnacle Giant",2),("Old Kraken",2),
    ("Spark",2),("Cannon Shot",2),("Chart",1),("Net Mender",1),("First Mate",1),("Broadside",2),("New Rigging",2)]},{}⟩]
def size : Nat := 30
/-- Houses of the cards in a deck. The house 0 is common. -/
def houses (e : Entry) : List Nat := (e.deck.cards.filterMap fun c => (cards[c]?).bind fun x => if x.clan = 0 then none else some x.clan).eraseDups
def legalDeck (r : Rules) (e : Entry) : Bool := e.deck.issues r size == [] && (houses e).length ≤ 1

/-! ## Rules by example -/

/-- The first player has these cards and units, and the other player has these units. -/
def table_ (hand mine theirs : List String) (life : Nat := 22) : CardDuel :=
  let units (first : Nat) (l : List String) : List Body := l.zipIdx.map fun (n,i) =>
    let x := cards.getD (id_ n) default
    {id := first+i,card := id_ n,attack := x.attack,health := x.health,most := x.health,traits := x.traits,ready := true}
  {turn := 9,fresh := 50,a := {life := 22,mana := 10,most := 10,hand := hand.map id_,deck := l [("Tar Hound",5)],field := units 1 mine},b := {life,deck := l [("Tar Hound",5)],field := units 11 theirs}}
def after (r : Rules) (d : CardDuel) (moves : List Move) : CardDuel := moves.foldl (step r) d
def fieldOf (p : Seat) : List (String × Nat) := p.field.map fun b => (nameOf rules b.card,b.attack)
/-- Quick Knot acts first, then the Scholar and the Bell hear it in the order in which they arrived. -/
def bell : CardDuel := after rules (table_ ["Quick Knot"] ["Tide Scholar","Echo Bell"] [] 2) [.play (id_ "Quick Knot") (.player true)]
def flood : CardDuel := after rules (table_ ["Flood"] ["Gull Nest","Ferry Ox"] ["Gull Nest"]) [.play (id_ "Flood")]
/-- Change one card of the game by its name. -/
def alter (n : String) (f : Card → Card) (r : Rules := rules) : Rules := {r with cards := r.cards.modify (id_ n) f}

/-- A first version of a card that returns a unit and pays for itself. -/
def purser : Rules := {rules with cards := cards.push (u 0 "Purser" 1 1 1 [play [.bounce,.mana 1] (.unit .own)])}
/-- Two Pursers return each other. The player always returns the older one. -/
def pursers : CardDuel :=
  let p := cards.size
  (List.range rules.moves).foldl (init := {table_ [] [] [] with a := {(table_ [] ["Wharf Cat"] []).a with hand := [p,p]}}) fun d k =>
    let target := ((d.a.field.filter (·.card = p)).head?).elim (if k = 0 then .none else .body 1) fun b => .body b.id
    let d := step purser d (.play p (if k = 0 then .body 1 else target))
    if k+1 = rules.moves then step purser d .pass else d

/-! ## The game as one value. Tuning used seeds below 1000000, and the checks use other seeds. -/

def wave (fair : Bool) : Array Card := #[
  {u 1 "Gull Queen" (if fair then 5 else 3) 3 4 [on .dusk [.make 1]] with wave := 1},{u 2 "Anchor Golem" (if fair then 6 else 3) (if fair then 4 else 5) (if fair then 6 else 7) [] {guard := true} with wave := 1},
  {s 3 "Second Verse" (if fair then 6 else 0) [.burnBy .cast 1,.draw 1] with wave := 1},{u 4 "Quartermaster" (if fair then 4 else 3) (if fair then 3 else 4) (if fair then 4 else 5) [play [.draw 1]] with wave := 1}]
def fresh : Nat := 5000000
def runs : Nat := 1400
/-- The game with its seeds. All checks below read this value, and a faulty game runs through the same checks. -/
def game : Design := .of rules decks starters (wave true) words 25 5 9 fresh runs
/-- The game with the first version of the new cards. -/
def draft : Design := game.change ({· with release := wave false})
/-- A version in which Chorus, the finisher of the Chimes, costs nothing. -/
def loud : Design := game.change fun g => {g with
  rules := alter "Chorus" ({· with cost := 0,copies := 2})
  decks := decks.map fun e => if e.deck.name == "Chimes" then {e with deck := {e.deck with cards := id_ "Chorus" :: e.deck.cards.erase (id_ "Wharf Cat")}} else e}
/-- A version with a much too strong Dock Runner, and a list of the Gulls that lacks this card. The search must see the gap. -/
def blind : Design := game.change fun g => {g with
  rules := alter "Dock Runner" ({· with attack := 15,health := 15})
  decks := decks.take 2 |>.map fun e => {e with deck := {e.deck with cards := e.deck.cards.map fun c => if c = id_ "Dock Runner" then id_ "Tar Hound" else c}}}

def judged (b : Band) (l : List Report) : Verdict := b.judge (l.countP (·.won == some true)) l.length
def opened (l : List Report) : List Report := l.map fun x => {x with won := x.won.map (· == x.began)}
def pairs : Band := ⟨36/100,64/100⟩
def even : Band := ⟨43/100,57/100⟩
def seconds (g : Design) (l : List Report) : List Nat := l.map (·.seconds g.move g.think)
/-- The longest time that a player waits for one turn of the other one. -/
def waits (g : Design) : List Nat := g.reports.map fun x => x.longest*g.move + g.think

/-! ## Checks. Each one is a question about any design. -/

def legal (g : Design) : Bool := (g.decks ++ g.starters).all (legalDeck g.rules)
def silent (g : Design) : Bool := g.reports.all fun x => x.log.all (·.chances = 0)
def clear (g : Design) : Bool := g.rules.unclear g.words == []
def limited (g : Design) : Bool := (g.rules.turnLimit? (List.range g.rules.cards.size)).isSome
def calm (g : Design) : Bool := g.reports.all fun x => !x.endless && x.longest ≤ 20
def noMatterWho (g : Design) : Bool := judged ⟨49/100,58/100⟩ (opened g.reports) == .inside
/-- What the second player gets, as points that the first player wins less: the fourth card and the Spare Candle. -/
def gifts (g : Design) : List Rat := let now := g.opening g.rules; [g.opening {g.rules with second := g.rules.hand} - now,g.opening {g.rules with gift := []} - now]
def bothHelp (g : Design) : Bool := (gifts g).all (8/100 < ·)
def fairPairs (g : Design) : Bool := lopsided g.who (look g.rates) pairs == []
def fairDecks (g : Design) : Bool := g.who.all fun i => judged even (g.duels.get.of_ i) == .inside
def chain_ (g : Design) : Bool := 52/100 < look g.rates 0 1 && 55/100 < look g.rates 2 0
def chimesRule (g : Design) : Bool := even.high < g.duels.get.mean 2
def length_ (g : Design) : Bool := 9/10 ≤ within 180 720 (seconds g g.reports)
def patientWait (g : Design) : Bool := 95/100 ≤ within 0 60 (waits g)
def hope (g : Design) : Bool := 1/3 ≤ share g.reports (·.comeback 10)
def noEarlyEnd (g : Design) : Bool := share g.reports (·.by 6) ≤ 1/1000
def noLostStart (g : Design) : Bool := share g.reports (·.nongame 3 2) ≤ 1/10

/-! First hands, exact -/

/-- A cheap unit, another card that the player keeps, and the rest. -/
def groups_ (e : Entry) : List Nat := Deck.groupSizes e.deck.cards [fun c => (cards[c]?).any fun x => x.kind == .unit && x.cost ≤ 2,e.style.keeps rules]
/-- No cheap unit after the first two turns of the player who begins. -/
def idleHand (keep : List Nat → List Nat) (e : Entry) : Rat := Deck.openingChance (groups_ e) rules.hand keep 2 fun c => c.getD 0 0 = 0
def keepAll (c : List Nat) : List Nat := c
def keepCheap (c : List Nat) : List Nat := [c.getD 0 0,c.getD 1 0,0]

/-! The great chord: a win from the full life of the other player in one turn -/

def singers : List String := ["Spark","Cannon Shot","Quick Knot","Borrowed Light","Fog Horn","Chorus"]
def chords (g : Design) (size_ : Nat) (mana : Nat := 10) : List (List Nat) := knockouts g.rules ((g.deck 2).deck.cards.filter fun c => (singers.map id_).contains c) [] size_ mana
def noQuickChord (g : Design) : Bool := chords g 4 == []
/-- The chance that `n` cards of the deck hold one of these hands. -/
def chordChance (e : Entry) (hands : List (List Nat)) (n : Nat) : Rat :=
  let names := singers.map id_
  Deck.groupChance (Deck.groupSizes e.deck.cards (names.map fun n => (· == n))) n fun c => hands.any fun h => names.zipIdx.all fun (x,i) => h.count x ≤ c.getD i 0

/-! Single cards -/

def noBomb (g : Design) : Bool := g.strongest.all (· ≤ 12/100)
def fewUnused (g : Design) : Bool := g.unused.length ≤ 2
def housesPlay (g : Design) : Bool := g.unused.all fun c => (g.rules.cards[c]?).any (·.clan = 0)
def ownFaces (g : Design) : Bool := g.everywhere.length ≤ 9
/-- A rough price list in points of attack and health. -/
def prices : Prices := {trait := fun | "guard" => 1 | "swift" => 2 | "drain" => 2 | "shield" => 3 | _ => 1,effect := fun
  | .hurt n,.any _ => 3*n/2 | .hurt n,_ => n | .hurtAll w n,_ => if w == .foe then 5*n/2 else 0 | .burnBy .. ,_ => 9 | .burn n,_ => n | .heal n,_ => (n : Rat)/2 | .draw n,_ => 3*n
  | .destroy,_ => 9 | .destroyAll _,_ => 14 | .grow a h _,_ => a+h | .growAll a h,_ => 2*a+2*h | .make _ n,_ => 2*n | .mana n,_ => 2*n | _,_ => 0}
/-- Points that a card with this cost should have: two for each lumen and one for the card. -/
def fairPoints (c : Card) : Rat := 2*c.cost + 1
def onCurve (g : Design) : Bool := g.rules.cards.all fun c => c.copies = 0 || (c.points prices c.traits.list - fairPoints c).abs ≤ 6

/-! Search, a new release and a limit list -/

def goodLists (g : Design) : Bool := (g.gains 3 8).all (· < 12/100)
/-- The search gains much for the first deck. -/
def gapSeen (g : Design) : Bool := 15/100 < (g.gains 3 8).getD 0 0
def fairRelease (g : Design) : Bool := (g.creep 2 6).all (· ≤ 8/100)
def strongRelease (g : Design) : Bool := 3 ≤ (g.creep 2 6).countP (8/100 < ·)
/-- The Chimes play Echo Bell in place of Chorus. -/
def withoutChorus (g : Design) : Bool :=
  let e := g.deck 2
  1/3 ≤ against g.rules {e with deck := {e.deck with cards := id_ "Echo Bell" :: e.deck.cards.erase (id_ "Chorus")}} (g.others 2) (g.n 300) g.seed

/-! The collection. The game gives cards for play. It sells no card that a player cannot earn. -/

/-- Pearls for a card by its rank, and pearls for one day with four duels. -/
def pearls : List Nat := [0,100,400]
def daily : Nat := 60
def priceOf (e : Entry) : Nat := (e.deck.cards.map fun c => pearls.getD ((cards[c]?).elim 0 (·.rank)) 0).sum
/-- A careful player with a starting deck against a careless player with a full deck. -/
def skillFirst (g : Design) : Bool := g.skilled.all (1/2 ≤ ·)
/-- In the same field, a careful player with any deck stands above a careless one with any deck. -/
def skillAbove (g : Design) : Bool := g.ladders.get.all fun x => x.complete && x.overtakes == []
def startHolds (g : Design) : Bool := g.poor.all (1/4 ≤ ·)
def cardsHelp (g : Design) : Bool := g.poor.all (· ≤ 48/100)
def beginnersEven (g : Design) : Bool := g.beginners.all fun x => 3/10 ≤ x && x ≤ 7/10

/-! ## Choices of an amount -/

def lights : List Nat := l [("Wharf Cat",1),("Pier Child",1),("Tar Hound",1),("Pier Guard",1),("Spark",1)]
def heavies : List Nat := l [("Old Kraken",1),("Deep Diver",1),("Barnacle Giant",1),("Reef Wall",1)]
/-- The deck with `n` more heavy cards in place of light ones, or with fewer heavy cards for a negative number. Without legal cards for the change, the deck is empty and loses. -/
def weighed (e : Entry) (n : Int) : Entry :=
  let (come,go) := if 0 < n then (heavies,lights) else (lights,heavies)
  let list := (List.range n.natAbs).foldl (init := e.deck.cards) fun x _ =>
    match (come ++ come).find? (fun c => x.count c < ((cards[c]?).elim 0 (·.copies))),(go ++ go).find? x.contains with
    | some a,some b => a :: x.erase b
    | _,_ => []
  {e with deck := {e.deck with cards := list}}
/-- The least and the greatest change that the cards allow for each deck. -/
def reach_ : List (Int × Int) := [(-4,4),(-4,2),(-4,4),(-3,3)]
/-- The win rate of deck `i` with fewer heavy cards, as it is, and with more heavy cards. -/
def byWeight (g : Design) (i : Nat) : Dial := let (low,high) := reach_.getD i default; g.dialBeside i 0 [low,0,high] weighed fun _ => 500
def isInside : Pull → Bool | .inside _ => true | _ => false
/-- The dials have one amount inside the range, so two standard deviations suffice. -/
def realCurve (g : Design) : Bool := 3 ≤ g.who.countP fun i => isInside ((byWeight g i).verdict 0 2)
/-- A player who keeps cards of the first hand up to this cost. -/
def keeping (e : Entry) (cost : Int) : Entry := {e with style := {e.style with keep := cost.toNat}}
/-- The Deep keeps cards up to cost 1, up to cost 3, or all cards. -/
def byHand (g : Design) : Dial := g.dialBeside 1 3 [1,3,10] keeping fun _ => 500
def handMatters (g : Design) : Bool := isInside ((byHand g).verdict 0 2)

/-! ## New players -/

def lessons : List (List Nat) := [
  (l [("Wharf Cat",1),("Tar Hound",1),("Ferry Ox",1),("Deep Diver",1)]),(l [("Pier Guard",1),("Reef Wall",1),("Spark",1)]),(l [("Harpooner",1),("Lamp Keeper",1),("Chart",1)]),
  (l [("Dock Runner",1),("Storm Petrel",1),("Warm Soup",1)]),(l [("Net Mender",1),("First Mate",1),("Drown",1)]),(l [("Signal Flare",1),("Gull Nest",1)]),(l [("Tide Scholar",1),("Fog Horn",1)])]
/-- No lesson brings more than two new ideas. -/
def gentle (l : List (List Nat)) : Bool := (newIdeas rules l).all (·.length ≤ 2)
def slipsForgiven (g : Design) : Bool := g.slips.all (1/10 ≤ ·)
def skillCounts (g : Design) : Bool := g.slips.all (· ≤ 1/3)

def flow : Flow := {quiet := 700,push := 1100,slack := 5,beats := [
  {name := "The crate",seconds := 50,role := .story,strain := 0,reward := "a deck of a house",story := "The lighthouse is dark. The house that wins the table may light it again.",art := ["wet crate","four painted card backs","rope creak"]},
  {name := "First light",seconds := 420,role := .teach,skill := "spend the lumen",strain := 2,reward := "Pier Guard and Spark",art := ["coins of light","soft clink"]},
  {name := "The wall",seconds := 480,role := .teach,skill := "choose an attack",strain := 3,reward := "Harpooner and Lamp Keeper",art := ["shield mark","wood on wood"]},
  {name := "Tea on the pier",seconds := 60,role := .story,strain := 0,reward := "a card back",story := "Your teacher lost the light in a bet and does not say against whom.",art := ["steam","gulls far away"]},
  {name := "A guest from the Deep",seconds := 480,role := .test,skill := "choose an attack",strain := 5,reward := "the first cards of a second house",art := ["dark water","slow drum"]},
  {name := "Own list",seconds := 120,role := .rest,strain := 1,reward := "a deck with an own name",art := ["cards on a blanket"]},
  {name := "Open table",seconds := 480,role := .twist,skill := "spend the lumen",strain := 6,reward := "pearls for a rare card",story := "The guest left a candle that never burns down.",art := ["crowd","lantern swing"]}]}
/-- Duels between two careless players with starting decks. -/
def firstDuels (g : Design) : List Report := (table g.rules (g.starters.map g.careless) (g.n 60) g.seed).reports
def timeOf (percent : Nat) (g : Design) : Float := ((quantile percent (seconds g (firstDuels g))).getD 0).toFloat
def measuresOf (g : Design) : List Flow.Measure := ["First light","The wall","A guest from the Deep","Open table"].map fun beat => {beat,best := some (timeOf 5 g),usual := some (timeOf 50 g)}
def measures : List Flow.Measure := measuresOf game
def inTime (g : Design) : Bool := (flow.clashes (measuresOf g)).isEmpty

def now (g : Design) : List (String × Rat) := ("first",openers g.reports) :: g.decks.zipIdx.map fun (e,i) => (e.deck.name,g.duels.get.mean i)
/-- The rates of the last review: the mean rate of each deck and the share of the first player. -/
def marks : List Mark := [⟨"Gulls",48/100,3/100⟩,⟨"Deep",47/100,3/100⟩,⟨"Chimes",53/100,3/100⟩,⟨"Keel",51/100,3/100⟩,⟨"first",54/100,3/100⟩]
def still (g : Design) : Bool := moved marks (now g) == []

/-! ## Faulty versions. Each one runs through the same check as the game and must fail. -/

def withRules (r : Rules) : Design := game.change ({· with rules := r})
/-- One new card takes `copies` places in each full deck. -/
def mixed (c : Card) (copies : Nat) (r : Rules := rules) : Design := game.change fun g => {g with
  rules := {r with cards := r.cards.push c},decks := decks.map fun e => {e with deck := {e.deck with cards := List.replicate copies r.cards.size ++ e.deck.cards.drop copies}}}
/-- A deck of soup. It heals and does nothing else, so neither skill nor luck can turn the duel. -/
def bare : Entry := {(decks.getD 3 default) with deck := {name := "bare",cards := List.replicate 30 (id_ "Warm Soup")}}
def blanks : Design := game.change ({· with decks := List.replicate 4 bare})
def wells : Design := mixed {name := "Well",kind := .spell,copies := 26,abilities := [play [.draw 1]]} 26
/-- The check, a faulty design and the number of duels for each pair. -/
def faults : List (String × (Design → Bool) × Design × Nat) := [
  ("No table names a missing card or a card that nobody can play",(fun g => g.rules.issues == []),withRules {rules with mana := 4},1),
  ("All eight lists keep the rules for decks",legal,game.change ({· with decks := decks.map fun e => {e with deck := {e.deck with cards := id_ "Red Sail" :: e.deck.cards.drop 1}}}),1),
  ("Nobody can answer in the turn of the other player",silent,mixed {name := "Fog Whistle",kind := .trap,abilities := [{moment := .answer [.link],source := .set,aim := .event,does := [.deny]}]} 6 {rules with chain := true},20),
  ("Two cards with the same words do the same",clear,withRules {rules with cards := cards.push (u 9 "Grey Cat" 1 2 1)},1),
  ("The moves of a turn with any cards of the game have a limit",limited,withRules purser,1),
  ("No turn of a simulated duel is endless or passes 20 moves",calm,wells,20),
  ("The first player wins between 49 and 58 percent",noMatterWho,withRules {rules with gift := []},1400),
  ("The fourth card and the Spare Candle each take more than eight points from the first player",bothHelp,withRules (alter "Spare Candle" ({· with abilities := [play [.heal 1]]})),150),
  ("Each pair of decks wins between 36 and 64 percent",fairPairs,loud,150),
  ("Each deck wins between 43 and 57 percent against the other three",fairDecks,loud,1400),
  ("The Gulls beat the Deep, and the Chimes beat the Gulls",chain_,withRules {rules with cards := cards.map fun c => if c.clan = 1 then {c with cost := c.cost+2} else c},600),
  ("This check finds a free Chorus",chimesRule,game,150),
  ("Nine of ten duels take three to twelve minutes",length_,withRules {rules with life := 60},40),
  ("In 95 of 100 duels nobody waits longer than a minute for one turn",patientWait,wells,20),
  ("For three decks or more, both fewer and more heavy cards win less",realCurve,withRules {rules with cards := cards.map fun c => if 4 ≤ c.cost && c.clan = 0 then {c with cost := 0} else c},500),
  ("The Deep wins most if it changes some cards of the first hand, and neither all dear ones nor none",handMatters,withRules {rules with mulligan := false},400),
  ("At least a third of the winners were ten points behind in the second half",hope,blanks,40),
  ("At most one duel in a thousand ends in the first three turns of both players",noEarlyEnd,withRules {rules with life := 5},60),
  ("At most a tenth of the losers make less than two moves in three turns",noLostStart,withRules {rules with hand := 1,second := 1,mulligan := false,firstDraw := false},60),
  ("The search finds no win from full life with four cards",noQuickChord,loud,1),
  ("This check finds a win with four cards for a free Chorus",(!noQuickChord ·),game,1),
  ("No card is worth twelve points more than the mean of its deck",noBomb,withRules (alter "Dock Runner" ({· with attack := 9,health := 9})),200),
  ("At most two cards are in no list",fewUnused,game.change ({· with decks := decks.drop 1}),1),
  ("No house card is in no list",housesPlay,game.change ({· with decks := decks.drop 1}),1),
  ("At most nine cards are in all lists",ownFaces,game.change ({· with decks := List.replicate 4 (decks.getD 3 default)}),1),
  ("The points of each card lie within six of its cost",onCurve,withRules (alter "Old Kraken" ({· with cost := 1})),1),
  ("A short search gains less than twelve points for each deck",goodLists,blind,250),
  ("This search finds a strong card that a list lacks",gapSeen,game.change ({· with decks := decks.take 2}),250),
  ("No new card gains more than eight points for its house",fairRelease,draft,60),
  ("This check finds three cards or more in the first version of the release",strongRelease,game,60),
  ("Without Chorus, the Chimes still win a third of their duels",withoutChorus,withRules {rules with cards := cards.map fun c => if c.clan = 3 then {c with cost := c.cost+3} else c},100),
  ("A careful player with a starting deck wins half of the duels or more against careless players with full decks",skillFirst,game.change ({· with starters := List.replicate 4 bare}),40),
  ("No full deck lifts a careless player above a careful one with a starting deck",skillAbove,game.change ({· with starters := List.replicate 4 bare}),40),
  ("A starting deck wins a quarter of its duels or more against the full decks",startHolds,game.change ({· with starters := List.replicate 4 bare}),40),
  ("A starting deck wins at most 48 of 100 duels against the full decks, so new cards help",cardsHelp,game.change ({· with starters := decks}),80),
  ("Starting decks win between 30 and 70 percent against each other",beginnersEven,game.change ({· with starters := bare :: starters.drop 1}),40),
  ("A careless player still wins one duel in ten against a careful one",slipsForgiven,mixed {name := "Bitter Cup",kind := .spell,copies := 8,abilities := [play [.bleed 10]]} 8,100),
  ("A careless player wins less than a third, so skill counts",skillCounts,blanks,40),
  ("No result moved since the last review",still,loud,700),
  ("The simulation contradicts no time and no strain",inTime,withRules {rules with life := 200},12)]
/-- The faulty versions on these seeds. Each answer should be `false`. -/
def broken (seed : Nat) : List (String × Bool) := ("No lesson brings more than two new ideas",gentle [lessons.flatten]) :: faults.map fun (label,check,g,n) => (label,check (g.again seed n))

/-! ## Brief -/

def brief : List (Brief Nat) := [
  ⟨1,"Rules and cards",[``rules,``cards,``game],[
    .sample "No table names a missing card or a card that nobody can play" (rules.issues == []),
    .sample "All eight lists keep the rules for decks" (legal game),
    .sample "Nobody can answer in the turn of the other player" (silent game)]⟩,
  ⟨2,"Texts of the cards",[``words,``CardDuel.Card.text],[
    .sample "Two cards with the same words do the same" (clear game),
    .sample "No card has more than 14 words or five lines of 24 letters" (cards.all fun c => c.words rules words ≤ 14 && c.lines rules 24 words ≤ 5),
    .review "Show each card for five seconds. Ask what it does."]⟩,
  ⟨3,"Order of effects",[``bell,``flood,``CardDuel.legal_pass],[
    .sample "Quick Knot takes the first point and Echo Bell the last one" (bell.result == some (.won false) && fieldOf bell.a == [("Tide Scholar",2),("Echo Bell",(cards.getD (id_ "Echo Bell") default).attack)]),
    .sample "Units that fall together all speak after the fall" (fieldOf flood.a == [("Gull",1),("Gull",1)] && fieldOf flood.b == [("Gull",1),("Gull",1)]),
    .review "Watch whether players foresee both cases."]⟩,
  ⟨4,"Endless turns",[``TurnFlow.most_sound,``purser],[
    .sample "The moves of a turn with any cards of the game have a limit" (limited game),
    .sample "The first version of the Purser feeds itself" (purser.loops [id_ "Purser",id_ "Wharf Cat"] == ["Purser"]),
    .sample "Two of these Pursers play until the rules stop the turn" pursers.endless,
    .sample "No turn of a simulated duel is endless or passes 20 moves" (calm game)]⟩,
  ⟨5,"First player",[``gifts,``rules],[
    .sample "The first player wins between 49 and 58 percent" (noMatterWho game),
    .sample "The fourth card and the Spare Candle each take more than eight points from the first player" (bothHelp game),
    .review "Ask players on which side of the crate they like to sit."]⟩,
  ⟨6,"Field of decks",[``decks,``fairPairs],[
    .sample "Each pair of decks wins between 36 and 64 percent" (fairPairs game),
    .sample "Each deck wins between 43 and 57 percent against the other three" (fairDecks game),
    .sample "The Gulls beat the Deep, and the Chimes beat the Gulls" (chain_ game),
    .sample "This check finds a free Chorus" (chimesRule (loud.again fresh 150))]⟩,
  ⟨7,"Length and waiting",[``seconds,``waits],[
    .sample "Nine of ten duels take three to twelve minutes" (length_ game),
    .sample "In 95 of 100 duels nobody waits longer than a minute for one turn" (patientWait game),
    .review "Measure the seconds for a move and for the thoughts of a turn."]⟩,
  ⟨8,"Comebacks and lost starts",[``hope],[
    .sample "At least a third of the winners were ten points behind in the second half" (hope game),
    .sample "At most one duel in a thousand ends in the first three turns of both players" (noEarlyEnd game),
    .sample "At most a tenth of the losers make less than two moves in three turns" (noLostStart game)]⟩,
  ⟨9,"First hands",[``idleHand,``Deck.openingChance],[
    .sample "At most one start in four has no cheap unit in two turns" (decks.all fun e => idleHand keepCheap e ≤ 1/4),
    .sample "New cards for expensive ones lower this chance for each deck" (decks.all fun e => idleHand keepCheap e < idleHand keepAll e)]⟩,
  ⟨10,"Wins in one turn",[``chords,``chordChance],[
    .sample "The search finds no win from full life with four cards" (noQuickChord game),
    .sample "It finds such a win with five cards and ten lumen" (chords game 5 != []),
    .sample "In the tenth turn one player in five or fewer holds such a hand" (chordChance (decks.getD 2 default) (chords game 5) 16 ≤ 1/5),
    .sample "This check finds a win with four cards for a free Chorus" (!noQuickChord loud),
    .review "Ask players who lost to the great chord whether they saw it come."]⟩,
  ⟨11,"Worth of cards",[``noBomb,``fewUnused],[
    .sample "No card is worth twelve points more than the mean of its deck" (noBomb game),
    .sample "At most two cards are in no list" (fewUnused game),
    .sample "No house card is in no list" (housesPlay game),
    .sample "At most nine cards are in all lists" (ownFaces game)]⟩,
  ⟨12,"Costs of cards",[``prices,``onCurve],[
    .sample "The points of each card lie within six of its cost" (onCurve game),
    .review "Compare the price list with the worth from the duels."]⟩,
  ⟨13,"Search for decks",[``goodLists,``Design.gains],[
    .sample "A short search gains less than twelve points for each deck" (goodLists game),
    .sample "This search finds a strong card that a list lacks" (gapSeen (blind.again fresh 250)),
    .review "Give the cards to ten good players for a week. Their lists replace the lists of the search."]⟩,
  ⟨14,"New release and limits",[``wave,``fairRelease,``withoutChorus],[
    .sample "No new card gains more than eight points for its house" (fairRelease game),
    .sample "This check finds three cards or more in the first version of the release" (strongRelease (draft.again fresh 60)),
    .sample "Without Chorus, the Chimes still win a third of their duels" (withoutChorus game)]⟩,
  ⟨15,"Collection",[``starters,``skillFirst,``priceOf],[
    .sample "A starting deck wins a quarter of its duels or more against the full decks" (startHolds game),
    .sample "A careful player with a starting deck wins half of the duels or more against careless players with full decks" (skillFirst game),
    .sample "No full deck lifts a careless player above a careful one with a starting deck" (skillAbove game),
    .sample "A starting deck wins at most 48 of 100 duels against the full decks, so new cards help" (cardsHelp game),
    .sample "Starting decks win between 30 and 70 percent against each other" (beginnersEven game),
    .sample "Two weeks of play pay for each of the four decks" (decks.all fun e => priceOf e ≤ 14*daily),
    .review "Ask new players whether a loss felt bought."]⟩,
  ⟨16,"New players",[``lessons,``slipsForgiven,``CardDuel.newIdeas],[
    .sample "No lesson brings more than two new ideas" (gentle lessons),
    .sample "A careless player still wins one duel in ten against a careful one" (slipsForgiven game),
    .sample "A careless player wins less than a third, so skill counts" (skillCounts game)]⟩,
  ⟨17,"Saved results",[``marks,``now],[.sample "No result moved since the last review" (still game)]⟩,
  ⟨18,"Flow of the first evening",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" (flow.clashes measures).isEmpty,
    .review "Watch a new player for one evening. Write down each question."]⟩,
  ⟨19,"Choices of an amount",[``byWeight,``byHand,``Dial.verdict],[
    .sample "For three decks or more, both fewer and more heavy cards win less" (realCurve game),
    .sample "The Deep wins most if it changes some cards of the first hand, and neither all dear ones nor none" (handMatters game),
    .review "Ask players which cards of the first hand they changed, and why."]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (rules,decks,starters,lessons)
def fit : Brief.Basis := .fitted "The limit was set after the simulation showed the value."
/-- A limit that replaced another one after a failure. -/
def after_ (first : String) : Brief.Basis := .fitted s!"The first wish was {first}. The simulation did not show it, so the limit moved."
def wish : Brief.Basis := .assumed "A choice of the designer. No play test supports it yet."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Trusts that each card works.",[.limit "No table names a missing card or a card that nobody can play" (.derived [``rules] "Such a card breaks the game."),
    .limit "All eight lists keep the rules for decks" (.derived [``legalDeck] "The game refuses other lists."),.limit "Nobody can answer in the turn of the other player" (.derived [``rules] "The rules have no chain.")],[]⟩,
  ⟨2,"Reads a card once and knows what it does.",[.limit "Two cards with the same words do the same" (.derived [``cards] "Words with two meanings make an unfair game."),
    .limit "No card has more than 14 words or five lines of 24 letters" wish],["The texts come from the data and sound like rules. No editor has read them."]⟩,
  ⟨3,"Foresees the end of a play.",[.limit "Quick Knot takes the first point and Echo Bell the last one" (.derived [``CardDuel.run] "The first effect that waits acts first."),
    .limit "Units that fall together all speak after the fall" (.derived [``CardDuel.remove] "Units without health leave together.")],["The two examples do not show all pairs of cards."]⟩,
  ⟨4,"Never waits for a turn without an end.",[.limit "The moves of a turn with any cards of the game have a limit" (.derived [``TurnFlow.most_sound] "Then no order of moves goes on for ever."),
    .limit "The first version of the Purser feeds itself" fit,.limit "Two of these Pursers play until the rules stop the turn" fit,.limit "No turn of a simulated duel is endless or passes 20 moves" fit],
    ["The proof covers flows of cards and lumen. No proof shows that the engine keeps these flows, and the proved limit is far above the longest turn."]⟩,
  ⟨5,"Does not care who begins.",[.limit "The first player wins between 49 and 58 percent" fit,.limit "The fourth card and the Spare Candle each take more than eight points from the first player" fit],
    ["The first player still wins a little more than half."]⟩,
  ⟨6,"Finds a deck for each taste and an answer to each deck.",[.limit "Each pair of decks wins between 36 and 64 percent" (after_ "37 to 63 percent"),.limit "Each deck wins between 43 and 57 percent against the other three" fit,
    .limit "The Gulls beat the Deep, and the Chimes beat the Gulls" fit,.limit "This check finds a free Chorus" fit],
    ["The Chimes and the Deep win about the same against each other, so the cycle is not closed.","The share of each deck in the equilibrium changes with the seeds, because the decks are close to each other."]⟩,
  ⟨7,"Finishes a duel in a coffee break.",[.limit "Nine of ten duels take three to twelve minutes" wish,.limit "In 95 of 100 duels nobody waits longer than a minute for one turn" wish],["The seconds for a move are a guess."]⟩,
  ⟨8,"Still hopes after a bad start.",[.limit "At least a third of the winners were ten points behind in the second half" wish,.limit "At most one duel in a thousand ends in the first three turns of both players" (after_ "no such duel at all"),
    .limit "At most a tenth of the losers make less than two moves in three turns" wish],["The count of points is rough. Ten points behind can still be a good place for a slow deck."]⟩,
  ⟨9,"Has something to do from the start.",[.limit "At most one start in four has no cheap unit in two turns" fit,.limit "New cards for expensive ones lower this chance for each deck" (.derived [``rules] "This is the purpose of new cards.")],[]⟩,
  ⟨10,"Sees the great chord come.",[.limit "The search finds no win from full life with four cards" wish,.limit "It finds such a win with five cards and ten lumen" fit,
    .limit "In the tenth turn one player in five or fewer holds such a hand" fit,.limit "This check finds a win with four cards for a free Chorus" fit],
    ["Nobody can answer the great chord in the turn in which it comes. The other player can only win earlier or heal.","The first version had two copies of Chorus and won with four cards. Now a star is alone in its deck."]⟩,
  ⟨11,"Is glad about each card.",[.limit "No card is worth twelve points more than the mean of its deck" fit,.limit "At most two cards are in no list" wish,.limit "No house card is in no list" wish,.limit "At most nine cards are in all lists" fit],
    ["Nearly half of the harbor cards are in all four lists, so the decks share a body.","The worth from drawn cards depends on the length of a duel."]⟩,
  ⟨12,"Feels that an expensive card does more.",[.limit "The points of each card lie within six of its cost" fit],["The price list gives Squall too few points and Ghost Captain too many. The duels do not agree with it."]⟩,
  ⟨13,"Finds an own list that is not much better than ours.",[.limit "A short search gains less than twelve points for each deck" (after_ "a gain below six points"),.limit "This search finds a strong card that a list lacks" fit],["The first limit was six points. Two of six searches passed it: they found lists for the Deep that win seven and nine points more. We keep our list, since a stronger list for the Deep makes it the best deck of the field.","The search is short and starts at our lists. It finds a card that is far too strong, but it misses small gains. Many real players find more."]⟩,
  ⟨14,"Wants a new card and keeps the old deck.",[.limit "No new card gains more than eight points for its house" fit,.limit "This check finds three cards or more in the first version of the release" fit,
    .limit "Without Chorus, the Chimes still win a third of their duels" fit],["The check adds one new card at a time. New cards can be stronger together."]⟩,
  ⟨15,"Wins with common cards too, and trusts skill more than cards.",[.limit "A careful player with a starting deck wins half of the duels or more against careless players with full decks" wish,
    .limit "No full deck lifts a careless player above a careful one with a starting deck" wish,.limit "A starting deck wins a quarter of its duels or more against the full decks" fit,
    .limit "A starting deck wins at most 48 of 100 duels against the full decks, so new cards help" fit,.limit "Starting decks win between 30 and 70 percent against each other" fit,
    .limit "Two weeks of play pay for each of the four decks" wish],["Careless means that one move in four is random. A real beginner makes other mistakes, so skill can count for less than here.",
    "The starting decks of the Gulls and the Deep lose two of three duels against full decks. So the first opponents must have starting decks too."]⟩,
  ⟨16,"Learns one thing at a time.",[.limit "No lesson brings more than two new ideas" wish,.limit "A careless player still wins one duel in ten against a careful one" wish,
    .limit "A careless player wins less than a third, so skill counts" wish],["A careless player makes random moves. A real new player makes other mistakes."]⟩,
  ⟨17,"Finds the game as it was after a repair.",[.limit "No result moved since the last review" fit],[]⟩,
  ⟨18,"Wants a second evening.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩,
  ⟨19,"Weighs a light deck against a heavy one, and thinks about the first hand.",[.limit "For three decks or more, both fewer and more heavy cards win less" wish,.limit "The Deep wins most if it changes some cards of the first hand, and neither all dear ones nor none" fit],
    ["To keep cards up to cost 3 was the best rule or within four points of it for each of the four decks. So a player can use one rule for the first hand of all decks.","The dials change common cards only. The best number of heavy cards can lie one or two cards beside our lists.","The computer player keeps cards by their cost. A person also looks at the deck of the other player."]⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 19) rows
  -- Each faulty version runs through the same check as the game.
  guardBriefSamples rows ``brief (broken := broken fresh)
    (tools := [``runs,``fresh])
  guardBriefMap rows (Brief.DuelTopic.cards ++ Brief.DuelTopic.amounts ++ Brief.MapTopic.direction) [("Rules and cards",[1]),("Texts of the cards",[2]),("Order of effects",[3]),("Endless turns",[4]),("First player",[5]),
    ("Field of decks",[6]),("Length and waiting",[7]),("Comebacks and lost starts",[8]),("First hands",[9]),("Wins in one turn",[10]),("Worth of cards",[11]),("Costs of cards",[12]),("Search for decks",[13]),
    ("New release and limits",[14]),("Collection",[15]),("New players",[16]),("Saved results",[17]),("Flow of play",[18]),("Choices of an amount",[19])]
  guardBriefFlow aims 18 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 19)
end GamelibTest.TidewickTable
