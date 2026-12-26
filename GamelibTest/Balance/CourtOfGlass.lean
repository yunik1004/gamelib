import Gamelib.Core.Deck.Groups
import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Design
import Gamelib.Tactic.Brief.Duels
import Gamelib.Tactic.Brief.Probe

/-!
# Court of Glass | A card duel of long turns and hidden answers

Four guilds settle a dispute at a glass table. There is no resource to save: a player can use each card at once, but strong units ask for other units, and each strong text works once in a turn. Cards that lie
face down answer the other player. The answers form a chain, and the last answer acts first. A deck has 40 cards: common cards and the cards of one guild. Up to three strong units wait in a vault beside it.

The computer players follow simple rules and see no hidden card. Their rates compare versions of the design. They do not predict a field of real players, who also find decks that the search does not.
-/
namespace GamelibTest.CourtOfGlass
open Gamelib Lab Gamelib.DesignDoc
open Gamelib.CardDuel

/-! ## Cards -/

/-- An ability that all copies of the card share: one use in each turn. -/
def once (moment : Moment) (does : List Effect) (aim : Aim := .none) (source : Zone := .field) (pays : List Pay := []) (needs : List Need := []) : Ability :=
  {moment,source,aim,does,pays,needs,once := true}
/-- A unit. Its level is 3, or 6 with an additional cost. -/
def u (clan : Nat) (name : String) (attack : Nat) (abilities : List Ability := []) (pays : List Pay := []) (rank : Nat := 0) (traits : Traits := {}) : Card :=
  {name,kind := .unit,clan,attack,abilities,cost := if pays.isEmpty then 3 else 6,pays,rank,worth := attack,traits}
/-- A spell. All copies of it work once in each turn. -/
def sp (clan : Nat) (name : String) (does : List Effect) (aim : Aim := .none) (needs : List Need := []) (pays : List Pay := []) (rank : Nat := 0) (copies : Nat := 3) : Card :=
  {name,kind := .spell,clan,abilities := [{moment := .play,source := .hand,aim,does,needs,pays,once := true}],worth := 12,rank,copies}
/-- A trap. -/
def tr (clan : Nat) (name : String) (to_ : List Event) (does : List Effect) (aim : Aim := .event) (pays : List Pay := []) (rank : Nat := 0) : Card :=
  {name,kind := .trap,clan,abilities := [{moment := .answer to_,source := .set,aim,does,pays}],worth := 13,rank}
/-- A unit of the vault. Its costs are units on the field. -/
def v (clan : Nat) (name : String) (attack : Nat) (pays : List Pay) (abilities : List Ability := []) (traits : Traits := {}) : Card :=
  {name,kind := .unit,clan,attack,cost := 8,vault := true,plain := false,copies := 1,rank := 2,worth := attack+20,traits,abilities := {moment := .act,source := .vault,pays,does := [.arrive]} :: abilities}
def unitOf (clan : Nat) : Filter := {kind := some .unit,clan}
/-- A silence stops an effect of the other player. It works only while no silence lies in the own grave, so most players use one in a duel. The numbers are the places of both cards in `cards`. -/
def silence (source : Zone) (pays : List Pay) (more : List Effect) : Ability :=
  {moment := .answer [.link],source,aim := .event,does := .deny :: more,pays,needs := [{zone := .grave,filter := {either := [2,3]},most := 0}]}
/-- The leader of a guild. Everybody sees it in the vault from the start, and its arrival takes nearly half of the life. It costs units on the field and cards of the guild in the grave, so it comes late. -/
def leader (clan : Nat) (name : String) (attack units fallen : Nat) (abilities : List Ability := []) : Card :=
  v clan name attack [.use .field units (unitOf clan),.use .grave fallen {clan}] (once .enter [.burn 95] :: abilities)
def cards : Array Card := #[
  u 0 "Tin Soldier" 17,u 0 "Toll Keeper" 12 [once .leave [.draw 1]],
  {u 0 "Sandman" 3 [silence .hand [.self] []] with worth := 20},
  {tr 0 "Hushbell" [.link] [] .event [] 1 with abilities := [silence .set [] [.burnBy (.grave {}) 3]]},tr 0 "Loose Stone" [.arrival] [.destroy] .event [.life 6],tr 0 "Fair Wind" [.strike] [.bounce],
  sp 0 "Shatter" [.destroy] (.unit .foe) [] [.use .hand 1],sp 0 "Rake" [.destroy] .cover,{sp 0 "Old Purse" [.draw 2,.bleed 10] with copies := 2},sp 0 "Black Sun" [.destroyAll .both] .none [] [] 2 1,
  -- Kiln
  u 1 "Kiln Apprentice" 13 [once .enter [.take] (.card .deck {clan := 1})],
  u 1 "Bellows Sprite" 12 [once .act [.arrive] .none .hand [] [{filter := {clan := 1},least := 1}]] [] 1,
  u 1 "Ember Mote" 6 [once .act [.arrive] .none .grave [.use .hand 1]],
  u 1 "Slag Golem" 17 [once .leave [.draw 1]],
  sp 1 "Stoke" [.bury,.draw 1] (.card .deck (unitOf 1)),
  sp 1 "Relight" [.call] (.card .grave {kind := some .unit,clan := 1,most := some 7}),
  tr 1 "Backdraft" [.arrival] [.destroy] .event [.life 5],
  v 1 "Cinder Moth" 12 [.use .field 1 (unitOf 1),.use .grave 1 (unitOf 1)] [once .act [.draw 1]],
  v 1 "Glass Drake" 27 [.use .field 2 (unitOf 1)] [once .enter [.burn 8]],
  leader 1 "Kiln Queen" 28 2 7,
  -- Thorn
  u 2 "Thorn Warden" 13 [once .enter [.take] (.card .deck {kind := some .trap,clan := 2})],
  u 2 "Hedge Watcher" 20,
  u 2 "Old Stump" 23 [once .enter [.destroy] .cover] [.use .field 1],
  tr 2 "Pit Vine" [.arrival] [.destroy],tr 2 "Barbed Path" [.strike] [.destroy],tr 2 "Late Frost" [.arrival,.strike] [.bounce] .event [] 1,
  sp 2 "Greenhouse" [.draw 2] .none [{zone := .set,least := 2}],
  leader 2 "Thorn Regent" 34 1 3,
  -- Hound
  u 3 "Grey Hound" 21 [once .leave [.take] (.card .deck (unitOf 3))],
  u 3 "Pack Leader" 16 [once .enter [.call] (.card .deck {clan := 3,weak := some 12})],
  u 3 "Whelp" 9 [once .act [.arrive] .none .hand [] [{filter := {clan := 3},least := 1}]],
  u 3 "Black Hound" 23 [once .enter [.burn 5]],
  sp 3 "Howl" [.growAll 6,.draw 1] .none [{filter := {clan := 3},least := 1}] [] 1,
  sp 3 "Fresh Trail" [.take] (.card .deck (unitOf 3)),
  {tr 3 "Ambush Den" [.arrival,.strike] [.destroy] .event with abilities := [{moment := .answer [.arrival,.strike],source := .set,needs := [{filter := {clan := 3},least := 1}],aim := .event,does := [.destroy]}]},
  {leader 3 "Hound King" 30 2 5 with traits := {leap := true}},
  v 3 "Night Runner" 19 [.use .field 1 (unitOf 3),.use .hand 1] [once .enter [.destroy] .cover],
  -- Mirror
  u 4 "Mirror Page" 12 [once .enter [.take] (.card .deck {kind := some .unit,clan := 4}),once .leave [.draw 1]],
  u 4 "Mirror Knight" 16 [once .act [.arrive] .none .hand [] [{whose := .foe,least := 1},{most := 0}]],
  u 4 "Silver Duke" 26 [once .enter [.destroy] (.unit .foe)] [.use .field 1],
  sp 4 "Second Image" [.take] (.card .grave (unitOf 4)),
  tr 4 "Cold Reflection" [.strike] [.destroy],
  leader 4 "Mirror Saint" 34 1 4,
  -- Cards for the starting decks
  u 0 "Clay Guard" 16,u 0 "Straw Man" 14,u 0 "Candle Boy" 12 [once .leave [.heal 8]]]
def id_ (n : String) : Nat := (cards.findIdx? (·.name == n)).getD cards.size
def nameOf (r : Rules) (n : Nat) : String := (r.cards[n]?).elim "?" (·.name)
/-- The second player starts with four random cards and a Toll Keeper. With five random cards the second player had a better start. -/
def rules : Rules := {cards,life := 200,hand := 5,second := 4,gift := [1],mana := 0,summons := 1,slots := 5,covers := 4,full := 7,chain := true,clash := true,wall := true,phases := true,firstAttack := false,dry := true,mulligan := false}
def words : Words := {clans := [(1,"Kiln"),(2,"Thorn"),(3,"Hound"),(4,"Mirror")]}

/-! ## Decks. The lists come from several searches with `improve` and `Lab.tune` on seeds below 1000000. -/

def l (xs : List (String × Nat)) : List Nat := xs.flatMap fun (n,k) => List.replicate k (id_ n)
def listOf (name : String) (cards vault : List Nat) : Deck := {name,cards,vault}
/-- These players keep a silence for a danger of 300 points, such as the arrival of a leader. -/
def style : Style := {life := 5,face := 6,attack := 10,health := 0,hand := 90,cover := 95,beam := 4,depth := 14,save := [(2,300),(3,300)]}
def kiln : Entry := ⟨listOf "Kiln" (l [("Tin Soldier",3),("Toll Keeper",3),("Sandman",1),("Hushbell",1),("Loose Stone",3),("Ember Mote",2),("Shatter",3),
  ("Rake",3),("Old Purse",2),("Kiln Apprentice",3),("Bellows Sprite",3),("Black Sun",1),("Backdraft",3),("Slag Golem",3),("Stoke",3),
  ("Relight",3)]) (l [("Cinder Moth",1),("Glass Drake",1),("Kiln Queen",1)]),style⟩
def thorn : Entry := ⟨listOf "Thorn" (l [("Tin Soldier",3),("Toll Keeper",3),("Sandman",1),("Hushbell",1),("Loose Stone",3),("Fair Wind",3),("Rake",3),
  ("Old Purse",2),("Black Sun",1),("Thorn Warden",3),("Hedge Watcher",3),("Old Stump",2),("Pit Vine",3),("Barbed Path",3),("Late Frost",3),
  ("Greenhouse",3)]) (l [("Thorn Regent",1)]),style⟩
def hound : Entry := ⟨listOf "Hound" (l [("Black Hound",3),("Toll Keeper",3),("Sandman",1),("Hushbell",2),("Loose Stone",3),("Fair Wind",2),("Shatter",2),
  ("Rake",3),("Old Purse",2),("Black Sun",1),("Grey Hound",3),("Pack Leader",3),("Whelp",3),("Howl",3),("Fresh Trail",3),("Ambush Den",3)]) (l [("Hound King",1),
  ("Night Runner",1)]),{style with face := 9}⟩
def mirror : Entry := ⟨listOf "Mirror" (l [("Tin Soldier",3),("Toll Keeper",3),("Sandman",2),("Hushbell",2),("Loose Stone",3),("Fair Wind",3),
  ("Shatter",3),("Rake",3),("Old Purse",2),("Black Sun",1),("Mirror Page",3),("Mirror Knight",3),("Silver Duke",3),("Second Image",3),
  ("Cold Reflection",3)]) (l [("Mirror Saint",1)]),style⟩
def decks : List Entry := [hound,thorn,kiln,mirror]
def size : Nat := 40
/-- Clans of the cards in a deck. The clan 0 is common. -/
def clans (e : Entry) : List Nat := ((e.deck.cards ++ e.deck.vault).filterMap fun c => (cards[c]?).bind fun x => if x.clan = 0 then none else some x.clan).eraseDups
def legalDeck (r : Rules) (e : Entry) : Bool := e.deck.issues r size == [] && (clans e).length ≤ 1 && e.deck.vault.length ≤ 3

/-! ## Rules by example -/

def bodies (r : Rules) (first : Nat) (l : List String) : List Body := l.zipIdx.map fun (n,i) =>
  {id := first+i,card := id_ n,attack := (r.cards.getD (id_ n) default).attack,health := 1,most := 1,ready := true}
/-- The first player has these cards and units, and the other player has these cards, units and covers. -/
def table_ (r : Rules) (hand mine theirs held : List String) (covers : List String := []) : CardDuel :=
  let deck := l [("Tin Soldier",5)]
  {turn := 9,fresh := 50,a := {life := r.life,hand := hand.map id_,deck,field := bodies r 1 mine,summons := 1},
   b := {life := r.life,hand := held.map id_,deck,field := bodies r 11 theirs,covers := covers.zipIdx.map fun (n,i) => {id := 31+i,card := id_ n,turn := 2}}}
def after (r : Rules) (d : CardDuel) (moves : List Move) : CardDuel := moves.foldl (step r) d
def fieldOf (p : Seat) : List String := p.field.map fun b => nameOf rules b.card
/-- The first player uses Shatter on Hedge Watcher, and the other player answers with Hushbell. -/
def rung (r : Rules) : CardDuel :=
  after r (table_ r ["Shatter","Tin Soldier","Sandman"] [] ["Hedge Watcher"] [] ["Hushbell"]) [.play (id_ "Shatter") (.body 11),.use .set 31 (id_ "Hushbell") 0 (.link 0)]
/-- The first player answers the bell with Sandman. -/
def slept (r : Rules) : CardDuel := after r (rung r) [.use .hand (id_ "Sandman") (id_ "Sandman") 0 (.link 1)]
/-- Black Sun removes a Toll Keeper of each player. The last effect on the chain belongs to the other player, so this player draws first. -/
def sun (r : Rules) : CardDuel := after r (table_ r ["Black Sun"] ["Toll Keeper"] ["Toll Keeper"] []) [.play (id_ "Black Sun")]
/-- An attack, and Fair Wind sends the attacker home before the hit. -/
def wind (r : Rules) : CardDuel := after r (table_ r [] ["Tin Soldier"] [] [] ["Fair Wind"]) [.attack 1 none,.use .set 31 (id_ "Fair Wind") 0 (.body 1)]
/-- Change one card of the game by its name. -/
def alter (n : String) (f : Card → Card) (r : Rules := rules) : Rules := {r with cards := r.cards.modify (id_ n) f}

/-- The first version of Ember Mote. It came back for one point of life, as often as its player wanted, and a second card turned each Kiln unit into damage. -/
def mouth : Card := {name := "Ash Mouth",kind := .unit,attack := 5,clan := 1,cost := 3,abilities := [{moment := .act,pays := [.use .field 1 (unitOf 1)],does := [.burn 14]}]}
def hot : Rules := let r := alter "Ember Mote" fun c => {c with abilities := [{moment := .act,source := .grave,pays := [.life 1],does := [.arrive]}]}; {r with cards := r.cards.push mouth}
/-- Ash Mouth beside the Ember Mote of today. -/
def warm : Rules := {rules with cards := cards.push mouth}
def ash : Nat := cards.size
/-- Ember Mote returns and burns, again and again, until the other player has no life. -/
def furnace (r : Rules) : CardDuel :=
  let d : CardDuel := table_ r [] [] [] []
  let d := {d with a := {d.a with grave := [id_ "Ember Mote"],field := [{id := 1,card := ash,attack := 5,health := 1,most := 1}]}}
  (List.range 15).foldl (init := d) fun d _ => after r d [.use .grave (id_ "Ember Mote") (id_ "Ember Mote") 0,.use .field 1 ash 0]

/-! ## The game as one value. Tuning used seeds below 1000000, and the checks use other seeds. -/

/-- A starting deck: the common cards of the full deck, the first card of its vault and some Hushbells as gifts. Common cards of the guild and of the table fill the gaps. -/
def startersOf (r : Rules) (bells : Nat) : List Entry := decks.map fun e =>
  let common (c : Nat) := (r.cards[c]?).any (·.rank = 0)
  let own := List.replicate bells (id_ "Hushbell") ++ e.deck.cards.filter common
  let more := (Design.pool r ((clans e).headD 0)).filter common
  let full := (more ++ more ++ more).foldl (fun l c => if l.length < size && l.count c < ((r.cards[c]?).elim 0 (·.copies)) then c :: l else l) own
  {e with deck := {e.deck with cards := full,vault := e.deck.vault.take 1}}
def starters : List Entry := startersOf rules 1
/-- The first starting decks. They had no bell, and Sandman, Greenhouse and Silver Duke were rare cards. -/
def poorStart : List Entry := startersOf (["Greenhouse","Sandman","Silver Duke"].foldl (fun r n => alter n ({· with rank := 1}) r) (alter "Bellows Sprite" ({· with rank := 0}))) 0

def wave (fair : Bool) : Array Card := #[
  {u 3 "Moon Hound" (if fair then 5 else 26) [once .leave (if fair then [.draw 1,.bleed 12] else [.draw 2])] with wave := 1},
  {u 2 "Root Mother" (if fair then 5 else 22) [once .enter (if fair then [.heal 2] else [.draw 2])] with wave := 1},
  {u 1 "Bottle Imp" (if fair then 9 else 20) [once .act [.arrive] .none .hand [] (if fair then [{filter := {clan := 1},least := 1}] else [])] with wave := 1},
  {u 4 "Twin Page" (if fair then 8 else 20) [if fair then once .leave [.draw 1] else once .enter [.draw 2]] with wave := 1}]

def fresh : Nat := 5000000
def runs : Nat := 2000
/-- The game with its seeds. All checks below read this value, and a faulty game runs through the same checks. -/
def game : Design := .of rules decks starters (wave true) words 25 7 15 fresh runs
/-- The game with the first version of the new cards. -/
def draft : Design := game.change ({· with release := wave false})
/-- A version in which the Hounds bite too hard. -/
def rabid : Design := game.change ({· with rules := {rules with cards := cards.map fun c => if c.clan = 3 && c.kind == .unit then {c with attack := c.attack+25} else c}})

def judged (b : Band) (l : List Report) : Verdict := b.judge (l.countP (·.won == some true)) l.length
def opened (l : List Report) : List Report := l.map fun x => {x with won := x.won.map (· == x.began)}
def pairs : Band := ⟨36/100,64/100⟩
def even : Band := ⟨43/100,57/100⟩
def seconds (g : Design) (l : List Report) : List Nat := l.map (·.seconds g.move g.think)
/-- The longest time that a player waits for one turn of the other one. -/
def waits (g : Design) : List Nat := g.reports.map fun x => x.longest*g.move + g.think

/-! ## Checks. Each one is a question about any design. -/

def legal (g : Design) : Bool := (g.decks ++ g.starters).all (legalDeck g.rules)
def clear (g : Design) : Bool := g.rules.unclear g.words == []
def bellSaves (g : Design) : Bool := fieldOf (after g.rules (rung g.rules) [.pass]).b == ["Hedge Watcher"]
def limited (g : Design) : Bool := (g.rules.turnLimit? (List.range g.rules.cards.size)).isSome
def burns (g : Design) : Bool := (furnace g.rules).result == some (.won false)
def calm (g : Design) : Bool := g.reports.all fun x => !x.endless && x.longest ≤ 20
def noMatterWho (g : Design) : Bool := judged ⟨45/100,55/100⟩ (opened g.reports) == .inside
/-- What the first player would gain with a card in the first turn. -/
def perk (g : Design) : Rat := g.opening {g.rules with firstDraw := true} - g.opening g.rules
def dear (g : Design) : Bool := 8/100 ≤ perk g
def fairPairs (g : Design) : Bool := lopsided g.who (look g.rates) pairs == []
def fairDecks (g : Design) : Bool := g.who.all fun i => judged even (g.duels.get.of_ i) == .inside
def eachWins (g : Design) : Bool := g.who.all fun i => g.who.any fun j => 1/2 < look g.rates i j
def houndsRule (g : Design) : Bool := even.high < g.duels.get.mean 0
def length_ (g : Design) : Bool := 8/10 ≤ within 300 1200 (seconds g g.reports)
def patientWait (g : Design) : Bool := 95/100 ≤ within 0 90 (waits g)
def hope (g : Design) : Bool := 1/5 ≤ share g.reports (·.comeback 10)
def noEarlyEnd (g : Design) : Bool := share g.reports (·.by 3) ≤ 1/1000
def noLostStart (g : Design) : Bool := share g.reports (·.nongame 3 2) ≤ 1/100

/-- The share of the turns with five moves or more in which the other player could answer. -/
def openTurns (g : Design) : Rat := let l := g.reports.flatMap fun x => x.log.filter (5 ≤ ·.moves); (l.countP (0 < ·.chances) : Nat)/(max l.length 1 : Nat)
/-- A player who uses a silence only for a danger that is worth this many points more than the card itself. With -90 the silence answers the first effect, and with 5000 it stays unused. -/
def holding (e : Entry) (points : Int) : Entry := {e with style := {e.style with save := e.style.save.map fun (c,_) => (c,points)}}
/-- What the wait brings, as the mean over all decks and opponents: use a silence at once, keep it for a great danger, or never use it. -/
def waiting (g : Design) : Dial := g.dialField 300 [-90,300,5000] holding fun a => if a = -90 then 1100 else 200
def waitPays (g : Design) : Bool := (waiting g).verdict 0 2 == .inside 300
def silences : List Nat := [id_ "Hushbell",id_ "Sandman"]
/-- For each deck, cards that leave for more silences and cards that come for fewer, the first ones first. -/
def spare : List (List (String × Nat) × List (String × Nat)) := [
  ([("Rake",1),("Fair Wind",1),("Howl",1)],[("Tin Soldier",3)]),([("Fair Wind",1),("Rake",1),("Tin Soldier",1),("Old Stump",1)],[("Shatter",2)]),
  ([("Rake",1),("Tin Soldier",1),("Backdraft",1),("Shatter",1)],[("Fair Wind",2)]),([("Tin Soldier",2)],[("Clay Guard",3),("Straw Man",1)])]
/-- Deck `i` with `n` silences, first a bell, then a Sandman and so on. The other cards come from `spare`, so each list keeps the rules for decks. -/
def withSilences (i : Nat) (e : Entry) (n : Int) : Entry :=
  let n := n.toNat
  let (out,more) := spare.getD i default
  let rest := e.deck.cards.filter (!silences.contains ·)
  let rest := (l out).take (n+rest.length-size) |>.foldl (·.erase ·) rest
  {e with deck := {e.deck with cards := (List.range n).map (fun k => silences.getD (k%2) 0) ++ rest ++ (l more).take (size-n-rest.length)}}
-- All lists that the dial plays keep the rules for decks.
#guard decks.zipIdx.all fun (e,i) => (List.range 7).all fun n => legalDeck rules (withSilences i e n)
/-- The win rate of deck `i` without a silence, with the number that the search left in it, and with all six. The dial names no better number between them. -/
def bySilences (g : Design) (i : Nat) : Dial :=
  let now : Int := ((g.deck i).deck.cards.countP (silences.contains ·) : Nat)
  g.dialBeside i now [0,now,6] (withSilences i) fun a => if a = 0 then 800 else 1000
def isInside : Pull → Bool | .inside _ => true | _ => false
/-- At least `k` elements pass the test. The search stops when the answer is certain, because each test plays many duels. -/
def atLeast (test : Nat → Bool) : Nat → List Nat → Bool
  | 0,_ => true
  | k+1,l => match l with
    | [] => false
    | a :: rest => if rest.length < k then false else if test a then atLeast test k rest else atLeast test (k+1) rest
#guard [0,1,2,3,4].map (atLeast (· % 2 = 0) · [0,1,2,3]) == [true,true,true,false,false]
/-- The dials have one amount inside the range, so two standard deviations suffice. -/
def realCount (g : Design) : Bool := atLeast (fun i => isInside ((bySilences g i).verdict 0 2)) 3 g.who
def freeOfAnswers (g : Design) : Bool := g.who.all fun i => 1/5 ≤ against g.rules (withSilences i (g.deck i) 0) (g.others i) (g.n 100) g.seed

/-! First hands, exact -/

def handOf (e : Entry) (tests : List (Nat → Bool)) (ok : List Nat → Bool) (n : Nat := 5) : Rat := Deck.groupChance (Deck.groupSizes e.deck.cards tests) n ok
/-- A unit that needs no other card. -/
def starter (c : Nat) : Bool := (cards[c]?).any fun x => x.kind == .unit && x.pays == [] && c != id_ "Sandman"
/-- No unit to begin with. -/
def brick (e : Entry) : Rat := handOf e [starter] fun c => c.getD 0 0 = 0
/-- The Kiln starts its engine: a card that finds another one, and a unit that arrives for free. -/
def spark : Rat := handOf (decks.getD 2 default) [fun c => [id_ "Kiln Apprentice",id_ "Stoke"].contains c,fun c => [id_ "Bellows Sprite",id_ "Ember Mote",id_ "Relight"].contains c] fun c => 0 < c.getD 0 0 && 0 < c.getD 1 0

/-! Wins in one turn -/

def quick (g : Design) (i size_ : Nat) : List (List Nat) :=
  let e := g.deck i
  knockouts g.rules (e.deck.cards.filter fun c => (cards[c]?).any fun x => x.clan != 0 || c = id_ "Old Purse") e.deck.vault size_ 0 {e.style with beam := 6,depth := 14}
/-- A version in which the Hounds hit six times as hard and attack at once. -/
def wild : Design := game.change ({· with rules := {rules with cards := cards.map fun c => if c.clan = 3 && c.kind == .unit then {c with attack := 6*c.attack,traits := {c.traits with swift := true}} else c}})
def noQuickWin (g : Design) : Bool := g.who.all fun i => quick g i 4 == []
def quickHounds (g : Design) : Bool := quick g 0 3 != []

/-! Single cards -/

def noBomb (g : Design) : Bool := g.strongest.all (· ≤ 14/100)
def onlyLessons (g : Design) : Bool := g.unused.map (nameOf g.rules) == ["Clay Guard","Straw Man","Candle Boy"]
def ownFaces (g : Design) : Bool := g.everywhere.length ≤ 7
/-- Most attack of a unit for the cards that it uses: 23 alone, 28 with one more card, 34 with two or three. -/
def curve (c : Card) : Nat := match (c.pays ++ (c.abilities.filter (·.source == .vault)).flatMap (·.pays)).foldl (fun n p => match p with | .use _ k _ => n+k | _ => n) 0 with | 0 => 23 | 1 => 28 | _ => 34
def onCurve (g : Design) : Bool := g.rules.cards.all fun c => c.kind != .unit || c.attack ≤ curve c

/-! Search, a new release and the limit list -/

def goodLists (g : Design) : Bool := (g.gains 3 8 24 600).all (· < 8/100)
def fairRelease (g : Design) : Bool := (g.creep 3 2 200).all (· ≤ 8/100)
def strongRelease (g : Design) : Bool := 3 ≤ (g.creep 3 2 200).countP (8/100 < ·)
/-- The limit list allows two Old Purses and one Black Sun. This is the gain of a deck that breaks it with a third purse. -/
def overLimit (g : Design) : List Rat := g.who.map fun i =>
  let r := alter "Old Purse" ({· with copies := 3}) g.rules
  g.gainOf r i (slotIn r (g.deck i) (g.others i) (id_ "Old Purse") 1 (g.weakest i 2) 40 (g.seed+300000) 2).1 600
def purseLimit (g : Design) : Bool := 2/100 ≤ (overLimit g).sum/4

/-! The collection. The game gives cards for play. It sells no card that a player cannot earn. -/

def shards : List Nat := [0,60,240]
def daily : Nat := 70
/-- Shards for the cards that the starting deck lacks. -/
def priceOf (i : Nat) : Nat :=
  let own (e : Entry) := e.deck.cards ++ e.deck.vault
  ((own (starters.getD i default)).foldl (·.erase ·) (own (decks.getD i default)) |>.map fun c => shards.getD ((cards[c]?).elim 0 (·.rank)) 0).sum
/-- A careful player with a starting deck against a careless player with a full deck. -/
def skillFirst (g : Design) : Bool := g.skilled.all (1/2 ≤ ·)
/-- In the same field, a careful player with any deck stands above a careless one with any deck. -/
def skillAbove (g : Design) : Bool := g.ladders.get.all fun x => x.complete && x.overtakes == []
def startHolds (g : Design) : Bool := g.poor.all (1/4 ≤ ·)
def cardsHelp (g : Design) : Bool := g.poor.all (· ≤ 47/100)
def beginnersEven (g : Design) : Bool := g.beginners.all fun x => 4/10 ≤ x && x ≤ 6/10

/-! ## New players -/

def lessons : List (List Nat) := [
  l [("Tin Soldier",1),("Hedge Watcher",1)],l [("Toll Keeper",1),("Slag Golem",1)],l [("Rake",1)],l [("Old Stump",1),("Silver Duke",1)],l [("Loose Stone",1),("Barbed Path",1),("Pit Vine",1)],
  l [("Kiln Apprentice",1),("Fresh Trail",1),("Thorn Warden",1),("Greenhouse",1)],l [("Hushbell",1),("Sandman",1)],l [("Fair Wind",1),("Late Frost",1)],l [("Whelp",1),("Bellows Sprite",1)],
  l [("Ember Mote",1),("Relight",1)],l [("Night Runner",1),("Thorn Regent",1)]]
/-- The first plan showed all cards that arrive for free in one lesson. -/
def crowded : List (List Nat) := lessons.take 6 ++ [l [("Fair Wind",1),("Late Frost",1)],l [("Whelp",1),("Bellows Sprite",1),("Ember Mote",1)]]
/-- No lesson brings more than two new ideas. -/
def gentle (l : List (List Nat)) : Bool := (newIdeas rules l).all (·.length ≤ 2)
def slipsForgiven (g : Design) : Bool := g.slips.all (1/5 ≤ ·)
def skillCounts (g : Design) : Bool := g.slips.all (· < 42/100)

def flow : Flow := {quiet := 900,push := 1500,slack := 5,beats := [
  {name := "The empty chair",seconds := 70,role := .story,strain := 0,reward := "a guild and its deck",story := "The old judge has not come back from the kiln. Each guild claims the chair.",art := ["long glass table","four banners","low bell"]},
  {name := "Plain steel",seconds := 420,role := .teach,skill := "clash of units",strain := 2,reward := "Hedge Watcher",art := ["units as glass figures","crack of glass"]},
  {name := "Face down",seconds := 540,role := .teach,skill := "set an answer",strain := 3,reward := "Loose Stone and Pit Vine",art := ["dark card backs","held breath"]},
  {name := "A walk in the hedge",seconds := 90,role := .story,strain := 0,reward := "a table cloth",story := "The gardener found a glove of the judge. It is warm.",art := ["wet leaves","lantern"]},
  {name := "The bell rings twice",seconds := 540,role := .test,skill := "set an answer",strain := 5,reward := "Hushbell",art := ["two bells","chain of light between cards"]},
  {name := "Open the vault",seconds := 150,role := .rest,strain := 1,reward := "the first vault card",art := ["iron door","warm light"]},
  {name := "The chair",seconds := 600,role := .twist,skill := "clash of units",strain := 6,reward := "shards for a rare card",story := "The other player wears the second glove.",art := ["tall chair","all banners down"]}]}
/-- Duels between two careless players with starting decks. On the first evening each player has half of the life. -/
def firstDuels (g : Design) : List Report := (table {g.rules with life := g.rules.life/2} (g.starters.map g.careless) (g.n 40) g.seed).reports
def timeOf (percent : Nat) (g : Design) : Float := ((quantile percent (seconds g (firstDuels g))).getD 0).toFloat
def measuresOf (g : Design) : List Flow.Measure := ["Plain steel","Face down","The bell rings twice","The chair"].map fun beat => {beat,best := some (timeOf 5 g),usual := some (timeOf 50 g)}
def measures : List Flow.Measure := measuresOf game
def inTime (g : Design) : Bool := (flow.clashes (measuresOf g)).isEmpty

def now (g : Design) : List (String × Rat) := ("first",openers g.reports) :: g.decks.zipIdx.map fun (e,i) => (e.deck.name,g.duels.get.mean i)
/-- The rates of the last review: the mean rate of each deck and the share of the first player. -/
def marks : List Mark := [⟨"Hound",50/100,4/100⟩,⟨"Thorn",49/100,4/100⟩,⟨"Kiln",51/100,4/100⟩,⟨"Mirror",49/100,4/100⟩,⟨"first",49/100,3/100⟩]
def still (g : Design) : Bool := moved marks (now g) == []

/-! ## Faulty versions. Each one runs through the same check as the game and must fail. -/

def well : Card := {name := "Well",kind := .spell,copies := 20,worth := 1,abilities := [{moment := .play,source := .hand,does := [.draw 1]}]}
/-- Half of each deck draws the next card for free. -/
def wells : Design := game.change fun g => {g with rules := {rules with cards := cards.push well},decks := decks.map fun e => {e with deck := {e.deck with cards := List.replicate 20 cards.size ++ e.deck.cards.drop 20}}}
def withRules (r : Rules) : Design := game.change ({· with rules := r})
/-- The first version of the silences and leaders. Each copy of a silence worked, the bell cost eight points of life, and the leaders did not strike. -/
def first : Design := withRules (alter "Hushbell" (fun c => {c with abilities := [{moment := .answer [.link],source := .set,aim := .event,does := [.deny],pays := [.life 8]}]})
  (alter "Sandman" (fun c => {c with abilities := c.abilities.map ({· with needs := [],once := true})}) (["Hound King","Thorn Regent","Kiln Queen","Mirror Saint"].foldl (fun r n => alter n (fun c => {c with
    abilities := c.abilities.filter (·.moment != .enter)}) r) {rules with life := 86})))
def bare : Entry := {(decks.getD 0 default) with deck := {name := "bare",cards := List.replicate 40 (id_ "Rake")}}
/-- Decks of a card that does nothing here. The first player decides the duel, and neither a new card nor skill helps. -/
def blanks : Design := game.change ({· with decks := List.replicate 4 bare})
/-- Each deck has cups that hurt only the player who drinks them. A careful player leaves them in the hand. -/
def cups : Design := game.change fun g => {g with
  rules := {rules with cards := cards.push {name := "Bitter Cup",kind := .spell,abilities := [{moment := .play,source := .hand,does := [.bleed 90]}]}}
  decks := decks.map fun e => {e with deck := {e.deck with cards := List.replicate 10 cards.size ++ e.deck.cards.drop 10}}}
/-- The player who has units gets more of everything, so the first lead decides. -/
def rolling : Design := game.change fun g => {g with
  rules := {rules with cards := cards.push (u 0 "Snowball" 20 [{moment := .dawn,does := [.growAll 30,.draw 2]}])}
  decks := decks.map fun e => {e with deck := {e.deck with cards := List.replicate 40 cards.size,vault := []}}}
/-- The check, a faulty design and the number of duels for each pair. With few duels some checks fail for the good game too, and then a found fault shows nothing. So each number of duels lets the good game pass on
most seeds. -/
def faults : List (String × (Design → Bool) × Design × Nat) := [
  ("No table names a missing card or a card that nobody can play",(fun g => g.rules.issues == []),withRules {rules with chain := false},1),
  ("All eight lists keep the rules for decks",legal,game.change ({· with decks := decks.map fun e => {e with deck := {e.deck with cards := id_ "Black Sun" :: e.deck.cards.drop 1}}}),1),
  ("Two cards with the same words do the same",clear,game.change ({· with words := {}}),1),
  ("Hushbell saves the unit from Shatter",bellSaves,withRules (alter "Hushbell" fun c => {c with abilities := c.abilities.map ({· with does := [.draw 1]})}),1),
  ("The moves of a turn with any cards of the game have a limit",limited,withRules hot,1),
  ("Both cards together win in one turn from full life",burns,withRules warm,1),
  ("No turn of a simulated duel is endless or passes 20 moves",calm,wells,20),
  ("The first player wins between 45 and 55 percent",noMatterWho,withRules {rules with firstDraw := true},200),
  ("A card in the first turn would give the first player eight points or more",dear,blanks,250),
  ("Each pair of decks wins between 36 and 64 percent",fairPairs,rabid,150),
  ("Each deck wins between 43 and 57 percent against the other three",fairDecks,rabid,600),
  ("Each deck beats at least one other deck",eachWins,withRules {rules with cards := cards.map fun c => if c.clan = 3 then {c with attack := 0} else c},60),
  ("This check finds Hounds that bite too hard",houndsRule,game,150),
  ("Eight of ten duels take five to twenty minutes",length_,withRules {rules with life := 20},40),
  ("In 95 of 100 duels nobody waits longer than 90 seconds for one turn",patientWait,wells,20),
  ("At least a fifth of the winners were ten points behind in the second half",hope,rolling,100),
  ("At most one duel in a thousand ends in the first three turns",noEarlyEnd,withRules {rules with life := 5},60),
  ("At most one loser in a hundred makes less than two moves in three turns",noLostStart,withRules {rules with hand := 0,second := 0,gift := []},60),
  ("In half of the turns with five moves or more, the other player has a chance to answer",(fun g => 1/2 ≤ openTurns g),game.change ({· with decks := decks.zipIdx.map fun (e,i) => withSilences i e 0}),60),
  ("Nine of ten losers had a chance to answer in the duel",(fun g => 9/10 ≤ share g.reports (·.heard true)),withRules {rules with chain := false},40),
  ("A silence that waits for a great danger wins more than a silence at once or never",waitPays,first,1000),
  ("For three decks or more, the best number of silences lies between none and all six",realCount,first,1000),
  ("Each deck still wins a fifth of its duels without a silence",freeOfAnswers,game.change ({· with decks := bare :: decks.drop 1}),40),
  ("The search finds no win from full life with four cards",noQuickWin,wild,1),
  ("This check finds a win with three cards for wild Hounds",quickHounds,game,1),
  ("No card is worth fourteen points more than the mean of its deck",noBomb,withRules (alter "Black Sun" fun c => {c with abilities := [{moment := .play,source := .hand,does := [.destroyAll .foe,.draw 5,.burn 30]}]}),200),
  ("Only the three cards for beginners are in no full list",onlyLessons,game.change ({· with decks := decks.drop 1}),1),
  ("At most seven cards are in all lists",ownFaces,game.change ({· with decks := List.replicate 4 (decks.getD 3 default)}),1),
  ("A unit has at most 23 attack alone, 28 for one more card and 34 for more",onCurve,rabid,1),
  ("A short search gains less than eight points for each deck",goodLists,game.change ({· with rules := {rules with cards := cards ++ (wave false).map fun c => {c with attack := 40,abilities := [once .enter [.draw 4]]}},decks := decks.take 2}),150),
  ("No new card gains more than eight points for its guild",fairRelease,draft,60),
  ("This check finds three cards or more in the first version of the release",strongRelease,game,60),
  ("A third Old Purse gives the four decks two points or more on average, so the limit list has a reason",purseLimit,withRules (alter "Old Purse" fun c => {c with abilities := [{moment := .play,source := .hand,does := [.bleed 10]}]}),150),
  ("A careful player with a starting deck wins half of the duels or more against careless players with full decks",skillFirst,game.change ({· with starters := poorStart}),100),
  ("No full deck lifts a careless player above a careful one with a starting deck",skillAbove,game.change ({· with starters := List.replicate 4 bare}),60),
  ("A starting deck wins a quarter of its duels or more against the full decks",startHolds,game.change ({· with starters := List.replicate 4 bare}),40),
  ("A starting deck wins at most 47 of 100 duels against the full decks, so new cards help",cardsHelp,game.change ({· with starters := decks}),300),
  ("Starting decks win between 40 and 60 percent against each other",beginnersEven,game.change ({· with starters := bare :: starters.drop 1}),150),
  ("A careless player still wins one duel in five against a careful one",slipsForgiven,cups,200),
  ("A careless player wins less than 42 percent, so skill counts",skillCounts,blanks,200),
  ("No result moved since the last review",still,rabid,200),
  ("The simulation contradicts no time and no strain",inTime,withRules {rules with life := 1600},6)]
/-- The faulty versions on these seeds. Each answer should be `false`. -/
def broken (seed : Nat) : List (String × Bool) := ("No lesson brings more than two new ideas",gentle crowded) :: faults.map fun (label,check,g,n) => (label,check (g.again seed n))

/-! ## Brief -/

def brief : List (Brief Nat) := [
  ⟨1,"Rules and cards",[``rules,``cards,``game],[
    .sample "No table names a missing card or a card that nobody can play" (rules.issues == []),
    .sample "All eight lists keep the rules for decks" (legal game)]⟩,
  ⟨2,"Texts of the cards",[``words,``CardDuel.Card.text],[
    .sample "Two cards with the same words do the same" (clear game),
    .sample "No card has more than 36 words or eight lines of 30 letters" (cards.all fun c => c.words rules words ≤ 36 && c.lines rules 30 words ≤ 8),
    .review "Show each card for ten seconds. Ask what it does."]⟩,
  ⟨3,"Order of effects",[``sun,``wind,``CardDuel.legal_pass],[
    .sample "Black Sun takes both Toll Keepers, and both players draw" (let d := sun rules; d.a.field.isEmpty && d.b.field.isEmpty && d.a.hand.length = 1 && d.b.hand.length = 1),
    .sample "An attacker that went home hits nobody" ((wind rules).b.life = rules.life && (wind rules).a.hand == [id_ "Tin Soldier"]),
    .review "Watch whether players foresee both cases."]⟩,
  ⟨4,"Chain",[``rung,``slept],[
    .sample "Hushbell saves the unit from Shatter" (bellSaves game),
    .sample "Sandman acts before the bell, so Shatter works again" ((rung rules).chain.length = 2 && (rung rules).window == some false && fieldOf (slept rules).b == []),
    .review "Let two people play this chain with real cards and explain it to each other."]⟩,
  ⟨5,"Endless turns",[``TurnFlow.most_sound,``hot,``furnace],[
    .sample "The moves of a turn with any cards of the game have a limit" (limited game),
    .sample "The first Ember Mote feeds Ash Mouth" (hot.loops [id_ "Ember Mote",ash,id_ "Tin Soldier"] != []),
    .sample "Both cards together win in one turn from full life" (burns (withRules hot)),
    .sample "No turn of a simulated duel is endless or passes 20 moves" (calm game)]⟩,
  ⟨6,"First player",[``perk,``rules],[
    .sample "The first player wins between 45 and 55 percent" (noMatterWho game),
    .sample "A card in the first turn would give the first player eight points or more" (dear game),
    .review "Ask players which turn they want."]⟩,
  ⟨7,"Field of decks",[``decks,``fairPairs],[
    .sample "Each pair of decks wins between 36 and 64 percent" (fairPairs game),
    .sample "Each deck wins between 43 and 57 percent against the other three" (fairDecks game),
    .sample "Each deck beats at least one other deck" (eachWins game),
    .sample "This check finds Hounds that bite too hard" (houndsRule (rabid.again fresh 300))]⟩,
  ⟨8,"Length and waiting",[``seconds,``waits],[
    .sample "Eight of ten duels take five to twenty minutes" (length_ game),
    .sample "In 95 of 100 duels nobody waits longer than 90 seconds for one turn" (patientWait game),
    .review "Measure the seconds for a move and for the thoughts of a turn."]⟩,
  ⟨9,"Comebacks and lost starts",[``hope],[
    .sample "At least a fifth of the winners were ten points behind in the second half" (hope game),
    .sample "At most one duel in a thousand ends in the first three turns" (noEarlyEnd game),
    .sample "At most one loser in a hundred makes less than two moves in three turns" (noLostStart game)]⟩,
  ⟨10,"Held answers",[``waiting,``openTurns],[
    .sample "In half of the turns with five moves or more, the other player has a chance to answer" (1/2 ≤ openTurns game),
    .sample "Nine of ten losers had a chance to answer in the duel" (9/10 ≤ share game.reports (·.heard true)),
    .sample "A silence that waits for a great danger wins more than a silence at once or never" (waitPays game),
    .review "Ask players who held a silence whether the wait was exciting."]⟩,
  ⟨11,"Number of answers",[``withSilences,``bySilences,``Dial.verdict],[
    .sample "For three decks or more, the best number of silences lies between none and all six" (realCount game),
    .sample "Each deck still wins a fifth of its duels without a silence" (freeOfAnswers game),
    .review "Compare the silences in the lists of real players."]⟩,
  ⟨12,"First hands",[``brick,``spark],[
    .sample "At most one first hand in six has no unit to start with" (decks.all fun e => brick e ≤ 1/6),
    .sample "Between a quarter and a half of the first hands start the Kiln" (1/4 ≤ spark && spark ≤ 1/2)]⟩,
  ⟨13,"Wins in one turn",[``quick],[
    .sample "The search finds no win from full life with four cards" (noQuickWin game),
    .sample "This check finds a win with three cards for wild Hounds" (quickHounds wild)]⟩,
  ⟨14,"Worth of cards",[``noBomb,``onlyLessons],[
    .sample "No card is worth fourteen points more than the mean of its deck" (noBomb game),
    .sample "Only the three cards for beginners are in no full list" (onlyLessons game),
    .sample "At most seven cards are in all lists" (ownFaces game)]⟩,
  ⟨15,"Costs of cards",[``curve,``onCurve],[
    .sample "A unit has at most 23 attack alone, 28 for one more card and 34 for more" (onCurve game),
    .review "Compare the attack of each unit with the worth from the duels."]⟩,
  ⟨16,"Search for decks",[``goodLists,``Design.gains],[
    .sample "A short search gains less than eight points for each deck" (goodLists game),
    .review "Give the cards to ten good players for a week. Their lists replace the lists of the search."]⟩,
  ⟨17,"New release and limits",[``wave,``fairRelease,``overLimit],[
    .sample "No new card gains more than eight points for its guild" (fairRelease game),
    .sample "This check finds three cards or more in the first version of the release" (strongRelease (draft.again fresh 60)),
    .sample "A third Old Purse gives the four decks two points or more on average, so the limit list has a reason" (purseLimit game)]⟩,
  ⟨18,"Collection",[``starters,``skillFirst,``priceOf],[
    .sample "A starting deck wins a quarter of its duels or more against the full decks" (startHolds game),
    .sample "A careful player with a starting deck wins half of the duels or more against careless players with full decks" (skillFirst game),
    .sample "This check finds the first starting decks" (!skillFirst ((game.change ({· with starters := poorStart})).again fresh 100)),
    .sample "No full deck lifts a careless player above a careful one with a starting deck" (skillAbove game),
    .sample "A starting deck wins at most 47 of 100 duels against the full decks, so new cards help" (cardsHelp game),
    .sample "Starting decks win between 40 and 60 percent against each other" (beginnersEven game),
    .sample "Two weeks of play pay for each of the four decks" (game.who.all fun i => priceOf i ≤ 14*daily),
    .review "Ask new players whether a loss felt bought."]⟩,
  ⟨19,"New players",[``lessons,``slipsForgiven,``CardDuel.newIdeas],[
    .sample "No lesson brings more than two new ideas" (gentle lessons),
    .sample "A careless player still wins one duel in five against a careful one" (slipsForgiven game),
    .sample "A careless player wins less than 42 percent, so skill counts" (skillCounts game)]⟩,
  ⟨20,"Saved results",[``marks,``now],[.sample "No result moved since the last review" (still game)]⟩,
  ⟨21,"Flow of the first evening",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" (flow.clashes measures).isEmpty,
    .review "Watch a new player for one evening. Write down each question."]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (rules,decks,starters,lessons)
def fit : Brief.Basis := .fitted "The limit was set after the simulation showed the value."
/-- A limit that replaced another one after a failure. -/
def after_ (first : String) : Brief.Basis := .fitted s!"The first wish was {first}. The simulation did not show it, so the limit moved."
def wish : Brief.Basis := .assumed "A choice of the designer. No play test supports it yet."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Trusts that each card works.",[.limit "No table names a missing card or a card that nobody can play" (.derived [``rules] "Such a card breaks the game."),
    .limit "All eight lists keep the rules for decks" (.derived [``legalDeck] "The game refuses other lists.")],[]⟩,
  ⟨2,"Reads a card and knows what it does.",[.limit "Two cards with the same words do the same" (.derived [``cards] "Words with two meanings make an unfair game."),
    .limit "No card has more than 36 words or eight lines of 30 letters" fit],["A card with 36 words is long for a new player, and Hushbell needs all of them. The texts come from the data, and no editor has read them."]⟩,
  ⟨3,"Foresees the end of a play.",[.limit "Black Sun takes both Toll Keepers, and both players draw" (.derived [``CardDuel.run] "Units that fall together leave together, and each text acts."),
    .limit "An attacker that went home hits nobody" (.derived [``CardDuel.meet] "The hit needs the attacker on the field.")],["The two examples do not show all pairs of cards."]⟩,
  ⟨4,"Enjoys the moment when the last answer counts.",[.limit "Hushbell saves the unit from Shatter" (.derived [``CardDuel.resolve] "A denied effect does nothing."),
    .limit "Sandman acts before the bell, so Shatter works again" (.derived [``CardDuel.run] "The last answer acts first.")],
    ["A player can answer only an event of the other player, never an own one.","The game chooses the cards for a cost by itself. It once took Sandman for Shatter, so this card now has a high worth."]⟩,
  ⟨5,"Never waits for a turn without an end.",[.limit "The moves of a turn with any cards of the game have a limit" (.derived [``TurnFlow.most_sound] "Then no order of moves goes on for ever."),
    .limit "The first Ember Mote feeds Ash Mouth" fit,.limit "Both cards together win in one turn from full life" fit,.limit "No turn of a simulated duel is endless or passes 20 moves" fit],
    ["No proof shows that the engine keeps the flows of the limit."]⟩,
  ⟨6,"Does not care who begins.",[.limit "The first player wins between 45 and 55 percent" wish,.limit "A card in the first turn would give the first player eight points or more" fit],[]⟩,
  ⟨7,"Finds a deck for each taste and an answer to each deck.",[.limit "Each pair of decks wins between 36 and 64 percent" fit,.limit "Each deck wins between 43 and 57 percent against the other three" fit,
    .limit "Each deck beats at least one other deck" (.fitted "The first limit was that the Hounds beat the Kiln in more than 51 of 100 duels. A change of the lists moved this match, so the new limit asks for one good match for each deck."),.limit "This check finds Hounds that bite too hard" fit],
    ["Seven common cards are in all four lists, so the decks share a third of their cards.","In 6000 duels the Mirror wins 53 percent against Thorn, its best match. In an equilibrium of the four rates one guild often gets no share, and the guild changes with the seeds. So a field of players who only want to win can lose one guild."]⟩,
  ⟨8,"Finishes a duel in a quarter of an hour.",[.limit "Eight of ten duels take five to twenty minutes" fit,.limit "In 95 of 100 duels nobody waits longer than 90 seconds for one turn" wish],["The seconds for a move are a guess. A chain with a person takes longer."]⟩,
  ⟨9,"Still hopes after a bad start.",[.limit "At least a fifth of the winners were ten points behind in the second half" fit,.limit "At most one duel in a thousand ends in the first three turns" (after_ "no such duel at all"),
    .limit "At most one loser in a hundred makes less than two moves in three turns" wish],["In about one of four duels the leader of the third turn stays the leader to the end."]⟩,
  ⟨10,"Holds the breath over a card that lies face down.",[.limit "In half of the turns with five moves or more, the other player has a chance to answer" wish,.limit "Nine of ten losers had a chance to answer in the duel" wish,
    .limit "A silence that waits for a great danger wins more than a silence at once or never" wish],
    ["In the first version an early answer was always best. Now one silence works in a duel, a bell strikes harder in a full grave, and each guild has a leader whose arrival is a great danger.",
    "The wait gains about two points over a silence at once, as a mean over the decks. A player hardly feels this, and only a play test can show it. The dial does not say which danger is great enough for each deck."]⟩,
  ⟨11,"Thinks about how many answers the deck needs.",[.limit "For three decks or more, the best number of silences lies between none and all six" wish,.limit "Each deck still wins a fifth of its duels without a silence" fit],
    ["In the first version each more answer helped each deck, up to all five. Now the two to four silences of our lists win more than none and more than six in most decks. The numbers between were not compared.","The dial counts the silences only. The traps against units have no such test yet."]⟩,
  ⟨12,"Has something to do from the start.",[.limit "At most one first hand in six has no unit to start with" fit,.limit "Between a quarter and a half of the first hands start the Kiln" fit],
    ["The game has no new cards for a bad first hand."]⟩,
  ⟨13,"Never loses before the first own turn counts.",[.limit "The search finds no win from full life with four cards" wish,.limit "This check finds a win with three cards for wild Hounds" fit],
    ["The search starts from an empty field and reads no cards from the deck. It does not prove that no such hand exists."]⟩,
  ⟨14,"Is glad about each card.",[.limit "No card is worth fourteen points more than the mean of its deck" fit,.limit "Only the three cards for beginners are in no full list" fit,.limit "At most seven cards are in all lists" fit],
    ["Seven cards are in all lists. A real field would call them staples.","The worth from drawn cards depends on the length of a duel."]⟩,
  ⟨15,"Feels that a strong unit asks for something.",[.limit "A unit has at most 23 attack alone, 28 for one more card and 34 for more" (after_ "21 attack for a unit alone")],["The curve reads the attack only and not the text."]⟩,
  ⟨16,"Finds an own list that is not much better than ours.",[.limit "A short search gains less than eight points for each deck" fit],
    ["The search is short and starts at our lists. An older version of the lists passed on some seeds and failed on another one, because one Black Sun was worth six points to the Kiln. Now the Kiln has it. Many real players find more."]⟩,
  ⟨17,"Wants a new card and keeps the old deck.",[.limit "No new card gains more than eight points for its guild" fit,.limit "This check finds three cards or more in the first version of the release" fit,
    .limit "A third Old Purse gives the four decks two points or more on average, so the limit list has a reason" (after_ "a gain below ten points for each deck, as a sign that the list needs no limit")],
    ["The numbers of the field moved after we wrote the release, and three of the new cards became too strong. Repeat this check after each change.","The card that Moon Hound draws when it leaves is worth far more than its attack. So the fair version pays twelve life for this card.","With a third Old Purse the decks gain four to five points on average, so the first players without a limit would all pack it.","The check adds one new card at a time. New cards can be stronger together."]⟩,
  ⟨18,"Enjoys the starting deck, and trusts skill more than cards.",[.limit "A careful player with a starting deck wins half of the duels or more against careless players with full decks" wish,
    .limit "This check finds the first starting decks" fit,.limit "No full deck lifts a careless player above a careful one with a starting deck" wish,
    .limit "A starting deck wins a quarter of its duels or more against the full decks" wish,.limit "A starting deck wins at most 47 of 100 duels against the full decks, so new cards help" fit,
    .limit "Starting decks win between 40 and 60 percent against each other" fit,.limit "Two weeks of play pay for each of the four decks" wish],
    ["The first starting decks won only one duel in five. Their players lost to careless players with full decks. Now Sandman, Greenhouse and Silver Duke are common cards, and each starting deck has one Hushbell. The Bellows Sprite is not in the starting deck of the Kiln, because this deck won 58 percent against the other starting decks.",
    "Careless means that one move in four is random. A real beginner makes other mistakes, so skill can count for less than here.",
    "The first pool of common cards could not fill a starting deck. Three plain cards close this gap, and no full list plays them."]⟩,
  ⟨19,"Learns the chain without a rule book.",[.limit "No lesson brings more than two new ideas" wish,.limit "A careless player still wins one duel in five against a careful one" wish,
    .limit "A careless player wins less than 42 percent, so skill counts" fit],["The first plan showed all cards that arrive for free in one lesson, with three new ideas. Now eleven lessons replace nine, so the first evening shows only a part of them.","A careless player makes random moves. A real new player makes other mistakes."]⟩,
  ⟨20,"Finds the game as it was after a repair.",[.limit "No result moved since the last review" fit],[]⟩,
  ⟨21,"Wants a second evening.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 21) rows
  -- Most checks play thousands of duels. Each of these gets a broken version of the game in place of many small changes.
  -- Each faulty version runs through the same check as the game.
  guardBriefSamples rows ``brief (broken := broken fresh)
    (tools := [``runs,``fresh])
  guardBriefMap rows (Brief.DuelTopic.cards ++ Brief.DuelTopic.answers ++ Brief.MapTopic.direction) [("Rules and cards",[1]),("Texts of the cards",[2]),("Order of effects",[3]),("Chain",[4]),
    ("Endless turns",[5]),("First player",[6]),("Field of decks",[7]),("Length and waiting",[8]),("Comebacks and lost starts",[9]),("Held answers",[10]),("Number of answers",[11]),("First hands",[12]),
    ("Wins in one turn",[13]),("Worth of cards",[14]),("Costs of cards",[15]),("Search for decks",[16]),("New release and limits",[17]),("Collection",[18]),("New players",[19]),("Saved results",[20]),("Flow of play",[21])]
  guardBriefFlow aims 21 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 21)
end GamelibTest.CourtOfGlass
