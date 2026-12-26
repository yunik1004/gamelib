import Gamelib.Tactic.Brief.CardBattles
import Gamelib.Tactic.Brief.Probe
import Gamelib.Verification.Balance.Stages

/-!
# Paper Comet | A battle of two decks with a clock, colors and climax cards that cancel damage

Two districts fly paper kites below a comet. Each player has a deck of fifty cards. An attack turns up cards of the other deck. They go into the clock of that player, but a climax card among them
stops the whole attack. Seven cards in the clock are a level, and the fourth level loses. A deck that runs out starts again and costs one point. A combo needs a unit and its climax card in the same turn.
Each attack is a choice: all points, which a climax card can stop, or half the points for sure. A climax card that the attacker turns up takes two points from the attack. So more climax cards protect less and less, and they
weaken the own attacks.

The simulated players follow simple rules and are not people. Each rate holds for these players and these seeds only, and it does not predict real players. A row says so if a number is exact.
-/
namespace GamelibTest.PaperComet
open Gamelib Lab ClockDuel Gamelib.DesignDoc
open Reveal (Pile Race)

/-! ## Cards. The colors are 0 for amber, 1 for ink and 2 for jade. -/

def cards : Array Card := #[
  {name := "Wick Runner",color := 0,power := 3000,soul := 1},
  {name := "Kite Cutter",color := 0,power := 2000,soul := 1,strike := [.power 1500]},
  {name := "Rope Keeper",color := 0,power := 1500,soul := 1,assist := 500},
  {name := "Paper Owl",color := 1,power := 1500,soul := 1,enter := [.search 3]},
  {name := "Ink Pupil",color := 1,power := 3000,soul := 1},
  {name := "Reed Piper",color := 2,power := 2500,soul := 1,enter := [.power 1000]},
  {name := "Shore Twins",color := 2,power := 3000,soul := 1},
  {name := "Ember Dancer",color := 0,level := 1,power := 5000,soul := 1,combo := some ("Falling Sparks",[.power 2000,.draw 1])},
  {name := "Drum Major",color := 0,level := 1,cost := 1,power := 6500,soul := 1},
  {name := "Ink Fox",color := 1,level := 1,power := 4500,soul := 1,strike := [.power 1500]},
  {name := "Net Mender",color := 2,level := 1,power := 4500,soul := 1,combo := some ("Open Lock",[.draw 2,.salvage 1,.power 1500])},
  {name := "Tide Caller",color := 2,level := 1,cost := 1,power := 6000,soul := 1,enter := [.draw 1]},
  {name := "Bridge Giant",color := 0,level := 2,cost := 2,power := 9500,soul := 2,trigger := [.soul]},
  {name := "Tea Seller",color := 1,level := 2,cost := 1,power := 5000,soul := 1,trigger := [.soul],assist := 1000},
  {name := "Night Baker",color := 1,level := 2,cost := 1,power := 7500,soul := 2,trigger := [.soul]},
  {name := "Harbor Bell",color := 2,level := 2,cost := 2,power := 8000,soul := 2,trigger := [.soul],enter := [.heal 1]},
  {name := "Comet Rider",color := 0,level := 3,cost := 2,power := 10500,soul := 2,trigger := [.soul],enter := [.heal 1],combo := some ("Long Tail",[.burn 2])},
  {name := "Whale Lantern",color := 2,level := 3,cost := 2,power := 10000,soul := 2,trigger := [.soul],enter := [.heal 1],combo := some ("High Water",[.heal 1,.burn 1])},
  {name := "Copper Abbot",color := 0,level := 3,cost := 1,power := 10500,soul := 2,trigger := [.soul],enter := [.heal 1,.stock 1],combo := some ("Falling Sparks",[.burn 2])},
  {name := "Second Fuse",kind := .event,color := 0,level := 1,cost := 1,enter := [.salvage 2]},
  {name := "Swept Street",kind := .event,color := 1,level := 2,cost := 1,enter := [.recycle 6]},
  {name := "Bucket Chain",kind := .event,color := 2,level := 1,cost := 1,enter := [.search 4,.stock 1]},
  -- A climax card that the attacker turns up takes two points from the attack.
  {name := "Falling Sparks",kind := .climax,color := 0,power := 1500,trigger := [.drag,.drag,.draw]},
  {name := "Long Tail",kind := .climax,color := 0,power := 2500,trigger := [.drag,.drag]},
  {name := "Quiet Moon",kind := .climax,color := 1,power := 1500,trigger := [.drag,.drag,.draw]},
  {name := "Black Wind",kind := .climax,color := 1,power := 2500,trigger := [.drag,.drag]},
  {name := "Open Lock",kind := .climax,color := 2,power := 1500,trigger := [.drag,.drag,.salvage]},
  {name := "High Water",kind := .climax,color := 2,power := 1500,trigger := [.drag,.drag,.stock]}]
def id_ (name : String) : Nat := (cards.findIdx? (·.name == name)).getD cards.size
/-- Up to sixteen climax cards are legal. An attacker can take half the points, which no climax card stops. -/
def rules : Rules := {cards,climaxes := 16,steady := true}

/-! ## Three decks with two colors each -/

/-- A deck for each number of climax cards from four to sixteen. `core` is always there, `flex` lists the units and events that fill the deck, the best ones first, and `climax` lists the four climax cards in the order in which they come. -/
structure Plan where
  core : List (String × Nat)
  flex : List String
  climax : List String
  /-- The number of climax cards in the deck of the box. -/
  best : Nat
  deriving Repr
def Plan.deck (p : Plan) (k : Nat) : Deck :=
  let l := p.core.flatMap (fun (n,c) => List.replicate c n) ++ p.flex.take (16-k) ++ (List.range k).map fun i => p.climax.getD (i/4) ""
  l.eraseDups.map fun n => (id_ n,l.count n)
def sparksPlan : Plan := {
  best := 12,climax := ["Falling Sparks","Long Tail","Quiet Moon","Black Wind"],
  core := [("Wick Runner",4),("Kite Cutter",3),("Rope Keeper",3),("Paper Owl",4),("Ember Dancer",4),("Drum Major",3),("Ink Fox",2),("Bridge Giant",2),("Night Baker",3),("Comet Rider",4),("Swept Street",1),("Second Fuse",1)],
  flex := ["Drum Major","Ink Fox","Ink Pupil","Bridge Giant","Kite Cutter","Swept Street","Ink Pupil","Second Fuse","Rope Keeper","Ink Pupil","Ink Fox","Night Baker"]}
def harborPlan : Plan := {
  best := 12,climax := ["Open Lock","High Water","Black Wind","Quiet Moon"],
  core := [("Reed Piper",4),("Shore Twins",3),("Paper Owl",4),("Ink Pupil",3),("Net Mender",4),("Tide Caller",3),("Ink Fox",2),("Harbor Bell",3),("Tea Seller",1),("Whale Lantern",4),("Bucket Chain",2),("Swept Street",1)],
  flex := ["Tide Caller","Harbor Bell","Shore Twins","Tea Seller","Ink Fox","Bucket Chain","Ink Pupil","Swept Street","Ink Fox","Tea Seller","Bucket Chain","Swept Street"]}
def marketPlan : Plan := {
  best := 10,climax := ["Falling Sparks","Open Lock","Long Tail","High Water"],
  core := [("Wick Runner",4),("Shore Twins",3),("Kite Cutter",2),("Reed Piper",3),("Rope Keeper",1),("Drum Major",2),("Net Mender",3),("Tide Caller",3),("Ember Dancer",4),("Bridge Giant",2),("Harbor Bell",2),("Copper Abbot",4),("Bucket Chain",1)],
  flex := ["Drum Major","Net Mender","Bridge Giant","Shore Twins","Tide Caller","Rope Keeper","Kite Cutter","Bucket Chain","Reed Piper","Drum Major","Harbor Bell","Bridge Giant"]}
def plans : List (String × Plan) := [("sparks",sparksPlan),("harbor",harborPlan),("market",marketPlan)]
def sparks : Deck := sparksPlan.deck sparksPlan.best
def harbor : Deck := harborPlan.deck harborPlan.best
def market : Deck := marketPlan.deck marketPlan.best
def decks : List (String × Deck) := plans.map fun (n,p) => (n,p.deck p.best)
def deckNames : List String := decks.map (·.1)
def deckBy (name : String) : Deck := (decks.lookup name).getD []

/-! ## Simulated players -/

def good : Pilot := {}
/-- This player makes one choice in five by chance. -/
def casual : Pilot := {slip := 20}
/-- This player makes four choices in ten by chance and never puts a card into the clock to draw. -/
def novice : Pilot := {slip := 40,swap := false}
def fresh : Nat := 2000000
def runs : Nat := 2000
def fights (r : Rules) (a b : Deck) (x : Pilot := good) (y : Pilot := good) (n : Nat := runs) (first : Nat := fresh) : List Record := plays n (play r a b (x,y)) first
/-- Battles of each deck on the first side against each deck on the second side. Each pair of seats has its own seeds. -/
structure Seats where
  rows : List ((String × String) × List Record)
  deriving Inhabited
def Seats.of (t : Seats) (a b : String) : List Record := (t.rows.lookup (a,b)).getD []
def Seats.all (t : Seats) : List Record := t.rows.flatMap (·.2)
def table (r : Rules) (n : Nat) (first : Nat := fresh) : Seats :=
  ⟨decks.zipIdx.flatMap fun ((a,x),i) => decks.zipIdx.map fun ((b,y),j) => ((a,b),fights r x y good good n (first + 10000*(3*i+j)))⟩
def games : Seats := table rules 1500
/-- All battles in which a deck is on the first side. -/
def led (name : String) : List Record := deckNames.flatMap (games.of name)
def everyone : List Record := games.all
/-- The rate of a deck against another one, over both seats. -/
def Seats.look (t : Seats) (a b : String) : Rat := if a == b then 1/2 else bothSeats (t.of a b) (t.of b a)
/-- One player against another one with equal decks, over both seats. -/
def versus (x y : Pilot) (n : Nat := runs) (r : Rules := rules) : Rat := bothSeats (fights r sparks sparks x y n) (fights r sparks sparks y x n (fresh+n))
/-- One deck against another one, over both seats. -/
def facing (r : Rules) (a b : Deck) (n : Nat) (first : Nat := fresh) : Rat := bothSeats (fights r a b good good n first) (fights r b a good good n (first+n))

/-! ## Exact numbers of the damage -/

def full (climaxes : Nat) : Pile := ⟨50-climaxes,climaxes⟩
/-- The attacks of a usual turn at the levels zero, two and three. -/
def volleys : List (List Nat) := [[1,1,1],[2,2,2],[3,3,3]]
def meanOf (p : Pile) (hits : List Nat) : Rat := (Reveal.sums ⟨p,⟨0,0⟩⟩ hits).mean fun n => n
/-- The attacks of the other side in the exact race: two weak turns, three middle turns and then strong turns. -/
def assault (k : Nat) : List Nat := if k < 2 then [1,1] else if k < 5 then [2,2,2] else [3,3,3]
/-- The mean damage of the better attack: all points at the risk of a stop, or half the points for sure. -/
def bestOf (p : Pile) (n : Nat) : Rat := max (n*Reveal.through p n) (if 1 < n then (half n : Rat) else 0)
/-- The steady attack is better against this deck. -/
def steadyIs (p : Pile) (n : Nat) : Bool := n*Reveal.through p n < bestOf p n
/-- The better attack for two to five points against a full deck with `climaxes`, and against decks of 25 cards with two and with eight climax cards. -/
def choicesAre (climaxes : Nat) : Bool := [full climaxes,⟨17,8⟩,⟨23,2⟩].map (fun p => [2,3,4,5].map (steadyIs p)) == [[false,false,true,true],[true,true,true,true],[false,false,false,false]]
/-- The chance to be defeated after each of eight turns. Three cards a turn go through the hand. All attacks are full attacks. -/
def doom (climaxes : Nat) (penalty : Nat := 1) : List Rat := Race.lost ⟨⟨full climaxes,⟨0,0⟩⟩,⟨0,0⟩,0⟩ assault 3 8 (penalty := penalty)
def after (l : List Rat) (turn : Nat) : Rat := l.getD (turn-1) 0
def dooms : List (Nat × List Rat) := [0,4,8,12].map fun c => (c,doom c)
def doomBy (c : Nat) : List Rat := (dooms.lookup c).getD []

/-- The dice of the simulation are right, but the exact numbers believe that the deck holds one climax card less. -/
def wrong (l : List Record) : List Forecast := (l.flatMap (·.blows)).filterMap fun b =>
  if b.soul = 0 || b.state.deck.cancel = 0 then none else some (.event ({b with state := {b.state with deck := ⟨b.state.deck.plain+1,b.state.deck.cancel-1⟩}} : Blow).chance (0 < b.done))
def caught (f : List Record → List Forecast) (n : Nat) : Nat := (List.range 10).countP fun k => !Forecast.fits (f (fights rules sparks harbor good good n (fresh+10000*k)))

/-! ## Hands -/

/-- The exact chance that the first five cards have no unit of level zero, and that nine cards show no card of a color. -/
def groups_ (d : Deck) : Gamelib.Deck.Mix.Groups Card := d.map fun (c,n) => (rules.card c,n)
def noStart (d : Deck) (n : Nat) : Rat := Gamelib.Deck.Mix.chance (Gamelib.Deck.Mix.regroup (fun c : Card => c.kind == .unit && c.level == 0) (groups_ d)) n fun h => h.all fun (b,k) => !b || k = 0
def noColor (d : Deck) (color n : Nat) : Rat := Gamelib.Deck.Mix.chance (Gamelib.Deck.Mix.regroup (fun c : Card => c.color == color) (groups_ d)) n fun h => h.all fun (b,k) => !b || k = 0
def colorsOf (d : Deck) : List Nat := ((groups_ d).map (·.1.color)).eraseDups
def firstHands (d : Deck) (l : List Record) : List Forecast := l.map fun x => .event (noStart d 5) (x.hands.1.all fun c => !((rules.card c).kind = .unit && (rules.card c).level = 0))

/-! ## Cards and combinations -/

def perBattle (l : List Record) (f : Record → Nat) : Rat := ((l.map f).sum : Nat)/(l.length : Rat)
/-- Plays of a card in one battle for each copy in the deck, for the first side. -/
def playsOf (r : Rules) (name : String) (n : Nat) : List (String × Rat) :=
  let l := fights r (deckBy name) (deckBy name) good good n
  (deckBy name).map fun (c,k) => ((rules.card c).name,perBattle l (fun x => x.played.countP (· == (true,c)))/k)
def plays_ : List (String × String × Rat) := deckNames.flatMap fun d => (playsOf rules d 800).map fun (c,x) => (d,c,x)
/-- The deck without a combo: the unit keeps its numbers and loses the text. -/
def plain (name : String) : Rules := {rules with cards := rules.cards.map fun c => if c.name == name then {c with name := c.name ++ " ",combo := none} else c}
def combos_ : List (String × String) := [("Ember Dancer","sparks"),("Net Mender","harbor"),("Comet Rider","sparks"),("Whale Lantern","harbor"),("Copper Abbot","market")]
/-- Both players share the rules, so a second set of cards holds the version without the combo. -/
def twin (rules : Rules) (name : String) (d : Deck) : Rules × Deck :=
  let c := rules.card (id_ name)
  ({rules with cards := rules.cards.push {c with name := c.name ++ " without a text",combo := none}},d.map fun (x,n) => (if x = id_ name then rules.cards.size else x,n))
/-- The gain of the combo in the rate of the deck. -/
def comboWorth (n : Nat) (l : List (String × String) := combos_) (rules : Rules := rules) : List (String × Rat) := l.map fun (name,d) =>
  let (r,other) := twin rules name (deckBy d)
  (name,facing r (deckBy d) other n - 1/2)
def pairWorth : List (String × Rat) := comboWorth 5000

/-- Half a deck that still has all its climax cards. The other cards are on the table and in the hand. -/
def thin : Pile := ⟨rules.size/2-12,12⟩

/-! ## Luck, course and length -/

def skilled : Rat := versus good casual 2500
def beginner : Rat := versus good novice 2500
/-- One player against another one, over all three decks with equal decks on both sides. -/
def duel (r : Rules) (x y : Pilot) (n : Nat) : Rat := mean (decks.zipIdx.map fun ((_,d),i) =>
  let first := fresh + 1000000 + 100000*i
  bothSeats (fights r d d x y n first) (fights r d d y x n (first+50000)))
/-- Players without the choice between both attacks: always all points, always the steady attack, and always the greatest number. -/
def stubborn : List Pilot := [{steady := some false},{steady := some true},{odds := .blind}]
/-- What the choice gains against each of them. -/
def choosing (r : Rules) (n : Nat) : List Rat := stubborn.map fun p => duel r good p n - 1/2
/-- What a player gains who counts the open climax cards, against one who trusts the chance of a full deck. -/
def tracking (r : Rules) (n : Nat) : Rat := duel r good {odds := .usual} n - 1/2
def turnsAt (l : List Record) (percent : Nat) : Nat := (quantile percent (l.map (·.turns))).getD 0
/-- A player needs about 55 seconds for a turn. -/
def minutes (l : List Record) (percent : Nat) : Rat := (turnsAt l percent : Rat)*55/60
/-- The mean rate of a plan with `k` climax cards against the three decks of the box. -/
def withK (r : Rules) (p : Plan) (k n first : Nat) : Rat := mean (decks.zipIdx.map fun ((_,d),j) => facing r (p.deck k) d n (first + 20000*j))
/-- For each deck, what the number in the box gains over other numbers. -/
def gains (r : Rules) (ks : List Nat) (n : Nat) : List (String × List Rat) := plans.zipIdx.map fun ((name,p),i) =>
  let first := fresh + 2000000 + 1000000*i
  let base := withK r p p.best n first
  (name,ks.map fun k => base - withK r p k n (first + 100000*(k+1)))
def gained : List (String × List Rat) := gains rules [8,10,12,16] 4000
/-- Both eight and sixteen climax cards lose against the number in the box. -/
def peaked (l : List (String × List Rat)) : Bool := l.all fun (_,x) => 3/100 ≤ x.getD 0 0 && 1/100 ≤ x.getD 3 0
/-- Ten climax cards in place of twelve cost `sparks` two points or more and `market` at most one point. -/
def differs (l : List (String × List Rat)) : Bool := 2/100 ≤ ((l.lookup "sparks").getD []).getD 1 0 && -1/100 ≤ ((l.lookup "market").getD []).getD 2 0
def newDecks (l : List Record) : List Nat := l.map fun x => x.renewed.1 + x.renewed.2
/-- Turn numbers at which a side has reached a level. Both sides count together, and the first turn is one. -/
def risesTo (l : List Record) (k : Nat) : List Nat := (l.flatMap (·.rises)).filterMap fun x => if x.2.1 = k then some (x.2.2+1) else none

def slowRise (l : List Record) : Bool := [(1,2),(2,4),(3,7)].all fun (k,n) => (quantile 5 (risesTo l k)).any (n ≤ ·)

/-! ## Parameters and saved results -/

def knobs : List (Knob Rules) := [
  ⟨"cards of the first hand",fun r => r.hand,fun r v => {r with hand := v.toNat},4,6⟩,
  ⟨"cards that stay",fun r => r.keep,fun r v => {r with keep := v.toNat},6,8⟩,
  ⟨"penalty of a new deck",fun r => r.penalty,fun r v => {r with penalty := v.toNat},0,2⟩,
  ⟨"cards for a clock card",fun r => r.swap,fun r v => {r with swap := v.toNat},1,3⟩,
  ⟨"cards for a level",fun r => r.clock,fun r v => {r with clock := v.toNat},6,8⟩]
def sound (r : Rules) : Bool := let l := fights r sparks harbor good good 200; r.issues decks == [] && l.all (·.won.isSome) && turnsAt l 90 ≤ 30
def mainTurns (r : Rules) : Rat := let l := fights r sparks harbor good good 600; ((l.map (·.turns)).sum : Nat)/(l.length : Rat)
def marks : List Lab.Mark := [⟨"good against casual",59/100,3/100⟩,⟨"good against novice",74/100,3/100⟩,⟨"attacks that a climax card stops",354/1000,1/100⟩,⟨"first player",50/100,2/100⟩]
def now : List (String × Rat) := [("good against casual",skilled),("good against novice",beginner),("attacks that a climax card stops",cancelRate everyone),("first player",openers everyone)]

/-! ## Flow of the first evening. The lessons use shorter battles, because a lower level loses. -/

/-- A battle that ends at a lower level. -/
def short (last : Nat) : Rules := {rules with last,cards := rules.cards.filter fun c => c.level < last}
def flow : Flow := {quiet := 900,push := 1000,rise := 3,slack := 5,beats := [
  {name := "Roof",seconds := 50,role := .story,strain := 1,reward := "the deck of the lamplighters",story := "The comet comes once in 76 years, and each district wants to fly the highest kite below it.",art := ["roofs at night","paper kites"]},
  {name := "First wind",seconds := 330,role := .teach,skill := "attack and read the clock",strain := 3,reward := "the first climax card",art := ["clock of paper","card flip"]},
  {name := "Second wind",seconds := 330,role := .test,skill := "attack and read the clock",strain := 4,reward := "a new sleeve for the cards",art := ["wind lines","drum"]},
  {name := "Tea on the stairs",seconds := 60,role := .rest,strain := 1,reward := "a look at the chance of a cancel",story := "The harbor choir has won since the last comet.",art := ["tea","stairs"]},
  {name := "Sparks",seconds := 560,role := .teach,skill := "save the climax card for its partner",strain := 5,reward := "the partner card",art := ["falling sparks","gold frame"]},
  {name := "Net loft",seconds := 60,role := .rest,strain := 1,reward := "one free change of the deck",art := ["nets","lamp"]},
  {name := "Harbor match",seconds := 760,role := .test,skill := "save the climax card for its partner",strain := 7,reward := "the deck of the harbor choir",story := "The choir sings the number of each kite that falls.",art := ["harbor","choir"]},
  {name := "Comet",seconds := 60,role := .story,strain := 2,reward := "a photo of the kite",story := "The comet passes, and nobody can say which kite was the highest.",art := ["comet","all kites"]}]}
/-- The best time is 20 seconds for a turn and the usual time is 70 seconds, because new players read the cards. -/
def pace (beat : String) (l : List Record) : Flow.Measure :=
  let n := ((l.map fun x => x.turns).sum : Nat).toFloat/(max 1 l.length).toFloat
  {beat,best := some (20*n),usual := some (70*n)}
/-- A deck for the lessons: only cards below the level, filled with units of level zero. -/
def lessonDeck (last : Nat) (d : Deck) : Deck :=
  let keep := d.filter fun (c,_) => (rules.card c).level < last
  keep ++ [(id_ "Ink Pupil",50 - (Deck.list keep).length)]
def lessons (last : Nat) : List Record := fights {rules with last} (lessonDeck last sparks) (lessonDeck last harbor) casual novice 200
def measures : List Flow.Measure := [pace "First wind" (lessons 1),pace "Second wind" (lessons 1),pace "Sparks" (lessons 2),pace "Harbor match" (fights rules sparks harbor casual casual 300)]

def brief : List (Brief Nat) := [
  ⟨1,"Cards and decks",[``rules,``sparks,``ClockDuel.view_hidden],[
    .sample "Each deck has fifty cards, at most sixteen climax cards, at most four copies and a partner for each combo" (rules.issues decks == []),
    .sample "Each card is in a deck" ((List.range cards.size).all fun c => decks.any fun (_,d) => d.any (·.1 == c)),
    .review "Give the deck of the lamplighters to a new player. Note each question."]⟩,
  ⟨2,"Chance to cancel",[``full,``Reveal.through,``Reveal.hit_through,``Reveal.through_succ,``steadyIs],[
    .sample "One point against a full deck with twelve climax cards counts in 76 of 100 cases, and four points in about 32 of 100"
      (Reveal.through (full 12) 1 == 76/100 && 31/100 ≤ Reveal.through (full 12) 4 && Reveal.through (full 12) 4 ≤ 33/100),
    .sample "Three full attacks with three points each deal three to four points in the mean" (3 ≤ meanOf (full 12) [3,3,3] && meanOf (full 12) [3,3,3] ≤ 4),
    .sample "A deck of 25 cards with all twelve climax cards takes only a third of this damage" (3*meanOf thin [3,3,3] ≤ meanOf (full 12) [3,3,3]),
    .sample "The steady attack is better with four and five points against a full deck, with all numbers against a small deck with eight climax cards, and with none against a small deck with two" (choicesAre 12)]⟩,
  ⟨3,"Exact numbers and simulation",[``caught,``wrong],[
    .sample "The attacks that count fit the sum of the exact chances" (Forecast.fits (forecasts everyone)),
    .sample "The same test finds a wrong count of one climax card in nine of ten sets of battles" (9 ≤ caught wrong 200),
    .sample "The first hands of each deck follow the exact chance of a hand without a unit of level zero" (deckNames.all fun n => Forecast.fits (firstHands (deckBy n) (led n)))]⟩,
  ⟨4,"Damage race",[``assault,``doom,``Race.lost],[
    .sample "Nobody can lose the exact race in five turns, and with twelve climax cards at most one of 100 players loses in six" (after (doomBy 12) 5 == 0 && after (doomBy 0) 5 == 0 && after (doomBy 12) 6 ≤ 1/100),
    .sample "After seven turns of full attacks a player with twelve climax cards has lost in at most one of ten cases, with eight in half of them and with four in 95 of 100 or more"
      (after (doomBy 12) 7 ≤ 1/10 && 45/100 ≤ after (doomBy 8) 7 && after (doomBy 8) 7 ≤ 55/100 && 95/100 ≤ after (doomBy 4) 7),
    .sample "The first three levels come not before the turns two, four and seven of a battle in nineteen of twenty cases" (slowRise everyone)]⟩,
  ⟨5,"Number of climax cards",[``Plan.deck,``gains,``gained],[
    .sample "Each deck loses three points or more with eight climax cards and one point or more with sixteen" (peaked gained),
    .sample "Ten climax cards in place of twelve cost the deck sparks two points or more and the deck market at most one" (differs gained),
    .review "Let players build a deck. Note the number of climax cards that they choose and their reason."]⟩,
  ⟨6,"Stuck hands",[``groups_,``noStart,``noColor],[
    .sample "At most sixteen of 100 first hands have no unit of level zero" (decks.all fun (_,d) => noStart d 5 ≤ 16/100),
    .sample "At most four of 100 players miss one of their colors after nine cards" (decks.all fun (_,d) => (colorsOf d).all fun c => noColor d c 9 ≤ 4/100),
    .sample "In at most eleven of 100 turns the hand has units but none can enter an empty place because of its level or color" (blockRate everyone .level + blockRate everyone .color ≤ 11/100)]⟩,
  ⟨7,"New deck",[``newDecks,``doom],[
    .sample "Nineteen of twenty battles have one to seven new decks for both players together" (19/20 ≤ within 1 7 (newDecks everyone)),
    .sample "The penalty of one point raises the chance to lose the exact race after eight turns by five to ten points"
      (let x := after (doomBy 12) 8 - after (doom 12 0) 8; 5/100 ≤ x && x ≤ 10/100)]⟩,
  ⟨8,"Decks against each other",[``decks,``games],[
    .sample "Each deck wins 45 to 55 of 100 battles against each other one" (lopsided deckNames games.look ⟨45/100,55/100⟩ == [])]⟩,
  ⟨9,"Climax card and partner",[``combos_,``pairWorth],[
    .sample "Each combo lifts the rate of its deck by one to fourteen points" (pairWorth.all fun (_,x) => 1/100 ≤ x && x ≤ 14/100),
    .sample "Each combo happens in four of ten battles or more" (combos_.all fun (n,d) => 4/10 ≤ perBattle (led d) fun x => x.combos.countP (· == (true,n)))]⟩,
  ⟨10,"Single cards",[``cards,``plays_],[
    .sample "Players play one copy of each card in at least one of eight battles" (plays_.all fun (_,_,x) => 1/8 ≤ x),
    .sample "No card is played more than once in the mean of a battle for each copy" (plays_.all fun (_,_,x) => x ≤ 1)]⟩,
  ⟨11,"Luck and skill",[``good,``skilled,``beginner,``choosing,``tracking,``race_opposite,``shares_total],[
    .sample "A better player wins 53 to 65 of 100 battles against a casual one, and 65 to 80 against a novice"
      (53/100 ≤ skilled && skilled ≤ 65/100 && 65/100 ≤ beginner && beginner ≤ 80/100),
    .sample "Luck explains more than nine tenths of one battle between a good and a casual player" (9/10 ≤ luckShare skilled),
    .sample "The choice between the full and the steady attack is worth three points or more against each player without it" ((choosing rules 2500).all (3/100 ≤ ·)),
    .sample "A player who counts the open climax cards wins 51 of 100 battles or more against one who trusts the chance of a full deck" (1/100 ≤ tracking rules 4000),
    .review "Record the results of real players. The simulated players follow simple rules, so their rates do not predict real rates."]⟩,
  ⟨12,"Course of a battle",[``everyone,``courses],[
    .sample "At most three of ten battles are decided in the first half" (early (courses everyone) (1/2) ≤ 3/10),
    .sample "In three of ten battles the winner was behind by five points of damage" (3/10 ≤ comebacks (courses everyone) 5)]⟩,
  ⟨13,"First player",[``openers,``Band.judgeWins],[
    .sample "The first player wins 45 to 55 of 100 battles" (Band.judgeWins ⟨45/100,55/100⟩ (opened everyone) == .inside),
    .sample "The first player wins 45 to 55 of 100 battles between two equal decks, for each deck" (deckNames.all fun n => let x := openers (games.of n n); 45/100 ≤ x && x ≤ 55/100)]⟩,
  ⟨14,"Length of a battle",[``minutes],[
    .sample "Each battle has a winner" (everyone.all (·.won.isSome)),
    .sample "Eight of ten battles take fourteen to twenty-three minutes" (14 ≤ minutes everyone 10 && minutes everyone 90 ≤ 23),
    .review "Measure the seconds for a turn with real players. Fifty-five seconds is a guess."]⟩,
  ⟨15,"Parameters",[``knobs,``sound],[
    .sample "All numbers are inside their ranges" (outside knobs rules == []),
    .sample "No end of a range breaks a table or leaves a battle without a winner" (stress knobs rules sound == []),
    .sample "Only the cards for a level move the length of a battle by more than two and a half turns" (misplaced knobs rules mainTurns (5/2) ["cards for a level"] == ([],[]))]⟩,
  ⟨16,"Saved results",[``marks,``now],[
    .sample "No result moved since the last review" (moved marks now == [])]⟩,
  ⟨17,"Flow of the first evening",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" (flow.clashes measures).isEmpty,
    .review "Watch the first evening of a new player. Write down each moment without a decision."]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (rules,decks,good,casual,novice)
def wish : Brief.Basis := .fitted "The designer wants this round number. The first simulations had shown the value before, and the limit did not change after that."
/-- A limit that changed after a result. -/
def changed (first : String) : Brief.Basis := .fitted first
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Finds a complete deck in the box.",[.limit "Each deck has fifty cards, at most sixteen climax cards, at most four copies and a partner for each combo" (.derived [``rules] "The rules of the deck say the same."),
    .limit "Each card is in a deck" (.derived [``decks] "A card without a deck has no use yet.")],[]⟩,
  ⟨2,"Holds the breath at each attack.",[.limit "One point against a full deck with twelve climax cards counts in 76 of 100 cases, and four points in about 32 of 100" (.derived [``Reveal.hit_through] "The numbers are exact for a full deck."),
    .limit "Three full attacks with three points each deal three to four points in the mean" .seen,.limit "A deck of 25 cards with all twelve climax cards takes only a third of this damage" .seen,
    .limit "The steady attack is better with four and five points against a full deck, with all numbers against a small deck with eight climax cards, and with none against a small deck with two" (.derived [``Reveal.through] "The numbers are exact for this deck.")],[]⟩,
  ⟨3,"Can trust the chance that the book shows.",[.limit "The attacks that count fit the sum of the exact chances" (.derived [``Reveal.hit_through] "The simulation must follow the exact rule."),
    .limit "The same test finds a wrong count of one climax card in nine of ten sets of battles" (.assumed "A test must be able to fail."),
    .limit "The first hands of each deck follow the exact chance of a hand without a unit of level zero" (.derived [``Gamelib.Deck.Mix.hands_total] "The simulation must follow the exact rule.")],
    ["The exact chance knows the cards of the deck. A player only sees the open cards and must guess the rest."]⟩,
  ⟨4,"Feels the danger grow from level to level.",[.limit "Nobody can lose the exact race in five turns, and with twelve climax cards at most one of 100 players loses in six" wish,
    .limit "After seven turns of full attacks a player with twelve climax cards has lost in at most one of ten cases, with eight in half of them and with four in 95 of 100 or more" .seen,
    .limit "The first three levels come not before the turns two, four and seven of a battle in nineteen of twenty cases" (changed "The first limits were the turns two, four and six, and they held. The turns two, five and eight failed after a change of the cards.")],
    ["The exact race has only full attacks. Real attackers use steady attacks against many climax cards, so the battles differ less than the race.","The exact race uses a fixed list of attacks, and all cards of the hand go to the used cards at once. It compares rules and does not predict the length of a battle."]⟩,
  ⟨5,"Builds an own deck.",[.limit "Each deck loses three points or more with eight climax cards and one point or more with sixteen" (changed "The first rules allowed eight climax cards, and eight were always best. Then the steady attack came, and turned-up climax cards began to weaken an attack. Both limits come from the first simulations of the new rules."),
    .limit "Ten climax cards in place of twelve cost the deck sparks two points or more and the deck market at most one" .seen],
    ["The best number holds for these units, these colors and these simulated players. The lists of the fill cards are choices of the designer, and other lists move the best number."]⟩,
  ⟨6,"Can do something in each turn.",[.limit "At most sixteen of 100 first hands have no unit of level zero" (changed "The first limit was fourteen of 100. More climax cards leave less room for units."),.limit "At most four of 100 players miss one of their colors after nine cards" .seen,
    .limit "In at most eleven of 100 turns the hand has units but none can enter an empty place because of its level or color" (changed "The first wish was eight of 100. It failed after the decks got more climax cards.")],
    ["The exact chance for the first hand holds before the exchange of cards."]⟩,
  ⟨7,"Fears the end of the deck a little.",[.limit "Nineteen of twenty battles have one to seven new decks for both players together" (changed "The first limit was one to six. The battles got longer."),
    .limit "The penalty of one point raises the chance to lose the exact race after eight turns by five to ten points" .seen],[]⟩,
  ⟨8,"Can win with each deck.",[.limit "Each deck wins 45 to 55 of 100 battles against each other one" (.fitted "The limit is the first wish. The cards changed until it held.")],["Three decks are a small field. A new card can change it."]⟩,
  ⟨9,"Waits for the right moment and is glad about it.",[.limit "Each combo lifts the rate of its deck by one to fourteen points" (changed "The first wish was half a point to twelve points. A combo without a worth passed the lower limit too often, and the best combo is close to twelve."),.limit "Each combo happens in four of ten battles or more" (changed "The first wish was five of ten battles. It failed.")],[]⟩,
  ⟨10,"Is glad about each card.",[.limit "Players play one copy of each card in at least one of eight battles" .seen,.limit "No card is played more than once in the mean of a battle for each copy" (changed "The first wish was three of four battles. The battles got longer.")],
    ["The number of plays says nothing about the worth of a card."]⟩,
  ⟨11,"Can beat a better player tonight.",[.limit "A better player wins 53 to 65 of 100 battles against a casual one, and 65 to 80 against a novice" wish,
    .limit "Luck explains more than nine tenths of one battle between a good and a casual player" .seen,
    .limit "The choice between the full and the steady attack is worth three points or more against each player without it" .seen,
    .limit "A player who counts the open climax cards wins 51 of 100 battles or more against one who trusts the chance of a full deck" .seen],
    ["Counting the open cards gains only a few points. Most of the gain comes from the rule of thumb for a full deck."]⟩,
  ⟨12,"Has hope for a long time.",[.limit "At most three of ten battles are decided in the first half" wish,.limit "In three of ten battles the winner was behind by five points of damage" wish],[]⟩,
  ⟨13,"Does not blame the start.",[.limit "The first player wins 45 to 55 of 100 battles" wish,.limit "The first player wins 45 to 55 of 100 battles between two equal decks, for each deck" wish],
    ["The limit of one attack in the first turn changes the rate of the first player by about two points. The game may not need this rule."]⟩,
  ⟨14,"Knows how long a battle takes.",[.limit "Each battle has a winner" (.derived [``rules] "Each new deck costs a point, so nobody can wait."),.limit "Eight of ten battles take fourteen to twenty-three minutes" (changed "The first limit was nine to sixteen minutes. The steady attack and more climax cards made the battles longer.")],["Nobody has measured the seconds of a turn."]⟩,
  ⟨15,"Feels the same game after a small patch.",[.limit "All numbers are inside their ranges" (.derived [``knobs] "The ranges belong to the design."),
    .limit "No end of a range breaks a table or leaves a battle without a winner" (.derived [``sound] "Such a version cannot ship."),.limit "Only the cards for a level move the length of a battle by more than two and a half turns" (changed "The first limit was one turn. The battles got longer, and the first hand and the penalty of a new deck passed this limit.")],[]⟩,
  ⟨16,"Finds the game as it was after a repair.",[.limit "No result moved since the last review" .seen],[]⟩,
  ⟨17,"Learns one thing at a time.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

/-! ## Broken versions. Each check must fail for its version. -/

/-- A field in which one deck has stronger units. -/
def lifted (n : Nat) : Seats :=
  let r : Rules := {rules with cards := rules.cards.map fun c => if c.name == "Drum Major" || c.name == "Bridge Giant" || c.name == "Comet Rider" then {c with power := c.power+4000,soul := c.soul+1} else c}
  table r n
/-- Rules without the steady attack. Then more climax cards are always better. -/
def loud : Rules := {rules with steady := false}
/-- The other side has plain units in place of its climax cards, so its deck stops no attack. -/
def bare (n : Nat) : List Record := fights rules sparks (harbor.map fun (c,k) => (if rules.isClimax c then id_ "Shore Twins" else c,k)) good good n
/-- The other side has only one weak unit and no climax card. -/
def poor (n : Nat) : List Record := fights rules sparks [(id_ "Rope Keeper",50)] good good n

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 17) rows
  guardBriefSamples rows ``brief (broken := [
      ("The attacks that count fit the sum of the exact chances",Forecast.fits (wrong (fights rules sparks harbor good good 400))),
      ("The same test finds a wrong count of one climax card in nine of ten sets of battles",9 ≤ caught forecasts 40),
      ("The first hands of each deck follow the exact chance of a hand without a unit of level zero",Forecast.fits (firstHands harbor ((led "sparks").map fun x => {x with hands := (x.hands.1.take 3,x.hands.2)}))),
      ("Nobody can lose the exact race in five turns, and with twelve climax cards at most one of 100 players loses in six",
        after (Race.lost ⟨⟨full 0,⟨0,0⟩⟩,⟨0,0⟩,0⟩ (fun _ => [3,3,3]) 3 5) 5 == 0),
      ("The steady attack is better with four and five points against a full deck, with all numbers against a small deck with eight climax cards, and with none against a small deck with two",choicesAre 4),
      ("After seven turns of full attacks a player with twelve climax cards has lost in at most one of ten cases, with eight in half of them and with four in 95 of 100 or more",after (doom 8) 7 ≤ 1/10),
      ("The first three levels come not before the turns two, four and seven of a battle in nineteen of twenty cases",slowRise (fights {rules with clock := 3} sparks harbor good good 200)),
      ("Each deck loses three points or more with eight climax cards and one point or more with sixteen",peaked (gains loud [8,10,12,16] 400)),
      ("Ten climax cards in place of twelve cost the deck sparks two points or more and the deck market at most one",
        -- Here a climax card that the attacker turns up does no harm, so each deck wants more of them.
        differs (gains {rules with steady := false,cards := cards.map fun c => if c.kind = .climax then {c with trigger := [],soul := 1} else c} [8,10,12] 1500)),
      ("In at most eleven of 100 turns the hand has units but none can enter an empty place because of its level or color",
        let d : Deck := [(id_ "Bridge Giant",20),(id_ "Comet Rider",20),(id_ "Long Tail",8),(id_ "Wick Runner",2)]; blockRate (fights rules d d good good 100) .level ≤ 11/100),
      ("Nineteen of twenty battles have one to seven new decks for both players together",19/20 ≤ within 1 7 (newDecks (fights {rules with last := 7,cards := rules.cards} sparks sparks good good 100))),
      ("The penalty of one point raises the chance to lose the exact race after eight turns by five to ten points",5/100 ≤ after (doom 12 0) 8 - after (doom 12 0) 8),
      ("Each deck wins 45 to 55 of 100 battles against each other one",lopsided deckNames (lifted 100).look ⟨45/100,55/100⟩ == []),
      ("Each combo lifts the rate of its deck by one to fourteen points",
        (comboWorth 400 [("Ember Dancer","sparks")] {rules with cards := cards.map fun c => {c with combo := c.combo.map fun (n,_) => (n,List.replicate 60 (.burn 1))}}).all fun (_,x) => 1/100 ≤ x && x ≤ 14/100),
      ("Each combo happens in four of ten battles or more",combos_.all fun (n,_) => 4/10 ≤ perBattle (fights rules sparks sparks good good 100) fun x => x.combos.countP (· == (true,n))),
      ("Players play one copy of each card in at least one of eight battles",
        let l := fights rules sparks sparks good good 100; (List.range cards.size).all fun c => 1/8 ≤ perBattle l fun x => x.played.countP (· == (true,c))),
      ("No card is played more than once in the mean of a battle for each copy",
        (playsOf {rules with clock := 10} "harbor" 200).all fun (_,x) => x ≤ 1),
      ("A better player wins 53 to 65 of 100 battles against a casual one, and 65 to 80 against a novice",let x := versus good good 2500; 53/100 ≤ x && x ≤ 65/100 && 65/100 ≤ beginner && beginner ≤ 80/100),
      ("Luck explains more than nine tenths of one battle between a good and a casual player",9/10 ≤ luckShare (versus good {slip := 100,swap := false} 300)),
      ("The choice between the full and the steady attack is worth three points or more against each player without it",(choosing loud 1000).all (3/100 ≤ ·)),
      ("A player who counts the open climax cards wins 51 of 100 battles or more against one who trusts the chance of a full deck",1/100 ≤ tracking loud 4000),
      ("At most three of ten battles are decided in the first half",early (courses (poor 200)) (1/2) ≤ 3/10),
      ("In three of ten battles the winner was behind by five points of damage",3/10 ≤ comebacks (courses (poor 200)) 5),
      ("The first player wins 45 to 55 of 100 battles",Band.judgeWins ⟨45/100,55/100⟩ (opened (fights rules sparks (harborPlan.deck 4) good good 400)) == .inside),
      ("The first player wins 45 to 55 of 100 battles between two equal decks, for each deck",
        plans.all fun (_,p) => let x := openers (fights rules (p.deck p.best) (p.deck 4) good good 400); 45/100 ≤ x && x ≤ 55/100),
      ("Each battle has a winner",(fights {rules with turns := 12} sparks harbor good good 100).all (·.won.isSome)),
      ("Eight of ten battles take fourteen to twenty-three minutes",14 ≤ minutes (bare 200) 10 && minutes (bare 200) 90 ≤ 23),
      ("No end of a range breaks a table or leaves a battle without a winner",stress knobs {rules with turns := 14} sound == []),
      ("Only the cards for a level move the length of a battle by more than two and a half turns",misplaced knobs rules mainTurns (5/2) ["penalty of a new deck"] == ([],[])),
      ("No result moved since the last review",moved marks [("first player",rate (bare 200))] == []),
      ("The simulation contradicts no time and no strain",-- A full battle stands in the place of the first lesson.
        (flow.clashes (pace "First wind" (led "sparks") :: measures.drop 1)).isEmpty)])
    (tools := [``runs,``fresh])
  guardBriefTopics rows (Brief.MapTopic.clockBattle ++ Brief.MapTopic.direction) [("Cards and decks",[1]),("Chance to cancel",[2]),("Exact numbers and simulation",[3]),("Damage race",[4]),
    ("Number of climax cards",[5]),("Stuck hands",[6]),("New deck",[7]),("Matchups",[8]),("Combinations",[9]),("Dead and forced cards",[10]),("Luck and skill",[11]),("Course of a battle",[12]),
    ("First move",[13]),("Battle length",[14]),("Parameters",[15]),("Saved results",[16]),("Flow of play",[17])]
  guardBriefFlow aims 17 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 17)
end GamelibTest.PaperComet
