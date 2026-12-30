import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! The usual kinds of card texts in duels with blocks and in duels with a front unit. Each kind has a case that works and one that does not. -/
namespace GamelibTest.CardDuelKeywords
open Gamelib Gamelib.CardDuel Lab

def life (d : CardDuel) : Nat × Nat := (d.a.life,d.b.life)

/-! ## Attacks of several units and mana from the table -/
namespace Ranks

def man (name : String) (attack health : Nat) (abilities : List Ability := []) (traits : Traits := {}) (cost : Nat := 2) : Card := {name,kind := .unit,cost,attack,health,abilities,traits,copies := 4}
def rite (name : String) (cost : Nat) (does : List Effect) (aim : Aim := .none) (more : List Ability := []) : Card := {name,kind := .spell,cost,copies := 4,abilities := {moment := .play,source := .hand,aim,does} :: more}
def cards : Array Card := #[
  {name := "Hill",kind := .spell,stay := .stands,ground := true,yields := [1],copies := 20},
  -- It rests when it comes to the table.
  {name := "Marsh",kind := .spell,stay := .stands,ground := true,yields := [1,2],copies := 20,abilities := [{moment := .when .sown,source := .stand,aim := .this,does := [.tire],hush := true}]},
  man "Bear" 2 2,man "Giant" 5 5,man "Snake" 1 1 [] {venom := true},
  -- A unit grows with each card that gives mana.
  man "Sower" 1 1 [{moment := .when .sown false .own,does := [.grow 1 1]}],
  man "Drummer" 1 3 [{moment := .when .attacks,does := [.lendAll .own {} 1]}],man "Sentry" 1 4 [{moment := .when .blocks,does := [.swell 2 0]}],
  man "Thief" 1 1 [{moment := .when .scores,does := [.draw 1]}],
  rite "Brawl" 1 [.brawl] (.pair (.unit .own) (.unit .foe)),rite "Tillage" 1 [.sow 1,.draw 1],rite "Trail" 2 [.place] (.card .deck {either := [0]}),
  -- It works from the grave too, and then it leaves the game. The other one can go for a new card.
  rite "Echo" 1 [.burn 2] .none [{moment := .act,source := .grave,pays := [.tint 2 [],.self],does := [.burn 2]}],
  rite "Relic" 3 [.burn 5] .none [{moment := .act,source := .hand,pays := [.tint 1 [],.self],does := [.draw 1]}],
  -- A weapon that stays when its unit falls.
  {name := "Axe",kind := .spell,stay := .stands,cost := 1,copies := 4,abilities := [{moment := .play,source := .hand,does := []},{moment := .act,source := .stand,pays := [.tint 1 []],aim := .unit .own,does := [.wear]}],
   auras := [{source := .stand,reach := .wearer,attack := 2}]},
  {name := "Mist",kind := .spell,cost := 1,plain := false,copies := 4,abilities := [{moment := .answer [.any],source := .hand,pays := [.tint 1 [],.self],does := [.cease]}]}]
def m : Rules := {cards,life := 20,hand := 7,second := 7,mana := 0,sources := true,ranks := true,mends := true,chain := true,both := true,watch := true,choose := true,slots := 40,covers := 40,full := 60,dry := true,order := true}
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
#guard m.issues == [] && m.unclear == []
def board (grounds : Nat) (hand mine theirs : List String) (their : List String := []) : CardDuel :=
  let lay (first : Nat) : List Cover := (List.range grounds).map fun i => {id := first+i,card := 0,turn := 1,up := true}
  ({turn := 3,fresh := 100,dice := Dice.ofSeed 1,a := {life := 20,hand := hand.map c,deck := [2,0,2,2],covers := lay 30,field := (m.line 1 (mine.map c)).map ({· with ready := true})}
    b := {life := 20,deck := [2,2,2],hand := their.map c,covers := lay 60,field := (m.line 11 (theirs.map c)).map ({· with ready := true})}} : CardDuel).refresh m
def can (d : CardDuel) (x : Move) : Bool := (legal m d).contains x
def go (d : CardDuel) (l : List Move) : Option CardDuel := l.foldlM (fun d x => if can d x then some (step m d x) else none) d
def ok (d : CardDuel) (l : List Move) (p : CardDuel → Bool) : Bool := (go d l).any p
def cast (name : String) (t : Target := .none) : Move := .play (c name) t
def stand (p : Seat) : List (Nat × Nat) := p.field.map fun b => (b.force,b.health)

-- Two units damage each other. Venom counts, and a unit that has gone does nothing.
#guard ok (board 1 ["Brawl"] ["Giant"] ["Bear"]) [cast "Brawl" (.of [.body 1,.body 11])] fun d => stand d.a == [(5,3)] && stand d.b == []
#guard ok (board 1 ["Brawl"] ["Snake"] ["Giant"]) [cast "Brawl" (.of [.body 1,.body 11])] fun d => stand d.a == [] && stand d.b == []
#guard !(legal m (board 1 ["Brawl"] ["Bear"] [])).contains (cast "Brawl") && (legal m (board 1 ["Brawl"] ["Bear"] [])) == (legal m (board 1 [] ["Bear"] []))
-- One more card that gives mana, and a unit that grows with each of them.
#guard ok (board 1 ["Hill","Hill","Hill","Tillage"] ["Sower"] []) [cast "Hill"] fun d => stand d.a == [(2,2)] && !can d (cast "Hill") && ok d [cast "Tillage",cast "Hill"] fun d => stand d.a == [(3,3)] && !can d (cast "Hill")
#guard ok (board 2 ["Trail"] ["Sower"] []) [cast "Trail" (.card 0)] fun d => stand d.a == [(2,2)] && d.a.covers.length = 3 && d.a.deck.length = 3
-- This card rests when it comes, and wakes up with its player.
#guard ok (board 0 ["Marsh","Tillage"] [] []) [cast "Marsh"] fun d => d.a.covers.map (·.rested) == [true] && !can d (cast "Tillage") && ok d [.pass,.pass] fun d => can d (cast "Tillage")
-- A unit that attacks helps all of them. One that blocks gets stronger, and one that hits the player draws.
#guard ok (board 0 [] ["Drummer","Bear"] []) [.attack 1 none,.attack 2 none,.pass] (fun d => life d == (20,15)) && ok (board 0 [] ["Drummer","Bear"] []) [.attack 2 none,.pass] fun d => life d == (20,18)
#guard ok (board 0 [] ["Bear"] ["Sentry"]) [.attack 1 none,.pass,.block 11 1] (fun d => stand d.a == []) && ok (board 0 [] ["Bear"] ["Sentry"]) [.attack 1 none,.pass,.pass] fun d => stand d.a == [(2,2)] && stand d.b == [(1,4)]
#guard ok (board 0 [] ["Thief"] ["Bear"]) [.attack 1 none,.pass,.pass] (fun d => d.a.hand.length = 1) && ok (board 0 [] ["Thief"] ["Bear"]) [.attack 1 none,.pass,.block 11 1] fun d => d.a.hand == []
-- From the hand, and one time from the grave.
#guard let again := Move.use .grave (c "Echo") (c "Echo") 1; ok (board 3 ["Echo"] [] []) [cast "Echo",again] (fun d => life d == (20,16) && d.a.exile == [c "Echo"] && !can d again) && ok (board 2 ["Echo"] [] []) [cast "Echo"] fun d => !can d again
#guard ok (board 1 ["Relic"] [] []) [.use .hand (c "Relic") (c "Relic") 1] (fun d => d.a.hand == [2] && life d == (20,20)) && !can (board 1 ["Relic"] [] []) (cast "Relic")
-- A weapon goes from one unit to another, and it stays when the unit falls.
#guard let wear (id : Nat) : Move := .use .stand 100 (c "Axe") 1 (.body id)
  ok (board 5 ["Axe","Brawl"] ["Bear","Bear"] ["Giant"]) [cast "Axe",wear 1] fun d => stand d.a == [(4,2),(2,2)] && ok d [wear 2] (fun d => stand d.a == [(2,2),(4,2)]) && ok d [cast "Brawl" (.of [.body 1,.body 11]),wear 2] fun d => stand d.a == [(4,2)] && stand d.b == [(5,1)]
-- An answer ends the attack. The units have attacked all the same.
#guard ok (board 1 [] ["Giant"] [] ["Mist"]) [.attack 1 none,.pass,.use .hand (c "Mist") (c "Mist") 0] fun d => life d == (20,20) && d.war.isNone && !can d (.attack 1 none) && d.active == 0
end Ranks

/-! ## One unit in front -/
namespace Front

def strike (n : Nat) (does : List Effect) (aim : Aim := .none) : Ability := {moment := .act,strike := true,fuel := if n = 0 then [] else [(0,n)],aim,does}
def follow (does : List Effect) : Ability := {moment := .follow,does}
def mon (name : String) (health retreat : Nat) (abilities : List Ability) (base : Option Nat := none) : Card := {name,kind := .unit,health,retreat,abilities,base,copies := 4}
def item (name : String) (does : List Effect) (aim : Aim) : Card := {name,kind := .spell,copies := 4,abilities := [{moment := .play,source := .hand,aim,does}]}
def cards : Array Card := #[
  {name := "Leaf",kind := .spell,stay := .stands,ground := true,yields := [1],copies := 60},
  mon "Seed" 5 2 [strike 1 [.smite 1]],mon "Stem" 8 2 [strike 2 [.smite 4]] (some 1),mon "Bloom" 14 3 [strike 2 [.per .fuel (.smite 2)]] (some 2),
  -- A coin until it fails. Damage for each prize that is gone. A third strike for prizes.
  mon "Lucky" 9 1 [strike 0 [.toss 0 3],strike 0 [.per (.taken .foe) (.smite 3)],strike 0 [.smite 9,.claim 1],follow [.per .paid (.smite 2)]],
  -- The other front unit cannot retreat. This one cannot strike in its next turn.
  mon "Grip" 9 1 [strike 0 [.smite 1,.lock .foe .retreat .next],strike 0 [.smite 5,.wait 2 1],follow [.lend 0 0 {still := true} [] .next]],
  -- The front unit retreats for less, and strikes of own units need less.
  {mon "Breeze" 6 1 [] with auras := [{reach := .all,retreat := -1},{reach := .others,fuel := -1}]},
  item "Garden" [.feed] (.pair (.card .grave {either := [0]}) (.unit .own)),item "Graft" [.flow 1] (.pair (.unit .own) (.unit .own)),item "Leap" [.raise] (.pair (.card .hand {kind := some .unit}) (.unit .own))]
def m : Rules := {cards,life := 1,hand := 7,second := 7,mana := 0,lead := true,prizes := 6,slots := 6,covers := 20,full := 60,dry := true,mulligan := false,firstDraw := true,firstAttack := false,watch := true,choose := true,turns := 200}
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
#guard m.issues == [] && m.unclear == []
def unit (id : Nat) (name : String) (leaves : Nat := 0) : Body := {(m.cards.getD (c name) default).body id (c name) with ready := true,below := List.replicate leaves (⟨if id > 10 then 1 else 0⟩,0)}
def board (hand : List String) (mine theirs : List Body) (grave : List String := []) (seed : Nat := 1) : CardDuel :=
  ({turn := 3,fresh := 100,dice := Dice.ofSeed seed,a := {life := 1,hand := hand.map c,deck := [0,0,0,0],grave := grave.map c,field := mine,front := (mine.headD default).id,prizes := [0,0,0,0,0,0]}
    b := {life := 1,deck := [0,0,0,0],field := theirs,front := (theirs.headD default).id,prizes := [0,0,0,0,0,0]}} : CardDuel).refresh m
def can (d : CardDuel) (x : Move) : Bool := (legal m d).contains x
def go (d : CardDuel) (l : List Move) : Option CardDuel := l.foldlM (fun d x => if can d x then some (step m d x) else none) d
def ok (d : CardDuel) (l : List Move) (p : CardDuel → Bool) : Bool := (go d l).any p
def cast (name : String) (t : Target) : Move := .play (c name) t
def hit (id : Nat) (name : String) (k : Nat) : Move := .use .field id (c name) k
def health (d : CardDuel) (id : Nat) : Nat := (d.body? id).elim 0 (·.2.health)
def below (d : CardDuel) (id : Nat) : Nat := (d.body? id).elim 0 (·.2.below.length)
def wall : Body := unit 11 "Bloom"

-- A card from the grave goes below a chosen unit, and one goes from a unit to another.
#guard ok (board ["Garden"] [unit 1 "Seed",unit 2 "Seed"] [wall] ["Leaf"]) [cast "Garden" (.of [.card 0,.body 2])] (fun d => below d 2 = 1 && d.a.grave == [c "Garden"]) && !(legal m (board ["Garden"] [unit 1 "Seed"] [wall])).any (· matches .play ..)
#guard ok (board ["Graft"] [unit 1 "Seed" 2,unit 2 "Seed"] [wall]) [cast "Graft" (.of [.body 1,.body 2])] fun d => (below d 1,below d 2) == (1,1) && can d (hit 1 "Seed" 0)
-- A growth over a card that is missing. Not onto a unit of another line, and not in the turn of the arrival.
#guard ok (board ["Leap","Bloom"] [unit 1 "Seed" 1,unit 2 "Lucky"] [wall]) [cast "Leap" (.of [.card 3,.body 1])] fun d => health d 1 = 14 && (d.body? 1).any (·.2.below == [(0,c "Seed"),(0,0)])
#guard let d := board ["Leap","Bloom","Seed"] [unit 1 "Lucky"] [wall]; !(legal m d).any (fun | .play k .. => k = c "Leap" | _ => false) && ok d [.play (c "Seed") .none] fun d => !(legal m d).any fun | .play k .. => k = c "Leap" | _ => false
-- Damage for all cards below that give color, and for the prizes that are gone.
#guard ok (board [] [unit 1 "Bloom" 3] [wall]) [hit 1 "Bloom" 0] fun d => health d 11 = 8
#guard let d := board [] [unit 1 "Lucky"] [wall]; ok d [hit 1 "Lucky" 1] (fun d => health d 11 = 14) && ok {d with b := {d.b with prizes := [0,0,0,0]}} [hit 1 "Lucky" 1] fun d => health d 11 = 8
-- One prize for the text, and one more for the unit that falls.
#guard ok (board [] [unit 1 "Lucky"] [wall,unit 12 "Seed"]) [hit 1 "Lucky" 2] (fun d => d.a.prizes.length = 5) && ok (board [] [unit 1 "Lucky"] [unit 12 "Seed",wall]) [hit 1 "Lucky" 2] fun d => d.a.prizes.length = 4
-- Heads until the first tail: none in about half of the duels, and exactly one in about a quarter.
def heads : List Nat := (List.range 400).map fun seed => (go (board [] [unit 1 "Lucky"] [wall] [] seed) [hit 1 "Lucky" 0]).elim 99 fun d => (14-health d 11)/2
#guard 160 < heads.count 0 && heads.count 0 < 240 && 70 < heads.count 1 && heads.count 1 < 130 && heads.any (3 < ·) && !heads.contains 99
-- No retreat in the next turn, and in the turn after it again.
#guard let d := board [] [unit 1 "Grip"] [unit 11 "Seed" 2,unit 12 "Seed"]
  ok d [.pass] (fun d => can d (.retreat 12)) && ok d [hit 1 "Grip" 0] fun d => !can d (.retreat 12) && ok d [.pass,.pass] fun d => can d (.retreat 12)
-- This unit rests for one own turn.
#guard ok (board [] [unit 1 "Grip"] [wall]) [hit 1 "Grip" 1,.pass] fun d => d.turn = 5 && !can d (hit 1 "Grip" 1) && ok d [.pass,.pass] fun d => can d (hit 1 "Grip" 1)
-- A unit behind the front makes the retreat and the strikes cheaper, but not its own strikes and not those of the other player.
#guard let f (l : List Body) := board [] (unit 1 "Seed" 1 :: l) [wall]
  !can (f [unit 2 "Lucky"]) (.retreat 2) && ok (f [unit 2 "Breeze"]) [.retreat 2] fun d => below d 1 = 0
#guard let f (l : List Body) := board [] (unit 1 "Seed" :: l) [unit 11 "Seed"]
  !can (f []) (hit 1 "Seed" 0) && can (f [unit 2 "Breeze"]) (hit 1 "Seed" 0) && ok (f [unit 2 "Breeze"]) [.pass] fun d => !can d (hit 11 "Seed" 0)

/-- Random play loses no card. -/
def deck (name : String) : Deck := {name,cards := List.replicate 20 0 ++ (List.range 40).map (1 + · % 9)}
def wild (seed : Nat) : Bool := Id.run do
  let mut d := start m (deck "A") (deck "B") (fun _ => true) (fun _ => true) (Dice.ofSeed seed)
  let mut dice := Dice.ofSeed (seed+1000)
  let count (p : Seat) : Nat := p.deck.length+p.hand.length+p.field.length+p.covers.length+p.grave.length+p.prizes.length+(p.field.map (·.below.length)).sum
  let mut good := true
  for _ in List.range 4000 do
    if d.over then break
    let l := legal m d
    let (i,x) := dice.roll l.length
    dice := x
    d := step m d (l.getD i .pass)
    good := good && !l.isEmpty && !d.endless && count d.a = 60 && count d.b = 60
  return good && d.over
#guard (sweep 60 wild).all id
end Front

/-! ## Faults -/

def faults (k : Rules) (x : Card) : List String := ({k with cards := #[Front.cards[0]!,x]} : Rules).issues
#guard faults Front.m (Front.item "a" [.feed] (.unit .own)) != [] && faults Front.m (Front.item "a" [.flow 1] (.pair (.card .hand) (.unit .own))) != [] && faults Front.m (Front.item "a" [.raise] (.pair (.card .grave) (.unit .own))) != []
#guard faults Front.m (Front.item "a" [.feed] (.pair (.card .hand) (.unit .own))) == [] && faults {Ranks.m with ranks := false,sources := false,mana := 9,cards := #[]} (Front.item "a" [.claim 1] .none) != []
end GamelibTest.CardDuelKeywords
