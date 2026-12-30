import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! Duels with the parts of a turn and of a fight: windows inside the count of a fight, the order of abilities that start together, lost moments, a second choice for an attack, known places in a deck,
changes for a time, abilities that wait, and choices of the other player. Each rule has a case that it allows and a case that it refuses. -/
namespace GamelibTest.CardDuelPhases
open Gamelib Gamelib.CardDuel Lab

def level := 1
def text (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}
def follow (does : List Effect) (aim : Aim := .none) (source : Zone := .hand) : Ability := {moment := .follow,source,aim,does}
def unit (name : String) (attack defense : Nat) (abilities : List Ability := []) (lv : Nat := 4) : Card := {name,kind := .unit,attack,defense,facts := [(level,(lv : Int))],abilities,worth := attack}
def spell (name : String) (abilities : List Ability) : Card := {name,kind := .spell,abilities}
def trap (name : String) (a : Ability) : Card := {name,kind := .trap,abilities := [{a with source := .set}]}
def cards : Array Card := #[
  unit "Pawn" 10 5,unit "Wall" 3 20,unit "Big" 25 20 [] 7,
  -- Answers inside a fight.
  unit "Lantern" 5 5 [{moment := .answer [.fight],source := .hand,pays := [.self],aim := .fighter .own,does := [.lend 20 0 {} [] .fight],beats := [.before,.count]}],
  trap "Late Net" {moment := .answer [.any],does := [.destroy],aim := .unit .foe},
  trap "Last Net" {moment := .answer [.any],does := [.destroy],aim := .unit .foe,beats := [.closing]},
  -- Cards that listen.
  unit "Echo" 1 1 [{moment := .when .buried,source := .grave,does := [.draw 1],may := true}],
  unit "Bell" 1 1 [{moment := .when .buried,source := .grave,does := [.heal 5]}],
  unit "Horn" 1 1 [{moment := .when .buried,source := .grave,does := [.burn 5]}],
  unit "Shy Echo" 1 1 [{moment := .when .buried,source := .grave,does := [.draw 1],prompt := true}],
  unit "Flipper" 4 9 [{moment := .when .flips,aim := .unit .foe,does := [.bounce]}],
  unit "Avenger" 5 5 [{moment := .when .slain,source := .field,does := [.burn 7]}],
  spell "Burn All" [text [.destroyAll .own]],spell "Burn, Then Heal" [text [.destroyAll .own,.heal 1]],
  trap "Reinforce" {moment := .answer [.strike],does := [.make 0]},
  -- Places in a deck.
  spell "Look" [text [.peek 3,.next 1],follow [.take,.sink 2] (.top 3)],
  spell "Shelve" [text [.stack] (.card .hand)],spell "Bury Deep" [text [.stack false] (.card .hand)],spell "Search" [text [.take] (.card .deck {facts := [.is level 7]})],
  -- Changes for a time.
  spell "Long Oil" [text [.lend 4 0 {} [] .next] (.unit .own)],spell "Zero" [text [.times 0] (.unit .foe)],spell "Half" [text [.times 1 2 .stay] (.unit .foe)],spell "Loan" [text [.seize .turn] (.unit .foe)],
  spell "Only Four" [text [.lock .own (.bring {facts := [.is level 4]})]],spell "Return" [text [.call] (.card .grave)],spell "Hush Now" [text [.lock .foe .answer,.draw 1]],
  -- Abilities that wait.
  spell "Blink" [text [.banish,.wait 1] (.unit .own),follow [.call] (.kept .exile)],
  spell "Vanish" [text [.banish,.wait 1] (.unit .foe),follow [.restore] (.kept .exile)],
  spell "Coin" [text [.roll [1,2]],follow [.burn 10],follow [.bleed 10]],
  -- The other player chooses.
  spell "Pick One" [{text [.destroy] (.unit .foe) with other := true}],
  trap "Hold" {moment := .answer [.strike],does := [.halt]},trap "Curfew" {moment := .answer [.strike],does := [.cease]},trap "Decoy" {moment := .answer [.strike],aim := .unit .own,does := [.divert]},
  trap "Annul" {moment := .answer [.link],aim := .event,does := [.quiet]},
  trap "Shelter" {moment := .answer [.linkAt],aim := .event,does := [.quiet]},
  {trap "Idol" {moment := .answer [.any],does := [.rise]} with stay := .stands,attack := 12,defense := 3},
  unit "Maw" 0 0 [{moment := .act,aim := .unit .foe,does := [.mount,.next 1],once := true,forever := true},follow [.lend 9 0 {} [] .stay] .none .field],
  spell "Rush" [{text [.burn 9] with hush := true}],
  {unit "Stone" 5 5 with traits := {immune := true}},{unit "Sweeper" 15 5 with traits := {wide := true}},{unit "Peace" 1 1 with traits := {calm := true}},{unit "Quiet" 30 5 with traits := {silent := true}},
  spell "Zap" [text [.destroy] (.unit .foe)],
  trap "Once" {moment := .answer [.any],does := [.heal 1],lone := true},{trap "Quick Net" {moment := .answer [.strike],aim := .event,does := [.destroy],hasty := true} with name := "Quick Net"},
  trap "Early" {moment := .answer [.any],does := [.heal 1],needs := [{stage := some .start}]},trap "Tardy" {moment := .answer [.any],does := [.heal 1],needs := [{stage := some .finish}]},
  unit "Weeper" 1 1 [{moment := .when .broken,source := .field,does := [.heal 3]}],
  unit "Scorn" 1 1 [{moment := .when .discarded,source := .grave,does := [.burn 2]}]]
def n (name : String) : Nat := cards.toList.findIdx (·.name == name)
def r : Rules := {cards,life := 100,mana := 0,summons := 1,slots := 5,covers := 5,full := 60,keep := some 6,chain := true,clash := true,wall := true,dry := true,poses := true,watch := true,both := true,
                  order := true,beats := true,replay := true,stages := true}
#guard r.issues == []

/-- The first player is in the third turn. The covers of both players come from an earlier turn. -/
def scene (hand mine theirs : List String) (covers : List String := []) (held : List String := []) (deck : List String := ["Pawn","Pawn","Pawn"]) (own : List String := []) : CardDuel :=
  let down (l : List String) (first : Nat) : List Cover := l.zipIdx.map fun (c,i) => {id := first+i,card := n c,turn := 2}
  ({turn := 3,fresh := 50,a := {life := 100,summons := 1,hand := hand.map n,deck := deck.map n,field := r.line 1 (mine.map n),covers := down own 41},
    b := {life := 100,hand := held.map n,deck := [0,0,0],field := r.line 11 (theirs.map n),covers := down covers 31}} : CardDuel).refresh r
def names (p : Seat) : List String := p.field.map fun b => r.nameOf b.card
def life (d : CardDuel) : Nat × Nat := (d.a.life,d.b.life)
/-- Play the first legal move that fits, for each entry. A move that nobody can make gives `none`. -/
def go (d : CardDuel) (l : List (Move → Bool)) (r : Rules := r) : Option CardDuel := l.foldlM (fun d p => ((legal r d).find? p).map (step r d)) d
def plays (name : String) : Move → Bool | .play c .. => c = n name | _ => false
def uses (name : String) : Move → Bool | .use _ _ c .. => c = n name | _ => false
def is (m : Move) : Move → Bool := (· == m)
def hit (a : Nat) (t : Option Nat) : Move → Bool := is (.attack a t)
def can (d : CardDuel) (p : Move → Bool) (k : Rules := r) : Bool := (legal k d).any p
/-- Nobody does more until the active player can move again. -/
def quiet (d : CardDuel) (k : Rules := r) : CardDuel := (List.range 30).foldl (fun d _ => if d.window.isSome then step k d .pass else d) d
def after (d : CardDuel) (l : List (Move → Bool)) (ok : CardDuel → Bool) (k : Rules := r) : Bool := (go d l k).any fun d => ok (quiet d k)

/-! ## The parts of a turn -/

def plain : CardDuel := scene ["Pawn"] ["Pawn"] []
-- No attack before the battle, no new unit in it, and a unit again after it. Nobody goes back into the battle.
#guard !can plain (hit 1 none) && can plain (is .battle) && can plain (plays "Pawn")
#guard after plain [is .battle] fun d => can d (hit 1 none) && !can d (plays "Pawn") && !can d (· matches .turn _)
#guard after plain [is .battle,hit 1 none,is .pass] fun d => life d == (100,90) && can d (plays "Pawn") && !can d (is .battle) && d.active = 0
#guard after plain [is .battle,is .pass,is .pass] fun d => d.active = 1 && d.stage == .main
-- At the start players can answer the draw and then the effects of the start. A card can name a part of the turn.
def turnBy (k : Nat) : Stage × Option Side × List Bool :=
  let d : CardDuel := {(scene [] [] [] [] [] ["Pawn","Pawn"] ["Once","Early","Tardy"]) with active := true}
  let d := (List.range k).foldl (fun d _ => step r d .pass) d
  (d.stage,d.window,["Once","Early","Tardy"].map (can d <| uses ·))
#guard [1,2,3,4].map turnBy == ([(Stage.finish,some 0,[true,false,true]),(.start,some 0,[true,true,false]),(.start,some 0,[true,true,false]),(.main,none,[true,false,false])] : List (Stage × Option Side × List Bool))
#guard (go (scene [] [] [] ["Tardy"]) [is .pass]).any fun d => d.stage == .finish && can d (uses "Tardy")
-- The first player has no battle in the first turn if the rules refuse it.
#guard !can {plain with turn := 1} (is .battle) {r with firstAttack := false} && can {plain with turn := 1} (is .battle)
-- A trap can end the attack or the whole battle.
#guard after (scene [] ["Pawn","Pawn"] [] ["Hold"]) [is .battle,hit 1 none,uses "Hold"] fun d => life d == (100,100) && can d (hit 2 none) && !can d (hit 1 none)
#guard after (scene [] ["Pawn","Pawn"] [] ["Curfew"]) [is .battle,hit 1 none,uses "Curfew"] fun d => life d == (100,100) && !can d (hit 2 none) && d.stage == .last

/-! ## The parts of a fight -/

-- Lantern wins a fight from the hand. Its attack ends with the fight, and it cannot come before the fight.
def duel_ : CardDuel := scene ["Lantern"] ["Pawn"] ["Big"]
#guard !can duel_ (uses "Lantern") && (go duel_ [is .battle]).any fun d => !can d (uses "Lantern")
#guard after duel_ [is .battle,hit 1 (some 11),uses "Lantern"] fun d => names d.a == ["Pawn"] && names d.b == [] && life d == (100,95) && d.a.field.map (·.force) == [10] && d.a.hand == []
#guard after duel_ [is .battle,hit 1 (some 11)] fun d => names d.a == [] && life d == (85,100)
-- The defender can use it too, and both players can answer in turns. There is only one chain at the last moment before the count.
#guard after (scene ["Lantern"] ["Pawn"] ["Pawn"] [] ["Lantern"]) [is .battle,hit 1 (some 11),uses "Lantern",uses "Lantern"] fun d => names d.a == [] && names d.b == []
#guard after (scene ["Lantern","Lantern"] ["Pawn"] ["Big"]) [is .battle,hit 1 (some 11),is .pass,uses "Lantern"] fun d => d.a.hand.length == 1 && names d.b == []
-- A trap without a part of the fight in its text works at the attack and not in the fight.
#guard (go (scene [] ["Pawn"] ["Pawn"] ["Late Net"]) [is .battle,is .pass,hit 1 (some 11)]).any (can · (uses "Late Net"))
#guard (go (scene [] ["Pawn"] ["Pawn"] ["Late Net"]) [is .battle,is .pass,hit 1 (some 11),is .pass]).any fun d => d.window.isNone && names d.a == []
-- At the end of the fight the losers are in the grave, and the winner still stands.
#guard (go (scene [] ["Big"] ["Pawn"] ["Last Net"]) [is .battle,is .pass,hit 1 (some 11),is .pass]).any fun d => d.fight.any (·.beat == .closing) && names d.b == [] && names d.a == ["Big"] && can d (uses "Last Net")
-- A hidden unit turns up before the count, and its ability works after it. It falls, and the attacker returns.
#guard let d := scene [] ["Pawn"] ["Flipper"]; let d := {d with b := {d.b with field := d.b.field.map ({· with pose := .hidden})}}
  after d [is .battle,hit 1 (some 11)] fun d => names d.a == [] && names d.b == [] && d.a.hand == [0]
-- An ability of a unit that fell starts from the grave side, and without the parts of a fight the result is the same.
#guard [r,{r with beats := false}].all fun k => after (scene [] ["Avenger"] ["Big"]) [is .battle,hit 1 (some 11)] (fun d => life d == (80,93)) k
#guard (go duel_ [is .battle,hit 1 (some 11)] {r with beats := false}).any fun d => names d.a == []

/-! ## A changed table after an attack -/

-- A new unit protects the player, so the attacker chooses again: the new unit or no attack. Without `replay` the attack goes on.
def joined : Option CardDuel := go (scene [] ["Big"] [] ["Reinforce"]) [is .battle,hit 1 none,uses "Reinforce",is (.put 0 .attack)]
#guard joined.any fun d => legal r d == [.attack 1 (some 50),.pass]
#guard joined.any fun d => after d [hit 1 (some 50)] fun d => life d == (100,85) && names d.b == []
#guard joined.any fun d => after d [is .pass] fun d => life d == (100,100) && names d.b == ["Pawn"] && !can d (hit 1 (some 50))
#guard after (scene [] ["Big"] [] ["Reinforce"]) [is .battle,hit 1 none,uses "Reinforce",is (.put 0 .attack)] (fun d => life d == (100,75)) {r with replay := false}
#guard after (scene [] ["Pawn"] ["Pawn","Wall"] ["Decoy"]) [is .battle,hit 1 (some 11),fun m => m matches .use _ _ _ _ (.body 12) _] fun d => names d.b == ["Pawn"]

/-! ## The order of abilities that start together -/

-- Echo can be refused, so Bell and Horn come first, and their owner chooses which one. The last link works first.
def fallen (l : List String) (card : String := "Burn All") : CardDuel := (go (scene [card] l []) [plays card]).getD default
#guard legal r (fallen ["Bell","Horn","Echo"]) == [.first 0,.first 1]
#guard after (fallen ["Bell","Horn","Echo"]) [is (.first 1),is (.aim .none)] fun d => life d == (105,95) && d.a.hand == [0]
#guard after (fallen ["Bell","Horn","Echo"]) [is (.first 0),is .pass] fun d => life d == (105,95) && d.a.hand == []
#guard (go (fallen ["Bell","Horn"]) [is (.first 1)]).any fun d => d.over || d.waiting.isEmpty
-- One ability alone needs no question, and without `order` the rules decide.
#guard (fallen ["Bell","Echo"]).choosing && !can (fallen ["Bell","Echo"]) (· matches .first _)
#guard after (scene ["Burn All"] ["Bell","Horn"] []) [plays "Burn All"] (fun d => !d.choosing && life d == (105,95)) {r with order := false}
-- With `prompt` the event must be the last thing that happened. The step after it costs Shy Echo its moment, but not Bell.
#guard (quiet (fallen ["Shy Echo"])).a.hand == [0] && (quiet (fallen ["Shy Echo"] "Burn, Then Heal")).a.hand == [] && life (quiet (fallen ["Bell"] "Burn, Then Heal")) == (106,100)

/-! ## Known places in a deck -/

-- Look shows three cards. One goes to the hand and two below the deck, where they come last.
def look : Option CardDuel := go (scene ["Look"] [] [] [] [] ["Pawn","Wall","Big","Horn"]) [plays "Look"]
#guard look.any fun d => d.a.top.length == 3 && (legal r d).length == 3 && d.a.top.all d.a.deck.contains
#guard look.any fun d => after d [fun m => m matches .aim _] fun d => d.a.hand.length == 1 && d.a.top == [] && d.a.bottom.length == 2 && d.a.deck.length == 3 &&
  ((d.draw r false 3).a.hand.take 2).reverse == d.a.bottom && (d.draw r false 3).a.deck == []
-- A card on top comes next, a card below comes last, and a search shuffles.
#guard after (scene ["Shelve","Big"] [] []) [plays "Shelve"] fun d => d.a.top == [n "Big"] && (d.draw r false 1).a.hand == [n "Big"] && (d.draw r false 1).a.top == []
#guard after (scene ["Bury Deep","Big"] [] []) [plays "Bury Deep"] fun d => (d.draw r false 3).a.hand == [0,0,0] && (d.draw r false 4).a.hand == [n "Big",0,0,0]
#guard after (scene ["Shelve","Wall","Search"] [] [] [] [] ["Pawn","Big"]) [fun m => m == .play (n "Shelve") (.card (n "Wall")),plays "Search"] fun d => d.a.top == [] && d.a.hand == [n "Big"]
-- The computer player does not see a card by chance before the draw.
#guard after (scene ["Look"] [] []) [] fun d => ((d.veil r false).peek r false 2).a.top == [cards.size,cards.size]
-- In a plan, an unknown card on top is worth as much as a draw.
#guard let d := {(scene ["Look"] [] []).veil r false with dream := some false}; (go d [plays "Look"]).any fun d => d.a.hand == [cards.size]

/-! ## Changes for a time -/

def force (d : CardDuel) (s : Side) : List Nat := (d.seat s).field.map (·.force)
/-- Both ends of a turn, without another move. -/
def later (d : CardDuel) (k : Nat) : CardDuel := (List.range k).foldl (fun d _ => quiet (step r d .pass)) d
#guard after (scene ["Long Oil"] ["Pawn"] []) [plays "Long Oil"] fun d => force d false == [14] && force (later d 1) false == [14] && force (later d 2) false == [10]
#guard after (scene ["Zero"] [] ["Big"]) [plays "Zero"] fun d => force d true == [0] && force (later d 1) true == [25]
#guard after (scene ["Half"] [] ["Big"]) [plays "Half"] fun d => force d true == [12] && force (later d 3) true == [12]
-- A loan of a unit ends with the turn, and the unit is still the card of its owner.
#guard after (scene ["Loan"] [] ["Big"]) [plays "Loan"] fun d => names d.a == ["Big"] && names (later d 1).b == ["Big"] && names (later d 1).a == [] && (later d 1).b.field.all (·.stolen = 0)
-- Only units of level 4 can return in this turn.
def heap (d : CardDuel) : CardDuel := {d with a := {d.a with grave := [0,n "Big"]}}
#guard after (heap (scene ["Only Four","Return","Return"] [] [])) [plays "Only Four"] fun d => !can d (is (.play (n "Return") (.card (n "Big")))) && after d [is (.play (n "Return") (.card 0))] fun d => names d.a == ["Pawn"]
#guard after (scene ["Hush Now","Zap"] [] ["Pawn"] ["Annul"]) [plays "Hush Now"] fun d => names ((go d [plays "Zap"]).getD d).b == []

/-! ## Abilities that wait, chance, and choices of the other player -/

-- Blink sends a unit away, and it returns at the end of the turn.
#guard after (scene ["Blink"] ["Big"] []) [plays "Blink"] fun d => names d.a == [] && d.a.exile == [n "Big"] && names (later d 1).a == ["Big"] && (later d 1).delayed == []
#guard after (scene ["Vanish"] [] ["Big"]) [plays "Vanish"] fun d => names d.b == [] && names (later d 1).b == ["Big"] && names (later d 1).a == []
#guard let l := sweep 40 fun k => life (quiet ((go {(scene ["Coin"] [] []) with dice := Dice.ofSeed k} [plays "Coin"]).getD default)); l.all (fun x => x == (100,90) || x == (90,100)) && 10 ≤ l.count (100,90) && 10 ≤ l.count (90,100)
#guard (go (scene ["Pick One"] [] ["Pawn","Big"]) [plays "Pick One"]).any fun d => d.turnOf = 1 && legal r d == [.aim (.body 11),.aim (.body 12)] && names (step r d (.aim (.body 11))).b == ["Big"]
-- An answer can cancel an effect. The source of a denied effect goes, and the source of a cancelled one stays.
#guard after (scene ["Zap"] [] ["Pawn"] ["Annul"]) [plays "Zap",uses "Annul"] fun d => names d.b == ["Pawn"]
#guard (go (scene ["Zap"] [] ["Pawn"] ["Shelter"]) [plays "Zap"]).any (can · (uses "Shelter")) && !(go (scene ["Rush"] [] ["Pawn"] ["Shelter"]) [plays "Rush"]).any (can · (uses "Shelter"))
#guard after (scene ["Rush"] [] [] ["Annul"]) [plays "Rush"] fun d => life d == (100,91) && d.b.covers.length == 1
-- The same card cannot be two times on one chain, and another copy can.
#guard (go (scene [] ["Pawn"] [] [] [] [] ["Once"]) [uses "Once"]).any fun d => !can d (uses "Once")

/-! ## Units from other cards -/

-- A trap becomes a unit, fights with its own numbers, and goes to the grave as a trap.
#guard after (scene [] [] [] [] [] ["Pawn"] ["Idol"]) [uses "Idol",is (.put 0 .attack)] fun d => names d.a == ["Idol"] && d.a.covers == [] && force d false == [12] && ({kind := some .unit} : Filter).count r d.a .field == 1 &&
  ((d.touch 41 Body.fell).tidy r).a.grave == [n "Idol"]
-- Maw wears an enemy unit. When Maw falls, the card goes to the grave of its owner. This works once in the whole duel.
def fed : Option CardDuel := (go (scene [] ["Maw"] ["Big"]) [uses "Maw"]).map quiet
#guard fed.any fun d => names d.b == [] && force d false == [9] && d.a.covers.map (·.host) == [1] && ((d.touch 1 Body.fell).tidy r).b.grave == [n "Big"] && ((d.touch 1 Body.fell).tidy r).a.covers == []
#guard fed.any fun d => let e := later d 2; let e := {e with b := {e.b with field := r.line 60 [0]}}; e.active = 0 && !can e (uses "Maw") && can {e with a := {e.a with forever := []}} (uses "Maw")

/-! ## Words on a unit -/

#guard after (scene ["Zap"] [] ["Stone"]) [plays "Zap"] fun d => names d.b == ["Stone"]
#guard after (scene ["Burn All"] ["Stone"] []) [plays "Burn All"] fun d => names d.a == []
#guard after (scene [] ["Sweeper"] ["Pawn","Pawn"]) [is .battle,hit 1 (some 11),is (.attack 1 (some 12))] fun d => names d.b == [] && life d == (100,90) && !can d (hit 1 none)
#guard after (scene [] ["Peace"] ["Big"]) [is .battle,hit 1 (some 11)] fun d => names d.a == [] && life d == (100,100)
#guard (go (scene [] ["Quiet"] [] ["Hold"]) [is .battle,hit 1 none]).any (fun d => life d == (100,70)) && !(go (scene [] ["Quiet"] [] ["Hold"]) [is .battle,hit 1 none,uses "Hold"]).isSome
#guard after (scene ["Zap"] [] ["Weeper"]) [plays "Zap"] fun d => life d == (100,103)
-- A fight is no effect, so Weeper does not hear it.
#guard after (scene [] ["Big"] ["Weeper"]) [is .battle,hit 1 (some 11)] fun d => names d.b == [] && life d == (100,76)

/-! ## The end of a turn -/

-- With nine cards the player discards three, each by choice, and an ability can hear it.
def rich : CardDuel := (go (scene ("Scorn" :: List.replicate 8 "Pawn") [] []) [is .pass]).getD default
#guard rich.shedding && rich.turnOf = 0 && legal r rich == [.shed (n "Scorn"),.shed 0]
#guard after rich [is (.shed (n "Scorn")),is (.shed 0),is (.shed 0)] fun d => d.a.hand.length == 6 && d.active = 1 && life d == (100,98)
#guard !(quiet ((go (scene (List.replicate 6 "Pawn") [] []) [is .pass]).getD default)).shedding && !(go (scene (List.replicate 9 "Pawn") [] []) [is .pass] {r with keep := none}).any (·.shedding)

/-- A trap that is set in this turn answers only if it is `hasty`. -/
def young (name : String) : Bool := let d := scene [] ["Pawn"] []; (go {d with b := {d.b with covers := [{id := 31,card := n name,turn := 3}]}} [is .battle,hit 1 none]).any (can · (uses name))
#guard young "Quick Net" && !young "Hold"

/-! ## Whole duels -/

def pool : List String := cards.toList.map (·.name) ++ ["Pawn","Pawn","Big","Wall","Lantern","Zap"]
def deck : Deck := {name := "all",cards := pool.map n}
/-- Each player owns the same cards at the end as at the start. -/
def whole (d : CardDuel) : Bool :=
  let of_ (s : Side) : List Nat :=
    let p := d.seat s
    let field := (d.sides.flatMap fun t => (d.seat t).field.map (t,·)).filterMap fun (t,b) => if d.owner t b = s && 0 < b.id then some b.card else none
    let covers := (d.sides.flatMap fun t => (d.seat t).covers.map (t,·)).filterMap fun (t,c) => if d.past t c.stolen = s then some c.card else none
    (p.deck ++ p.hand ++ p.grave ++ p.exile ++ covers ++ field ++ d.attempt.toList.filterMap fun x => if x.side = s then some x.body.card else none).mergeSort
  -- Reinforce makes new Pawns, so leave them out.
  let mine (l : List Nat) := l.filter (· != 0)
  mine (of_ false) == mine deck.cards.mergeSort && mine (of_ true) == mine deck.cards.mergeSort
def wild (r : Rules) (k : Nat) : CardDuel × Bool := Id.run do
  let mut d := start r deck deck (fun _ => true) (fun _ => true) (Dice.ofSeed k)
  let mut dice := Dice.ofSeed (k+9000)
  let mut ok := true
  for _ in [0:900] do
    if d.over then break
    let l := legal r d
    let (i,x) := dice.roll l.length
    dice := x
    d := step r d (l.getD i .pass)
    let fits (p : Seat) := (p.top ++ p.bottom).all fun c => (p.top ++ p.bottom).count c ≤ p.deck.count c
    ok := ok && !l.isEmpty && whole d && fits d.a && fits d.b && !d.endless
  return (d,ok)
#guard (sweep 300 fun k => (wild r k).2).all id && (sweep 100 fun k => (wild {r with beats := false,replay := false,order := false} k).2).all id
def style : Style := {health := 0,attack := 10,beam := 2,depth := 6,fog := 10}
-- Computer players start battles, answer inside fights, choose an order and discard. Their duels end.
def games : List (CardDuel × List Move) := sweep 24 fun k => playMoves r ⟨deck,style⟩ ⟨deck,{style with slip := 20}⟩ (Dice.ofSeed k)
#guard games.all fun (d,_) => d.over && !d.endless && whole d
#guard games.all fun (_,l) => l.contains .battle && l.any (· matches .attack ..)
#guard 1 ≤ games.countP fun (_,l) => l.any (uses "Lantern")

/-! ## Texts and broken tables -/

def words : Words := {keys := [(1,"level")]}
#guard r.unclear words == []
#guard cards[n "Lantern"]!.text r words == ["Answer to a fight, from the hand: In a fight it works before the count or at the count. Pay this card. Give your unit in this fight +20 attack until the fight ends."]
#guard cards[n "Only Four"]!.text r words == ["You can bring only a card with level 4 by effects or recipes this turn."]
#guard cards[n "Blink"]!.text r words == ["Send your unit into exile. At the end of the turn:","Put them from exile on the field."]
def fault (c : Card) (k : Rules := r) : Bool := ({k with cards := cards.push c} : Rules).issues != []
#guard fault (trap "a" {moment := .answer [.fight],does := [.halt]}) && fault (spell "b" [text [.roll [4]]]) && fault (spell "c" [text [.wait 3]]) && fault (trap "d" {moment := .answer [.any],does := [.rise]}) &&
  fault (spell "e" [text [.call] (.kept .grave)]) && fault (spell "f" [{text [.draw 1] with prompt := true}])
#guard [{r with beats := false},{r with stages := true,phases := true},{r with watch := false},{r with full := 5},{r with chain := false}].all fun (k : Rules) => k.issues != []
#guard r.uncharted.contains "Blink" && r.turnLimit? [0] == none

end GamelibTest.CardDuelPhases
