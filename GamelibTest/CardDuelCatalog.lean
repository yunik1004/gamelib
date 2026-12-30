import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! A catalog of the kinds of card texts that large card games use: abilities that save a card, answers to what a Ability.onPlay does, bans on a named card, promises for a turn, secret looks, numbers that a text
reads from its target, arrivals on the other side, columns and more. Each kind has a card, a case that works and a case that must not work. -/
namespace GamelibTest.CardDuelCatalog
open Gamelib Gamelib.CardDuel Lab

def level := 1
def tribe := 2
def follow (does : List Effect) (aim : Aim := .none) (source : Zone := .hand) : Ability := {moment := .follow,source,aim,does}
def act (does : List Effect) (aim : Aim := .none) (source : Zone := .field) (pays : List Pay := []) : Ability := {moment := .act,source,aim,does,pays,once := true}
def when (what : Happening) (does : List Effect) (source : Zone := .field) (whose : Whose := .foe) : Ability := {moment := .when what false whose,source,does}
def unit (name : String) (attack defense : Nat) (abilities : List Ability := []) (lv : Nat := 4) : Card := {name,kind := .unit,attack,defense,facts := [(level,(lv : Int)),(tribe,1)],abilities,worth := attack}
def spell (name : String) (abilities : List Ability) : Card := {name,kind := .spell,abilities}
def trap (name : String) (a : Ability) : Card := {name,kind := .trap,abilities := [{a with source := .set}]}
def boss : Filter := {facts := [.is level 7]}
def cards : Array Card := #[
  unit "Pawn" 10 5,unit "Wall" 3 20,unit "Big" 25 20 [] 7,{unit "Doll" 0 0 with copies := 0},
  -- Saving a card.
  unit "Cloak" 1 1 [{moment := .instead false {kind := some .unit},source := .grave,pays := [.self],does := [.heal 1]}],
  unit "Phoenix" 12 5 [{moment := .instead,pays := [.use .hand 1],does := [.grow (-2)]}],
  -- Answers to what a Ability.onPlay does.
  unit "Censor" 1 1 [{moment := .answer [.linkDoes [.deck]],source := .hand,pays := [.self],aim := .event,does := [.quiet],once := true}],
  unit "Sexton" 1 1 [{moment := .answer [.linkDoes [.grave]],source := .hand,pays := [.self],aim := .event,does := [.quiet],once := true}],
  unit "Porter" 1 1 [{moment := .answer [.linkFrom .hand],source := .hand,pays := [.self],aim := .event,does := [.quiet],once := true}],
  spell "Study" [Ability.onPlay [.draw 2]],spell "Seek" [Ability.onPlay [.take] (.card .deck boss)],spell "Raise" [Ability.onPlay [.call] (.card .grave {kind := some .unit})],spell "Mend" [Ability.onPlay [.heal 5]],
  -- Bans.
  spell "Name It" [Ability.onPlay [.outlaw .both .next] (.named)],spell "No Search" [Ability.onPlay [.lock .foe .search .next]],spell "One Each" [Ability.onPlay [.lock .both (.more 1)]],spell "Dry Dawn" [Ability.onPlay [.lock .foe .turnDraw .next]],
  spell "Truce" [Ability.onPlay [.lock .own .fights .next,.lock .own .burns .next]],spell "Scorch" [Ability.onPlay [.burn 9]],
  -- A promise for the rest of the turn.
  spell "Tally" [Ability.onPlay [.vow 1],when .arrives [.draw 1] .deck],
  -- Looks.
  spell "Glance" [Ability.onPlay [.peek 2 true]],spell "Spy" [Ability.onPlay [.peek 2 true .foe]],spell "Search Them" [Ability.onPlay [.show,.next 1] (.every .hand {} .foe),follow [.bury] (.card .hand {} .foe)],
  -- Numbers from the target.
  spell "Feast" [Ability.onPlay [.per .force (.heal 1),.destroy] (.unit .foe)],spell "Cull" [{Ability.onPlay [.destroy,.next 1] (.unit .foe) with picks := (1,3)},follow [.per .kept (.draw 1)]],
  spell "Meteor" [Ability.onPlay [.bury,.next 1] (.every .field {} .both),follow [.model 3 .keptForce]],
  -- Whole zones, pairs and single targets of a pair.
  spell "Flood" [Ability.onPlay [.bounce] (.every .field)],spell "Night" [Ability.onPlay [.turn .hidden] (.every .field {} .both)],spell "Trade" [Ability.onPlay [.on 0 .cede,.on 1 .seize] (.pair (.unit .own) (.unit .foe))],
  -- Arrivals.
  unit "Colossus" 30 30 [{act [.visit] .none .hand [.prey 1] with once := false}] 7,spell "Ambush" [Ability.onPlay [.lay [.hidden]] (.card .hand {kind := some .unit})],
  spell "Settle" [Ability.onPlay [.place] (.unit .foe)],spell "Prepare" [Ability.onPlay [.plant true] (.card .deck {kind := some .trap})],trap "Snap" {moment := .answer [.any],does := [.heal 2]},spell "Slow Prepare" [Ability.onPlay [.plant] (.card .deck {kind := some .trap})],
  spell "Brief Return" [Ability.onPlay [.call,.next 1] (.card .grave {kind := some .unit}),follow [.lend 0 0 {mute := true,lost := true} [] .stay] (.kept .field)],
  -- Changes.
  unit "Mask" 5 5 [act [.copy] (.unit .foe),act [.heal 9]],unit "Healer" 5 5 [act [.heal 20]],spell "Toad" [Ability.onPlay [.morph 3] (.unit .foe)],spell "Paint" [Ability.onPlay [.become [(tribe,9)] .next] (.unit .own)],
  {unit "Nine" 5 5 with abilities := [{act [.burn 9] with needs := [{filter := {facts := [.is tribe 9]},least := 1}]}]},
  -- Words.
  {unit "Berserk" 15 5 with traits := {eager := true}},{unit "Ghost" 5 5 with traits := {shy := true}},{unit "Sting" 20 5 with traits := {leap := true,light := true}},
  -- Costs.
  spell "Greed" [{Ability.onPlay [.draw 2] with pays := [.top 2 true]}],spell "Dig" [{Ability.onPlay [.draw 1] with pays := [.top 2]}],spell "Boast" [{Ability.onPlay [.draw 1] with pays := [.show 1 boss]}],spell "Give Back" [{Ability.onPlay [.draw 1] with pays := [.deck .hand 1]}],
  -- Conditions.
  spell "Underdog" [{Ability.onPlay [.draw 1] with needs := [{fewer := true}]}],spell "Last Hope" [{Ability.onPlay [.draw 3] with needs := [{behind := true}]}],spell "Pure Call" [{Ability.onPlay [.draw 1] with needs := [{brought := some boss}]}],
  spell "Crowd" [{Ability.onPlay [.destroyAll .foe] with needs := [{whose := .foe,arrivals := 2}]}],trap "Third" {moment := .answer [.any],needs := [{chain := 2}],does := [.heal 50]},
  unit "Mole" 1 1 [{act [.draw 1] .none .grave [.self] with aged := true}],
  -- Two arrivals from the hand, and what cards hear.
  unit "Twin A" 1 1 [{moment := .when .slain false .own,source := .hand,may := true,does := [.arrive]}],unit "Twin B" 1 1 [{moment := .when .slain false .own,source := .hand,may := true,does := [.arrive]}],
  unit "Tribute" 1 1 [{moment := .when .offered,does := [.heal 3]}],unit "Lucky" 1 1 [{moment := .when .drawn,source := .hand,does := [.heal 4]}],unit "Exile" 5 5 [{moment := .when .ousted,does := [.burn 6]}],
  {unit "Lord" 20 5 [] 6 with pays := [.use .field 1]},
  -- Others.
  spell "Encore" [Ability.onPlay [.again]],spell "Second Wind" [Ability.onPlay [.ready] (.unit .own)],spell "Halves" [Ability.onPlay [.halve .both]],unit "Mark Him" 1 1 [act [.markOn 5 2] (.unit .foe)],
  {unit "Alias" 1 1 with also := [0]},spell "Pawn Call" [Ability.onPlay [.take] (.card .deck {only := some 0})],
  {unit "Relic" 0 0 with triumph := some (.hand,[{zone := .hand,filter := {either := [0]},least := 2}])},
  -- A recipe with a unit of the other player, and one that keeps the cards below.
  {unit "Merge" 28 5 with vault := true,recipes := [{parts := [{},{whose := .foe}]}]},{unit "Rank Up" 30 5 with vault := true,recipes := [{parts := [{filter := {only := some 1}}],fate := .below,heap := true}]}]
def n (name : String) : Nat := cards.toList.findIdx (·.name == name)
def r : Rules := {cards,life := 100,mana := 0,summons := 1,slots := 5,covers := 5,full := 60,keep := some 6,chain := true,clash := true,wall := true,dry := true,poses := true,watch := true,both := true,
                  order := true,beats := true,replay := true,stages := true,solo := true}
#guard r.issues == []

/-- The first player is in the third turn. The covers of both players come from an earlier turn. -/
def scene (hand mine theirs : List String) (covers held grave : List String := []) (deck : List String := ["Pawn","Pawn","Pawn"]) (vault : List String := []) : CardDuel :=
  ({turn := 3,fresh := 50,a := {life := 100,summons := 1,hand := hand.map n,deck := deck.map n,field := r.line 1 (mine.map n),grave := grave.map n,vault := vault.map n},
    b := {life := 100,hand := held.map n,deck := [0,0,0],field := r.line 11 (theirs.map n),covers := covers.zipIdx.map fun (c,i) => {id := 31+i,card := n c,turn := 2}}} : CardDuel).refresh r
def names : Seat → List String := r.units
def life (d : CardDuel) : Nat × Nat := (d.a.life,d.b.life)
/-- Play the first legal move that fits, for each entry. A move that nobody can make gives `none`. -/
def go (d : CardDuel) (l : List (Move → Bool)) (r : Rules := r) : Option CardDuel := followBy? r d l
def plays (name : String) : Move → Bool | .play c .. => c = n name | _ => false
def uses (name : String) : Move → Bool | .use _ _ c .. => c = n name | _ => false
def is (m : Move) : Move → Bool := (· == m)
def hit (a : Nat) (t : Option Nat) : Move → Bool := is (.attack a t)
def can (d : CardDuel) (p : Move → Bool) (k : Rules := r) : Bool := (legal k d).any p
/-- Nobody does more until the active player can move again. -/
def quiet (d : CardDuel) (k : Rules := r) : CardDuel := (List.range 30).foldl (fun d _ => if d.window.isSome then step k d .pass else d) d
def after (d : CardDuel) (l : List (Move → Bool)) (ok : CardDuel → Bool) (k : Rules := r) : Bool := (go d l k).any fun d => ok (quiet d k)
def later (d : CardDuel) (k : Nat) : CardDuel := (List.range k).foldl (fun d _ => quiet (step r d .pass)) d

/-! ## Saving a card from its end -/

-- Cloak leaves the grave in place of the unit, in a fight and against an effect. Its player can refuse.
def struck (grave : List String) : Option CardDuel := go (scene [] ["Pawn"] ["Big"] [] [] grave) [is .battle,hit 1 (some 11)]
#guard (struck ["Cloak"]).any fun d => d.turnOf = 0 && legal r d == [.use .grave (n "Cloak") (n "Cloak") 0 (.body 1),.pass]
#guard (struck ["Cloak"]).any fun d => after d [uses "Cloak"] fun d => names d.a == ["Pawn"] && d.a.exile == [n "Cloak"] && life d == (86,100)
#guard (struck ["Cloak"]).any fun d => after d [is .pass] fun d => names d.a == [] && d.a.grave == [0,n "Cloak"]
#guard (struck []).any fun d => names (quiet d).a == []
-- The unit pays for itself. The next step of the Ability.onPlay comes after the choice, and nobody hears a fall.
#guard after (scene ["Night","Phoenix"] ["Phoenix"] []) [plays "Night"] fun d => names d.a == ["Phoenix"]
#guard let d := {(scene [] [] ["Phoenix"] [] ["Pawn"]) with a := {(scene ["Feast"] [] []).a with field := []}}
  after d [plays "Feast",uses "Phoenix"] (fun d => names d.b == ["Phoenix"] && d.b.field.map (·.force) == [10] && d.b.hand == [] && life d == (112,100)) &&
  after {d with b := {d.b with hand := []}} [plays "Feast"] fun d => names d.b == []

/-! ## Answers to what a Ability.onPlay does -/

#guard (go (scene ["Study"] [] [] [] ["Censor","Sexton"]) [plays "Study"]).any fun d => can d (uses "Censor") && !can d (uses "Sexton")
#guard (go (scene ["Raise"] [] [] [] ["Censor","Sexton","Porter"] ["Pawn"]) [plays "Raise"]).any fun d => !can d (uses "Censor") && can d (uses "Sexton") && can d (uses "Porter")
#guard !(go (scene ["Mend"] [] [] [] ["Censor","Sexton"]) [plays "Mend"]).any fun d => can d (uses "Censor") || can d (uses "Sexton")
#guard after (scene ["Study"] [] [] [] ["Censor"]) [plays "Study",uses "Censor"] fun d => d.a.hand == []

/-! ## Bans -/

-- A named card does nothing for both players until the end of the next turn, and also an effect on the chain is empty.
#guard after (scene ["Name It","Mend","Study"] [] []) [is (.play (n "Name It") (.card (n "Mend")))] fun d => !can d (plays "Mend") && can d (plays "Study") && d.b.bans.contains (.card (n "Mend"))
#guard let d := scene ["Mend"] [] []; let d := {d with a := {d.a with bans := [.card (n "Mend")]}}; life (resolve r d {owner := false,card := n "Mend",ability := 0,target := some .none}) == (100,100)
#guard let d := scene ["Seek","Study"] [] [] [] [] [] ["Big","Pawn"]; after d [plays "Seek"] (fun d => d.a.hand.contains (n "Big")) &&
  let d := {d with a := {d.a with bans := [.search]}}; !can d (plays "Seek") && can d (plays "Study")
#guard after (scene ["One Each","Raise","Raise"] [] [] [] [] ["Pawn","Big"]) [plays "One Each",plays "Raise",is (.put 0 .attack)] fun d => names d.a == ["Pawn"] && !can d (plays "Raise")
#guard after (scene ["Dry Dawn"] [] []) [plays "Dry Dawn"] fun d => (later d 1).b.hand == [] && (later (scene [] [] []) 1).b.hand == [0]
#guard after (scene ["Truce"] ["Pawn"] ["Big"]) [plays "Truce",is .battle,hit 1 (some 11)] fun d => life d == (100,100) && names d.a == []

/-! ## Promises, looks and numbers from a target -/

-- Tally draws for each arrival of the other player in this turn only. The card lies in the grave then.
#guard after (scene ["Tally","Colossus"] [] ["Pawn"]) [plays "Tally",uses "Colossus",is (.put 0 .attack)] fun d => names d.b == ["Colossus"] && d.a.hand == [0]
#guard after (scene ["Tally"] [] []) [plays "Tally"] fun d => d.a.vows.length == 1 && (later d 1).a.vows == []
-- Only the player who looked knows the cards. An open look tells both.
#guard after (scene ["Glance"] [] [] [] [] [] ["Big","Wall","Pawn"]) [plays "Glance"] fun d => d.a.top.length == 2 && (d.veil r false).a.top == d.a.top && (d.veil r true).a.top == [cards.size,cards.size] &&
  ((d.peek r false 1).veil r true).a.top == [d.a.top.headD 0,cards.size] && ((d.draw r false 1).a.dark).length == 1
#guard after (scene ["Spy"] [] []) [plays "Spy"] fun d => (d.veil r false).b.top == [0,0] && (d.veil r true).b.top == [cards.size,cards.size]
-- A shown card stays known until it leaves the hand, and an own search for any card stays secret.
#guard (go (scene ["Search Them"] [] [] [] ["Big","Pawn","Wall"]) [plays "Search Them"]).any fun d => (d.veil r false).b.hand == [n "Big",0,n "Wall"] && after d [is (.aim (.card (n "Big") 1))] fun d => d.b.hand == [0,n "Wall"] && d.b.seen.length == 2 && !d.b.seen.contains (n "Big")
#guard ((scene [] [] [] [] ["Big","Pawn"]).veil r false).b.hand == [cards.size,cards.size]
#guard after (scene ["Seek"] [] [] [] [] [] ["Big"]) [plays "Seek"] fun d => (d.veil r true).a.hand == [n "Big"]
#guard after (scene ["Feast"] [] ["Big"]) [plays "Feast"] fun d => life d == (125,100) && names d.b == []
#guard after (scene ["Cull"] [] ["Pawn","Big","Wall"]) [is (.play (n "Cull") (.of [.body 11,.body 12]))] fun d => names d.b == ["Wall"] && d.a.hand == [0,0]
#guard after (scene ["Meteor"] ["Pawn"] ["Big","Wall"]) [plays "Meteor",is (.put 0 .attack)] fun d => names d.a == ["Doll"] && names d.b == [] && d.a.field.map (·.force) == [38]

/-! ## Whole zones, pairs and arrivals -/

#guard after (scene ["Flood"] ["Pawn"] ["Big","Pawn"]) [plays "Flood"] fun d => names d.a == ["Pawn"] && d.b.hand.length == 2
#guard !can (scene ["Flood"] ["Pawn"] []) (plays "Flood") && after (scene ["Night"] ["Pawn"] ["Big"]) [plays "Night"] fun d => (d.a.field ++ d.b.field).all (·.pose == .hidden)
#guard after (scene ["Trade"] ["Wall"] ["Big","Pawn"]) [is (.play (n "Trade") (.of [.body 1,.body 11]))] fun d => names d.a == ["Big"] && names d.b == ["Pawn","Wall"] && (d.a.field ++ d.b.field).countP (·.stolen != 0) == 2
#guard !can (scene ["Trade"] [] ["Big"]) (plays "Trade")
#guard !can (scene ["Colossus"] ["Pawn"] []) (uses "Colossus") && after (scene ["Colossus"] [] ["Pawn"]) [uses "Colossus",is (.put 0 .defense)] fun d => names d.b == ["Colossus"] && d.b.grave == [0] && ((d.touch 50 Body.fell).tidy r).a.grave == [n "Colossus"]
#guard after (scene ["Ambush","Pawn"] [] []) [plays "Ambush"] fun d => d.a.field.map (·.pose) == [.hidden]
#guard after (scene ["Settle"] [] ["Big"]) [plays "Settle"] fun d => names d.b == [] && d.a.covers.map (·.card) == [n "Big"] && ((d.a.covers.head?).elim d fun c => d.scrap r c.id).b.grave == [n "Big"]
#guard ["Prepare","Slow Prepare"].map (fun c => (go (scene [c] [] [] [] [] [] ["Snap"]) [plays c]).any fun d => can (quiet d) (uses "Snap")) == [true,false]
-- The unit that returned has no words, and it leaves the game at its end.
#guard after (scene ["Brief Return"] [] [] [] [] ["Healer"]) [plays "Brief Return",is (.put 0 .attack)] fun d => names d.a == ["Healer"] && !can d (uses "Healer") && ((d.touch 50 Body.fell).tidy r).a.exile == [n "Healer"]

/-! ## Changes and words -/

#guard after (scene [] ["Mask"] ["Healer"]) [uses "Mask"] fun d => !can d (uses "Mask") && after d [uses "Healer"] (fun d => life d == (120,100)) && (later d 2).a.field.all (·.guise.isNone)
#guard after (scene ["Toad"] [] ["Big"]) [plays "Toad"] fun d => names d.b == ["Doll"] && d.b.grave == [] && d.b.field.map (·.force) == [0]
#guard !can (scene [] ["Nine"] []) (uses "Nine") && after (scene ["Paint"] ["Nine"] []) [plays "Paint",uses "Nine"] (fun d => life d == (100,91)) && after (scene ["Paint"] ["Nine"] []) [plays "Paint"] fun d => !can (later d 2) (uses "Nine")
-- Berserk must attack before the battle ends, but nobody must start a battle.
#guard can (scene [] ["Berserk"] []) (is .pass) && after (scene [] ["Berserk"] []) [is .battle] (fun d => !can d (is .pass) && after d [hit 1 none] (can · (is .pass))) && after (scene [] ["Pawn"] []) [is .battle] (can · (is .pass))
#guard after (scene [] ["Big"] ["Ghost"]) [is .battle] (fun d => legal r d == [.pass]) && after (scene [] ["Big"] ["Ghost","Pawn"]) [is .battle] fun d => !can d (hit 1 (some 11)) && can d (hit 1 (some 12))
#guard after (scene [] ["Sting"] []) [is .battle,hit 1 none] fun d => life d == (100,90)

/-! ## Costs and conditions -/

#guard after (scene ["Greed"] [] [] [] [] [] ["Pawn","Pawn","Pawn","Pawn"]) [plays "Greed"] fun d => d.a.gone.length == 2 && d.a.grave == [n "Greed"] && d.a.hand.length == 2 && d.a.deck == []
#guard !can (scene ["Greed"] [] [] [] [] [] ["Pawn"]) (plays "Greed") && after (scene ["Dig"] [] []) [plays "Dig"] fun d => d.a.grave.length == 3 && d.a.hand.length == 1
#guard !can (scene ["Boast","Pawn"] [] []) (plays "Boast") && after (scene ["Boast","Big"] [] []) [plays "Boast"] fun d => (d.veil r true).a.hand == [cards.size,n "Big"]
#guard after (scene ["Give Back","Big"] [] []) [plays "Give Back"] fun d => d.a.hand.length == 1 && d.a.deck.length == 3
#guard can (scene ["Underdog"] [] ["Pawn"]) (plays "Underdog") && !can (scene ["Underdog"] ["Pawn"] ["Pawn"]) (plays "Underdog")
#guard let d := scene ["Last Hope"] [] []; !can d (plays "Last Hope") && can {d with a := {d.a with life := 99}} (plays "Last Hope")
#guard ["Pawn","Big"].map (fun c => after (scene ["Raise","Pure Call"] [] [] [] [] [c]) [plays "Raise",is (.put 0 .attack)] (can · (plays "Pure Call"))) == [false,true]
#guard let d := scene ["Crowd"] [] ["Pawn"]; !can d (plays "Crowd") && can {d with b := {d.b with landed := 2}} (plays "Crowd")
#guard !(go (scene ["Mend"] [] [] ["Third"]) [plays "Mend"]).any (can · (uses "Third")) && (go (scene ["Study"] [] [] ["Third"] ["Censor"]) [plays "Study",uses "Censor"]).any (can · (uses "Third"))
-- Mole waits one turn in the grave.
#guard can (scene [] [] [] [] [] ["Mole"]) (uses "Mole") && !can ((scene [] [] []).inter r false [n "Mole"]) (uses "Mole") && !can ((scene [] ["Mole"] []).remove r [1]) (uses "Mole")

/-! ## What cards hear -/

-- Both Twins hear the fall, but only one of them goes on the chain.
def twins (k : Rules) : List Nat := (go (scene ["Twin A","Twin B"] ["Pawn"] ["Big"]) [is .battle,hit 1 (some 11),is (.first 0),is (.aim .none)] k).toList.map fun d =>
  ((List.range 20).foldl (fun d _ => if d.turnOf = 1 then step k d .pass else ((legal k d).find? fun m => m matches .aim _ | .put ..).elim (step k d .pass) (step k d)) d).a.field.length
#guard twins r == [1] && twins {r with solo := false} == [2]
#guard after (scene ["Lord"] ["Tribute"] []) [plays "Lord"] fun d => life d == (103,100) && names d.a == ["Lord"]
#guard after (scene ["Study"] [] [] [] [] [] ["Lucky","Pawn"]) [plays "Study"] fun d => life d == (104,100)
-- A choice to save another unit comes between the blow and this moment. The moment still comes, once, and not for a unit that was saved.
#guard let k : Rules := {r with cards := r.cards.push (spell "Ruin" [Ability.onPlay [.destroyAll .foe]])}
  let d := scene [] [] ["Exile"]
  let d : CardDuel := {d with a := {d.a with hand := [r.cards.size]},b := {d.b with grave := [n "Cloak"]}}
  let ends (m : Move → Bool) : Option (List String × Nat × Nat) := (go d [fun m => m matches .play ..,m] k).map fun d => let d := quiet d k; (names d.b,life d)
  ends (is .pass) == some ([],94,100) && ends (uses "Cloak") == some (["Exile"],100,101)
#guard after (scene ["Flood"] [] ["Exile"]) [plays "Flood"] (fun d => life d == (94,100)) && after (scene [] ["Big"] ["Exile"]) [is .battle,hit 1 (some 11)] fun d => life d == (100,80)

/-! ## Turns, places and recipes -/

#guard after (scene ["Encore"] [] []) [plays "Encore"] fun d => (later d 1).active = 0 && (later d 1).turn == 4 && (later d 2).active = 1
#guard after (scene ["Halves"] [] []) [plays "Halves"] fun d => life d == (50,50)
#guard after {(scene ["Second Wind"] ["Pawn"] []) with stage := .last} [plays "Second Wind"] fun d => d.a.field.all (·.ready)
#guard after (scene [] ["Mark Him"] ["Pawn"]) [uses "Mark Him"] fun d => d.marksOf 11 5 == 2
#guard after (scene ["Pawn Call"] [] [] [] [] [] ["Alias","Big"]) [plays "Pawn Call"] fun d => d.a.hand == [n "Alias"]
#guard (go (scene ["Relic","Pawn","Study"] [] [] [] [] [] ["Pawn","Pawn"]) [plays "Study"]).any fun d => (quiet d).result == some (.won false)
#guard after (scene ["Relic","Pawn"] [] []) [plays "Pawn"] fun d => d.result.isNone
-- Merge takes a unit of each player, and each card goes to the grave of its owner.
#guard after (scene [] ["Pawn"] ["Wall"] [] [] [] [] ["Merge"]) [fun m => m matches .build ..,is (.put 0 .attack)] fun d => names d.a == ["Merge"] && names d.b == [] && d.a.grave == [0] && d.b.grave == [n "Wall"]
#guard !can (scene [] ["Pawn","Pawn"] [] [] [] [] [] ["Merge"]) (· matches .build ..)
def ranked (k : Rules) : List (Nat × Nat) := let d := scene [] ["Wall"] [] [] [] [] [] ["Rank Up"]; (go (d.touch 1 ({· with below := [(false,0),(true,0)]})) [fun m => m matches .build ..,is (.put 0 .attack)] k).toList.map fun d => ((d.a.field.map (·.below.length)).sum,d.a.grave.length)
#guard ranked r == [(3,0)] && ranked (r.alter "Rank Up" fun c => {c with recipes := c.recipes.map ({· with heap := false})}) == [(1,1)]

/-! ## Costs of the hand and effects from the grave -/

-- Discount makes spells cheaper from the table, and Moss gives attack from the grave.
def small : Rules := {cards := #[{name := "Bolt",kind := .spell,cost := 3,abilities := [Ability.onPlay [.burn 2]]},{name := "Discount",kind := .unit,cost := 1,attack := 1,auras := [{reach := .all,filter := {kind := some .spell},cost := -2}]},
  {name := "Moss",kind := .unit,cost := 9,auras := [{source := .grave,reach := .all,attack := 3}]}],watch := true,remote := true}
def poor (field grave : List Nat) (mana : Nat) : CardDuel := ({turn := 3,a := {life := 30,hand := [0],mana,field := small.line 1 field,grave},b := {life := 30,deck := [0]}} : CardDuel).refresh small
#guard small.issues == [] && ({small with remote := false} : Rules).issues != [] && !(legal small (poor [] [] 2)).contains (.play 0) && (legal small (poor [1] [] 1)).contains (.play 0) && (step small (poor [1] [] 2) (.play 0)).a.mana == 1 && (step small (poor [1,1] [] 2) (.play 0)).a.mana == 2
#guard (poor [1] [] 0).a.field.map (·.force) == [1] && (poor [1] [2] 0).a.field.map (·.force) == [4]

/-! ## Columns -/

def grid : Rules := {r with cards := cards.push (trap "Beam" {moment := .answer [.strike],aim := .lane .foe,does := [.destroy]}),slots := 3,covers := 3,spots := #[(-1,-1),(0,-1),(1,-1)],lanes := true}
#guard grid.issues == [] && ({grid with covers := 4} : Rules).issues != []
-- A player chooses the place of a trap. The second player sees the table turned by half, so its place 2 stands before the place 0 of the first player.
def beam (place : Nat) : CardDuel := let d := scene [] [] []; {d with a := {d.a with field := grid.line 1 [0,n "Big"]},b := {d.b with covers := [{id := 31,card := cards.size,turn := 2,place}]}}
#guard (go (scene ["Snap"] [] []) [is (.cover (n "Snap"))] grid).any fun d => legal grid d == [.put 0 .hidden,.put 1 .hidden,.put 2 .hidden] && (step grid d (.put 2 .hidden)).a.covers.map (·.place) == [2]
#guard [2,1,0].map (fun k => (go (beam k) [is .battle,hit 1 none] grid).toList.flatMap fun d => (legal grid d).filterMap fun | .use _ _ _ _ t _ => some t | _ => none) == [[.body 1],[.body 2],[]]

-- A trap in this column silences the other spells and traps there, for both players and for this turn only.
def dim : Rules := {grid with cards := cards ++ #[trap "Dim" {moment := .answer [.any],does := [.dull]},{spell "Lamp" [{moment := .act,source := .stand,does := [.heal 7],once := true}] with stay := .stands},
  {spell "Banner" [] with stay := .stands,auras := [{source := .stand,reach := .all,attack := 4}]}]}
#guard dim.issues == []
#guard let bad (c : Card) : Bool := ({dim with cards := dim.cards.push c} : Rules).issues != []; bad (unit "x" 1 1 [act [.dull]]) && bad (spell "x" [Ability.onPlay [.lock .both (.column 0)]]) && ({dim with lanes := false} : Rules).issues != []
/-- The second player has the trap at a place. The first one has a lamp and a banner at the place 0. -/
def dark (place card : Nat) : CardDuel := let d := scene [] ["Pawn"] []; CardDuel.refresh dim {d with
  a := {d.a with covers := [{id := 41,card,turn := 1,up := true}]},b := {d.b with covers := [{id := 31,card := cards.size,turn := 2,place}]}}
def lamp : Nat := cards.size+1
def light (place : Nat) : Option Nat := (go (dark place lamp) [fun | .use .stand _ _ _ _ _ => true | _ => false,fun | .use .set _ _ _ _ _ => true | _ => false] dim).map fun d => (quiet d dim).a.life
#guard [2,1].map light == [some 100,some 107]
#guard let d := dark 2 (cards.size+2); let e := CardDuel.refresh dim {d with a := {d.a with bans := [.column (-1)]},b := {d.b with bans := [.column (-1)]}}; d.a.field.map (·.force) == [14] && e.a.field.map (·.force) == [10]

/-! ## As many targets as it takes -/

/-- The other player sends away cards until both have the same number on the field. -/
def level_ : Rules := {r with cards := cards.push (spell "Scales" [{Ability.onPlay [.banish] (.every .field) with aim := .unit .foe,even := some ([.zone .foe .field],[.zone .own .field]),other := true}])}
#guard level_.issues == [] && ({level_ with cards := cards.push (spell "x" [{Ability.onPlay [.draw 1] with even := some ([],[])}])} : Rules).issues != []
def scales (mine theirs : List String) : CardDuel := let d := scene [] mine theirs; {d with a := {d.a with hand := [cards.size]}}
#guard let d := scales ["Pawn"] ["Pawn","Wall","Big"]; (go d [fun | .play c .. => c == cards.size | _ => false] level_).any fun d =>
  let d := (List.range 6).foldl (fun d _ => if d.b.field.length = 3 then step level_ d ((legal level_ d).headD .pass) else d) d; d.b.field.length == 1 && d.a.field.length == 1 && d.b.exile.length == 2
#guard let d := scales ["Pawn","Wall"] ["Pawn","Wall"]; !can d (fun | .play c .. => c == cards.size | _ => false) level_ || ((go d [fun | .play c .. => c == cards.size | _ => false] level_).any fun d => (quiet d level_).b.field.length == 2)

/-! ## Whole duels with all cards -/

def pool : List Nat := (List.range cards.size).filter fun k => (cards[k]?).any fun c => 0 < c.copies && !c.vault
def deck : Deck := {name := "all",cards := pool ++ [0,0,0,1,1,2,2],vault := [n "Merge",n "Rank Up"]}
/-- Each player owns the same cards at the end as at the start. Meteor makes Dolls. -/
def whole (d : CardDuel) : Bool :=
  let of_ (s : Side) : List Nat :=
    let p := d.seat s
    let field := (d.sides.flatMap fun t => (d.seat t).field.map (t,·)).flatMap fun (t,b) => (if d.owner t b = s then [b.card] else []) ++ (b.below.filter (·.1 = s)).map (·.2)
    let covers := (d.sides.flatMap fun t => (d.seat t).covers.map (t,·)).filterMap fun (t,c) => if d.past t c.stolen = s then some c.card else none
    (p.deck ++ p.hand ++ p.grave ++ p.exile ++ p.gone ++ p.vault ++ covers ++ field ++ d.attempt.toList.flatMap fun x => (if x.side = s then [x.body.card] else []) ++ (x.body.below.filter (·.1 = s)).map (·.2)).mergeSort
  let all := ((deck.cards.filter (· != n "Toad")) ++ deck.vault).mergeSort
  d.sides.all fun s => (of_ s).filter (· != n "Doll") == all
def known (p : Seat) : Bool := (p.top ++ p.bottom).all (fun c => (p.top ++ p.bottom).count c ≤ p.deck.count c) && p.seen.all (fun c => p.seen.count c ≤ p.hand.count c) &&
  p.dark.all (fun x => (p.dark.map (·.2)).count x.2 ≤ (p.top ++ p.bottom).count x.2) && p.young.all fun c => p.young.count c ≤ p.grave.count c
/-- The deck without Toad, so that all cards can be counted. -/
def counted : Deck := {deck with cards := deck.cards.filter (· != n "Toad")}
def wild (r : Rules) (k : Nat) : Bool := (wander r (start r counted counted (fun _ => true) (fun _ => true) (Dice.ofSeed k)) (k+1000) fun d => whole d && known d.a && known d.b).2
#guard (sweep 300 fun k => wild r k).all id
#guard (sweep 100 fun k => wild {r with beats := false,order := false,solo := false} k).all id && (sweep 100 fun k => wild {r with slots := 3,covers := 3,spots := grid.spots,lanes := true} k).all id
def style : Style := {health := 0,attack := 10,beam := 2,depth := 5,fog := 10}
def games : List (CardDuel × List Move) := sweep 24 fun k => playMoves r ⟨deck,style⟩ ⟨deck,{style with guess := if k % 4 = 0 then 1 else 0,slip := 20}⟩ (Dice.ofSeed k)
#guard games.all fun (d,_) => d.over && !d.endless
-- The players use what a card can do for them: they save units, and they answer with Censor.
#guard 1 ≤ games.countP fun (_,l) => l.any fun m => uses "Cloak" m || uses "Phoenix" m
#guard 1 ≤ games.countP fun (_,l) => l.any (uses "Censor")

/-! ## Texts and broken tables -/

def words : Words := {keys := [(1,"level"),(2,"tribe"),(5,"seal")]}
#guard r.unclear words == [] && cards.all fun c => (c.text r words).all fun t => (t.splitOn "  ").length == 1
def said (name : String) : List String := cards[n name]!.text r words
#guard said "Censor" == ["Once a turn. Answer to an effect that moves a card from a deck, from the hand: Pay this card. Cancel what it does."]
#guard said "Cloak" == ["If a unit of yours would be destroyed, you can save it from the grave: Pay this card. Heal 1."]
#guard said "Trade" == ["First: The enemy takes control of your unit. Second: Take control of an enemy unit."] && said "Feast" == ["For each point of its attack: Heal 1. Destroy an enemy unit."]
def fault (c : Card) (k : Rules := r) : Bool := ({k with cards := cards.push c} : Rules).issues != []
#guard fault (spell "a" [Ability.onPlay [.vow 0]]) && fault (spell "b" [Ability.onPlay [.on 2 .destroy] (.unit .foe)]) && fault (spell "c" [Ability.onPlay [.destroy] (.pair (.card .hand) (.card .grave))]) && fault (spell "d" [Ability.onPlay [.destroy] (.lane)]) &&
  fault (unit "e" 1 1 [{moment := .instead,does := [.draw 1],aged := true}]) && fault (unit "f" 1 1 [{moment := .instead,aim := .unit .foe,does := [.destroy]}]) &&
  fault {unit "g" 1 1 with auras := [{cost := 1}]} && fault {unit "h" 1 1 with auras := [{source := .grave,attack := 1}]}
#guard ({r with solo := true,watch := false} : Rules).issues != [] && ["Cloak","Trade","Tally","Greed"].all r.uncharted.contains

end GamelibTest.CardDuelCatalog
