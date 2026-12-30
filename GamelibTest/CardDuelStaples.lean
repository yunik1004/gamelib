import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! More kinds of card texts, found by a comparison with well-known cards of large card games: texts with a choice, targets by chance, discoveries, costs with a free number, steps of the other player,
bans on what a Ability.onPlay does, limits for a fact, a trap that holds a unit, weapons and copies. Each kind has a case that works and a case that must not work. The first two tables have a chain and a clash, and the
third one has mana. -/
namespace GamelibTest.CardDuelStaples
open Gamelib Gamelib.CardDuel Lab

def level := 1
def tribe := 2
def follow (does : List Effect) (aim : Aim := .none) : Ability := {moment := .follow,source := .hand,aim,does}
def answer (to : List Event) (does : List Effect) (aim : Aim := .event) (pays : List Pay := [.self]) : Ability := {moment := .answer to,source := .hand,pays,aim,does,once := true}
def spell (name : String) (abilities : List Ability) (cost : Nat := 0) : Card := {name,kind := .spell,cost,abilities}

/-! ## A table with a chain -/

def unit (name : String) (attack defense : Nat) (abilities : List Ability := []) (kin : Int := 1) : Card := {name,kind := .unit,attack,defense,facts := [(level,4),(tribe,kin)],abilities,worth := attack}
def flag (name : String) (ban : Ban) : Card := {spell name [] with stay := .stands,auras := [{source := .stand,whose := .both,bans := [ban]}]}
def trap (name : String) (a : Ability) : Card := {name,kind := .trap,abilities := [{a with source := .set}]}
def any (does : List Effect) (aim : Aim := .none) : Ability := {moment := .answer [.any],aim,does}
def cards : Array Card := #[
  unit "Fox" 10 5,unit "Fox Two" 12 5,unit "Bear" 20 10 [] 2,unit "Rock" 0 25 [] 3,{unit "Husk" 0 0 with copies := 0},
  -- A choice.
  spell "Storm" [Ability.onPlay [.chosen] (.modes [1,2]),follow [.destroy] (.every .field {pose := some .attack}),follow [.sweep .foe]],
  spell "Gift" [{Ability.onPlay [.chosen] (.modes [1,2,3]) with picks := (2,2)},follow [.heal 5],follow [.destroy] (.unit .foe),follow [.burn 7]],
  -- Costs with a free number, and the number of the targets.
  spell "Toll" [{Ability.onPlay [.next 1] with pays := [.many .hand 1 3]},{follow [.destroy] (.unit .foe) with even := some ([.paid],[])}],
  spell "Vault Greed" [{Ability.onPlay [.per .paid (.draw 1)] with pays := [.many .vault 1 2]}],spell "Forget" [{Ability.onPlay [.draw 1] with pays := [.vanish .grave 1]}],
  {unit "Queen" 0 0 [{answer [.linkOf .spell] [.quiet] .event [.force 8] with source := .field,once := false},{moment := .when .built,does := [.per (.parts {}) (.lend 8 0 {} [] .stay)]}] with vault := true,recipes := [{parts := [{least := 2,most := 4}]}]},
  -- Steps of the other player.
  unit "Meteor" 30 6 [{answer [.any] [.bury,.next 1] (.every .field {} .both) [] with needs := [{whose := .foe,arrivals := 2}]},follow [.arrive,.theirs (.model 4 .keptForce)]],
  spell "Swap Hands" [Ability.onPlay [.next 1,.theirs (.next 1)],{follow [.shed] (.card .hand) with picks := (1,1)}],spell "Lone Star" [Ability.onPlay [.next 1] (.unit .both),follow [.destroy] (.rest .field {} .both)],
  -- Answers.
  unit "Ghost" 0 18 [answer [.linkOf .unit] [.destroy] .origin],unit "Tick" 5 2 [answer [.any] [.vow 1] .none,{moment := .when .brought false .foe,source := .deck,does := [.draw 1]}],
  trap "Veto" {answer [.building] [.deny] with pays := []},unit "Digger" 5 5 [{moment := .act,does := [.draw 1],once := true}],unit "Diver" 6 6 [{moment := .act,source := .hand,does := [.arrive]}],
  -- Bans.
  flag "Tomb" (.touch .grave),flag "Lantern" (.touch .exile),flag "One Kin" (.differ tribe),flag "Same Kin" (.agree tribe),flag "Calm" (.hollow .spell),flag "Haze" .slow,flag "Rift" (.losing {kind := some .unit}),
  spell "Erase Name" [Ability.onPlay [.banish,.hollow .both .next] (.card .grave {} .both)],spell "Raise" [Ability.onPlay [.call] (.card .grave {kind := some .unit})],spell "Exile It" [Ability.onPlay [.banish] (.unit .foe)],spell "Dust" [Ability.onPlay [.destroy] (.support .both)],
  spell "Blast" [Ability.onPlay [.burn 6]],spell "Gone" [Ability.onPlay [.vanish] (.unit .foe)],
  -- A trap that holds a unit.
  {trap "Leash" (any [.call,.next 1] (.card .grave {kind := some .unit})) with stay := .stands,abilities := [{any [.call,.next 1] (.card .grave {kind := some .unit}) with source := .set},follow [.bind] (.kept .field)]},
  {spell "Charm" [Ability.onPlay [.wear,.seize,.bind true] (.unit .foe)] with stay := .worn}]
def n (name : String) : Nat := cards.toList.findIdx (·.name == name)
def r : Rules := {cards,life := 100,mana := 0,summons := 1,slots := 5,covers := 5,full := 60,keep := some 6,chain := true,clash := true,wall := true,dry := true,poses := true,watch := true,both := true,
                  order := true,beats := true,stages := true}
#guard r.issues == []

/-- The first player is in the third turn. The covers of both players come from an earlier turn. -/
def scene (hand mine theirs : List String) (covers held grave : List String := []) (table : List String := []) (vault : List String := []) : CardDuel :=
  let own := table.zipIdx.map fun (c,i) => {id := 41+i,card := n c,turn := 1,up := cards[n c]!.kind == .spell}
  ({turn := 3,fresh := 50,a := {life := 100,covers := own,summons := 1,hand := hand.map n,deck := [0,0,0],field := r.line 1 (mine.map n),grave := grave.map n,vault := vault.map n},
    b := {life := 100,hand := held.map n,deck := [0,0,0],field := r.line 11 (theirs.map n),covers := covers.zipIdx.map fun (c,i) => {id := 31+i,card := n c,turn := 2}}} : CardDuel).refresh r
def names (p : Seat) (r : Rules := r) : List String := r.units p
def hand (p : Seat) : List String := p.hand.map r.nameOf
def life (d : CardDuel) : Nat × Nat := (d.a.life,d.b.life)
/-- Play the first legal move that fits, for each entry. A move that nobody can make gives `none`. -/
def go (d : CardDuel) (l : List (Move → Bool)) (r : Rules := r) : Option CardDuel := followBy? r d l
def plays (name : String) : Move → Bool | .play c .. => c = n name | _ => false
def uses (name : String) : Move → Bool | .use _ _ c .. => c = n name | _ => false
def is (m : Move) : Move → Bool := (· == m)
def can (d : CardDuel) (p : Move → Bool) (k : Rules := r) : Bool := (legal k d).any p
/-- Nobody answers, and each new unit takes the first pose. -/
def quiet (d : CardDuel) (k : Rules := r) : CardDuel := (List.range 30).foldl (fun d _ => if d.window.isSome then step k d .pass else if !d.placing.isEmpty then step k d ((legal k d).headD .pass) else d) d
def after (d : CardDuel) (l : List (Move → Bool)) (ok : CardDuel → Bool) (k : Rules := r) : Bool := (go d l k).any fun d => ok (quiet d k)

-- One of two texts. A Ability.onPlay without a target is no choice.
#guard after (scene ["Storm"] ["Fox"] ["Bear"] ["Leash"]) [is (.play (n "Storm") (.mode 1))] fun d => names d.b == [] && d.b.covers.length = 1
#guard after (scene ["Storm"] ["Fox"] ["Bear"] ["Leash"]) [is (.play (n "Storm") (.mode 2))] fun d => names d.b == ["Bear"] && d.b.covers == []
#guard !can (scene ["Storm"] ["Fox"] []) (is (.play (n "Storm") (.mode 1)))
-- Two of three texts, with the target of the second one. Never the same Ability.onPlay twice.
#guard after (scene ["Gift"] [] ["Bear"]) [is (.play (n "Gift") (.of [.mode 1,.mode 2,.body 11]))] fun d => names d.b == [] && life d == (105,100)
#guard (legal r (scene ["Gift"] [] ["Bear"])).countP (plays "Gift") = 3 && (legal r (scene ["Gift"] [] [])).countP (plays "Gift") = 1

-- The cost says how many targets there are.
#guard after (scene ["Toll","Fox","Fox"] [] ["Bear","Rock","Fox"]) [is (.play (n "Toll") .none [[0,0]]),fun _ => true] (fun d => d.b.field.length = 1 && d.a.hand == []) {r with choose := true}
#guard let k := {r with choose := true}; ((legal k (scene ["Toll","Fox","Bear"] [] ["Bear"])).filter (plays "Toll")).length = 3 && !can (scene ["Toll"] [] ["Bear"]) (plays "Toll") k
#guard ((legal r (scene ["Toll","Fox","Bear"] [] ["Bear"])).filter (plays "Toll")).length = 2
#guard after (scene ["Vault Greed"] [] [] [] [] [] [] ["Queen","Queen"]) [is (.play (n "Vault Greed") .none [[n "Queen",n "Queen"]])] fun d => d.a.hand.length = 2 && d.a.vault == []
#guard after (scene ["Forget"] [] [] [] [] ["Fox"]) [plays "Forget"] (fun d => d.a.gone == [0] && d.a.exile == []) && !can (scene ["Forget"] [] []) (plays "Forget")
-- The Queen has as much attack as her parts give, and she pays with it.
def queen : Option CardDuel := (go (scene ["Blast"] ["Fox","Bear"] [] [] [] [] [] ["Queen"]) [fun | .build .. => true | _ => false,fun _ => true]).map quiet
#guard queen.any fun d => d.a.field.map (·.force) == [16]
def court (force : Nat) : CardDuel := let d := scene ["Blast"] [] ["Queen"]; {d with b := {d.b with field := d.b.field.map ({· with attack := force})}}
#guard after (court 16) [plays "Blast",uses "Queen"] (fun d => life d == (100,100) && d.b.field.map (·.force) == [8]) && (go (court 7) [plays "Blast"]).any fun d => !can d (uses "Queen")

-- The units go away, and the other player gets a unit as strong as all of them.
#guard let d := {(scene ["Fox"] ["Bear"] ["Rock"] [] ["Meteor"]) with a := {(scene ["Fox"] ["Bear"] []).a with landed := 1}}
  (go d [plays "Fox",uses "Meteor"]).any (fun d => let d := quiet (step r d (legal r d).head!); names d.b == ["Meteor"] && names d.a == ["Husk"] && d.a.field.map (·.force) == [30]) &&
  !(go {d with a := {d.a with landed := 0}} [plays "Fox"]).any fun d => can d (uses "Meteor")
-- Each player chooses a card of the own hand and discards it.
#guard (go (scene ["Swap Hands","Fox"] [] [] [] ["Bear","Rock"]) [plays "Swap Hands"]).any fun d => d.turnOf = 1 && (legal r d).length = 2 && let d := quiet (step r d (legal r d).head!); d.a.hand.length = 0 && d.b.hand.length = 1
-- Everything but the chosen one.
#guard after (scene ["Lone Star"] ["Fox","Bear"] ["Rock"]) [is (.play (n "Lone Star") (.body 2))] fun d => names d.a == ["Bear"] && names d.b == []

-- The source falls, and its effect still works.
#guard after (scene [] ["Digger"] [] [] ["Ghost"]) [uses "Digger",uses "Ghost"] fun d => names d.a == [] && d.a.hand.length = 1
#guard (go (scene ["Blast"] [] [] [] ["Ghost"]) [plays "Blast"]).any fun d => !can d (uses "Ghost")
-- An arrival by an effect counts, and a play from the hand does not.
#guard let d := {(scene ["Diver"] [] []) with b := {(scene [] [] []).b with vows := [(.turn,n "Tick",1)]}}
  after d [uses "Diver"] (fun d => d.b.hand.length = 1) && after d [plays "Diver"] fun d => names d.a == ["Diver"] && d.b.hand.length = 0
-- An ability that brings its card needs a place and no ban. A cost that takes a unit makes room.
#guard can (scene ["Diver"] ["Fox"] []) (uses "Diver") && !can (scene ["Diver"] ["Fox"] [] [] [] [] ["One Kin"]) (uses "Diver") && !can (scene ["Diver","Raise"] ["Rock","Rock","Rock","Rock","Rock"] [] [] [] ["Fox"]) fun m => uses "Diver" m || plays "Raise" m
#guard can (scene ["Raise"] ["Fox"] [] [] [] ["Bear"] ["One Kin"]) (plays "Raise") && !can (scene ["Raise"] ["Fox"] [] [] [] ["Fox"] ["One Kin"]) (plays "Raise")
-- An arrival by a recipe can be stopped, and a play cannot.
#guard (go (scene ["Fox"] ["Fox","Bear"] [] ["Veto"] [] [] [] ["Queen"]) [fun | .build .. => true | _ => false]).any fun d => can d (uses "Veto")
#guard !(go (scene ["Fox"] [] [] ["Veto"]) [plays "Fox"]).any fun d => can d (uses "Veto")

-- Bans: no way out of the grave, also for a cost, and no way out of the game.
#guard can (scene ["Raise"] [] [] [] [] ["Fox"]) (plays "Raise") && !can (scene ["Raise","Forget"] [] [] [] [] ["Fox"] ["Tomb"]) fun m => plays "Raise" m || plays "Forget" m
#guard can (scene ["Exile It"] [] ["Fox"]) (plays "Exile It") && !can (scene ["Exile It","Forget"] [] ["Fox"] [] [] ["Fox"] ["Lantern"]) fun m => plays "Exile It" m || plays "Forget" m
-- One unit of each tribe: the player chooses which one goes, and a second one cannot come. A unit without a rival is no choice.
#guard after (scene ["One Kin","Fox"] ["Fox","Fox Two","Bear"] ["Rock"]) [plays "One Kin"] fun d => legal r d == [.aim (.body 1),.aim (.body 2)] &&
  after d [is (.aim (.body 1))] fun d => names d.a == ["Fox Two","Bear"] && names d.b == ["Rock"] && !can d (plays "Fox")
-- One tribe for all units: the player chooses until it holds.
#guard after (scene ["Same Kin","Fox","Bear"] ["Fox","Fox Two","Bear"] []) [plays "Same Kin"] fun d => (legal r d).length = 3 &&
  after d [is (.aim (.body 3))] (fun d => names d.a == ["Fox","Fox Two"] && can d (plays "Fox") && !can d (plays "Bear")) &&
  after d [is (.aim (.body 1)),is (.aim (.body 2))] fun d => names d.a == ["Bear"] && !can d (plays "Fox") && can d (plays "Bear")
-- Other spells are empty, and the lasting effect of the other flag stops too. Two such flags stop each other.
#guard !can (scene ["Blast"] [] [] [] [] [] ["Calm"]) (plays "Blast") && can (scene ["Raise"] [] [] [] [] ["Fox"] ["Calm","Tomb"]) (plays "Fox") == false
#guard (scene [] [] [] [] [] [] ["Calm","Tomb"]).barred r false (.touch .grave) == false && (scene [] [] [] [] [] [] ["Tomb"]).barred r false (.touch .grave)
#guard can (scene ["Blast"] [] [] [] [] [] ["Calm","Calm"]) (plays "Blast")
-- A spell must lie on the table for a turn.
#guard let d := scene ["Blast"] [] [] [] [] [] ["Haze"]; !can d (plays "Blast") && can d (is (.cover (n "Blast"))) && after d [is (.cover (n "Blast"))] fun d => !can d fun | .reveal .. => true | _ => false
#guard after (scene ["Exile It","Lone Star"] ["Fox"] ["Bear"] [] [] [] ["Rift"]) [is (.play (n "Lone Star") (.body 1))] fun d => d.b.exile == [n "Bear"] && d.a.grave == [n "Lone Star"]
-- A name without effects can still be played.
#guard after (scene ["Erase Name","Digger"] ["Digger"] [] [] [] ["Digger"]) [is (.play (n "Erase Name") (.card (n "Digger")))] fun d => !can d (uses "Digger") && can d (plays "Digger")
#guard after (scene ["Gone"] [] ["Bear"]) [plays "Gone"] fun d => d.b.gone == [n "Bear"] && d.b.exile == [] && d.b.grave == []
-- The other spells and traps on the table are targets, also the own ones, but not the units.
#guard (legal r (scene ["Dust"] ["Fox"] ["Bear"] ["Leash"] [] [] ["Tomb"])).countP (plays "Dust") = 2

-- The trap brings a unit and holds it. Without the trap the unit falls, and without the unit the trap goes.
def leash (hand : List String := []) : Option CardDuel := (go (scene hand [] ["Bear"] [] [] ["Fox"] ["Leash"]) [uses "Leash"]).map quiet
#guard (leash).any fun d => names d.a == ["Fox"] && d.a.covers.length = 1
#guard (leash ["Dust"]).any fun d => after d [plays "Dust"] fun d => names d.a == [] && d.a.grave.contains 0
#guard (leash ["Lone Star"]).any fun d => after d [is (.play (n "Lone Star") (.body 11))] fun d => names d.a == [] && d.a.covers == []
-- The unit returns to its owner when the charm goes.
def charm : Option CardDuel := (go (scene ["Charm","Dust"] [] ["Bear"]) [plays "Charm"]).map quiet
#guard charm.any fun d => names d.a == ["Bear"] && after d [plays "Dust"] fun d => names d.a == [] && names d.b == ["Bear"]

/-! ## Cards that lie on the table until the chain ends -/

def level_ (source : Zone) (needs : List Need) : Ability := {any [.vanish] (.thing .foe) with
  source,needs,other := true,late := true,even := some ([.zone .foe .field,.zone .foe .set,.zone .foe .stand],[.zone .own .field,.zone .own .set,.zone .own .stand])}
def slow : Array Card := #[
  unit "Fox" 10 5,unit "Bear" 20 10 [] 2,{unit "Pair" 25 25 with vault := true,recipes := [{parts := [{filter := {kind := some .unit},least := 2,most := 2}],key := 7}]},
  -- Costs by chance and by choice, in steps, at the start of the main phase.
  spell "Gamble" [{Ability.onPlay [.per (.bundles 2) (.draw 1),.lock .own .draw] with needs := [{early := true}],pays := [.lot .vault 2 4 2]}],
  spell "Search" [{Ability.onPlay [.lock .foe .half,.per .paid (.peek 1),.next 1] with pays := [.lot .vault 2 4 2 false]},follow [.take,.next 2] (.top 4),follow [.stack false] (.tops 4)],
  spell "Burst" [Ability.onPlay [.burn 9]],spell "Wipe" [Ability.onPlay [.destroyAll .foe]],
  -- An answer from the hand or from the table that leaves the other player as many cards.
  {trap "Level Off" (any []) with abilities := [level_ .set [],level_ .hand [{zone := .field,most := 0},{zone := .set,most := 0},{zone := .stand,most := 0}]]},
  trap "Break" (any [.destroy] (.support .foe)),trap "Stare" (any [.lend 0 0 {mute := true}] (.unit .foe {up := true})),
  {spell "Clock" [Ability.onPlay [.wait 1 1],follow [.destroy] .this] with stay := .stands},
  spell "Merge" [{Ability.onPlay [.build 7 [.field] .both] with pays := [.use .hand 1]}],spell "Fetch" [{Ability.onPlay [.take] (.card .grave) with pays := [.banish .grave 1]}]]
def k (name : String) : Nat := slow.toList.findIdx (·.name == name)
def rs : Rules := {r with cards := slow,linger := true,choose := true}
#guard rs.issues == []
#guard ({rs with linger := false}).issues == ["'Level Off' answers from the hand and does not leave it"]
#guard ({rs with chain := false,linger := true}).issues.contains "cards stay on the table until the chain ends, but the rules have no chain"
def desk (hand mine theirs : List String) (covers held grave vault : List String := []) : CardDuel :=
  {turn := 3,fresh := 50,a := {life := 100,summons := 1,hand := hand.map k,deck := [1,0,1,0,1,0],field := rs.line 1 (mine.map k),grave := grave.map k,vault := vault.map k},
    b := {life := 100,hand := held.map k,deck := [0,0,0],field := rs.line 11 (theirs.map k),covers := covers.zipIdx.map fun (c,i) => {id := 31+i,card := k c,turn := 2}}}
def puts (name : String) : Move → Bool | .play c .. | .use _ _ c .. => c = k name | _ => false
def shows (p : Seat) : List String := p.covers.map fun c => rs.nameOf c.card
def can' (d : CardDuel) (p : Move → Bool) : Bool := can d p rs
def after' (d : CardDuel) (l : List (Move → Bool)) (ok : CardDuel → Bool) : Bool := after d l ok rs
def pairs : List String := List.replicate 5 "Pair"

-- The spell lies on the table while the other player answers. Its loss there does not stop the effect, and then the table is empty.
#guard (go (desk ["Burst"] [] [] ["Break"]) [puts "Burst"] rs).any fun d => shows d.a == ["Burst"] && d.a.grave == [] && d.turnOf = 1 &&
  after' d [puts "Break"] fun d => life d == (100,91) && d.a.covers == [] && d.b.covers == [] && d.a.grave == [k "Burst"] && d.b.grave == [k "Break"]
#guard (go (desk ["Burst"] [] [] ["Break"]) [plays "Burst"] {rs with linger := false}).all fun d => d.a.covers == []
-- It needs a free place.
#guard let d := desk ["Burst"] [] []; let full (n : Nat) : CardDuel := {d with a := {d.a with covers := (List.range n).map fun i => {id := 60+i,card := k "Break",turn := 3}}}; can' (full 4) (puts "Burst") && !can' (full 5) (puts "Burst")
-- A trap from the hand lies on the table and counts there. The other player chooses the cards that go.
#guard (go (desk ["Level Off"] [] ["Fox","Bear"] ["Break"]) [puts "Level Off"] rs).any fun d => let d := quiet d rs; d.turnOf = 1 && (legal rs d).length = 3 &&
  after' d [fun _ => true] fun d => d.b.field.length + d.b.covers.length = 1 && d.b.gone.length = 2 && d.a.covers == [] && d.a.grave == [k "Level Off"]
#guard !can' (desk ["Level Off"] ["Fox"] ["Fox","Bear"]) (puts "Level Off")
-- Two or four cards, never three. The number of cards that chance takes is the number of the choice.
#guard ((legal rs (desk ["Gamble"] [] [] [] [] [] pairs)).filter (puts "Gamble")) == [.play (k "Gamble") .none [[2]],.play (k "Gamble") .none [[4]]]
#guard after' (desk ["Gamble","Gamble"] [] [] [] [] [] pairs) [is (.play (k "Gamble") .none [[4]])] fun d => d.a.gone.length = 4 && d.a.vault.length = 1 && d.a.hand.length = 3 && d.barred rs false .draw
#guard !can' (desk ["Gamble"] [] [] [] [] [] ["Pair"]) (puts "Gamble")
-- It is late after another move of the turn.
#guard after' (desk ["Gamble","Burst"] [] [] [] [] [] pairs) [puts "Burst"] fun d => !can' d (puts "Gamble")
-- The player chooses these cards, sees as many cards of the deck, takes one and sends the rest to the bottom. Damage is half then.
#guard (go (desk ["Search","Burst"] [] [] [] [] [] pairs) [puts "Search"] rs).any fun d => let d := quiet d rs; (legal rs d).length = 2 && let d := quiet (step rs d (.aim (.card (k "Fox")))) rs
  d.a.gone.length = 2 && d.a.hand.contains (k "Fox") && d.a.deck.length = 5 && d.a.bottom == [1] && d.a.top == [] && after' d [puts "Burst"] fun d => life d == (100,96)
-- A face-down unit does not fit.
#guard let d := desk ["Stare"] [] ["Bear"]; let d := {d with a := {d.a with hand := [],covers := [{id := 60,card := k "Stare",turn := 1}]}}
  can' d (puts "Stare") && !can' {d with b := {d.b with field := d.b.field.map ({· with pose := .hidden})}} (puts "Stare")
-- The card itself is the target.
#guard after' (desk ["Clock"] [] []) [puts "Clock"] fun d => let next (d : CardDuel) : CardDuel := (List.range 40).foldl (fun e _ => if e.turn != d.turn then e else step rs e .pass) d
  shows d.a == ["Clock"] && shows (next d).a == ["Clock"] && shows (next (next d)).a == []
-- A unit of each player for one recipe. The cost must leave something to build.
#guard after' (desk ["Merge","Fox"] ["Fox"] ["Bear"] [] [] [] ["Pair"]) [puts "Merge",fun | .build .. => true | _ => false] fun d => d.a.field.map (·.card) == [k "Pair"] && d.b.field == [] && d.b.grave == [k "Bear"]
#guard !can' (desk ["Merge","Fox"] [] ["Bear"] [] [] [] ["Pair"]) (puts "Merge")
-- A cost cannot take the target away.
#guard !can' (desk ["Fetch"] [] [] [] [] ["Fox"]) (puts "Fetch") && ((legal rs (desk ["Fetch"] [] [] [] [] ["Fox","Bear"])).filter (puts "Fetch")).length = 2
-- 200 duels by chance end within their bounds, and no used spell stays on an empty chain.
#guard (List.range 200).all fun seed =>
  let start := desk ["Gamble","Search","Burst","Merge","Stare"] ["Fox","Bear"] ["Bear","Fox"] ["Break","Level Off"] ["Fetch","Level Off","Wipe"] ["Fox","Bear"] pairs
  ((List.range 150).foldl (init := (start,seed+7,true)) fun (d,x,ok) _ => if d.over then (d,x,ok) else
    let l := legal rs d
    let x := (x*1103515245+12345) % 2147483648
    let d := step rs d (l.getD (x/65536 % max 1 l.length) .pass)
    (d,x,ok && !d.endless && (d.window.isSome || d.choosing || !d.chain.isEmpty || (d.a.covers ++ d.b.covers).all (!·.brief)))).2.2
-- Faults of tables: an unknown card inside another step, and a wait on the table for something that finds the card elsewhere.
#guard ({r with cards := #[unit "Maker" 1 1 [{moment := .act,does := [.theirs (.model 9 (.just 1))]}],unit "Waiter" 1 1 [{moment := .when .buried,does := [.draw 1]}]]}).issues ==
  ["'Maker' makes an unknown card","'Waiter' waits on the table for something that finds it in another zone"]

/-! ## A table with mana -/

def man (name : String) (cost attack health : Nat) (abilities : List Ability := []) (traits : Traits := {}) : Card := {name,kind := .unit,cost,attack,health,abilities,traits}
def coins : Array Card := #[
  man "Page" 1 1 2,man "Giant" 6 6 7,man "Rider" 2 3 1 [] {rush := true},man "Axe" 3 3 2 [] {gear := true},man "Knife" 1 1 1 [] {gear := true},{man "Imp" 1 1 1 with copies := 0},
  spell "Missiles" [Ability.onPlay [.next 1,.next 1,.next 1],{follow [.hurt 1] (.any) with blind := true}] 1,spell "Bolt" [Ability.onPlay [.hurt 3,.owe 1] (.any)] 1,spell "Oil" [Ability.onPlay [.grow 3] (.unit .own {gear := true})] 1,
  spell "Rust" [Ability.onPlay [.destroy] (.unit .foe {gear := true})] 1,spell "Peddle" [Ability.onPlay [.discover 3 {most := some 1} 1],follow [.clone] (.offered)] 1,spell "Twin" [Ability.onPlay [.clone .field] (.unit .both)] 2,
  spell "Level All" [Ability.onPlay [.equal (.just 1) true] (.every .field {} .both)] 2,spell "Humble" [Ability.onPlay [.equal (.just 1) false .stay] (.unit .foe)] 1,man "Rogue" 2 2 2 [{Ability.onPlay [.hurt 2] (.any) with needs := [{cast := 1}]}],
  {man "Sage" 2 2 2 with auras := [{reach := .all,filter := {kind := some .spell},power := 1}]},spell "Wave" [Ability.onPlay [.hurtAll .foe 2]] 3,spell "Mind" [{Ability.onPlay [.clone] (.card .hand {} .foe) with blind := true}] 1,
  man "Imp Lord" 4 3 3 [Ability.onPlay [.next 1],{follow [.shed] (.card .hand) with blind := true,picks := (2,2)}],spell "Mine" [Ability.onPlay [.theirs (.clone .deck)] (.named {only := some 5})] 1,
  spell "Brawl" [{Ability.onPlay [.next 1] (.unit .both) with blind := true},follow [.destroy] (.rest .field {} .both)] 5,
  {man "Flame" 0 0 1 [{moment := .act,source := .vault,pays := [.mana 2],aim := .any .both,does := [.hurt 1],once := true}] with vault := true,plain := false}]
def m : Rules := {cards := coins,watch := true}
#guard m.issues == []
def c (name : String) : Nat := coins.toList.findIdx (·.name == name)
def board (hand mine theirs held : List String) (mana : Nat := 10) (seed : Nat := 1) : CardDuel :=
  ({turn := 3,fresh := 50,dice := Dice.ofSeed seed,a := {life := 30,mana,most := mana,hand := hand.map c,deck := [0,0,0],field := (m.line 1 (mine.map c)).map ({· with ready := true}),vault := [c "Flame"]},
    b := {life := 30,hand := held.map c,deck := [0,0,0],field := m.line 11 (theirs.map c)}} : CardDuel).refresh m
def cast (name : String) : Move → Bool | .play k .. => k = c name | _ => false
def hit (a : Nat) (t : Option Nat) : Move → Bool := is (.attack a t)
def next (d : CardDuel) (l : List (Move → Bool)) (ok : CardDuel → Bool) : Bool := after d l ok m
def health (p : Seat) : List Nat := p.field.map (·.health)

-- Three points in all, always on the other side, and not always on the same target. A player who only plans does not know them.
def shots : List (Nat × Nat) := (List.range 40).filterMap fun k => (go (board ["Missiles"] ["Page"] ["Giant"] [] 10 k) [cast "Missiles"] m).map fun d => (30-d.b.life,7-(health d.b).sum)
#guard shots.length = 40 && shots.all (fun (x,y) => x+y = 3) && 3 ≤ shots.eraseDups.length
#guard let see (k : Nat) := step m ((board ["Missiles"] [] ["Giant"] [] 10 k).veil m false) (.play (c "Missiles")); (List.range 10).all fun k => (see k).b == (see 0).b
-- Two cards go, or the only one.
#guard next (board ["Imp Lord","Page","Page","Bolt"] [] [] []) [cast "Imp Lord"] (fun d => d.a.hand.length = 1) && next (board ["Imp Lord","Page"] [] [] []) [cast "Imp Lord"] fun d => d.a.hand == []
-- A discovery shows three different cards that fit, and never a card that only effects make.
#guard (List.range 20).all fun k => (go (board ["Peddle"] [] [] [] 10 k) [cast "Peddle"] m).any fun d =>
  let l := legal m d; l.length = 3 && l.eraseDups.length = 3 && l.all (fun | .aim (.card n _) => (coins[n]!).cost ≤ 1 && n != c "Imp" | _ => false) && (quiet (step m d l.head!) m).a.hand.length = 1
#guard next (board ["Mind"] [] [] ["Giant"]) [cast "Mind"] (fun d => d.a.hand == [c "Giant"] && d.b.hand == [c "Giant"]) && !can (board ["Mind"] [] [] []) (cast "Mind") m
#guard next (board ["Twin"] [] ["Giant"] []) [cast "Twin"] fun d => names d.a m == ["Giant"] && names d.b m == ["Giant"]
#guard next (board ["Mine"] [] [] []) [cast "Mine"] fun d => d.b.deck.count (c "Imp") = 1 && d.a.deck.count (c "Imp") = 0
#guard (List.range 10).all fun k => next (board ["Brawl"] ["Page","Page"] ["Giant","Page"] [] 10 k) [cast "Brawl"] fun d => d.a.field.length + d.b.field.length = 1
-- Less mana in the next own turn, and only once.
#guard next {(board ["Bolt"] [] ["Giant"] [] 4) with a := {(board ["Bolt"] [] [] [] 4).a with most := 4}} [cast "Bolt",is .pass] fun d => d.active = 1 && let d := step m d .pass; d.active = 0 && d.a.mana = 4 && d.a.most = 5 && d.a.owed = 0
-- The health and the attack become a number. Damage by a spell grows, and damage by a unit does not.
#guard next (board ["Level All"] ["Giant"] ["Giant"] []) [cast "Level All"] (fun d => health d.a == [1] && health d.b == [1]) && next (board ["Humble"] [] ["Giant"] []) [cast "Humble"] fun d => d.b.field.map (·.force) == [1]
#guard next (board ["Wave"] ["Sage"] ["Giant"] []) [cast "Wave"] (fun d => health d.b == [4]) && next (board ["Page","Rogue"] ["Sage"] ["Giant"] []) [cast "Page",is (.play (c "Rogue") (.body 11))] fun d => health d.b == [5]
#guard !can (board ["Rogue"] [] ["Giant"] []) (is (.play (c "Rogue") (.body 11))) m && can (board ["Rogue"] [] ["Giant"] []) (cast "Rogue") m
-- A power beside the deck works once in a turn.
#guard next (board [] [] ["Giant"] []) [is (.use .vault (c "Flame") (c "Flame") 0 (.body 11))] fun d => health d.b == [6] && d.a.mana = 8 && !can d (fun | .use .. => true | _ => false) m

-- A rush reaches units and not the player, and in the next turn it reaches both.
#guard next (board ["Rider"] [] ["Page"] []) [cast "Rider"] (fun d => can d (hit 50 (some 11)) m && !can d (hit 50 none) m) && next (board ["Page"] [] ["Page"] []) [cast "Page"] fun d => !can d (hit 50 (some 11)) m
#guard next (board ["Rider"] [] [] []) [cast "Rider",is .pass,is .pass] fun d => can d (hit 50 none) m
-- A weapon attacks at once. Its player takes the damage, and it breaks after two attacks.
#guard next (board ["Axe"] [] ["Giant"] []) [cast "Axe",hit 50 (some 11)] fun d => d.a.life = 24 && health d.b == [4] && health d.a == [1] && !can d (hit 50 none) m
#guard next (board ["Axe"] [] [] []) [cast "Axe",hit 50 none] (fun d => d.b.life = 27 && names d.a m == ["Axe"]) && next (board ["Knife"] [] [] []) [cast "Knife",hit 50 none] fun d => d.b.life = 29 && d.a.field == []
-- Nobody attacks it, damage to all units passes it, and it takes no place. Only the fitting Ability.onPlay finds it.
#guard let d := board ["Rust","Wave","Bolt"] ["Page"] ["Axe"] []; !can d (hit 1 (some 11)) m && can d (hit 1 none) m && !can d (is (.play (c "Bolt") (.body 11))) m &&
  next d [cast "Wave"] (fun d => health d.b == [2]) && next d [cast "Rust"] fun d => d.b.field == []
#guard next (board ["Oil"] ["Axe","Page"] [] []) [cast "Oil"] (fun d => d.a.field.map (·.force) == [6,1]) && !can (board ["Oil"] ["Page"] [] []) (cast "Oil") m
#guard next (board ["Knife"] ["Axe"] [] []) [cast "Knife"] fun d => names d.a m == ["Knife"]
#guard next (board ["Page"] ["Page","Page","Page","Page","Page","Page","Axe"] [] []) [cast "Page"] fun d => d.a.field.length = 8

/-! ## Whole duels, texts and broken tables -/

/-- A duel with moves by chance ends, always has a legal move and stays in its bounds. -/
def wild (r : Rules) (x : Deck) (k : Nat) : Bool :=
  (wander r (start r x x (fun _ => true) (fun _ => true) (Dice.ofSeed k)) (k+1000) fun d =>
    let fits (p : Seat) : Bool := (p.field.countP (!·.traits.gear)) ≤ r.slots && p.field.countP (·.traits.gear) ≤ 1 && p.covers.length ≤ r.covers && p.field.all fun b => 0 < b.health
    (d.choosing || d.window.isSome || d.over || (fits d.a && fits d.b))).2
def all (k : Rules) : List Nat := (List.range k.cards.size).filter fun n => 0 < k.cards[n]!.copies && !k.cards[n]!.vault
def first : Deck := {name := "All",cards := all r ++ all r ++ [0,0,1,1,2,2],vault := [n "Queen",n "Queen"]}
def second : Deck := {name := "Coins",cards := all m ++ all m,vault := [c "Flame"]}
#guard (sweep 200 (wild r first)).all id && (sweep 200 (wild m second)).all id
def style : Style := {health := 0,attack := 10,beam := 2,depth := 5}
#guard (sweep 12 fun k => (playMoves r ⟨first,style⟩ ⟨first,style⟩ (Dice.ofSeed k)).1).all fun d => d.over && !d.endless
def coinGames : List (CardDuel × List Move) := sweep 24 fun k => playMoves m ⟨second,{beam := 3}⟩ ⟨second,{beam := 3,guess := if k % 4 = 0 then 1 else 0}⟩ (Dice.ofSeed k)
#guard coinGames.all fun (d,_) => d.over && !d.endless
-- The players see the worth of a weapon, of a blow by chance and of a discovery.
#guard ["Axe","Missiles","Peddle"].all fun x => coinGames.any fun (_,l) => l.any (cast x)

def words : Words := {keys := [(1,"level"),(2,"tribe")]}
#guard r.unclear words == [] && m.unclear == [] && (cards.all fun x => (x.text r words).all fun t => (t.splitOn "  ").length == 1)
#guard cards[n "Storm"]!.text r words == ["Choose 1 of the 2 that follow:","Destroy all enemy units in attack.","Destroy all spells and traps of the enemy."]
#guard coins[c "Mind"]!.text m == ["Chance chooses. Take a copy of a card from the enemy hand into your hand."] && coins[c "Axe"]!.text m == ["weapon."]
def fault (x : Card) (k : Rules := r) : Bool := ({k with cards := k.cards.push x} : Rules).issues != []
#guard fault (spell "a" [Ability.onPlay [.chosen]]) && fault (spell "b" [Ability.onPlay [.chosen] (.modes [1])]) && fault (spell "c" [Ability.onPlay [.discover 3 {} 1],follow [.draw 1]]) && fault (spell "d" [Ability.onPlay [.bind] (.unit .foe)]) &&
  fault (spell "e" [{Ability.onPlay [.draw 1] with blind := true}]) && fault (spell "f" [{Ability.onPlay [.draw 1] with pays := [.many .hand 3 1]}]) && fault (spell "g" [{Ability.onPlay [.destroy] (.unit .foe) with even := some ([.paid],[])}]) &&
  fault {unit "h" 1 1 with traits := {gear := true}} && fault {unit "i" 1 1 with auras := [{bans := [.hollowCard 0]}]} && !fault (spell "j" [Ability.onPlay [.draw 1]])
#guard ["Axe","Rider","Missiles","Peddle","Bolt"].all m.uncharted.contains && !m.uncharted.contains "Page"

end GamelibTest.CardDuelStaples
