import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! Duels with poses, places, recipes, lasting effects, cards that listen, and answers of both players. Each rule has a case that it allows and a case that it refuses. -/
namespace GamelibTest.CardDuelForms
open Gamelib Gamelib.CardDuel Lab

/-- The keys of the facts: a level, an element and the rating of a unit with arrows. -/
def level := 1
def element := 2
def rating := 3
def lv (n : Nat) (el : Int := 1) : List (Nat × Int) := [(level,n),(element,el)]
def text (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}
def unit (name : String) (attack defense : Nat) (facts : List (Nat × Int)) (abilities : List Ability := []) : Card := {name,kind := .unit,attack,defense,facts,abilities,worth := attack}
def vaulted (c : Card) (recipes : List Recipe) : Card := {c with vault := true,plain := false,copies := 1,recipes}
def cards : Array Card := #[
  unit "Pawn" 10 5 (lv 4),unit "Wall" 3 20 (lv 4 2),unit "Tuner" 5 5 (lv 2),unit "Big" 25 20 (lv 7),
  -- The sum of the levels is exactly 6: one Tuner and other units.
  vaulted (unit "Sum" 24 10 (lv 6)) [{parts := [{filter := {only := some 2}},{filter := {kind := some .unit},most := 5}],tally := .sum level,least := 6,most := 6}],
  -- Two units of level 4 lie below it, and one of them pays for its ability.
  vaulted (unit "Stack" 20 20 [(element,1)] [{moment := .act,pays := [.detach 1],aim := .thing,does := [.destroy],once := true}]) [{parts := [{filter := {kind := some .unit,facts := [.is level 4]},least := 2,most := 2}],fate := .below}],
  -- Two different named units, for a spell with the recipe 1.
  vaulted (unit "Mix" 28 10 (lv 7)) [{parts := [{filter := {only := some 0}},{filter := {only := some 1}}],key := 1}],
  {name := "Melt",kind := .spell,abilities := [text [.build 1 [.hand,.field]]]},
  -- Points left, right and to the front. Each part counts 1 or its own rating.
  {vaulted (unit "Star" 15 0 [(rating,2),(element,3)]) [{parts := [{filter := {kind := some .unit},least := 1,most := 2}],tally := .either rating,least := 2,most := 2}] with arrows := [(-1,-1),(1,-1)],gated := true},
  {vaulted (unit "Nova" 23 0 [(rating,3)]) [{parts := [{filter := {kind := some .unit},least := 1,most := 3}],tally := .either rating,least := 3,most := 3}] with arrows := [(0,1)],gated := true},
  -- A rite from the hand: levels of at least 7.
  {unit "Rite Lord" 26 20 (lv 7) with plain := false,recipes := [{source := .hand,key := 2,parts := [{filter := {kind := some .unit},most := 5,zones := [.hand,.field]}],tally := .sum level,least := 7}]},
  {name := "Rite",kind := .spell,abilities := [text [.build 2 [.hand,.field]]]},
  {name := "Banner",kind := .spell,stay := .stands,auras := [{source := .stand,reach := .all,filter := {facts := [.is element 1]},attack := 5}]},
  {name := "Blade",kind := .spell,stay := .worn,abilities := [text [.wear] (.unit .own)],auras := [{source := .stand,reach := .wearer,attack := 7,traits := {pierce := true}}]},
  {name := "Field",kind := .spell,stay := .ground,auras := [{source := .stand,whose := .both,bans := [.act .grave]}]},
  {name := "Hush",kind := .trap,stay := .stands,abilities := [{moment := .answer [.any],source := .set,does := []}],auras := [{source := .stand,reach := .all,whose := .both,traits := {mute := true}}]},
  unit "Ghost" 8 8 (lv 4) [{moment := .when .buried,source := .grave,does := [.draw 1],once := true}],
  unit "Watcher" 8 8 (lv 4) [{moment := .when .arrives (self := false) (whose := .foe),aim := .event,does := [.destroy],may := true}],
  unit "Flipper" 4 9 (lv 3) [{moment := .when .flips,aim := .unit .foe,does := [.bounce]}],
  {name := "Judge",kind := .trap,abilities := [{moment := .answer [.attempt],source := .set,aim := .event,does := [.deny]}]},
  {name := "Jolt",kind := .spell,abilities := [text [.destroy] (.unit .foe),{moment := .answer [.any],source := .hand,pays := [.self],aim := .unit .foe,does := [.destroy]}]},
  unit "Fader" 3 3 (lv 4) [{moment := .answer [.link],source := .hand,pays := [.self],aim := .event,does := [.deny],speed := some 3}],
  {name := "Twice",kind := .spell,abilities := [{text [.banish] (.unit .both) with picks := (1,2)}]},
  {name := "Thief",kind := .spell,abilities := [text [.seize] (.unit .foe)]},
  {name := "Dig",kind := .spell,abilities := [{text [.take,.next 1] (.card .deck {facts := [.is level 4]}) with late := true},{moment := .follow,source := .hand,aim := .card .hand {},does := [.bury]}]},
  {unit "Low Scale" 5 5 (lv 4) with scale := some 1},{unit "High Scale" 5 5 (lv 4) with scale := some 8},
  unit "Spool" 5 5 (lv 4) [{moment := .act,does := [.mark 9 2],once := true},{moment := .act,pays := [.unmark 9 1],does := [.burn 3]}],
  {unit "Void" 5 5 (lv 4) with auras := [{whose := .both,bans := [.grave]}]},
  {unit "Shy" 5 5 (lv 4) with traits := {veiled := true,safe := true}},{unit "Rock" 5 5 (lv 4) with traits := {firm := true}}]
def n (name : String) : Nat := cards.toList.findIdx (·.name == name)

/-- Five places in a row, and two shared places between both rows. -/
def r : Rules := {cards,life := 100,mana := 0,summons := 1,slots := 5,covers := 5,full := 10,chain := true,clash := true,wall := true,phases := true,dry := true,poses := true,watch := true,
                  spots := #[(-2,-1),(-1,-1),(0,-1),(1,-1),(2,-1)],shared := #[(-1,0),(1,0)],scaled := level}
#guard r.issues == []

def scene (hand mine theirs : List String) (vault : List String := []) (deck : List String := ["Pawn","Pawn","Pawn"]) (covers : List String := []) (held : List String := []) : CardDuel :=
  ({turn := 3,fresh := 50,a := {life := 100,summons := 1,hand := hand.map n,deck := deck.map n,vault := vault.map n,field := r.line 1 (mine.map n)},
    b := {life := 100,hand := held.map n,deck := [0,0,0],field := r.line 11 (theirs.map n),covers := covers.zipIdx.map fun (c,i) => {id := 31+i,card := n c,turn := 2}}} : CardDuel).refresh r
def names (p : Seat) : List String := p.field.map fun b => r.nameOf b.card
def force (p : Seat) : List Nat := p.field.map (·.force)
def life (d : CardDuel) : Nat × Nat := (d.a.life,d.b.life)
def built (d : CardDuel) : List (List (Zone × Nat)) := (legal r d).filterMap fun | .build _ _ l => some l | _ => none

/-! ## Poses -/

def lay (d : CardDuel) (p : Pose) : CardDuel := {d with b := {d.b with field := d.b.field.map ({· with pose := p})}}
def strike (mine theirs : String) (p : Pose := .attack) : List String × List String × (Nat × Nat) :=
  let d := steps r (lay (scene [] [mine] [theirs]) p) [.attack 1 (some 11)]; (names d.a,names d.b,life d)
-- Attack against attack hurts the player. Attack against defense does not, and the wall holds without a loss.
#guard strike "Big" "Pawn" == (["Big"],[],(100,85)) && strike "Big" "Pawn" .defense == (["Big"],[],(100,100))
#guard strike "Pawn" "Wall" .defense == (["Pawn"],["Wall"],(90,100)) && strike "Wall" "Pawn" .defense == (["Wall"],["Pawn"],(98,100))
-- A hidden unit turns up before the fight, and its flip works after it. The attacker returns to the hand.
#guard let d := steps r (lay (scene [] ["Pawn"] ["Flipper"]) .hidden) [.attack 1 (some 11)]; names d.a == [] && d.a.hand == [n "Pawn"]
-- `firm` holds in a fight, and the player still takes the damage.
#guard strike "Big" "Rock" == (["Big"],["Rock"],(100,80))
-- A unit turns once in a turn, not in the turn of its arrival and not after an attack.
#guard (legal r (scene [] ["Pawn"] [])).contains (.turn 1) && !(legal r (steps r (scene [] ["Pawn"] []) [.turn 1])).contains (.turn 1)
#guard !(legal r (steps r (scene ["Pawn"] [] []) [.play 0])).any (· matches .turn _) && !(legal r (steps r (scene [] ["Pawn"] ["Wall"]) [.attack 1 (some 11)])).contains (.turn 1)
#guard !(legal r (steps r (scene [] ["Pawn"] []) [.turn 1])).any (· matches .attack ..)
-- A unit that is set uses the summon of the turn and lies hidden. Nobody can answer it.
#guard let d := steps r (scene ["Pawn","Pawn"] [] []) [.cover 0]; d.a.field.map (·.pose) == [.hidden] && !(legal r d).any (· matches .play ..) && d.came == []
-- A hidden unit shows nothing: a filter for its level does not fit, and the other player sees no card.
#guard let d := lay (scene [] [] ["Pawn"]) .hidden; d.b.field.all (fun b => !({facts := [.is level 4]} : Filter).body r b && ({pose := some .hidden} : Filter).body r b) && (d.veil r false 7).b.field.map (fun b => (b.card,b.force,b.wall)) == [(cards.size,0,7)]

/-! ## Recipes -/

-- Levels 2 and 4 make 6. Two Tuners and a level 7 do not.
#guard built (scene [] ["Tuner","Pawn"] [] ["Sum"]) == [[(.field,1),(.field,2)]] && built (scene [] ["Tuner","Big"] [] ["Sum"]) == [] && built (scene [] ["Pawn","Pawn"] [] ["Sum"]) == []
#guard let d := steps r (scene [] ["Tuner","Pawn"] [] ["Sum"]) [.build (n "Sum") 0 [(.field,1),(.field,2)],.put 0 .attack]; names d.a == ["Sum"] && d.a.grave.length == 2 && d.a.vault == [] && d.a.proper == [n "Sum"]
-- Equal levels go below the unit. Its ability takes one of them, and once in a turn.
def stack : CardDuel := steps r (scene [] ["Pawn","Wall"] ["Big"] ["Stack"]) [.build (n "Stack") 0 [(.field,1),(.field,2)],.put 0 .attack]
#guard stack.a.field.map (·.below.map (·.2)) == [[0,1]] && stack.a.grave == []
#guard let d := steps r stack [.use .field 50 (n "Stack") 0 (.body 11)]; names d.b == [] && d.a.field.map (·.below) == [[(0,1)]] && d.a.grave == [0] && !(legal r d).any (· matches .use ..)
#guard built (scene [] ["Pawn","Tuner"] [] ["Stack"]) == [] && built (lay {(scene [] [] ["Pawn","Pawn"] []) with active := true,b := {(scene [] [] ["Pawn","Pawn"]).b with vault := [n "Stack"]}} .hidden) == []
-- When it falls, the cards below it go to the grave.
#guard let d := (stack.touch 50 Body.fell).tidy r; d.a.grave.mergeSort == [0,1,n "Stack"]
-- A spell builds from the hand and the field. Without all parts nobody can play it.
#guard let d := steps r (scene ["Melt","Pawn"] ["Wall"] [] ["Mix"]) [.play (n "Melt")]; legal r d == [.build (n "Mix") 0 [(.hand,0),(.field,1)]]
#guard let d := steps r (scene ["Melt","Pawn"] ["Wall"] [] ["Mix"]) [.play (n "Melt"),.build (n "Mix") 0 [(.hand,0),(.field,1)],.put 0 .attack]; names d.a == ["Mix"] && d.a.hand == [] && d.a.grave.length == 3
#guard !(legal r (scene ["Melt","Pawn"] ["Pawn"] [] ["Mix"])).any (· matches .play 7 ..) && built (scene [] ["Pawn","Wall"] [] ["Mix"]) == []
-- A rite needs at least its level, from the hand and the field, and the lord is no part of itself.
#guard (built (steps r (scene ["Rite","Rite Lord","Pawn"] ["Pawn"] []) [.play (n "Rite")])).length == 1 && !(legal r (scene ["Rite","Rite Lord","Pawn"] [] [])).contains (.play (n "Rite"))
-- A unit with a recipe returns from the grave only if its recipe brought it before.
#guard let d := scene ["Dig"] [] []; let a : Ability := text [.call] (.card .grave); let e : CardDuel := {d with a := {d.a with grave := [n "Sum",0]}}
  choices r e false (n "Dig") a == [.card 0] && (choices r {e with a := {e.a with proper := [n "Sum"]}} false (n "Dig") a).length == 2

/-! ## Places and arrows -/

def star : CardDuel := steps r (scene [] ["Pawn","Pawn"] [] ["Star","Star","Nova"]) [.build (n "Star") 0 [(.field,1),(.field,2)]]
-- The first unit with arrows needs a shared place, and it never defends.
#guard legal r star == [.put 5 .attack,.put 6 .attack]
#guard let d := steps r star [.put 5 .attack]; r.spot false 5 == (-1,0) && (d.arrows r).mergeSort (fun a b => a.1 ≤ b.1) == [(-2,-1),(0,-1)] && !(legal r d).any (· matches .turn _)
-- The next one can take a place to which an arrow points. A player holds one shared place, so the other one stays shut.
#guard let d := steps r star [.put 5 .attack]; d.free r false true true == [0,2] && d.free r false true false == [0,1,2,3,4] && d.free r false == [0,1,2,3,4] && d.free r true true true == [6]
-- The other player sees the grid turned by half, and the arrow of Nova reaches the row of the other player.
#guard r.spot true 0 == (2,1) && ({star with a := {star.a with field := [{id := 1,card := n "Nova",attack := 1,health := 1,most := 1,place := 5}]}} : CardDuel).arrows r == [(-1,1)] && r.spot true 3 == (-1,1)
-- A rating counts as many units or as one: Star and a Pawn make 3 or 2.
#guard let d := steps r star [.put 5 .attack]; let d : CardDuel := {d with a := {d.a with field := d.a.field ++ [{r.line 1 [0] |>.head! with place := 3}]}}
  (built d).length == 3 && (legal r d).contains (.build (n "Nova") 0 [(.field,1),(.field,50)])

/-! ## Lasting effects -/

-- A banner works on units that come later, only on its element, and it ends with the banner.
def banner : CardDuel := steps r (scene ["Banner","Pawn"] ["Pawn","Wall"] ["Pawn"]) [.play (n "Banner"),.play 0]
#guard force (steps r banner [(legal r banner).headD .pass]).a == [15,3,15] && force banner.b == [10]
#guard force ((banner.scrap r 50).refresh r).a == [10,3,10]
-- A blade leaves with its unit. It pierces a defense.
def blade : CardDuel := steps r (scene ["Blade"] ["Pawn","Pawn"] ["Pawn"]) [.play (n "Blade") (.body 1)]
#guard force blade.a == [17,10] && life (steps r (lay blade .defense) [.attack 1 (some 11)]) == (100,88) && ((blade.touch 1 Body.fell).tidy r).a.covers == [] && ((blade.touch 2 Body.fell).tidy r).a.covers.length == 1
-- The ground forbids abilities from the grave for both players, and a new ground takes the place of the old one.
#guard let d := steps r (scene ["Field","Field"] [] []) [.play (n "Field")]; d.barred r true (.act .grave) && !d.barred r true (.act .hand) && (steps r d [.play (n "Field")]).a.covers.length == 1
-- Silent units neither act nor give. The order of the cards does not matter.
#guard let d := scene [] ["Spool","Void"] []; let e := ({d with b := {d.b with covers := [{id := 40,card := n "Hush",turn := 1,up := true}]}} : CardDuel).refresh r
  d.barred r true .grave && !e.barred r true .grave && (legal r d).any (· matches .use ..) && !(legal r e).any (· matches .use ..) && ((e.scrap r 40).refresh r).a == d.a
-- Under Void, fallen cards leave the game.
#guard let d := steps r (scene [] ["Void"] ["Big"]) [.turn 1]; let d := ((({d with b := {d.b with field := []}} : CardDuel).refresh r).discard r false 1); d.a.grave == [] && ((scene ["Pawn"] ["Void"] []).discard r false 1).a.exile == [0]
-- What an effect lends ends with the turn.
#guard let d := ((scene [] ["Pawn"] []).touch 1 fun b => {b with brief := {attack := 9}}); force d.a == [19] && force (steps r d [.pass]).a == [10]

/-! ## Cards that listen -/

-- Ghost draws when it goes to the grave from any place, once in a turn for both copies.
#guard let d := steps r (scene ["Dig","Ghost","Ghost"] [] [] [] ["Pawn","Pawn"]) [.play (n "Dig"),.aim (.card (n "Ghost"))]; d.a.grave.length == 2 && d.a.hand.length == 3
-- A Watcher can destroy a new enemy unit, or refuse. It does not hear a unit of its own side.
def watched : CardDuel := steps r (scene ["Pawn"] [] ["Watcher"]) [.play 0,.put 0 .attack]
#guard watched.turnOf = 1 && legal r watched == [.aim (.body 50),.pass] && names (steps r watched [.aim (.body 50)]).a == [] && names (steps r watched [.pass]).a == ["Pawn"]
#guard !(steps r (scene ["Pawn"] ["Watcher"] []) [.play 0,.put 1 .attack]).choosing
-- Marks count, and a cost takes them.
#guard let d := steps r (scene [] ["Spool"] []) [.use .field 1 (n "Spool") 0]; d.marksOf 1 9 == 2 && life (steps r d [.use .field 1 (n "Spool") 1,.use .field 1 (n "Spool") 1]) == (100,94) &&
  !(legal r (steps r d [.use .field 1 (n "Spool") 1,.use .field 1 (n "Spool") 1])).any (· matches .use ..)

/-! ## Answers of both players -/

def b : Rules := {r with both := true}
-- Judge stops an arrival: the unit goes to the grave and nobody hears it arrive. Without `both` there is no such moment.
def judged : CardDuel := steps b (scene ["Pawn"] [] ["Watcher"] [] [] ["Judge"]) [.play 0]
#guard judged.turnOf = 1 && names judged.a == [] && (legal b judged).contains (.use .set 31 (n "Judge") 0 .attempt)
#guard let d := steps b judged [.use .set 31 (n "Judge") 0 .attempt]; names d.a == [] && d.a.grave == [0] && !d.choosing && d.window.isNone
-- A player answers an own link after the other player passed, and Fader stops an answer.
def jolt : CardDuel := steps b (scene ["Jolt","Jolt","Fader"] ["Pawn"] ["Wall","Pawn"] [] ["Pawn"] [] ["Fader"]) [.play (n "Jolt") (.body 11)]
#guard jolt.turnOf = 1 && (steps b jolt [.pass]).window == some false && !((steps b jolt [.pass]).legal b).any (· matches .use .hand _ 21 ..)
#guard let d := steps b jolt [.use .hand (n "Fader") (n "Fader") 0 (.link 0)]; d.window == some false && (legal b d).contains (.use .hand (n "Fader") (n "Fader") 0 (.link 1))
-- The answer has speed 3, so an ability with speed 2 cannot answer it.
#guard let d := steps b jolt [.use .hand (n "Fader") (n "Fader") 0 (.link 0)]; !(legal b d).any (· matches .use .hand _ 20 ..)
-- Without the second Fader the first Jolt does nothing, and with it both walls fall.
#guard let d := steps b jolt [.use .hand (n "Fader") (n "Fader") 0 (.link 0),.pass]; names d.b == ["Wall","Pawn"]
#guard let d := steps b jolt [.use .hand (n "Fader") (n "Fader") 0 (.link 0),.use .hand (n "Fader") (n "Fader") 0 (.link 1),.pass]; names d.b == ["Pawn"]
-- Each player can answer at the end of a turn.
#guard let d := steps b (scene [] ["Pawn"] [] [] ["Pawn"] [] ["Jolt"]) [.pass]; d.window == some true && d.active = 0 && names (steps b d [.use .hand 20 20 1 (.body 1)]).a == []

/-! ## Targets, control and choices -/

#guard let d := scene ["Twice"] ["Pawn"] ["Wall"]; (legal r d).filter (· matches .play ..) == [.play 22 (.body 1),.play 22 (.body 11),.play 22 (.also (.body 1) (.body 11))] &&
  (let e := steps r d [.play 22 (.also (.body 1) (.body 11))]; names e.a == [] && names e.b == [] && e.a.exile == [0] && e.b.exile == [1])
-- A stolen unit fights for its new player, and its card goes to the grave of its owner.
#guard let d := steps r (scene ["Thief"] [] ["Pawn"]) [.play (n "Thief") (.body 11)]; names d.a == ["Pawn"] && (legal r d).any (· matches .attack ..) && ((d.touch 11 Body.fell).tidy r).b.grave == [0]
-- An aim cannot reach a veiled unit, and an effect does not destroy a safe one.
#guard !(legal r (scene ["Thief"] [] ["Shy"])).any (· matches .play ..) && (((scene [] [] ["Shy"]).touch 11 Body.fell).tidy r).b.field.length == 1
-- The card that Dig takes is chosen when it works, and then a second choice follows.
#guard let d := steps r (scene ["Dig","Big"] [] [] [] ["Pawn","Wall","Tuner"]) [.play (n "Dig")]; legal r d == [.aim (.card 0)] || (legal r d).length == 1 || d.choosing
#guard let d := steps r (scene ["Dig","Big"] [] [] [] ["Pawn","Ghost","Tuner"]) [.play (n "Dig")]; legal r d == [.aim (.card 0),.aim (.card (n "Ghost"))] && (steps r d [.aim (.card 0)]).choosing && (steps r d [.aim (.card 0),.aim (.card 3)]).a.hand == [0]
-- With `choose`, each payment is a move of its own.
#guard let c : Card := {name := "Trade",kind := .spell,abilities := [{text [.draw 1] with pays := [.use .hand 1]}]}; let k : Rules := {r with cards := cards.push c}
  let d := scene ["Pawn","Wall","Pawn"] [] []; let d : CardDuel := {d with a := {d.a with hand := cards.size :: d.a.hand}}
  ((legal k d).filter (· matches .play 31 ..)).length == 1 && ((legal {k with choose := true} d).filter (· matches .play 31 ..)).length == 2 && (steps {k with choose := true} d [.play 31 .none [[1]]]).a.grave.contains 1

/-! ## Scales -/

-- Units between both scales arrive together, once in a turn. A level equal to a scale does not fit.
def scales : CardDuel := steps r (scene ["Low Scale","High Scale","Pawn","Big"] [] []) [.hang 25,.hang 26]
#guard ((legal r scales).filter (· matches .swing _)).length == 3 && names (steps r scales [.swing [(.hand,0),(.hand,3)],.put 0 .attack,.put 1 .attack]).a == ["Pawn","Big"]
#guard !(legal r (steps r scales [.swing [(.hand,0)],.put 0 .attack])).any (· matches .swing _) && !(legal r (steps r (scene ["Low Scale","Pawn"] [] []) [.hang 25])).any (· matches .swing _)
-- Each unit of a swing counts for a limit of arrivals, also when it comes together with the others.
#guard [0,1,2].map (fun k => let c : Card := {name := "Limit",kind := .spell,stay := .stands,auras := [{source := .stand,whose := .both,bans := [.more k]}]}
    let r : Rules := {r with cards := cards.push c}; let d : CardDuel := {scales with b := {scales.b with covers := [{id := 90,card := cards.size,turn := 2,up := true}]}}
    ((legal r (d.refresh r)).filter (· matches .swing _)).length) == [0,2,3]
-- A fallen scale lies face up in the vault, and the next swing needs a shared place for it.
#guard let d := (scales.scrap r 50); d.a.vault == [25] && d.a.shown == [25] && d.a.grave == []

/-! ## Whole duels -/

def pool : List String := ["Pawn","Pawn","Pawn","Wall","Wall","Tuner","Tuner","Tuner","Big","Melt","Melt","Banner","Blade","Field","Hush","Ghost","Ghost","Watcher","Flipper","Judge","Jolt","Jolt","Fader","Twice","Thief","Dig","Dig",
  "Low Scale","High Scale","Spool","Void","Shy","Rock","Rite","Rite Lord"]
def deck : Deck := {name := "all",cards := pool.map n,vault := ["Sum","Stack","Mix","Star","Star","Nova"].map n}
def style : Style := {health := 0,attack := 10,beam := 2,depth := 5,fog := 10}
/-- Each player owns the same cards at the end as at the start, on the table, below units, and out of the game. -/
def whole (d : CardDuel) : Bool :=
  let of_ (s : Side) : List Nat :=
    let p := d.seat s
    let mine (b : Body) : List Nat := (b.below.filter (·.1 = s)).map (·.2)
    let field := (d.sides.flatMap fun t => (d.seat t).field.map (t,·)).flatMap fun (t,b) => (if d.owner t b = s then [b.card] else []) ++ mine b
    (p.deck ++ p.hand ++ p.grave ++ p.vault ++ p.exile ++ p.covers.map (·.card) ++ field ++ d.attempt.toList.flatMap fun x => (if x.side = s then [x.body.card] else []) ++ mine x.body).mergeSort
  let all := (deck.cards ++ deck.vault).mergeSort
  of_ false == all && of_ true == all
/-- Every move of both players by chance. All places hold one unit, and nobody ever has no move. -/
def wild (r : Rules) (k : Nat) : CardDuel × Bool := Id.run do
  let mut d := start r deck deck (fun _ => true) (fun _ => true) (Dice.ofSeed k)
  let mut dice := Dice.ofSeed (k+9000)
  let mut ok := true
  for _ in [0:600] do
    if d.over then break
    let l := legal r d
    let (i,x) := dice.roll l.length
    dice := x
    d := step r d (l.getD i .pass)
    let places (p : Seat) := p.field.map (·.place)
    ok := ok && !l.isEmpty && whole d && (places d.a).eraseDups.length == d.a.field.length && (places d.b).eraseDups.length == d.b.field.length && d.a.field.length ≤ 6
  return (d,ok)
#guard (sweep 200 fun k => (wild r k).2).all id && (sweep 200 fun k => (wild {b with choose := true} k).2).all id
-- Duels between computer players end, use the recipes and lose no card.
def games : List (CardDuel × List Move) := sweep 24 fun k => playMoves (if k % 2 = 0 then r else b) ⟨deck,style⟩ ⟨deck,{style with slip := 20}⟩ (Dice.ofSeed k)
#guard games.all fun (d,_) => d.over && !d.endless && whole d
#guard 12 ≤ games.countP fun (_,l) => l.any (· matches .build ..)

/-! ## Texts and broken tables -/

def words : Words := {keys := [(1,"level"),(3,"rating"),(9,"charge")],facts := [((2,1),"fire"),((2,2),"stone"),((2,3),"star")]}
def say (name : String) : List String := cards[n name]!.text r words
#guard say "Banner" == ["This stays on the table.","Always: your units (fire card): +5 attack."]
#guard say "Stack" == ["Build: 2 units with level 4. They go below this.","Once a turn. Your turn: Pay 1 card below this. Destroy an enemy card on the table."]
#guard r.unclear words == [] && cards.all fun c => c.kind matches .unit || !(c.text r words).isEmpty
def fault (c : Card) (k : Rules := r) : Bool := ({k with cards := cards.push c} : Rules).issues != []
#guard fault (vaulted (unit "a" 1 1 []) [{parts := []}]) && fault (vaulted (unit "b" 1 1 []) [{parts := [{}],key := 7}]) && fault {name := "c",kind := .spell,abilities := [text [.build 7 [.hand]]]} &&
  fault {name := "d",kind := .spell,abilities := [text [.next 4]]} && fault {name := "e",kind := .spell,stay := .worn} && fault (vaulted (unit "f" 1 1 []) [{parts := [{least := 2}]}])
#guard ({r with watch := false} : Rules).issues != [] && ({r with poses := false} : Rules).issues != [] && ({r with spots := #[]} : Rules).issues != [] && ({r with both := true,chain := false} : Rules).issues != []
-- No limit is proved for cards that the flows of one turn do not know.
#guard r.uncharted.contains "Sum" && !r.uncharted.contains "Pawn" && r.turnLimit? [0] == none

end GamelibTest.CardDuelForms
