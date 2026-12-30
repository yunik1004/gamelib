import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Field
import Gamelib.Simulation.CardDuel.Text

/-! Duels of three and four players: whom a player faces, answers from several players, one attack on several opponents, effects against each opponent, time that is counted in turns of the table, a player who
leaves, and teams. Each rule has a case that it allows and one that it refuses. -/
namespace GamelibTest.CardDuelTable
open Gamelib Gamelib.CardDuel Lab

def rite (name : String) (does : List Effect) (aim : Aim := .none) : Card := {name,kind := .spell,abilities := [{moment := .play,source := .hand,aim,does}]}
def man (name : String) (attack health : Nat) (traits : Traits := {}) (abilities : List Ability := []) : Card := {name,kind := .unit,cost := 1,attack,health,traits,abilities}
def cards : Array Card := #[
  man "Page" 2 2,man "Wall" 1 5 {guard := true},man "Bell" 1 1 {} [{moment := .leave,does := [.each (.burn 1)]}],
  rite "Spark" [.burn 3],rite "Storm" [.each (.burn 2)],rite "Snare" [.hurt 2] (.unit .foe),rite "Duel" [.hurt 2] (.unit .rival),rite "Rain" [.hurtAll .foe 1],
  rite "Steal" [.seize] (.unit .foe),rite "Gift" [.lend 2 0 {} [] .round] (.unit .own),rite "Oath" [.lend 2 0 {} [] (.ends 1)] (.unit .own),
  rite "Doom" [.burn 20],rite "Ruin" [.each (.burn 20)],rite "Levy" [.each (.drop 1)],rite "Study" [.draw 1],
  {name := "Deny",kind := .trap,abilities := [{moment := .answer [.link],source := .set,aim := .event,does := [.deny]}]},
  {name := "Ember",kind := .trap,abilities := [{moment := .answer [.any],source := .set,does := [.burn 1]}]}]
/-- Rules without a chain have no cards that answer. -/
def m : Rules := {cards := cards.filter (·.kind != .trap),players := 3,life := 20,mana := 10,firstDraw := true,turns := 180}
/-- All cards with a chain that all players can answer. -/
def k : Rules := {m with cards,chain := true,both := true}
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
/-- Rules in which all units attack at once and the other players block. -/
def w : Rules := {cards,players := 3,turns := 180,life := 20,hand := 7,second := 7,mana := 10,ranks := true,mends := true,chain := true,both := true,slots := 40,covers := 40}
#guard m.issues == [] && k.issues == []

/-- The hand, the units and the cards that lie face down of one player. The units of the seat `s` have the numbers from `10*s+1` on, and its covers have those from `10*s+6` on. -/
def seat (s : Nat) (hand units : List String) (covers : List String := []) (life : Nat := 20) : Seat :=
  {life,mana := 10,most := 10,hand := hand.map c,deck := [0,0,0],field := (m.line (10*s+1) (units.map c)).map ({· with ready := true})
   covers := covers.zipIdx.map fun (x,i) => {id := 10*s+6+i,card := c x,turn := 1}}
/-- The first player is in the second turn of the table. -/
def table (a b : Seat) (more : List Seat) : CardDuel := let d : CardDuel := {turn := more.length+3,fresh := 100,dice := Dice.ofSeed 1,a,b,more}; d.refresh m
def can (d : CardDuel) (x : Move) (r : Rules := m) : Bool := (legal r d).contains x
def go (d : CardDuel) (l : List Move) (r : Rules := m) : Option CardDuel := l.foldlM (fun d x => if can d x r then some (step r d x) else none) d
def ok (d : CardDuel) (l : List Move) (p : CardDuel → Bool) (r : Rules := m) : Bool := (go d l r).any p
def cast (name : String) (t : Target := .none) : Move := .play (c name) t
def lives (d : CardDuel) : List Nat := (List.range d.width).map fun s => (d.seat ⟨s⟩).life
def names (d : CardDuel) (s : Side) : List String := (d.seat s).field.map fun b => m.nameOf b.card
def force (d : CardDuel) (id : Nat) : Nat := (d.body? id).elim 99 (·.2.force)

/-! ## Turns and opponents -/

def calm : CardDuel := table (seat 0 ["Spark","Storm"] ["Page"]) (seat 1 [] ["Page"]) [seat 2 [] ["Wall"]]
-- The turn goes around the table, and the turn of the table is counted for all.
#guard ((List.range 7).foldl (init := ([],calm)) fun (l,d) _ => (l ++ [(d.active,d.lap)],step m d .pass)).1 == [(0,2),(1,2),(2,2),(0,3),(1,3),(2,3),(0,4)]
-- Without a choice a player faces the next one. The player can turn to another opponent, and not to the own seat. The next turn to
-- somebody else needs another move first, so nobody turns without end.
#guard calm.foe 0 = 1 && ok calm [.face 2] (·.foe 0 = 2) && !can calm (.face 0) && !can calm (.face 1) && !can calm (.face 3) && ok calm [.face 2] fun d => !can d (.face 1) && ok d [cast "Spark"] fun d => can d (.face 1) && !can d (.face 2)
-- An attack goes to the player whom the attacker faces. The guard of one opponent does not protect the other one.
#guard ok calm [.attack 1 none] (lives · == [20,18,20]) && ok calm [.face 2] fun d => !can d (.attack 1 none) && can d (.attack 1 (some 21)) && !can d (.attack 1 (some 11))
-- The choice ends with the turn.
#guard ok calm [.face 2,.pass] fun d => d.foe 1 = 2 && ok d [.pass,.pass] fun d => d.active = 0 && d.foe 0 = 1
-- An effect without a target hits the faced opponent, and `each` hits all of them.
#guard ok calm [cast "Spark"] (lives · == [20,17,20]) && ok calm [.face 2,cast "Spark"] (lives · == [20,20,17]) && ok calm [cast "Storm"] (lives · == [20,18,18])
-- A target can belong to any opponent, but `rival` asks for a unit of the faced one.
#guard let d := table (seat 0 ["Snare","Duel","Rain"] ["Page"]) (seat 1 [] ["Page"]) [seat 2 [] ["Page"]]
  can d (cast "Snare" (.body 11)) && can d (cast "Snare" (.body 21)) && !can d (cast "Snare" (.body 1)) && can d (cast "Duel" (.body 11)) && !can d (cast "Duel" (.body 21)) &&
  ok d [.face 2] (fun d => can d (cast "Duel" (.body 21)) && !can d (cast "Duel" (.body 11))) && ok d [cast "Rain"] fun d => [1,11,21].map (fun id => (d.body? id).elim 0 (·.2.health)) == [2,1,1]
-- Each opponent discards an own card.
#guard ok (table (seat 0 ["Levy","Page"] []) (seat 1 ["Page","Page","Page"] []) [seat 2 ["Page"] []]) [cast "Levy"] fun d => [0,1,2].map (fun s => (d.seat ⟨s⟩).hand.length) == [1,2,0]
-- `round` lasts until the next turn of the player, over the turns of all others. `ends 1` lasts until the end of the turn after this one.
#guard let d := table (seat 0 ["Gift","Oath"] ["Page"]) (seat 1 [] []) [seat 2 [] []]
  let past (name : String) := (List.range 4).map fun n => (go d (cast name (.body 1) :: List.replicate n .pass)).elim 99 (force · 1)
  past "Gift" == [4,4,4,2] && past "Oath" == [4,4,2,2]
-- At a table of two both spans end where they ended before.
#guard let d : CardDuel := table (seat 0 ["Gift"] ["Page"]) (seat 1 [] []) []
  let m := {m with players := 2}
  (List.range 3).map (fun n => (go d (cast "Gift" (.body 1) :: List.replicate n .pass) m).elim 99 (force · 1)) == [4,4,2]

/-! ## Answers -/

-- All players can answer in the order of turns, and the effect waits until all of them pass.
#guard let d := table (seat 0 ["Spark"] []) (seat 1 [] [] ["Deny"]) [seat 2 [] [] ["Deny"]]
  let use (id : Nat) (s : Side) (d : CardDuel) := (legal k d).find? fun | .use .set x .. => x = id && d.turnOf = s | _ => false
  ok d [cast "Spark"] (r := k) fun d => d.window.isSome && lives d == [20,20,20] &&
    (use 16 1 d).any (fun x => ok d [x] (r := k) fun d => (List.range 6).foldl (fun d _ => if d.window.isSome then step k d .pass else d) d |> fun d => lives d == [20,20,20]) &&
    -- The third player answers when the second one passes.
    ok d [.pass] (r := k) fun d => (use 26 2 d).isSome && ok d [.pass] (r := k) fun d => lives d == [20,17,20]
-- With one answer in the chain, only a new answer opens it again.
#guard let d := table (seat 0 ["Spark"] []) (seat 1 [] [] ["Ember"]) [seat 2 [] [] ["Ember"]]
  ok d [cast "Spark"] (r := k) fun d => d.turnOf = 1 && ok d [.pass] (r := k) fun d => d.turnOf = 2 && d.window == some 2

/-! ## Stolen units and players who leave -/

def heist : CardDuel := table (seat 0 ["Steal","Doom","Study"] []) (seat 1 [] ["Page"]) [seat 2 ["Steal"] ["Wall"]]
-- A stolen unit goes to the grave of its owner, also after a second theft.
#guard ok heist [cast "Steal" (.body 21)] fun d => names d 0 == ["Wall"] && names d 2 == [] && ((d.touch 21 Body.fell).tidy m |> fun d => (d.seat 2).grave == [c "Wall"] && d.a.grave == [c "Steal"])
#guard ok heist [cast "Steal" (.body 11),.pass,.pass,cast "Steal" (.body 11)] fun d => names d 2 == ["Wall","Page"] && ((d.touch 11 Body.fell).tidy m).b.grave == [c "Page"]
-- When a player leaves, all own cards leave, also from other fields. The duel goes on for the others, and the turn skips the empty seat.
#guard ok heist [cast "Steal" (.body 11),cast "Doom"] fun d => d.b.out && !d.over && names d 0 == [] && d.sides == [0,2] && d.foe 0 = 2 && !can d (.face 1) && ok d [.pass] (·.active = 2)
-- Units that this player had stolen return.
#guard let d := {table (seat 0 ["Doom"] []) (seat 1 [] []) [seat 2 [] []] with b := {seat 1 [] [] with field := (m.line 21 [c "Wall"]).map ({· with stolen := 1})}}
  ok d [cast "Doom"] fun d => names d 2 == ["Wall"] && (d.seat 2).field.all (·.stolen = 0)
-- The last player wins. If the last opponents leave together, the player still wins, and if all leave together, nobody wins.
#guard ok (table (seat 0 ["Ruin"] []) (seat 1 [] []) [seat 2 [] []]) [cast "Ruin"] (·.result == some (.won 0))
#guard ((table (seat 0 [] [] [] 0) (seat 1 [] [] [] 0) [seat 2 [] [] [] 0]).tidy m).result == some .tie
#guard ((table (seat 0 [] [] [] 0) (seat 1 [] [] [] 0) [seat 2 [] []]).tidy m).result == some (.won 2)
-- A player can leave in the own turn. The next one begins, and an empty deck does not hurt the empty seat.
#guard let d := {table (seat 0 [] ["Bell"] [] 1) (seat 1 [] [] [] 20) [seat 2 [] []] with a := {seat 0 [] ["Page"] [] 1 with deck := [],tired := 1}}
  ok d [.pass,.pass,.pass] fun d => d.a.out && d.active = 1 && !d.over && d.lap = 3
-- An attack ends when the attacked player leaves, and other units can still attack the next opponent.
#guard ok (table (seat 0 [] ["Page","Page"]) (seat 1 [] [] [] 2) [seat 2 [] []]) [.attack 1 none] fun d => d.b.out && !can d (.attack 1 none) && ok d [.attack 2 none] (lives · == [20,0,18])

/-! ## Teams -/

def pair : Rules := {m with turns := 240,players := 4,teams := [1,2,1,2]}
def four : CardDuel := let t (s : Nat) (h : List String) (u : List String) (n : Nat) (life : Nat := 20) : Seat := {seat s h u [] life with team := n}
  table (t 0 ["Storm","Snare","Doom","Gift"] ["Page"] 1) (t 1 [] ["Page"] 2) [t 2 [] ["Page"] 1,t 3 [] ["Page"] 2 1]
#guard pair.issues == []
-- Nobody attacks or hurts a partner, and `each` counts opponents only.
#guard four.foes 0 == [1,3] && !can four (.face 2) pair && can four (.face 3) pair && !can four (cast "Snare" (.body 21)) pair && ok four [cast "Storm"] (r := pair) fun d => lives d == [20,18,20,0] && (d.seat 3).out && !d.over
-- A team wins when both opponents are out.
#guard ok four [cast "Storm",cast "Doom"] (r := pair) fun d => match d.result with | some (.won s) => d.allied s 0 && d.allied s 2 && !d.allied s 1 | _ => false

-- With `bond` partners share one life. Damage, costs and healing of one count for both, and the limit of healing holds.
def bonded : Rules := {pair with bond := true,cards := pair.cards ++ #[rite "Cure" [.heal 9],rite "Fix" [.fix .foe 7],rite "Half" [.halve .foe],{rite "Pact" [.draw 1] with pays := [.life 4]}]}
def joined (l : List String) (life : Nat := 20) : CardDuel :=
  let d := four.mapSeats ({· with life,pooled := life})
  {d with a := {d.a with hand := l.map fun x => bonded.cards.toList.findIdx (·.name == x)}}
def shot (life : Nat) (x : String) : List Nat := lives (step bonded (joined [x] life) (.play (bonded.cards.toList.findIdx (·.name == x))))
#guard bonded.issues == [] && ({m with bond := true} : Rules).issues.contains "partners share their life, but the rules have no teams"
#guard shot 20 "Spark" == [20,17,20,17] && shot 20 "Storm" == [20,16,20,16] && shot 15 "Cure" == [20,15,20,15] && shot 15 "Pact" == [11,15,11,15]
-- An effect that sets the life works once for each team.
#guard shot 20 "Fix" == [20,7,20,7] && shot 20 "Half" == [20,10,20,10]
-- The team leaves together.
#guard (step bonded (joined ["Storm"] 4) (cast "Storm")).result == some (.won 0)
#guard ({k with turns := 240,players := 4,teams := [1,1,2,2],bond := true} : Rules).issues == []

/-! ## Common turns -/

/-- Two teams that share their life and their turns. -/
def crew : Rules := {m with turns := 240,players := 4,teams := [1,1,2,2],bond := true,joint := true}
def both : CardDuel :=
  let t (s : Nat) (h u : List String) (n : Nat) : Seat := {seat s h u with team := n,pooled := 20}
  {table (t 0 ["Spark"] ["Page"] 1) (t 1 ["Spark","Storm"] ["Page"] 1) [t 2 [] ["Page"] 2,t 3 ["Page"] [] 2] with joint := true}
#guard crew.issues == [] && ({crew with teams := [],bond := false} : Rules).issues.contains "partners share their turn, but the rules have no teams"
-- The word goes to the partner and back. Each partner uses the own cards and units, in any order. Nobody gives the word twice without another move.
#guard can both (.yield 1) crew && !can both (.yield 0) crew && !can both (.yield 2) crew
#guard ok both [cast "Spark",.yield 1] (r := crew) fun d => d.active = 1 && !can d (.yield 1) crew && can d (.yield 0) crew && ok d [.yield 0] (r := crew) (!can · (.yield 1) crew) &&
  ok d [cast "Storm",.attack 11 none,.yield 0,.attack 1 none] (r := crew) fun d => lives d == [20,20,9,9] && d.turn = both.turn
-- One player ends the turn for the team. Then all partners of the other team draw, and after them the first team begins again.
#guard ok both [.yield 1,.pass] (r := crew) fun d => d.active = 2 && (d.seat 2).hand.length = 1 && (d.seat 3).hand.length = 2 && (d.seat 2).field.all (·.ready) && ok d [.yield 3,cast "Page",.pass] (r := crew) fun d => d.active = 0 && d.a.hand.length = 2 && d.b.hand.length = 3 && d.lap = both.lap+1
-- A change until the next turn of its player lasts over the turn of the other team.
#guard let r := crew; let d := {both with a := {both.a with hand := [c "Gift"]}}
  (List.range 3).map (fun n => (go d (cast "Gift" (.body 1) :: List.replicate n .pass) r).elim 99 (force · 1)) == [4,4,2]
-- A unit that must attack holds the turn of the team, also if a partner has the word.
#guard let r := {crew with cards := crew.cards.push (man "Bull" 2 2 {eager := true})}
  let d := {both with b := {both.b with field := (r.line 11 [r.find "Bull"]).map ({· with ready := true})}}
  r.issues == [] && !can d .pass r && can d (.yield 1) r && ok d [.yield 1,.attack 11 none] (r := r) (can · .pass r)
-- The limit for a common turn counts the cards of all partners.
#guard let l := [c "Page",c "Spark",c "Storm"]
  (m.turnLimit? l).any fun n => (crew.turnLimit? l).any fun k => 2*n < k
/-- The active player of each turn, and the turn of the table. -/
def order (teams : List Nat) (n : Nat) : List (Side × Nat) :=
  let r := {crew with players := teams.length,teams,bond := false}
  ((List.range n).foldl (init := ([],startTable r (List.replicate teams.length ({name := "Pages",cards := List.replicate 40 0},fun _ => true)) (Dice.ofSeed 1))) fun (l,d) _ => (l ++ [(d.active,d.lap)],step r d .pass)).1
-- Partners can sit apart, and a player can have no team. Each team has one turn in each turn of the table.
#guard order [1,1,2,2] 5 == [(0,1),(2,1),(0,2),(2,2),(0,3)] && order [1,2,1,2] 5 == [(0,1),(1,1),(0,2),(1,2),(0,3)] && order [1,2,1,3] 6 == [(0,1),(1,1),(3,1),(0,2),(1,2),(3,2)] && order [0,1,1] 4 == [(0,1),(1,1),(0,2),(1,2)]
-- Without a common life, a partner goes on if the active player leaves.
#guard let r := {crew with bond := false,cards := crew.cards.push (rite "Fall" [.fix .own 0])}
  let d := {both with a := {both.a with hand := [r.find "Fall"]}}
  ok d [.play (r.find "Fall")] (r := r) fun d => d.a.out && d.active = 1 && !d.over && d.turn = both.turn && can d (.attack 11 none) r && ok d [.attack 11 none,.pass] (r := r) (·.active = 2)
/-- Partners attack together, and the other team blocks with units of both. -/
def front : Rules := {w with players := 4,turns := 240,teams := [1,1,2,2],bond := true,joint := true}
#guard front.issues == []
#guard ok (both.refresh front) [.attack 1 none,.yield 1,.attack 11 none,.pass] (r := front) fun d => (d.war.any (·.attackers.length = 2)) &&
  let d := (List.range 8).foldl (fun d _ => if d.window.isSome then step front d .pass else d) d
  d.turnOf = 2 && can d (.block 21 1) front && can d (.block 21 11) front && lives ((List.range 20).foldl (fun d _ => if d.window.isSome || d.war.isSome then step front d .pass else d) d) == [20,20,16,16]
#guard let d := {both.refresh front with more := [{seat 2 [] [] with team := 2,pooled := 20},{seat 3 [] ["Page"] with team := 2,pooled := 20}]}
  ok d [.attack 1 none,.pass] (r := front) fun d => let d := (List.range 8).foldl (fun d _ => if d.window.isSome then step front d .pass else d) d
    d.turnOf = 2 && can d (.block 31 1) front

/-! ## One grid for all -/

/-- Four players around the middle. Each has three places, and a unit from the vault can take the place in the middle. -/
def grid : Rules := {cards := #[{name := "Tower",kind := .unit,vault := true,plain := false,attack := 1,health := 1,arrows := [(-1,-1),(0,-1),(0,1)]},{name := "Page",kind := .unit,attack := 1,health := 1}]
                     players := 4,slots := 3,spots := #[(-1,-2),(0,-2),(1,-2)],shared := #[(0,0)],around := [0,1,2,3]}
def middle (s : Nat) : CardDuel := let f (t : Nat) : Seat := {life := 20,field := if t = s then [{(grid.cards.getD 0 default).body 1 0 with place := 3}] else []}; {turn := 5,a := f 0,b := f 1,more := [f 2,f 3]}
-- Each player sees the own places in front. No two places of the table are the same.
#guard (List.range 4).map (fun s => (List.range 3).map (grid.spot ⟨s⟩)) == [[(-1,-2),(0,-2),(1,-2)],[(2,-1),(2,0),(2,1)],[(1,2),(0,2),(-1,2)],[(-2,1),(-2,0),(-2,-1)]] && (List.range 4).all fun s => grid.spot ⟨s⟩ 3 = (0,0)
-- One player holds the middle, and then nobody else can take it.
#guard [0,1,2,3].all fun s => (List.range 4).all fun t => ((middle s).free grid ⟨t⟩ true).contains 3 = false && ((middle 9).free grid ⟨t⟩ true).contains 3
-- The arrows of a unit in the middle turn with its player.
#guard (List.range 4).map (fun s => (middle s).arrows grid) == [[(-1,-1),(0,-1),(0,1)],[(1,-1),(1,0),(-1,0)],[(1,1),(0,1),(0,-1)],[(-1,1),(-1,0),(1,0)]]
#guard grid.issues.all (!·.contains "place") && ({grid with around := []} : Rules).issues.contains "more than two players share places, but `around` does not say where each one sits" &&
  ({grid with around := [0,1,2]} : Rules).issues.contains "`around` does not have one entry for each player" && ({grid with around := [0,1,2,2]} : Rules).issues.contains "two places on the table are the same point" &&
  ({grid with lanes := true} : Rules).issues.contains "a player sits at a side of the table, so columns do not meet"

/-! ## One attack on several opponents -/

def war : CardDuel := (table (seat 0 [] ["Page","Page"]) (seat 1 [] ["Page"]) [seat 2 [] ["Bell"]]).refresh w
-- One unit attacks the second player and the other one attacks the third. Each of them blocks only the own attacker.
def split : Option CardDuel := go war [.attack 1 none,.face 2,.attack 2 none,.pass] w
#guard split.any fun d => d.war.isSome
def quiet (d : CardDuel) : CardDuel := (List.range 20).foldl (fun d _ => if d.window.isSome || d.war.isSome then step w d .pass else d) d
#guard split.any fun d => lives (quiet d) == [20,18,18]
#guard w.issues == []

/-! ## Texts and checks -/

#guard ["Storm","Spark","Duel","Snare","Rain","Gift","Oath"].map (fun n => (cards.getD (c n) default).text m) == [["Against each enemy in turn: 2 damage to the enemy."],["3 damage to the enemy."],
  ["2 damage to the enemy's unit."],["2 damage to an enemy unit."],["1 damage to all enemy units."],["Give your unit +2 attack until your next turn."],["Give your unit +2 attack until 2 turns have ended."]]
-- At a table of two, "the enemy" is the only one.
#guard (cards.getD (c "Duel") default).text {m with players := 2} == ["2 damage to an enemy unit."]
#guard ({m with players := 1} : Rules).issues.contains "a duel needs two players" && ({m with teams := [1,1,1]} : Rules).issues.contains "all players belong to one team" &&
  ({m with teams := [1,2,1,2]} : Rules).issues.contains "a team has a player who does not sit at the table"

/-! ## Whole duels -/

def deck : Deck := {name := "All",cards := (List.range m.cards.size).filter (· != c "Doom") |>.filter (· != c "Ruin") |>.flatMap (List.replicate 2)}
/-- The cards of a player at all places of the table. -/
def owned (d : CardDuel) (s : Side) : Nat :=
  let p := d.seat s
  p.deck.length+p.hand.length+p.grave.length+p.exile.length+(d.sides.map fun t => ((d.seat t).field.countP (d.owner t · = s))+(d.seat t).covers.countP (d.past t ·.stolen = s)).sum
/-- Random legal moves: no state has a fault, no player who stays loses a card, and each duel ends. -/
def wild (r : Rules) (seed : Nat) : Bool := Id.run do
  let deck := if r.chain then {deck with cards := deck.cards ++ [c "Deny",c "Ember",c "Ember"]} else deck
  let mut d := startTable r (List.replicate r.players (deck,fun _ => seed % 2 = 0)) (Dice.ofSeed seed)
  let mut dice := Dice.ofSeed (seed+500)
  let mut good : Bool := d.width = r.players
  for i in [0:3000] do
    if d.over || !good then break
    let l := legal r d
    if i % 5 = 0 then good := d.faults r == []
    let (n,x) := dice.roll l.length
    dice := x
    d := step r d (l.getD n .pass)
    if !d.over && !d.choosing && d.window.isNone then good := good && d.sides.all (owned d · = deck.cards.length)
  return good && d.over && !d.endless
#guard (sweep 16 (wild m)).all id && (sweep 16 (wild k)).all id && (sweep 16 (wild {pair with cards,chain := true,both := true})).all id && (sweep 16 (wild {k with turns := 240,players := 4,teams := [1,1,2,2],bond := true})).all id && (sweep 16 (wild crew)).all id && (sweep 16 (wild {crew with teams := [1,2,1,2],bond := false})).all id && (sweep 8 (wild front)).all id && (sweep 8 (wild w)).all id && (sweep 8 (wild {m with players := 6,turns := 360})).all id

def style : Style := {beam := 3,deck := 60}
-- All entries sit in each seat equally often. A careful player beats two who play by chance, and each result has one winner.
def l : List Seating := seatings m [⟨deck,style⟩,⟨deck,{style with slip := 100}⟩,⟨deck,{style with slip := 100}⟩] 30
#guard l.length = 30 && (l.take 3).map (·.who) == [[0,1,2],[1,2,0],[2,0,1]] && 2/3 < entryRate l 0 && ((List.range 3).map (seatRate l)).sum ≤ 1 && l.all fun x => x.outs.all (·.2 < x.turns) && x.wait ≤ x.turns
/-- A computer player decides the same if the hands and the face-down cards of all others, also of a partner, are different ones. -/
def blind (r : Rules) (seed : Nat) : Bool := Id.run do
  let mut d := startTable r (List.replicate r.players ({deck with cards := deck.cards ++ if r.chain then [c "Deny",c "Ember"] else []},fun _ => true)) (Dice.ofSeed seed)
  let mut dice := Dice.ofSeed (seed+300)
  let mut good := true
  for i in [0:400] do
    if d.over then break
    let s := d.turnOf
    if i % 7 = 0 && !d.choosing then
      let other (p : Seat) : Seat := {p with hand := p.hand.map fun x => if p.seen.contains x then x else c "Ruin",covers := p.covers.map fun x => if x.up then x else {x with card := c "Page"}}
      let e := (d.after s).foldl (·.edit · other) d
      good := good && if d.window.isSome then reply r style d == reply r style e else plans r style d == plans r style e
    let l := legal r d
    let (n,x) := dice.roll l.length
    dice := x
    d := step r d (l.getD n .pass)
  return good
#guard (sweep 8 (blind m)).all id && (sweep 8 (blind k)).all id && (sweep 8 (blind crew)).all id
-- In common turns, computer players give the word to their partners, and both make moves.
#guard (sweep 6 fun seed => let (d,l) := playTableMoves crew (List.replicate 4 ⟨deck,style⟩) (Dice.ofSeed seed); d.over && !d.endless && 4 < l.countP (· matches .yield _)).all id
-- The limit for the moves of a turn counts the turns to other opponents and steps against each opponent. Random moves stay below it.
def flat : Rules := {m with cards := m.cards.filter fun c => !["Steal","Gift","Oath","Study","Doom","Ruin"].contains c.name}
-- "Study" costs nothing and draws a card, so a turn with it has no limit.
#guard m.turnLimit? [c "Study"] == none && m.loops [c "Study"] == ["Study"] && flat.uncharted == [] && (flat.turnLimit? (List.range flat.cards.size)).any fun n => 20 < n && l.length = 30 &&
  (sweep 20 fun seed => Id.run do
    let r := {flat with moves := 1000}
    let r := if seed % 2 = 0 then r else {r with players := 4,teams := [1,1,2,2],bond := true,joint := true}
    let n := if seed % 2 = 0 then n else (r.turnLimit? (List.range r.cards.size)).getD 0
    let mut d := startTable r (List.replicate r.players ({deck with cards := (List.range flat.cards.size).flatMap (List.replicate 3)},fun _ => true)) (Dice.ofSeed seed)
    let mut dice := Dice.ofSeed (seed+900)
    let mut most := 0
    for _ in [0:3000] do
      if d.over then break
      let a := (legal r d).filter (· != .pass)
      let (k,x) := dice.roll (max 1 a.length)
      dice := x
      d := step r d (a.getD k .pass)
      most := max most d.moves
    return 2 < most && most ≤ n).all id
-- With `leader`, a player hits the opponent who has the most. Without it the choice between equal gains is free.
#guard let d := table (seat 0 [] ["Page"]) (seat 1 [] ["Page"] [] 8) [seat 2 [] ["Page","Page"] [] 20]
  (plans m {leader := 90} d).head?.any fun x => x.2.contains (.face 2)
-- Partners win together.
#guard (seatings pair [⟨deck,style⟩,⟨deck,style⟩,⟨deck,style⟩,⟨deck,style⟩] 8).all fun x => x.won.isEmpty || x.won == [0,2] || x.won == [1,3]
end GamelibTest.CardDuelTable
