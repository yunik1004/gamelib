import Gamelib.Simulation.CardDuel.Pilot

/-! Rules of a duel at their limits: attacks, waiting effects, the chain, targets that have gone, limits for each turn, costs, hidden cards and computer players. -/
namespace GamelibTest.CardDuel
open Gamelib Gamelib.CardDuel Lab

def text (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}
def cards : Array Card := #[
  {name := "Pawn",kind := .unit,cost := 1,attack := 2,health := 2,clan := 1},
  {name := "Wall",kind := .unit,cost := 2,attack := 1,health := 4,traits := {guard := true}},
  {name := "Imp",kind := .unit,cost := 1,attack := 1,health := 1,clan := 1,abilities := [{moment := .leave,does := [.burn 1]}]},
  {name := "Clerk",kind := .unit,cost := 2,attack := 1,health := 1,clan := 1,abilities := [{moment := .fall,does := [.draw 1]}]},
  {name := "Bolt",kind := .spell,cost := 1,abilities := [text [.hurt 3] .any]},
  {name := "Wave",kind := .spell,cost := 3,abilities := [text [.hurtAll .both 2]]},
  {name := "Drain Fly",kind := .unit,cost := 2,attack := 2,health := 1,traits := {drain := true,leap := true,swift := true}},
  {name := "Snake",kind := .unit,cost := 2,attack := 1,health := 1,traits := {venom := true}},
  {name := "Glass",kind := .unit,cost := 2,attack := 1,health := 1,traits := {shield := true}},
  {name := "Trapdoor",kind := .trap,abilities := [{moment := .answer [.arrival,.strike],source := .set,aim := .event,does := [.destroy]}]},
  {name := "Silence",kind := .trap,abilities := [{moment := .answer [.link],source := .set,aim := .event,does := [.deny]}]},
  {name := "Rebuild",kind := .spell,cost := 2,abilities := [text [.call] (.card .grave {kind := some .unit})]},
  {name := "Giant",kind := .unit,vault := true,plain := false,copies := 1,attack := 9,health := 9,
    abilities := [{moment := .act,source := .vault,pays := [.use .field 2],does := [.arrive]}]},
  {name := "Seer",kind := .unit,cost := 1,attack := 1,health := 1,abilities := [{moment := .act,does := [.draw 1],once := true}]},
  {name := "Tally",kind := .spell,cost := 0,abilities := [text [.burnBy .cast 2]]},
  {name := "Scout",kind := .unit,cost := 1,attack := 1,health := 1,abilities := [{moment := .enter,aim := .card .deck {clan := 1},does := [.take],once := true}]},
  {name := "Mirror",kind := .unit,cost := 0,attack := 1,health := 1,abilities := [{moment := .enter,does := [.make 16]}]},
  {name := "Spring",kind := .spell,cost := 0,abilities := [{moment := .play,source := .hand,does := [.draw 1,.mana 1],once := true}]}]
def r : Rules := {cards,firstDraw := false}
/-- Rules with a chain and a clash of attack numbers. -/
def k : Rules := {r with chain := true,clash := true,wall := true,mana := 0,summons := 1,phases := true,dry := true}

/-- A turn of the first player with this hand and these units. Units of the first player have the numbers from 1 on, and those of the other one from 11 on. -/
def scene (hand mine theirs : List Nat) (covers : List Nat := []) (deck : List Nat := [0,0,0]) (vault : List Nat := []) : CardDuel :=
  {turn := 3,fresh := 50,a := {life := 20,mana := 10,most := 10,summons := 1,hand,deck,vault,field := r.line 1 mine},
   b := {life := 20,deck := [0,0,0],field := r.line 11 theirs,covers := covers.zipIdx.map fun (c,i) => {id := 31+i,card := c,turn := 2}}}
def life (d : CardDuel) : Nat × Nat := (d.a.life,d.b.life)
def field (p : Seat) : List (Nat × Nat × Nat) := p.field.map fun b => (b.card,b.attack,b.health)

/-! Cards by name -/
#guard r.find "Imp" == 2 && r.find "Nobody" == cards.size && r.nameOf 2 == "Imp" && r.nameOf 99 == "?" && r.list [("Wall",2),("Pawn",1)] == [1,1,0]
#guard ((r.alter "Wall" ({· with health := 9})).cards.map (·.health)).toList.take 3 == [2,9,1] && r.alter "Nobody" ({· with health := 9}) == r

/-! Attacks with damage that stays -/
#guard let d := steps r (scene [] [0] [1]) [.attack 1 (some 11)]; field d.a == [(0,2,1)] && field d.b == [(1,1,2)] && d.a.field.all (!·.ready)
-- A guard stops an attack against the player and other units. A unit with `leap` ignores it.
#guard (legal r (scene [] [0] [1,0])) == [.attack 1 (some 11),.pass]
#guard (legal r (scene [] [6] [1])) == [.attack 1 (some 11),.attack 1 none,.pass]
#guard life (steps r {scene [] [6] [1] with a := {(scene [] [6] [1]).a with life := 10}} [.attack 1 none]) == (12,18)
-- Poison defeats a large unit, and a shield stops the first damage only.
#guard field (steps r (scene [] [7] [1]) [.attack 1 (some 11)]).b == []
#guard field (steps r (scene [4,4] [] [8]) [.play 4 (.body 11)]).b == [(8,1,1)] && field (steps r (scene [4,4] [] [8]) [.play 4 (.body 11),.play 4 (.body 11)]).b == []
-- In a clash the smaller attack loses, also if it has fallen to zero. Equal attacks above zero defeat both units, and two units without attack stay.
def clash (mine theirs : Nat) : Nat × Nat × Nat × Nat :=
  let weak (n : Nat) (l : List Body) : List Body := l.map ({· with attack := n})
  let d := scene [] [0] [0]
  let d := (steps k {d with a := {d.a with field := weak mine d.a.field},b := {d.b with field := weak theirs d.b.field}} [.attack 1 (some 11)])
  (d.a.field.length,d.b.field.length,life d)
#guard clash 2 1 == (1,0,20,19) && clash 2 0 == (1,0,20,18) && clash 2 2 == (0,0,20,20) && clash 1 2 == (0,1,19,20)
#guard let d := scene [] [0] [0]; let e := ({d with a := {d.a with field := d.a.field.map ({· with attack := 0})}} : CardDuel).meet k {attacker := 1,target := some 11}; e.a.field.map (·.health) == [0] && life e == (18,20)
#guard let d := scene [] [0] [0]; let f (l : List Body) := l.map ({· with attack := 0}); let e := {d with a := {d.a with field := f d.a.field},b := {d.b with field := f d.b.field}}; e.meet k {attacker := 1,target := some 11} == e
-- A new unit waits for its next turn, unless it is swift.
#guard (legal r (steps r (scene [0] [] []) [.play 0])).all (!· matches .attack ..) && (legal r (steps r (scene [6] [] []) [.play 6])).any (· matches .attack ..)
-- The damage that ends the duel ends it at once, and no move is left.
#guard let d := steps r {scene [4] [] [] with b := {(scene [] [] []).b with life := 3}} [.play 4 (.player true)]; d.result == some (.won false) && legal r d == []
#guard (steps r {scene [5] [2] [2] with a := {(scene [5] [2] []).a with life := 1},b := {(scene [] [] [2]).b with life := 1}} [.play 5]).result != none

/-! Units leave together, and their effects follow in a fixed order: the active player first -/
-- Both Imps and the Clerk die. The Clerk leaves with the others, so it sees nobody fall.
#guard let d := steps r (scene [5] [2,3] [2]) [.play 5]; field d.a == [] && life d == (19,19) && d.a.hand == []
-- A Clerk that stays draws one card for each fallen unit.
#guard let d := steps r (scene [4] [2,3,2] [0]) [.attack 1 (some 11),.attack 3 (some 11)]; d.a.hand.length == 3 && life d == (20,18)
-- In a chain, the effect that waits first resolves last. Both players have one life, so the last link of the chain wins.
#guard (steps k {scene [5] [2] [2] with a := {(scene [5] [2] []).a with life := 1},b := {(scene [] [] [2]).b with life := 1}} [.play 5]).result == some (.won true)
#guard (steps r {scene [5] [2] [2] with a := {(scene [5] [2] []).a with life := 1},b := {(scene [] [] [2]).b with life := 1}} [.play 5]).result == some (.won false)

/-! Answers and the chain -/
/-- The other player holds both traps, and the first player plays a unit. -/
def ambush : CardDuel := steps k (scene [0] [] [] [9,10]) [.play 0]
#guard ambush.window == some true && ambush.turnOf = 1 && legal k ambush == [.use .set 31 9 0 (.body 50),.pass]
#guard let d := steps k ambush [.use .set 31 9 0 (.body 50)]; field d.a == [] && d.a.grave == [0] && d.b.grave == [9] && d.window == none
#guard (steps k ambush [.pass]).a.field.length == 1
-- A trap from this turn cannot answer yet.
#guard (steps k {ambush with window := none,came := [],b := {ambush.b with covers := [{id := 31,card := 9,turn := 3}]}} []).window == none
#guard (uses k {ambush with b := {ambush.b with covers := [{id := 31,card := 9,turn := 3}]}} true (· matches .answer _)) == []
-- A denied spell does nothing. An answer to this answer saves the spell.
def spell : CardDuel := steps k (scene [4] [] [0] [10]) [.play 4 (.body 11)]
#guard legal k spell == [.use .set 31 10 0 (.link 0),.pass]
#guard field (steps k spell [.pass]).b == [] && field (steps k spell [.use .set 31 10 0 (.link 0)]).b == [(0,2,2)]
def twice : CardDuel := steps k {scene [4] [] [0] [10] with a := {(scene [4] [] []).a with covers := [{id := 41,card := 10,turn := 1}]}} [.play 4 (.body 11),.use .set 31 10 0 (.link 0)]
#guard twice.window == some false && twice.chain.length == 2
#guard field (steps k twice [.use .set 41 10 0 (.link 1)]).b == [] && field (steps k twice [.pass]).b == [(0,2,2)]
-- An attack meets nobody if the attacker leaves first.
#guard let d := steps k (scene [] [0] [] [9]) [.attack 1 none]; d.window == some true && life (steps k d [.use .set 31 9 0 (.body 1)]) == (20,20) && life (steps k d [.pass]) == (20,18)

/-! A target that has gone -/
-- The effect is empty, the other effects still happen, and nothing breaks.
#guard Effect.run r {owner := false,card := 4,ability := 0,target := some (.body 99)} .deck .hand (scene [] [] [0]) (.hurt 3) == scene [] [] [0]
#guard Effect.run r {owner := false,card := 11,ability := 0,target := some (.card 7)} .grave .hand (scene [] [] [0]) .call == scene [] [] [0]
#guard Effect.run r {owner := false,card := 10,ability := 0,target := some (.link 4)} .deck .set (scene [] [] [0]) .deny == scene [] [] [0]
/-- No unit has the number of the target, so damage, defeat, return and growth change nothing. -/
theorem gone (d : CardDuel) (id : Nat) (f : Body → Body) (h : d.body? id = none) :
    d.touch id f = d := by simp [touch,h]

/-! Costs, conditions and limits for each turn -/
#guard !(legal k (scene [] [0] [] [] [0] [12])).any (· matches .use .vault ..)
#guard let d := steps k (scene [] [0,2] [] [] [0] [12]) [.use .vault 12 12 0]; field d.a == [(12,9,9)] && d.a.grave == [0,2] && d.a.vault == [] && life d == (20,19)
-- The number of a card in the vault can be equal to the number of a unit, and the cost still takes this unit.
#guard let d := {scene [] [0,2] [] [] [0] [12] with a := {(scene [] [] [] [] [0] [12]).a with field := r.line 12 [0,2]}}; (steps k d [.use .vault 12 12 0]).a.field.map (·.card) == [12]
-- One copy uses the ability, and then no copy can use it again in this turn.
#guard let d := steps r (scene [] [13,13] []) [.use .field 1 13 0]; d.a.hand.length == 1 && (legal r d).all (!· matches .use ..)
#guard (legal r (steps r (scene [] [13,13] []) [.use .field 1 13 0,.pass,.pass])).any (· matches .use ..)
-- One normal summon in each turn.
#guard (legal k (steps k (scene [0,0] [] []) [.play 0])) == [.pass]
-- A spell without a target cannot be played. A search asks for a card and finds only the clan.
#guard !(legal r (scene [11] [] [])).contains (.play 11)
#guard let d := steps r (scene [15] [] [] [] [0,1,2]) [.play 15]; d.choosing && legal r d == [.aim (.card 0),.aim (.card 2)] && (steps r d [.aim (.card 2)]).a.hand == [2] && (steps r d [.aim (.card 2)]).a.deck == [0,1]
#guard (steps r (scene [14] [] []) [.play 14]).b.life == 18 && (steps r (scene [17,14] [] []) [.play 17,.play 14]).b.life == 16
-- The second copy of Spring does nothing in this turn, so the rules do not allow it.
#guard !(legal r (steps r (scene [17,17] [] []) [.play 17])).contains (.play 17)

-- A filter with `either` accepts the cards of its list and no other card.
#guard (List.range cards.size).filter (({either := [2,8]} : Filter).card k) == [2,8] && ({either := [2,8],kind := some .spell} : Filter).card k 2 == false && ({} : Filter).card k 5
/-- The other player holds a Trapdoor. The style decides if it answers this unit. -/
def trapped (y : Style) : Move := reply k y ambush
-- `save` keeps the named card for a greater danger, and it changes nothing for another card.
#guard trapped {} == .use .set 31 9 0 (.body 50) && trapped {save := [(9,5000)]} == .pass && trapped {save := [(10,5000)]} == trapped {}

/-! Phases, empty decks and effects without an end -/
#guard (legal k (steps k (scene [4] [0,0] []) [.attack 1 none,.play 4 (.player true)])) == [.pass] && (legal k (steps k (scene [4] [0,0] []) [.attack 1 none])).any (· matches .attack ..)
#guard (steps k {scene [] [] [] with b := {(scene [] [] []).b with deck := []}} [.pass]).result == some (.won false)
#guard let d := steps r {scene [] [] [] with b := {(scene [] [] []).b with deck := []}} [.pass]; life d == (20,19) && d.active = 1
-- A Mirror makes a Mirror. The field is full after seven units, so the effect ends without a victim. With no limit of places, the rules stop the duel and mark it.
#guard (steps r (scene [16] [] []) [.play 16]).a.field.length == 7 && !(steps r (scene [16] [] []) [.play 16]).endless
#guard let d := steps {r with slots := 10000} (scene [16] [] []) [.play 16]; d.endless && d.result == some .tie
-- After the most moves of a turn, only the end of the turn is legal.
#guard legal {r with moves := 1} (steps {r with moves := 1} (scene [4,4] [] []) [.play 4 (.player true)]) == [.pass]
#guard (steps {r with moves := 1} (scene [4,4] [] []) [.play 4 (.player true),.pass]).endless

/-! Hidden cards -/
def a : Deck := {name := "a",cards := [0,0,0,1,1,2,2,3,3,4,4,4,5,6,6,7,7,8,13,13]}
def known : CardDuel := start r a a (fun _ => true) (fun _ => true) (.ofSeed 3)
-- The player who thinks cannot see the hand of the other player. Another hand of the same size gives the same view and the same plan.
def other : CardDuel := {known with b := {known.b with hand := [6,6,6,6]}}
#guard known.b.hand.length == 4 && known.b.hand != other.b.hand && {known.veil r false with dice := ⟨0⟩} == {other.veil r false with dice := ⟨0⟩}
#guard plans r {} known == plans r {} other
-- An imagined world deals each card of the pool once: the visible cards stay, and the others go to the hand, the covers and the deck.
#guard (List.range 5).all fun n =>
  let d := scene [] [0] [2] [0,0]
  let w := (d.imagine k false [0,0,1,1,2,2,4,8,9,9,10,10] (.ofSeed n)).b
  (w.hand ++ w.covers.map (·.card) ++ w.deck).mergeSort == [0,0,1,1,2,4,8,9,9,10,10] && w.covers.all fun c => [9,10].contains c.card
-- In a dream a new card is unknown.
#guard ((known.veil r false).draw r false 1).a.hand.head? == some cards.size
/-- No legal move of a whole duel is refused, and a record belongs to each turn. -/
def whole (r : Rules) (seed : Nat) : CardDuel := play r ⟨a,{}⟩ ⟨a,{}⟩ (.ofSeed seed)
#guard (List.range 20).all fun n => let d := whole r n; d.over && !d.endless && d.log.length == d.turn && d.log.length ≤ r.turns
-- The same seed gives the same duel.
#guard whole r 5 == whole r 5 && whole r 5 != whole r 6

/-- Cards of one player in all zones. -/
def owned (p : Seat) : List Nat := (p.deck ++ p.hand ++ p.grave ++ p.field.map (·.card) ++ p.covers.map (·.card)).mergeSort
-- No card appears or gets lost in a duel without made cards.
#guard (List.range 20).all fun n => let d := whole r n; owned d.a == a.cards.mergeSort && owned d.b == a.cards.mergeSort

/-! Both sides follow the same rules -/

def turned (s : Side) : Side := ⟨1-s.place⟩
def flipTarget : Target → Target | .player s => .player (turned s) | t => t
def flipMove : Move → Move | .play c t => .play c (flipTarget t) | .use z i c a t => .use z i c a (flipTarget t) | .aim t => .aim (flipTarget t) | m => m
/-- The same duel with the two sides exchanged. -/
def flip (d : CardDuel) : CardDuel :=
  let link (l : Link) : Link := {l with owner := turned l.owner,target := l.target.map flipTarget}
  {d with
    a := d.b,b := d.a,active := turned d.active,waiting := d.waiting.map link,chain := d.chain.map link,came := d.came.map fun (s,i) => (turned s,i)
    window := d.window.map turned,dream := d.dream.map turned,result := d.result.map fun | .won s => .won (turned s) | .tie => .tie
    log := d.log.map fun t => {t with side := turned t.side,life := (t.life.2,t.life.1),lead := -t.lead}}
/-- At each moment of a duel, the exchanged duel has the exchanged legal moves, and each of them leads to the exchanged state. A computer player gives the exchanged reply. -/
def fair (r : Rules) (x y : Deck) (seed : Nat) : Bool :=
  let dice := Dice.ofSeed seed
  let moves := (playMoves r ⟨x,{slip := 40}⟩ ⟨y,{slip := 40}⟩ dice).2
  let first := start r x y (Style.keeps {} r) (Style.keeps {} r) dice
  (moves.foldl (init := (true,first)) fun (ok,d) m =>
    (ok && legal r (flip d) == (legal r d).map flipMove && (legal r d).all (fun m => step r (flip d) (flipMove m) == flip (step r d m)) &&
      (d.window.isNone || reply r {} (flip d) == flipMove (reply r {} d)),step r d m)).1
/-- A deck with traps and searches for the rules with a chain. -/
def c : Deck := {name := "c",cards := [0,0,0,2,2,3,3,4,4,5,6,8,9,9,9,10,10,10,11,15,17],vault := [12]}
#guard (List.range 6).all (fair r a a) && (List.range 12).all (fair k c c) && (List.range 4).all (fair {k with clash := false} a c)
-- The duels hold answers, so the comparison meets the chain too.
#guard (List.range 12).any fun n => (play k ⟨c,{slip := 40}⟩ ⟨c,{slip := 40}⟩ (.ofSeed n)).log.any (0 < ·.answers)

end GamelibTest.CardDuel
