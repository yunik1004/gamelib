import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! Card texts of duels with mana and without a chain: secrets, a card that keeps its player alive, changed costs, texts that work two times, damage that falls apart by chance, decks without equal cards and
texts that repeat. Each kind has a case that works and a case that must not work. -/
namespace GamelibTest.CardDuelSecrets
open Gamelib Gamelib.CardDuel Lab

def text (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}
def follow (does : List Effect) (aim : Aim := .none) : Ability := {moment := .follow,source := .hand,aim,does}
def man (name : String) (cost attack health : Nat) (abilities : List Ability := []) (traits : Traits := {}) : Card := {name,kind := .unit,cost,attack,health,abilities,traits}
def spell (name : String) (cost : Nat) (abilities : List Ability) : Card := {name,kind := .spell,cost,abilities}
/-- A secret works in the turn of the other player. -/
def secret (name : String) (a : Ability) : Card := {name,kind := .spell,cost := 3,stay := .secret,abilities := [{a with source := .set,needs := [{mine := some false}]}]}
def cards : Array Card := #[
  man "Page" 1 1 2,man "Giant" 6 6 7,spell "Bolt" 1 [text [.hurt 3] (.any .both)],spell "Blast" 4 [text [.burn 6]],man "Swift" 1 2 1 [] {swift := true},
  secret "Hush" {moment := .when .casts false .foe,does := [.counter]},
  secret "Mirror" {moment := .when .arrives false .foe,aim := .event,does := [.clone .field]},
  secret "Trap" {moment := .when .attacks false .foe,does := [.hurtAll .foe 2,.burn 2]},
  secret "Shell" {moment := .brink,does := [.lock .own .fights,.lock .own .burns]},
  man "Emperor" 5 4 4 [{moment := .dusk,aim := .every .hand {} .own,does := [.price (-1)]}],
  spell "Step" 0 [text [.bounce,.next 1] (.unit .own),follow [.price (-2)] (.kept .hand)],
  spell "Ready" 0 [text [.thrift {kind := some .spell} (-2)]],
  {man "Clerk" 2 3 2 with auras := [{reach := .all,filter := {kind := some .spell},cost := -1,floor := 1}]},
  man "Archer" 3 2 2 [text [.hurt 1] (.any)],man "Hoarder" 2 2 1 [{moment := .leave,does := [.draw 1]}],
  {man "Herald" 3 2 4 with auras := [{reach := .all,filter := {kind := some .unit},twice := some .play}]},{man "Baron" 4 1 7 with auras := [{reach := .all,filter := {kind := some .unit},twice := some .leave}]},
  spell "Hail" 1 [text [.split 3]],{man "Mage" 2 1 1 with auras := [{reach := .all,filter := {kind := some .spell},power := 1}]},
  man "Miser" 6 4 6 [{text [.heal 30] with needs := [{zone := .deck,single := true}]}],spell "Decree" 9 [text [.fix .foe 15]],
  spell "Rot" 2 [text [.hurtAll .both 1,.next 1],{follow [.hurtAll .both 1,.next 1] with needs := [{fell := true}]}],
  spell "Favor" 3 [{text [.per (.short .hand) (.draw 1)] with needs := [{zone := .hand,fewer := true}]}],
  spell "Track" 1 [text [.discover 3 {} 1 (some .deck)],follow [.take] .offered]]
def m : Rules := {cards,watch := true,choose := true}
#guard m.issues == []
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
/-- The first player is in the third turn. `down` are the secrets of the other player. -/
def board (hand mine theirs held : List String) (down : List String := []) (mana : Nat := 10) (seed : Nat := 1) (deck : List String := ["Page","Page","Page"]) : CardDuel :=
  ({turn := 3,fresh := 50,dice := Dice.ofSeed seed,a := {life := 30,mana,most := mana,hand := hand.map c,deck := deck.map c,field := (m.line 1 (mine.map c)).map ({· with ready := true})},
    b := {life := 30,hand := held.map c,deck := [0,0,0],field := m.line 11 (theirs.map c),covers := down.zipIdx.map fun (x,i) => {id := 31+i,card := c x,turn := 2}}} : CardDuel).refresh m
def go (d : CardDuel) (l : List Move) : Option CardDuel := l.foldlM (fun d x => if (legal m d).contains x then some (step m d x) else none) d
def ok (d : CardDuel) (l : List Move) (p : CardDuel → Bool) : Bool := (go d l).any p
def cast (name : String) (t : Target := .none) : Move := .play (c name) t
def life (d : CardDuel) : Nat × Nat := (d.a.life,d.b.life)
def names (p : Seat) : List String := p.field.map fun b => m.nameOf b.card
def health (p : Seat) : List Nat := p.field.map (·.health)

/-! ## Secrets -/

-- The secret costs mana and lies face down. The other player sees a card and not which one. The same one cannot lie there twice.
#guard ok (board ["Hush","Hush"] [] [] []) [cast "Hush"] fun d => d.a.mana = 7 && d.a.covers.map (·.up) == [false] && d.a.grave == [] && !(legal m d).contains (cast "Hush") && (d.veil m true).a.covers.map (·.card) == [cards.size]
#guard !(legal m (board ["Hush"] [] [] [] [] 2)).contains (cast "Hush")
-- The spell of the other player does nothing, and both cards go to the grave. A unit does not wake this secret.
#guard ok (board ["Blast","Blast"] [] [] [] ["Hush"]) [cast "Blast"] fun d => life d == (30,30) && d.b.covers == [] && d.b.grave == [c "Hush"] && d.a.grave == [c "Blast"] && d.a.mana = 6 && ok d [cast "Blast"] fun d => life d == (30,24)
#guard ok (board ["Page"] [] [] [] ["Hush"]) [cast "Page"] fun d => names d.a == ["Page"] && d.b.covers.length = 1
-- The own spell does not wake it, and nothing wakes it in the own turn.
#guard ok {board ["Blast"] [] [] [] with a := {(board ["Blast"] [] [] []).a with covers := [{id := 41,card := c "Hush",turn := 1}]}} [cast "Blast"] fun d => life d == (30,24) && d.a.covers.length = 1
#guard cards[c "Clerk"]!.text m == ["Always: Each spell in the hand of yours costs -1 mana, but not less than 1."] && cards[c "Miser"]!.text m == ["Played from the hand: If all cards in your deck are different: Heal 30."]
-- A copy of the unit that arrives.
#guard ok (board ["Giant"] [] [] [] ["Mirror"]) [cast "Giant"] fun d => names d.a == ["Giant"] && names d.b == ["Giant"] && d.b.covers == []
-- The attacker falls before its blow. Another attack finds no secret.
#guard ok (board [] ["Page","Page","Giant"] [] [] ["Trap"]) [.attack 1 none] fun d => names d.a == ["Giant"] && life d == (28,30) && ok d [.attack 3 none] fun d => life d == (28,24)

/-! ## The last life -/

def low (n : Nat) (d : CardDuel) : CardDuel := {d with b := {d.b with life := n}}
-- The player keeps the life from before the blow and takes no more damage in this turn. The card works once.
#guard ok (low 5 (board ["Blast","Blast"] ["Giant"] [] [] ["Shell"])) [cast "Blast"] fun d => life d == (30,5) && !d.over && d.b.covers == [] && ok d [cast "Blast",.attack 1 none] fun d => life d == (30,5) && !d.over
#guard ok (low 5 (board [] ["Giant"] [] [] ["Shell"])) [.attack 1 none] fun d => life d == (30,5) && !d.over
-- Damage that leaves life does not wake it. Without it the player loses.
#guard ok (low 7 (board ["Blast"] [] [] [] ["Shell"])) [cast "Blast"] fun d => life d == (30,1) && d.b.covers.length = 1
#guard ok (low 5 (board ["Blast"] [] [] [])) [cast "Blast"] fun d => d.over

/-! ## Costs -/

-- Each card of the hand costs one less for good, also after the unit has gone, and a new card does not.
#guard ok (board ["Emperor","Giant","Giant","Bolt"] [] [] []) [cast "Emperor",.pass] fun d => [c "Giant",c "Bolt"].map (d.price m false) == [5,0] && d.a.costs.length = 3
#guard ok {board ["Giant"] [] [] [] with a := {(board ["Giant","Giant"] [] [] []).a with costs := [(c "Giant",-2)]}} [cast "Giant"] fun d => d.a.mana = 6 && d.a.costs == [] && d.price m false (c "Giant") = 6
-- The unit returns and costs two less. The two points belong to this copy.
#guard ok (board ["Step"] ["Giant"] [] []) [cast "Step" (.body 1)] fun d => names d.a == [] && d.price m false (c "Giant") = 4 && ok d [cast "Giant"] fun d => d.a.mana = 6 && d.a.costs == []
-- Only the next spell of this turn is cheap. A unit neither gets nor takes it.
#guard ok (board ["Ready","Page","Blast","Blast"] [] [] []) [cast "Ready",cast "Page",cast "Blast"] fun d => d.a.mana = 7 && d.price m false (c "Blast") = 4
#guard ok (board ["Ready","Blast"] [] [] []) [cast "Ready",.pass,.pass] fun d => d.active = 0 && d.price m false (c "Blast") = 4
-- A floor holds for this card, and a cost below it stays.
#guard let d := board ["Bolt","Blast","Step"] ["Clerk"] [] []; [c "Bolt",c "Blast",c "Step"].map (d.price m false) == [1,3,0]
-- The other player does not see the changed costs.
#guard ok (board ["Step"] ["Giant"] [] []) [cast "Step" (.body 1)] fun d => (d.veil m true).a.costs == []

/-! ## Two times, by chance and again -/

#guard ok (board ["Archer"] ["Herald"] [] []) [cast "Archer" (.player true)] (fun d => life d == (30,28)) && ok (board ["Archer"] [] [] []) [cast "Archer" (.player true)] fun d => life d == (30,29)
-- The doubled text of a spell stays single, and so does the text of a unit of the other player.
#guard ok (board ["Blast"] ["Herald"] [] []) [cast "Blast"] (fun d => life d == (30,24)) && ok (board ["Archer"] [] ["Herald"] []) [cast "Archer" (.player true)] fun d => life d == (30,29)
#guard ok (board ["Bolt"] ["Hoarder","Baron"] [] []) [cast "Bolt" (.body 1)] (fun d => d.a.hand.length = 2) && ok (board ["Bolt"] ["Hoarder"] ["Baron"] []) [cast "Bolt" (.body 1)] fun d => d.a.hand.length = 1
-- Three points, or four with one more point of damage. A dead unit takes no point.
def shots (mine : List String) : List (Nat × Nat) := (List.range 40).filterMap fun k => (go (board ["Hail"] mine ["Page"] [] [] 10 k) [cast "Hail"]).map fun d => (30-d.b.life,2-(health d.b).sum)
#guard (shots []).length = 40 && (shots []).all (fun (x,y) => x+y = 3 && y ≤ 2) && (shots []).eraseDups.length = 3 && (shots ["Mage"]).all fun (x,y) => x+y = 4 && y ≤ 2
#guard ok (board ["Miser"] [] [] [] [] 10 1 ["Page","Bolt"]) [cast "Miser"] (fun d => d.a.field.length = 1) &&
  let hurt (deck : List String) := let d := board ["Miser"] [] [] [] [] 10 1 deck; {d with a := {d.a with life := 3}}
  ok (hurt ["Page","Bolt"]) [cast "Miser"] (fun d => d.a.life = 30) && ok (hurt ["Page","Bolt","Page"]) [cast "Miser"] fun d => d.a.life = 3
#guard ok (board ["Decree"] [] [] []) [cast "Decree"] (fun d => life d == (30,15)) && ok (low 4 (board ["Decree"] [] [] [])) [cast "Decree"] fun d => life d == (30,15)
-- The wave comes again as long as a unit falls: healths 1, 2 and 7 give three waves.
#guard ok (board ["Rot"] ["Hoarder"] ["Page","Giant"] []) [cast "Rot"] (fun d => names d.a == [] && health d.b == [4]) && ok (board ["Rot"] [] ["Page","Giant"] []) [cast "Rot"] fun d => health d.b == [1,6]
#guard ok (board ["Favor"] [] [] ["Page","Page","Page"] [] 10 1 ["Page","Page","Page","Page"]) [cast "Favor"] (fun d => d.a.hand.length = 3) && !(legal m (board ["Favor","Page"] [] [] ["Page"])).contains (cast "Favor")
-- The discovery shows cards of the own deck, and the chosen one leaves it.
#guard ok (board ["Track"] [] [] [] [] 10 1 ["Giant","Page","Page","Bolt"]) [cast "Track"] fun d => (legal m d).length = 3 && ok d [.aim (.card (c "Giant"))] fun d => d.a.hand == [c "Giant"] && d.a.deck.length = 3 && !d.a.deck.contains (c "Giant")

/-! ## Whole duels -/

def deck : Deck := {name := "All",cards := List.range cards.size ++ List.range cards.size}
def wild (seed : Nat) : Bool := Id.run do
  let mut d := start m deck deck (fun _ => true) (fun _ => true) (Dice.ofSeed seed)
  let mut dice := Dice.ofSeed (seed+1000)
  let mut good := true
  for _ in List.range 1500 do
    if d.over then break
    let l := legal m d
    let (i,x) := dice.roll l.length
    dice := x
    d := step m d (l.getD i .pass)
    good := good && !l.isEmpty && !d.endless && [d.a,d.b].all fun p => p.covers.all (!·.up) && (p.covers.map (·.card)).eraseDups.length = p.covers.length && (d.choosing || p.costs.all fun x => p.hand.contains x.1)
  return good && d.over
#guard (sweep 200 wild).all id
def games : List (CardDuel × List Move) := sweep 24 fun k => playMoves m ⟨deck,{beam := 3}⟩ ⟨deck,{beam := 3}⟩ (Dice.ofSeed k)
#guard games.all fun (d,_) => d.over && !d.endless
#guard ["Hush","Trap","Emperor","Hail","Track"].all fun x => games.any fun (_,l) => l.any fun | .play k .. => k = c x | _ => false

#guard m.unclear == [] && cards.all fun x => (x.text m).all fun t => (t.splitOn "  ").length == 1
#guard cards[c "Shell"]!.text m == ["Secret: this lies face down until it works.","If damage would take your last life, you keep the life from before: If it is the turn of the enemy: You cannot lose life in fights this turn. You cannot lose life by effects this turn."]
def faults (x : Card) (k : Rules := m) : List String := ({k with cards := #[x]} : Rules).issues
#guard faults {spell "a" 1 [text [.draw 1]] with stay := .secret} == ["'a' is a secret that nothing can start"]
#guard faults (spell "b" 1 [text [.counter]]) != [] && faults (secret "c" {moment := .when .casts false .foe,does := [.counter]}) {m with chain := true} != []
#guard faults (spell "d" 1 [text [.thrift {} (-1)]]) {m with mana := 0} != [] && faults {man "e" 1 1 1 with auras := [{twice := some .dawn}]} != [] && faults (secret "f" {moment := .brink,aim := .unit .foe,does := [.destroy]}) != []

end GamelibTest.CardDuelSecrets
