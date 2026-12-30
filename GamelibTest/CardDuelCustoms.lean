import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! Parts of cards that a design writes itself: steps, conditions, costs, numbers and lasting changes of damage and healing. The file also tests marks of a player, spells and attacks that go to a new unit,
units at which nobody aims and units that keep one health. Each kind has a case that works and a case that must not work. -/
namespace GamelibTest.CardDuelCustoms
open Gamelib Gamelib.CardDuel Lab

def souls := 1
def text (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}
def follow (does : List Effect) (aim : Aim := .none) : Ability := {moment := .follow,source := .set,aim,does}
def man (name : String) (cost attack health : Nat) (abilities : List Ability := []) (traits : Traits := {}) : Card := {name,kind := .unit,cost,attack,health,abilities,traits}
def spell (name : String) (cost : Nat) (abilities : List Ability) : Card := {name,kind := .spell,cost,abilities}
def secret (name : String) (l : List Ability) : Card := {name,kind := .spell,cost := 2,stay := .secret,abilities := l}
def cards : Array Card := #[
  man "Page" 1 1 2,man "Giant" 6 6 7,spell "Bolt" 1 [text [.hurt 3] (.any .both)],spell "Balm" 1 [text [.heal 4]],
  -- Rules of the design.
  spell "Trade" 3 [text [.rule 0]],spell "Even" 1 [{text [.draw 2] with needs := [{rule := some 1}]}],spell "Offer" 2 [{text [.draw 3] with pays := [.rule 2]}],
  spell "Echoes" 1 [text [.per (.rule 3) (.burn 1)]],{man "Prophet" 7 7 7 with auras := [{reach := .all,filter := {kind := some .spell},rule := some 4}]},spell "Fold" 1 [text [.rule 5] (.unit .foe)],
  -- Marks of a player.
  man "Reaper" 2 2 2 [{moment := .fall,does := [.gain souls 1]}],spell "Raise" 0 [{text [.make 0 2] with pays := [.spend souls 2]}],spell "Toll" 1 [text [.per (.purse .own souls) (.burn 2)]],
  -- A new unit takes the spell or the attack.
  secret "Decoy" [{moment := .when .casts false .foe,source := .set,does := [.make 0,.next 1]},follow [.lure] .newest],
  secret "Squire" [{moment := .when .attacks false .foe,source := .set,does := [.make 0,.next 1]},follow [.divert] .newest],
  man "Sprite" 2 3 2 [] {elusive := true},spell "Stand" 1 [text [.lendAll .own {} 0 0 {stout := true}]],spell "Wave" 3 [text [.hurtAll .both 4]]]
/-- The rules without the parts of the design. These parts use them. -/
def plain : Rules := {cards,watch := true,choose := true}
def customs : Array Custom := #[
  {words := "Both players swap their hands.",act := fun l d => let t := d.foe l.owner; let (p,q) := (d.seat l.owner,d.seat t); (d.edit l.owner ({· with hand := q.hand,seen := q.seen})).edit t ({· with hand := p.hand,seen := p.seen})},
  {words := "you have an even number of cards in the hand",met := fun d s _ => (d.seat s).hand.length % 2 == 0},
  {words := "your whole hand",pay := fun d s _ => let l := (d.seat s).hand; if l.isEmpty then none else some ((d.edit s ({· with hand := [],seen := []})).expel plain s l)},
  {words := "different card in your grave",read := fun d s _ => (d.seat s).grave.eraseDups.length},
  {words := "Your spells deal and heal twice as much.",scale := fun _ _ _ n => 2*n},
  {words := "Shuffle that unit into the deck of its owner. Its owner draws 1 card.",aims := true,touches := [.deck],act := fun l d => match l.target with
    | some (.body id) => (d.lift? plain id).elim d fun (t,b,d) => let o := d.owner t b; ((d.edit o fun p => {p with deck := b.card :: p.deck}).draw plain o 1)
    | _ => d}]
def m : Rules := {plain with customs}
#guard m.issues == []
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
def board (hand mine theirs : List String) (down : List String := []) (held : List String := []) (grave : List String := []) : CardDuel :=
  ({turn := 3,fresh := 50,dice := Dice.ofSeed 1,a := {life := 20,mana := 10,most := 10,hand := hand.map c,deck := [0,0,0,0,0],grave := grave.map c,field := (m.line 1 (mine.map c)).map ({· with ready := true})},
    b := {life := 30,deck := [0,0,0],hand := held.map c,field := m.line 11 (theirs.map c),covers := down.zipIdx.map fun (x,i) => {id := 31+i,card := c x,turn := 2}}} : CardDuel).refresh m
def can (d : CardDuel) (x : Move) : Bool := (legal m d).contains x
def go (d : CardDuel) (l : List Move) : Option CardDuel := l.foldlM (fun d x => if can d x then some (step m d x) else none) d
def ok (d : CardDuel) (l : List Move) (p : CardDuel → Bool) : Bool := (go d l).any p
def cast (name : String) (t : Target := .none) : Move := .play (c name) t
def life (d : CardDuel) : Nat × Nat := (d.a.life,d.b.life)
def names (p : Seat) : List String := p.field.map fun b => m.nameOf b.card
def health (p : Seat) : List Nat := p.field.map (·.health)

/-! ## Rules of the design -/

#guard ok (board ["Trade","Page"] [] [] [] ["Giant","Bolt"]) [cast "Trade"] fun d => d.a.hand == ["Giant","Bolt"].map c && d.b.hand == [c "Page"]
#guard can (board ["Even","Page"] [] []) (cast "Even") && !can (board ["Even","Page","Page"] [] []) (cast "Even")
-- The card itself has left the hand before the cost.
#guard ok (board ["Offer","Page","Giant"] [] []) [cast "Offer"] fun d => d.a.hand.length = 3 && [c "Page",c "Giant"].all d.a.exile.contains
#guard ok (board ["Echoes"] [] [] [] [] ["Page","Page","Giant"]) [cast "Echoes"] fun d => life d == (20,27)
-- Twice as much, for the player of the lasting effect only, and not in a fight.
#guard ok (board ["Bolt","Balm"] ["Prophet"] []) [cast "Bolt" (.player true),cast "Balm"] fun d => life d == (28,24) && ok d [.attack 1 none] fun d => life d == (28,17)
#guard ok (board ["Bolt","Balm"] [] ["Prophet"]) [cast "Bolt" (.player true),cast "Balm"] fun d => life d == (24,27)
#guard ok (board ["Fold"] [] ["Giant"]) [cast "Fold" (.body 11)] fun d => names d.b == [] && d.b.hand.length = 1 && d.b.deck.length = 3 && d.b.grave == []
#guard !can (board ["Fold"] [] []) (cast "Fold")
-- Without the parts of the design, the conditions and the costs fail and the steps do nothing.
#guard !(legal plain (board ["Even","Page","Offer"] [] [])).any fun x => x == cast "Even" || x == cast "Offer"

/-! ## Marks, new targets and traits -/

#guard ok (board ["Bolt","Bolt","Raise","Toll"] ["Reaper","Page","Page"] []) [cast "Bolt" (.body 2)] fun d => d.a.marks == [(souls,1)] && !can d (cast "Raise") && ok d [cast "Toll",cast "Bolt" (.body 3)] fun d => life d == (20,28) && ok d [cast "Raise"] fun d => names d.a == ["Reaper","Page","Page"] && d.a.marks == [(souls,0)]
#guard ok (board ["Bolt"] ["Reaper"] ["Page"]) [cast "Bolt" (.body 11)] fun d => d.a.marks == []
-- The new unit takes the spell. A spell without a unit as its target goes on, and the new unit still comes.
#guard ok (board ["Bolt"] [] ["Giant"] ["Decoy"]) [cast "Bolt" (.body 11)] fun d => names d.b == ["Giant"] && health d.b == [7] && d.b.covers == []
#guard ok (board ["Bolt"] [] ["Giant"] ["Decoy"]) [cast "Bolt" (.player true)] fun d => names d.b == ["Giant","Page"] && life d == (20,27)
#guard ok (board [] ["Giant"] [] ["Squire"]) [.attack 1 none] fun d => life d == (20,30) && names d.b == [] && health d.a == [6]
#guard let d := board ["Bolt"] ["Sprite","Giant"] ["Sprite"]; !can d (cast "Bolt" (.body 1)) && !can d (cast "Bolt" (.body 11)) && can d (cast "Bolt" (.body 2)) && can d (.attack 2 (some 11))
#guard ok (board ["Stand","Wave"] ["Page","Giant"] ["Page"]) [cast "Stand",cast "Wave"] fun d => health d.a == [1,3] && names d.b == [] && ok d [.pass,.pass] fun d => d.a.field.all (!·.words.stout)

/-! ## Whole duels, texts and faults -/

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
    good := good && (faults m d).isEmpty && !d.endless
  return good && d.over
#guard (sweep 200 wild).all id
def games : List (CardDuel × List Move) := sweep 16 fun k => playMoves m ⟨deck,{beam := 3}⟩ ⟨deck,{beam := 3}⟩ (Dice.ofSeed k)
#guard games.all fun (d,_) => d.over && !d.endless
#guard m.unclear == []
#guard cards[c "Even"]!.text m == ["If you have an even number of cards in the hand: Draw 2 cards."] && cards[c "Offer"]!.text m == ["Pay your whole hand. Draw 3 cards."] && cards[c "Echoes"]!.text m == ["For each different card in your grave: 1 damage to the enemy."]
#guard cards[c "Prophet"]!.text m == ["Always: Your spells deal and heal twice as much."] && cards[c "Raise"]!.text m {keys := [(souls,"soul")]} == ["Pay 2 soul of yours. Make 2 Page."]
-- The flows of a turn do not know these parts, and the audit names each part that is missing.
#guard ["Trade","Offer","Echoes","Reaper","Raise"].all m.uncharted.contains
#guard ["Trade","Even","Offer","Prophet","Fold"].all fun x => plain.issues.contains s!"'{x}' names a rule that the design does not have"
#guard ({m with cards := #[spell "a" 1 [text [.rule 5]]]} : Rules).issues == ["'a' has a rule without a target"] && ({m with cards := #[spell "b" 1 [text [.lure] (.unit .own)]]} : Rules).issues != []

end GamelibTest.CardDuelCustoms
