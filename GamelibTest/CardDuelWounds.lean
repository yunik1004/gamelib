import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! Card texts of duels in which units keep their wounds: lost health, healing, armor, neighbors, silence, given abilities, units that lurk, copies and attacks on a player. Each kind has a case that works
and a case that must not work. -/
namespace GamelibTest.CardDuelWounds
open Gamelib Gamelib.CardDuel Lab

def text (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}
def when (what : Happening) (does : List Effect) (self : Bool := true) (whose : Whose := .both) (filter : Filter := {}) : Ability := {moment := .when what self whose filter,does}
def man (name : String) (cost attack health : Nat) (abilities : List Ability := []) (traits : Traits := {}) : Card := {name,kind := .unit,cost,attack,health,abilities,traits}
def spell (name : String) (cost : Nat) (abilities : List Ability) : Card := {name,kind := .spell,cost,abilities}
def secret (name : String) (a : Ability) : Card := {name,kind := .spell,cost := 2,stay := .secret,abilities := [{a with source := .set}]}
def units : Filter := {kind := some .unit}
def cards : Array Card := #[
  man "Page" 1 1 2,man "Giant" 6 6 7,man "Watch" 2 2 3 [] {guard := true},man "Bubble" 2 2 2 [] {shield := true},
  -- Lost health.
  spell "Knife" 0 [text [.hurt 2] (.unit .foe {wounded := some false})],spell "Finish" 1 [text [.destroy] (.unit .foe {wounded := some true})],
  {man "Berserk" 2 2 4 with auras := [{filter := {wounded := some true},attack := 3}]},
  man "Acolyte" 3 1 3 [when .hurt [.draw 1]],man "Smith" 2 1 4 [when .hurt [.armor 1] false .own],spell "Storm" 1 [text [.hurtAll .both 1]],
  -- Health comes back.
  spell "Balm" 1 [text [.mend 4] (.any .both)],spell "Rain" 1 [text [.mend 4] (.every .field {} .both)],
  man "Cleric" 1 1 3 [when .mended [.draw 1] false .both units],man "Warden" 2 1 5 [when .mended [.grow 2] false],
  -- Armor and life.
  spell "Block" 3 [text [.armor 5]],spell "Slam" 1 [text [.per (.armor) (.hurt 1)] (.unit .foe)],spell "Blast" 4 [text [.burn 6]],
  {man "Molten" 20 8 8 with auras := [{source := .hand,reach := .all,filter := {only := some 17},cost := -1,by_ := some .missing}]},
  -- Neighbors.
  man "Argus" 4 2 3 [{moment := .play,source := .hand,does := [.flank (.grow 1 1 {guard := true})]}],{man "Wolf" 2 2 2 with auras := [{reach := .beside,attack := 1}]},
  spell "Shell" 5 [text [.hurt 5,.flank (.hurt 2)] (.unit .foe)],spell "Swipe" 4 [text [.hurt 4,.splash .foe 1] (.any)],
  man "Turncoat" 1 3 3 [{moment := .act,does := [.flank (.hurt 1)],once := true}],
  -- Texts that go and come.
  spell "Silence" 0 [text [.blank] (.unit .both)],spell "Rally" 1 [text [.grow 2 2 {guard := true}] (.unit .own)],man "Hunter" 5 4 2 [text [.destroy] (.unit .foe {words := some {guard := true}})],
  spell "Dispel" 1 [text [.unlearn {shield := true,guard := true}] (.unit .foe)],
  spell "Spirit" 2 [text [.bestow 1] (.unit .own),{moment := .leave,aim := .kept .grave,does := [.call]}],spell "Wisdom" 1 [text [.bestow 1] (.unit .both),when .attacks [.draw 1]],
  -- The mana of later turns.
  spell "Growth" 2 [text [.crystals 1]],man "Felon" 3 3 5 [text [.crystals (-1)]],
  -- Units that lurk, that swap their numbers and that copy.
  man "Thief" 2 3 2 [] {lurk := true},man "Guardian" 2 1 5 [] {lurk := true,guard := true},spell "Swap" 0 [text [.invert] (.unit .both)],man "Mimic" 5 3 3 [text [.mimic] (.unit .both)],
  -- Attacks on a player, and the number of an event.
  secret "Barrier" {moment := .when .attacks false .foe,needs := [{direct := some true}],does := [.armor 8]},secret "Snakes" {moment := .when .attacks false .foe,needs := [{direct := some false}],does := [.make 0 3]},
  secret "Eye" {moment := .when .scores false .foe,does := [.per .event (.burn 1)]}]
def m : Rules := {cards,watch := true,remote := true,choose := true}
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
#guard m.issues == [] && c "Molten" = 17
/-- The first player is in the third turn. -/
def board (hand mine theirs : List String) (down : List String := []) (mana : Nat := 10) : CardDuel :=
  ({turn := 3,fresh := 50,dice := Dice.ofSeed 1,a := {life := 30,mana,most := mana,hand := hand.map c,deck := [0,0,0,0,0],field := (m.line 1 (mine.map c)).map ({· with ready := true})},
    b := {life := 30,deck := [0,0,0],field := m.line 11 (theirs.map c),covers := down.zipIdx.map fun (x,i) => {id := 31+i,card := c x,turn := 2}}} : CardDuel).refresh m
def can (d : CardDuel) (x : Move) : Bool := (legal m d).contains x
def go (d : CardDuel) (l : List Move) : Option CardDuel := l.foldlM (fun d x => if can d x then some (step m d x) else none) d
def ok (d : CardDuel) (l : List Move) (p : CardDuel → Bool) : Bool := (go d l).any p
def cast (name : String) (t : Target := .none) : Move := .play (c name) t
def life (d : CardDuel) : Nat × Nat := (d.a.life,d.b.life)
def names (p : Seat) : List String := p.field.map fun b => m.nameOf b.card
/-- Attack and health of the units of a player. -/
def stand (p : Seat) : List (Nat × Nat) := p.field.map fun b => (b.force,b.health)
def worn (d : CardDuel) (id n : Nat) : CardDuel := (d.touch id fun b => {b with health := b.health-n}).refresh m

/-! ## Lost health -/

#guard let d := board ["Knife","Finish"] [] ["Giant"]; !can d (cast "Finish" (.body 11)) && ok d [cast "Knife" (.body 11)] fun d => !can d (cast "Knife" (.body 11)) && ok d [cast "Finish" (.body 11)] fun d => names d.b == []
-- The rage comes with the wound and goes with it.
#guard ok (board ["Knife","Balm"] [] ["Berserk"]) [cast "Knife" (.body 11)] fun d => stand d.b == [(5,2)] && ok d [cast "Balm" (.body 11)] fun d => stand d.b == [(2,4)]
-- Each blow counts, in a fight and by a text, and the last one too. A shield takes the blow, and nothing is lost.
#guard ok (board ["Storm"] ["Acolyte"] []) [cast "Storm"] (fun d => d.a.hand.length = 1 && stand d.a == [(1,2)]) && ok (board [] ["Acolyte"] ["Giant"]) [.attack 1 (some 11)] fun d => d.a.hand.length = 1 && names d.a == [] && stand d.b == [(6,6)]
#guard ok (board ["Storm"] ["Smith","Bubble","Page"] ["Giant"]) [cast "Storm"] fun d => d.a.armor = 1 && stand d.a == [(1,3),(2,2),(1,1)]
#guard ok (board ["Finish"] [] ["Acolyte"]) [] fun d => ok (worn d 11 1) [cast "Finish" (.body 11)] fun d => d.b.hand == []

/-! ## Healing and armor -/

#guard ok (worn (board ["Balm","Balm"] ["Cleric","Giant"] []) 2 3) [cast "Balm" (.body 2)] fun d => stand d.a == [(1,3),(6,7)] && d.a.hand.length = 2 && ok d [cast "Balm" (.body 2)] fun d => d.a.hand.length = 1
-- A healed player does not count as a unit, but some cards listen to both.
#guard ok {board ["Balm"] ["Cleric","Warden"] [] with b := {(board [] [] []).b with life := 28}} [cast "Balm" (.player true)] fun d => life d == (30,30) && d.a.hand == [] && stand d.a == [(1,3),(3,5)]
#guard ok (worn (worn (board ["Rain"] ["Giant"] ["Giant","Page"]) 1 6) 11 1) [cast "Rain"] fun d => stand d.a == [(6,5)] && stand d.b == [(6,7),(1,2)]
-- Armor goes first, and it has no limit. It makes the blow of a text.
#guard ok (board ["Block","Slam"] [] ["Giant"]) [cast "Block",cast "Slam" (.body 11)] fun d => d.a.armor = 5 && stand d.b == [(6,2)]
#guard ok (board [] ["Giant"] []) [] fun d => let d := {d with b := {d.b with armor := 4}}; ok d [.attack 1 none] fun d => d.b.armor = 0 && life d == (30,28)
#guard ok (board ["Slam"] [] ["Giant"]) [cast "Slam" (.body 11)] fun d => stand d.b == [(6,7)]
#guard let d := board ["Molten"] [] []; d.price m false 17 = 20 && {d with a := {d.a with life := 12}}.price m false 17 = 2

/-! ## Neighbors -/

-- A new unit stands at the end, so it has one neighbor.
#guard ok (board ["Argus"] ["Page","Page"] ["Page"]) [cast "Argus"] fun d => stand d.a == [(1,2),(2,3),(2,3)] && (d.a.field.map (·.words.guard)) == [false,true,false] && stand d.b == [(1,2)]
#guard ok (board ["Argus"] [] ["Page"]) [cast "Argus"] fun d => stand d.a == [(2,3)] && stand d.b == [(1,2)]
#guard stand (board [] ["Page","Wolf","Page","Page"] ["Page"]).a == [(2,2),(2,2),(2,2),(1,2)] && stand (board [] ["Page","Page"] ["Wolf"]).a == [(1,2),(1,2)]
-- The blow finds the neighbors although the target falls, and the ranks close behind it.
#guard ok (board ["Shell"] [] ["Giant","Watch","Giant","Giant"]) [cast "Shell" (.body 12)] fun d => stand d.b == [(6,5),(6,5),(6,7)]
#guard ok (board ["Swipe","Swipe"] ["Page"] ["Giant","Giant"]) [cast "Swipe" (.body 11)] fun d => stand d.b == [(6,3),(6,6)] && life d == (30,29) && ok d [cast "Swipe" (.player true)] fun d => stand d.b == [(6,2),(6,5)] && life d == (30,25) && stand d.a == [(1,2)]
#guard ok (board [] ["Page","Turncoat","Giant"] ["Page"]) [.use .field 2 (c "Turncoat") 0] fun d => stand d.a == [(1,1),(3,3),(6,6)] && stand d.b == [(1,2)]
-- With places on the table, only units on places that touch are neighbors.
#guard let k : Rules := {m with spots := #[(-1,-1),(0,-1),(1,-1),(3,-1)],slots := 4}
  let d : CardDuel := {board [] [] [] with a := {(board [] [] []).a with field := k.line 1 [0,0,0,0]}}
  [1,2,3,4].map (d.beside k) == [[2],[1,3],[2],[]]

/-! ## Silence and gifts -/

-- Silence ends the text, the traits and all gifts, and the wound stays. A later gift works.
#guard ok (board ["Rally","Silence","Storm","Rally"] ["Acolyte"] []) [cast "Rally" (.body 1),cast "Silence" (.body 1)] fun d => stand d.a == [(1,3)] && !(d.a.field.any (·.words.guard)) && ok d [cast "Storm"] fun d => d.a.hand.length = 1 && ok d [cast "Rally" (.body 1)] fun d => stand d.a == [(3,4)] && d.a.field.all (·.words.guard)
#guard ok (board ["Silence"] ["Wolf","Page"] []) [cast "Silence" (.body 1)] fun d => stand d.a == [(2,2),(1,2)]
-- A lasting effect of another unit still works on it.
#guard ok (board ["Silence"] ["Wolf","Page"] []) [cast "Silence" (.body 2)] fun d => stand d.a == [(2,2),(2,2)]
#guard can (board ["Hunter"] [] ["Watch","Page"]) (cast "Hunter" (.body 11)) && !can (board ["Hunter"] [] ["Watch","Page"]) (cast "Hunter" (.body 12))
#guard ok (board ["Dispel","Knife"] ["Page"] ["Bubble","Watch"]) [cast "Dispel" (.body 11),cast "Knife" (.body 11)] (fun d => names d.b == ["Watch"]) && ok (board ["Dispel","Knife"] ["Page"] ["Bubble","Watch"]) [cast "Knife" (.body 11)] fun d => names d.b == ["Bubble","Watch"] && !can d (.attack 1 none) && ok d [cast "Dispel" (.body 12)] fun d => can d (.attack 1 none)
-- The unit falls and comes back once, as a new one. A silent one stays away.
#guard ok (board ["Spirit"] ["Page"] ["Giant"]) [cast "Spirit" (.body 1),.attack 1 (some 11)] fun d => stand d.a == [(1,2)] && d.a.field.all (·.gained.isEmpty) && !d.a.grave.contains (c "Page") && ok d [.pass,.attack 11 (some 50)] fun d => names d.a == []
#guard ok (board ["Spirit","Silence"] ["Page"] ["Giant"]) [cast "Spirit" (.body 1),cast "Silence" (.body 1),.attack 1 (some 11)] fun d => names d.a == []
-- The giver draws for a unit of its own. A gift on an enemy unit works for the enemy.
#guard ok (board ["Wisdom","Wisdom"] ["Page","Page"] []) [cast "Wisdom" (.body 1),cast "Wisdom" (.body 1),.attack 1 none] fun d => d.a.hand.length = 2 && ok d [.attack 2 none] fun d => d.a.hand.length = 2
#guard ok (board ["Wisdom"] [] ["Page"]) [cast "Wisdom" (.body 11),.pass,.attack 11 none] fun d => d.a.hand.length = 0 && d.b.hand.length = 2

/-! ## Mana, stealth, numbers and copies -/

#guard ok (board ["Growth"] [] [] [] 5) [cast "Growth"] fun d => d.a.mana = 3 && d.a.most = 6 && ok d [.pass,.pass] fun d => d.a.most = 7 && d.a.mana = 7
#guard ok (board ["Growth","Felon"] [] []) [cast "Growth"] (fun d => d.a.most = 10) && ok (board ["Felon"] [] [] [] 5) [cast "Felon"] fun d => d.a.most = 4 && d.a.mana = 2
-- Nobody aims at a unit that lurks, and a guard that lurks guards nothing. A blow on all still hits it. After its attack it lies open.
#guard let d := board ["Knife","Storm"] ["Page"] ["Thief","Guardian"]; !can d (cast "Knife" (.body 11)) && !can d (.attack 1 (some 11)) && can d (.attack 1 none) && ok d [cast "Storm"] fun d => stand d.b == [(3,1),(1,4)]
#guard ok (board [] ["Thief"] ["Page"]) [.attack 1 none] fun d => !(d.a.field.any (·.words.lurk)) && ok d [.pass] fun d => can d (.attack 11 (some 1))
#guard ok (board [] ["Thief"] ["Page"]) [.pass] fun d => !can d (.attack 11 (some 1))
#guard ok (board ["Swap","Swap"] ["Watch"] []) [cast "Swap" (.body 1)] fun d => stand d.a == [(3,2)] && ok d [cast "Swap" (.body 1)] fun d => stand d.a == [(2,3)]
#guard ok (worn (board ["Mimic","Balm"] [] ["Acolyte"]) 11 1) [cast "Mimic" (.body 11)] fun d => stand d.a == [(1,2)] && names d.a == ["Acolyte"] && !can d (.attack 50 none) && ok d [cast "Balm" (.body 50)] fun d => stand d.a == [(1,3)]
#guard ok (board ["Mimic"] [] []) [cast "Mimic"] fun d => names d.a == ["Mimic"]

/-! ## Attacks on a player -/

#guard ok (board [] ["Giant","Page"] ["Page"] ["Barrier","Snakes"]) [.attack 1 none] fun d => d.b.armor = 2 && life d == (30,30) && names d.b == ["Page"] && ok d [.attack 2 (some 11)] fun d => names d.b == ["Page","Page","Page","Page"] && d.b.covers == []
#guard ok (board [] ["Giant","Page"] ["Page"] ["Eye"]) [.attack 2 (some 11)] fun d => d.b.covers.length = 1 && ok d [.attack 1 none] fun d => life d == (24,24) && d.b.covers == []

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
    good := good && !l.isEmpty && !d.endless && [d.a,d.b].all fun p => p.life ≤ 30 && p.most ≤ 10 && p.field.all fun b => b.health ≤ b.most && (d.choosing || 0 < b.health)
  return good && d.over
#guard (sweep 200 wild).all id
def games : List (CardDuel × List Move) := sweep 24 fun k => playMoves m ⟨deck,{beam := 3}⟩ ⟨deck,{beam := 3}⟩ (Dice.ofSeed k)
#guard games.all fun (d,_) => d.over && !d.endless
#guard ["Shell","Swipe","Spirit","Block","Thief","Argus"].all fun x => games.any fun (_,l) => l.any fun | .play k .. => k = c x | _ => false
#guard (cards.toList.map (·.name)).filter (!m.uncharted.contains ·) == ["Page","Giant","Watch","Bubble","Knife","Finish","Storm","Blast","Rally","Hunter","Thief","Guardian"]

/-! ## Texts and faults -/

#guard m.unclear == [] && cards.all fun x => (x.text m).all fun t => (t.splitOn "  ").length == 1
#guard cards[c "Shell"]!.text m == ["5 damage to an enemy unit. The units beside it: 2 damage to them."]
#guard cards[c "Berserk"]!.text m == ["Always: This, if it is a card with lost health: +3 attack."]
#guard cards[c "Eye"]!.text m == ["Secret: this lies face down until it works.","When an enemy card damages a player in a fight: For each point of it: 1 damage to the enemy."]
def faults (x : Card) (k : Rules := m) : List String := ({k with cards := #[x]} : Rules).issues
def clash : Rules := {m with clash := true}
#guard faults (man "a" 1 1 1 [when .hurt [.draw 1]]) clash != [] && faults (spell "b" 1 [text [.mend 1] (.any .own)]) clash != [] && faults (spell "c" 1 [text [.mend 1]]) != []
#guard !(({m with cards := m.cards.map ({· with auras := []})} : Rules).issues.isEmpty) && faults {man "Dear" 20 1 1 with auras := []} == ["'Dear' costs more than the most mana"]
#guard faults (spell "d" 1 [text [.crystals 1]]) {m with mana := 0} != [] && faults (spell "e" 1 [text [.bestow 0] (.unit .own)]) != [] && faults (spell "f" 1 [text [.bestow 3] (.unit .own)]) != []
#guard faults {man "g" 1 1 1 with auras := [{filter := {wounded := some true},attack := 1}]} clash != [] && faults {man "g" 1 1 1 with auras := [{filter := {wounded := some true},attack := 1}]} == []

end GamelibTest.CardDuelWounds
