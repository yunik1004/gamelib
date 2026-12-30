import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! Duels with mana, a leader on the table from the start, points with which units grow one time, and cards that count down on the table. Each rule has a case that it allows and one that it refuses. -/
namespace GamelibTest.CardDuelLeaders
open Gamelib Gamelib.CardDuel Lab

def points := 1
def clock := 2
/-- A unit can grow one time for a point: more attack, more health, and an attack on units at once. One unit in each turn, from the fifth turn of the first player and the fourth turn of the second one on. -/
def star (more : List Effect := []) (aim : Aim := .none) : Ability :=
  {moment := .act,aim,needs := [{turns := 5}],pays := [.spend points 1],does := (if aim == .none then [.grow 2 2 {rush := true}] else []) ++ more,once := true,each := true,forever := true,batch := some 1}
def man (name : String) (cost attack health : Nat) (traits : Traits := {}) (abilities : List Ability := []) (first : Ability := star) : Card := {name,kind := .unit,cost,attack,health,traits,abilities := first :: abilities}
def spell (name : String) (cost : Nat) (does : List Effect) (aim : Aim := .none) : Card := {name,kind := .spell,cost,abilities := [{moment := .play,source := .hand,aim,does}]}
/-- A card that stays for some turns. Then it goes to the grave, and its last text works. -/
def urn (name : String) (cost time : Nat) (last : List Effect) (faster : List Ability := []) : Card :=
  {name,kind := .spell,cost,stay := .stands,abilities := [{moment := .play,source := .hand,does := [.mark clock time]},
    {moment := .dawn,source := .stand,pays := [.unmark clock 1],does := [.next 2]},{moment := .follow,source := .stand,needs := [{rule := some 0}],pays := [.self],does := .next 3 :: []},{moment := .follow,source := .stand,does := last}] ++ faster}
/-- A leader is a card that no deck holds. -/
def leader (name : String) (cost : Nat) (does : List Effect) (aim : Aim := .none) : Card := {name,kind := .spell,stay := .stands,plain := false,copies := 0,abilities := [{moment := .act,source := .stand,aim,pays := [.mana cost],does,once := true}]}
def customs : Array Custom := #[{words := "its time is over",met := fun d _ id => d.marksOf id clock = 0}]
def cards : Array Card := #[
  man "Squire" 2 2 2,man "Wall" 3 1 5 {guard := true},man "Duelist" 4 4 3 {rush := true},man "Rider" 5 4 3 {swift := true},
  -- Growth that does more, and growth that waits for a target.
  man "Oracle" 3 2 3 {} [] (star [.draw 1]),man "Slinger" 4 3 3 {} [{moment := .follow,does := [.hurt 3],aim := .unit .foe}] (star [.next 1]),
  urn "Bell" 1 2 [.draw 2],urn "Nest" 3 3 [.make 0 2],spell "Spark" 2 [.hurt 3] (.unit .foe),spell "Wind" 1 [.draw 1],
  leader "Pyromancer" 2 [.hurt 1] (.any .both),leader "Warden" 2 [.make 0 1]]
def m : Rules := {cards,customs,life := 20,hand := 3,second := 4,mana := 10,slots := 5,covers := 5,full := 9,dry := true,watch := true,purse := [(points,2)],secondPurse := [(points,3)]}
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
#guard m.issues == []
def board (hand mine theirs : List String) (turn : Nat := 9) : CardDuel :=
  ({turn,fresh := 100,dice := Dice.ofSeed 1,a := {life := 20,mana := 10,most := 10,hand := hand.map c,deck := [0,0,0,0,0],marks := m.purse,field := (m.line 1 (mine.map c)).map ({· with ready := true})}
    b := {life := 20,mana := 10,most := 10,deck := [0,0,0],marks := m.secondPurse,field := m.line 11 (theirs.map c)}} : CardDuel).refresh m
def can (d : CardDuel) (x : Move) : Bool := (legal m d).contains x
def go (d : CardDuel) (l : List Move) : Option CardDuel := l.foldlM (fun d x => if can d x then some (step m d x) else none) d
def ok (d : CardDuel) (l : List Move) (p : CardDuel → Bool) : Bool := (go d l).any p
def cast (name : String) (t : Target := .none) : Move := .play (c name) t
def grow (id : Nat) (name : String) : Move := .use .field id (c name) 0
def stand (p : Seat) : List (Nat × Nat) := p.field.map fun b => (b.force,b.health)

/-! ## Points -/

#guard ok (board [] ["Squire","Squire"] ["Wall"]) [grow 1 "Squire"] fun d => stand d.a == [(4,4),(2,2)] && d.a.marks == [(points,1)] && !can d (grow 2 "Squire") && ok d [.pass,.pass] fun d => !can d (grow 1 "Squire") && ok d [grow 2 "Squire"] fun d => d.a.marks == [(points,0)]
#guard !can (board [] ["Squire"] [] 7) (grow 1 "Squire") && can (board [] ["Squire"] [] 9) (grow 1 "Squire")
-- A unit that arrived in this turn attacks a unit after it grows, but not the player.
#guard ok (board ["Squire"] [] ["Squire"]) [cast "Squire"] fun d => !(legal m d).any (· matches .attack ..) && ok d [grow 100 "Squire"] fun d => can d (.attack 100 (some 11)) && !can d (.attack 100 none)
#guard ok (board [] ["Oracle"] []) [grow 1 "Oracle"] fun d => d.a.hand.length = 1 && stand d.a == [(4,5)]
#guard ok (board [] ["Slinger"] ["Squire","Wall"]) [grow 1 "Slinger",.aim (.body 11)] fun d => d.b.field.length = 1 && stand d.a == [(5,5)]
-- The rush of the card itself, and a swift unit.
#guard ok (board ["Duelist","Rider"] [] ["Squire"]) [cast "Duelist",cast "Rider"] fun d => (legal m d).filter (· matches .attack ..) == [.attack 100 (some 11),.attack 101 (some 11),.attack 101 none]

/-! ## Cards that count down -/

#guard ok (board ["Bell"] [] []) [cast "Bell",.pass,.pass] fun d => d.a.covers.map (·.marks) == [[(clock,1)]] && d.a.hand.length = 1 && ok d [.pass,.pass] fun d => d.a.covers == [] && d.a.hand.length = 4 && d.a.grave == [c "Bell"]
#guard ok (board ["Nest"] [] []) [cast "Nest",.pass,.pass,.pass,.pass] fun d => stand d.a == [] && ok d [.pass,.pass] fun d => stand d.a == [(2,2),(2,2)]

/-! ## Leaders -/

def fire : Deck := {name := "Fire",table := [c "Pyromancer"],cards := (List.range 10) ++ (List.range 10) ++ List.range 10}
def oath : Deck := {name := "Oath",table := [c "Warden"],cards := (List.range 10) ++ (List.range 10) ++ List.range 10}
#guard let d := start m fire oath (fun _ => true) (fun _ => true) (Dice.ofSeed 3)
  d.a.covers.map (·.card) == [c "Pyromancer"] && d.b.covers.map (·.card) == [c "Warden"] && d.a.marks == [(points,2)] && d.b.marks == [(points,3)] && !(legal m d).any (· matches .use ..) &&
    ok d [.pass,.pass] fun d => let id := (d.a.covers.headD default).id; can d (.use .stand id (c "Pyromancer") 0 (.player true)) && ok d [.use .stand id (c "Pyromancer") 0 (.player true)] fun d => d.b.life = 19 && d.a.mana = 0 && !(legal m d).any (· matches .use ..)

/-! ## Whole duels, texts and faults -/

def wild (seed : Nat) : Bool := Id.run do
  let mut d := start m fire oath (fun _ => true) (fun _ => true) (Dice.ofSeed seed)
  let mut dice := Dice.ofSeed (seed+1000)
  let mut good := true
  for _ in List.range 1500 do
    if d.over then break
    let l := legal m d
    let (i,x) := dice.roll l.length
    dice := x
    d := step m d (l.getD i .pass)
    good := good && !l.isEmpty && !d.endless && (faults m d).isEmpty && [d.a,d.b].all fun p => p.field.length ≤ 5 && 1 ≤ p.covers.length && (p.marks.lookup points).getD 0 ≤ 3
  return good && d.over
#guard (sweep 60 wild).all id
def games : List (CardDuel × List Move) := sweep 12 fun k => playMoves m ⟨fire,{beam := 3}⟩ ⟨oath,{beam := 3}⟩ (Dice.ofSeed k)
-- Computer players grow units and use their leaders.
#guard games.all fun (d,l) => d.over && !d.endless && (l.any fun | .use .field .. => true | _ => false) && l.any fun | .use .stand .. => true | _ => false
#guard m.unclear == [] && cards.all fun x => (x.text m).all fun t => (t.splitOn "  ").length == 1
def w : Words := {keys := [(points,"point"),(clock,"turn")]}
#guard (cards[c "Squire"]!.text m w).length = 1 && cards[c "Pyromancer"]!.text m w == ["This stays on the table.","Once a turn. Your turn, from the face-up support: Pay 2 mana. 1 damage to any unit or player."]

/-! ## An ability that costs something and chooses late works one time, also without a chain -/

def slow : Card := {man "Slow" 1 1 1 with abilities := [{moment := .act,aim := .unit .foe,late := true,once := true,pays := [.life 5],does := [.hurt 1]}]}
def n : Rules := {m with cards := #[slow]}
#guard let d : CardDuel := {turn := 9,fresh := 50,a := {life := 20,field := (n.line 1 [0]).map ({· with ready := true}),deck := [0]},b := {life := 20,deck := [0],field := n.line 11 [0,0]}}
  let d := step n d (.use .field 1 0 0); d.a.life = 15 && legal n d == [.aim (.body 11),.aim (.body 12)] && let d := step n d (.aim (.body 12)); d.b.field.map (·.id) == [11] && d.a.life = 15
end GamelibTest.CardDuelLeaders
