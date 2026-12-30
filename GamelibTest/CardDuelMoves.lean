import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! Cards that hear a new pose, a card put face down, a return from the table and a move to another place. Bans and events that a design writes itself, and conditions that read the cards below the source. Each kind has a case that works and a case that must not work. -/
namespace GamelibTest.CardDuelMoves
open Gamelib Gamelib.CardDuel Lab

def text (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}
def unit (name : String) (attack : Nat) (abilities : List Ability := []) (auras : List Aura := []) : Card := {name,kind := .unit,attack,defense := 5,abilities,auras,worth := attack}
def spell (name : String) (abilities : List Ability) : Card := {name,kind := .spell,abilities}
def hears (what : Happening) (whose : Whose := .both) (does : List Effect := [.burn 1]) : Ability := {moment := .when what false whose,does}
def core : Ability := {moment := .act,needs := [{under := true,filter := {only := some 1},least := 1}],does := [.burn 5],once := true}
def cards : Array Card := #[
  unit "Pawn" 10,unit "Ox" 20,
  -- Units that listen.
  unit "Dancer" 1 [hears .turns],unit "Spy" 1 [hears .laid .foe],unit "Porter" 1 [hears .returned],unit "Scout" 1 [hears .moved],unit "Bell" 1 [hears (.rule 0)],unit "Critic" 1 [hears (.rule 3) .own],unit "Medic" 1 [hears (.rule 5) .foe [.heal 3]],unit "Miser" 1 [hears (.rule 6) .own [.heal 9]],{spell "Debt" [text [.burn 2]] with pays := [.life 79]},
  {spell "Double Debt" [{text [.burn 2] with pays := [.life 45]}] with pays := [.life 30]},
  spell "Spin" [text [.turn .defense] (.unit .both)],spell "Gale" [text [.bounce] (.unit .both)],spell "Study" [text [.draw 1]],
  -- Another place, for a target and for the unit itself.
  spell "March" [text [.shift] (.unit .own)],unit "Rover" 12 [{moment := .act,does := [.shift],once := true}],
  -- A step of the design tells its own event.
  spell "Ring" [text [.rule 0]],
  -- Units with less than 15 attack cannot attack, and only one spell in a turn. The second one binds the enemy for a turn.
  unit "Idol" 30 [] [{whose := .both,bans := [.rule 1]}],spell "Hush" [text [.lock .foe (.rule 2) .next]],
  -- Cards below the source.
  unit "Reactor" 15 [core] [{needs := [{under := true,least := 2}],attack := 50}],unit "Oracle" 15 [{moment := .act,needs := [{rule := some 4}],does := [.burn 7],once := true}],
  {name := "Ditch",kind := .trap,abilities := [{moment := .answer [.strike],source := .set,does := [.halt]}]}]
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
def plain : Rules := {cards,life := 80,mana := 0,summons := 1,slots := 3,covers := 4,chain := true,clash := true,wall := true,poses := true,watch := true,choose := true,mulligan := false,both := true
                      spots := #[(0,0),(1,0),(2,0)]}
def m : Rules := {plain with customs := #[
  {words := "The bell rings.",act := fun l d => d.note plain (.rule 0) l.owner l.card},
  {words := "no attack with less than 15",bars := fun d _ x => match x with | .attack id _ => (d.body? id).any (·.2.force < 15) | _ => false},
  {words := "no spells",bars := fun _ _ x => match x with | .play n _ _ | .cover n _ => (cards[n]?).any (·.kind == .spell) | _ => false},
  {words := "An effect stops an attack.",tells := fun by_ was d => match (if by_ == .effect then was.strike else none),d.strike with
    | some x,none => ((was.body? x.attacker).map fun (s,b) => (s,b.card,b.id)).toList | _,_ => []},
  {words := "two different cards lie below this",met := fun d _ id => (d.body? id).any fun (_,b) => 2 ≤ (b.below.map (·.2)).eraseDups.length},
  {words := "A player loses 20 life or more in one fight.",tells := fun by_ was d => if by_ != .fight then [] else d.sides.filterMap fun s => if (d.seat s).life+20 ≤ (was.seat s).life then some (s,0,0) else none},
  {words := "A player pays the last life but one.",tells := fun by_ was d => if by_ == .play && was.a.life != 1 && d.a.life = 1 then [(false,0,0)] else []}]}
#guard m.issues == []
def board (hand mine theirs : List String) (below : List String := []) (down : List String := []) : CardDuel :=
  let row (first : Nat) (l : List String) : List Body := (m.line first (l.map c)).zipIdx.map fun (b,k) => {b with ready := true,place := k}
  ({turn := 5,fresh := 60,dice := Dice.ofSeed 1,stage := .main,a := {life := 80,summons := 1,hand := hand.map c,deck := [0,0,0,0],field := (row 1 mine).map fun b => if b.id = 1 then {b with below := below.map fun x => (false,c x)} else b},
    b := {life := 80,deck := [0,0,0,0],field := row 11 theirs,covers := down.zipIdx.map fun (x,i) => {id := 31+i,card := c x,turn := 2}}} : CardDuel).refresh m
/-- Do these moves, and pass whenever a player can answer. -/
def go (d : CardDuel) (l : List Move) : Option CardDuel :=
  let rest (d : CardDuel) : CardDuel := (List.range 12).foldl (fun d _ => if d.window.isSome then step m d .pass else d) d
  l.foldlM (fun d x => if (legal m d).contains x then some (rest (step m d x)) else none) d
def ok (d : CardDuel) (l : List Move) (p : CardDuel → Bool) : Bool := (go d l).any p
def cast (name : String) (t : Target := .none) : Move := .play (c name) t
def life (d : CardDuel) (n : Nat) : Bool := d.b.life = n
def act (id : Nat) (name : String) : Move := .use .field id (c name) 0

/-! ## Things to hear -/

-- A turn by an effect and by the player. A unit that is already in that pose does not turn.
#guard ok (board ["Spin"] ["Dancer","Ox"] []) [cast "Spin" (.body 2)] (life · 79) && ok (board [] ["Dancer","Ox"] []) [.turn 2] (life · 79)
#guard ok (board ["Spin"] ["Dancer","Ox"] []) [.turn 2,.pass] fun d => life d 79
#guard let d := board ["Spin"] ["Dancer"] ["Ox"]; let d := {d with b := {d.b with field := d.b.field.map ({· with pose := .defense})}}; ok d [cast "Spin" (.body 11)] (life · 80)
-- The spy hears the enemy only, for units and for other cards.
def spied (hand : List String) (x : Move) (n : Nat) : Bool := let d := board hand [] ["Spy"]; (go d [x]).any fun d => d.a.life = n
#guard spied ["Study"] (.cover (c "Study")) 79 && spied ["Pawn"] (.cover (c "Pawn")) 79 && spied ["Study"] (cast "Study") 80
#guard ok (board ["Study"] ["Spy"] []) [.cover (c "Study")] (life · 80)
#guard ok (board ["Gale"] ["Porter"] ["Ox"]) [cast "Gale" (.body 11)] (life · 79) && ok (board ["Study"] ["Porter"] ["Ox"]) [cast "Study"] (life · 80)
#guard ok (board ["Ring"] ["Bell"] []) [cast "Ring"] (life · 79) && ok (board ["Study"] ["Bell"] []) [cast "Study"] (life · 80)

-- The design finds this event itself: an effect stops an attack. The trap does it, and without the trap the attack goes on.
def attack (down : List String) (answer : Bool) : Option Nat := (go (board [] ["Critic","Ox"] [] [] down) []).map fun d =>
  let d := step m d (.attack 2 none)
  let d := match (legal m d).find? (· matches .use .set ..) with | some x => if answer then step m d x else d | none => d
  ((List.range 12).foldl (fun d _ => if d.window.isSome then step m d .pass else d) d).b.life
#guard attack ["Ditch"] true == some 79 && attack ["Ditch"] false == some 60 && attack [] true == some 60

-- The same for a fight, and for a cost. Damage by an effect and a small fight do not count.
#guard ok (board [] ["Medic","Ox"] []) [.attack 2 none] (fun d => d.a.life = 83 && life d 60) && ok (board [] ["Medic","Pawn"] []) [.attack 2 none] (fun d => d.a.life = 80 && life d 70)
#guard ok (board ["Debt"] ["Miser","Medic"] []) [cast "Debt"] (fun d => d.a.life = 10 && life d 78) && ok (board ["Study"] ["Miser"] []) [cast "Study"] fun d => d.a.life = 80

-- A spell that lies face down asks for its cost too. Nobody can turn it up without the life.
#guard [80,79].map (fun n => (legal m (let d := board [] ["Miser"] []; {d with a := {d.a with life := n,covers := [{id := 41,card := c "Debt",turn := 2}]}})).contains (.reveal 41)) == [true,false]

-- The costs of the card and of its text count together.
#guard [80,75].map (fun n => (legal m (let d := board ["Double Debt"] [] []; {d with a := {d.a with life := n}})).contains (cast "Double Debt")) == [true,false]

-- The check of a state finds a cost of the design that takes nothing, for a text that does nothing.
#guard let k : Rules := {m with cards := #[unit "Idler" 5 [{moment := .act,pays := [.rule 0],does := [.rule 0]}]],customs := #[{words := "nothing"}]}
       let d : CardDuel := {(board [] ["Pawn"] []) with b := {life := 80,deck := [0]}}
       (faults k d).length = 1 && (faults m (board [] ["Pawn"] [])) == []

/-! ## Another place -/

def places (d : CardDuel) : List Nat := d.a.field.map (·.place)
#guard ok (board ["March"] ["Scout","Ox"] []) [cast "March" (.body 2)] fun d => places d == [0,2] && life d 79
-- Two places are free, so the player chooses.
#guard let d := board [] ["Rover"] []; (go d [act 1 "Rover"]).any fun d => legal m d == [.put 1 .attack,.put 2 .attack] && ok d [.put 2 .attack] fun d => places d == [2]
-- A full row leaves the unit where it is.
#guard ok (board ["March"] ["Scout","Ox","Pawn"] []) [cast "March" (.body 2)] fun d => places d == [0,1,2] && life d 80

/-! ## Bans of the design -/

def can (d : CardDuel) (x : Move) : Bool := (legal m d).contains x
def fights (d : CardDuel) (id : Nat) : Bool := (legal m d).any fun | .attack i _ => i = id | _ => false
#guard let d := board [] ["Pawn","Ox"] []; fights d 1 && fights d 2
#guard let d := board [] ["Pawn","Ox"] ["Idol"]; !fights d 1 && fights d 2
#guard ok (board ["Hush"] [] []) [cast "Hush",.pass] fun d => d.active = 1 && let d := {d with b := {d.b with hand := [c "Study",c "Pawn"]}}; !can d (cast "Study") && can d (cast "Pawn") && can d .pass
#guard let d := board [] [] []; let d := {d with active := true,b := {d.b with hand := [c "Study"]}}; can d (cast "Study")

/-! ## Cards below the source -/

#guard can (board [] ["Reactor"] [] ["Ox"]) (act 1 "Reactor") && !can (board [] ["Reactor"] [] ["Pawn"]) (act 1 "Reactor") && !can (board [] ["Reactor","Pawn"] []) (act 1 "Reactor")
#guard ((board [] ["Reactor"] [] ["Ox","Ox"]).a.field.map (·.force)) == [65] && ((board [] ["Reactor"] [] ["Ox"]).a.field.map (·.force)) == [15]
#guard can (board [] ["Oracle"] [] ["Ox","Pawn"]) (act 1 "Oracle") && !can (board [] ["Oracle"] [] ["Ox","Ox"]) (act 1 "Oracle")

/-! ## Whole duels, texts and faults -/

def deck : Deck := {name := "All",cards := (List.range cards.size).flatMap (List.replicate 2)}
def wild (seed : Nat) : Bool := Id.run do
  let mut d := start m deck deck (fun _ => true) (fun _ => true) (Dice.ofSeed seed)
  let mut dice := Dice.ofSeed (seed+1000)
  let mut good := true
  for _ in List.range 2500 do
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
#guard cards[c "Critic"]!.text m == ["When this happens to a card of yours (An effect stops an attack): 1 damage to the enemy."]
#guard cards[c "Reactor"]!.text m == ["Always: If 2 or more cards below this: This: +50 attack.","Once a turn. Your turn: If 1 or more Ox below this: 5 damage to the enemy."]
#guard ({m with customs := m.customs.extract 0 1} : Rules).issues == ["Critic","Medic","Miser","Idol","Hush","Oracle"].map fun x => s!"'{x}' names a rule that the design does not have"
#guard ({m with spots := #[]} : Rules).issues == ["March","Rover"].map fun x => s!"'{x}' moves a unit, but the rules have no places"

end GamelibTest.CardDuelMoves
