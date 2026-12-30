import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! Costs that count a fact, units that a player summons a second time, effects that nothing cancels, conditions that must hold twice, units that stay with their player, and recipes with a rule of the
design. Each kind has a case that works and a case that must not work. -/
namespace GamelibTest.CardDuelRites
open Gamelib Gamelib.CardDuel Lab

def level := 1
def tributes := 2
def text (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}
def unit (name : String) (attack lv : Nat) (abilities : List Ability := []) (traits : Traits := {}) : Card := {name,kind := .unit,attack,defense := 5,facts := [(level,(lv : Int))],abilities,traits,worth := attack}
def spell (name : String) (abilities : List Ability) : Card := {name,kind := .spell,abilities}
def trap (name : String) (a : Ability) : Card := {name,kind := .trap,abilities := [{a with source := .set}]}
def cards : Array Card := #[
  unit "Pawn" 10 2,unit "Ox" 20 3,{unit "Calf" 5 4 with facts := [(level,4),(tributes,2)]},
  -- Two tributes, or one unit that stands for two.
  {unit "King" 40 8 with pays := [.total .field tributes 2 3]},
  -- Exactly seven levels from the grave.
  spell "Furnace" [{text [.per .paid (.burn 1)] with pays := [.total .grave level 7 7]}],
  -- A second summon wakes the unit.
  unit "Twin Soul" 15 4 [{moment := .act,pays := [.summon],aim := .this,does := [.bestow 1,.grow 0 0 {double := true}],once := true,each := true},{moment := .act,does := [.burn 5],once := true,dormant := true}],
  -- Effects that nothing cancels, and an arrival that nothing stops.
  spell "Study" [text [.draw 2]],spell "Oath" [{text [.draw 2] with sure := true}],trap "Veto" {moment := .answer [.link],aim := .event,does := [.quiet]},
  {unit "Comet" 25 4 with sure := true},trap "Bar" {moment := .answer [.attempt],aim := .event,does := [.deny]},
  -- The hand of the enemy must be empty now and later.
  spell "Bare" [{text [.burn 9] with needs := [{whose := .foe,zone := .hand,most := 0}],proven := true}],spell "Once Bare" [{text [.burn 9] with needs := [{whose := .foe,zone := .hand,most := 0}]}],trap "Gift" {moment := .answer [.link],does := [.draw 1]},
  -- Units that stay.
  unit "Vassal" 10 4 [] {loyal := true},unit "Idol" 10 4 [] {precious := true},spell "Bribe" [text [.seize] (.unit .foe)],spell "Rite" [{text [.draw 1] with pays := [.use .field 1]}],
  -- Units that no effect sends away, and an arrival without an answer.
  unit "Oak" 10 4 [] {rooted := true},spell "Gale" [text [.bounce] (.unit .foe)],spell "Rift" [text [.banish] (.unit .foe)],spell "Axe" [text [.destroy] (.unit .foe)],
  trap "Pit" {moment := .answer [.arrival],aim := .event,does := [.destroy]},{unit "Ghost" 10 4 with hushed := true},
  -- Two units, and one of them can come from the hand if the guide is the other one.
  unit "Guide" 6 3,{unit "Dragon" 30 6 with vault := true,recipes := [{parts := [{least := 2,most := 2,zones := [.field,.hand],filter := {kind := some .unit}}],tally := .sum level,least := 6,most := 6,rule := some 0}]}]
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
def m : Rules := {cards,life := 80,mana := 0,summons := 1,slots := 4,covers := 4,chain := true,clash := true,wall := true,poses := true,watch := true,choose := true,mulligan := false,both := true
                  customs := #[{words := "a part comes from the hand only beside Guide",fits := fun d _ l => l.all (·.1 == .field) || (l.countP (·.1 == .hand) = 1 && l.any fun (z,id) => z == .field && (d.body? id).any (·.2.card = c "Guide"))}]}
#guard m.issues == []
def board (hand mine theirs : List String) (down grave : List String := []) : CardDuel :=
  ({turn := 5,fresh := 60,dice := Dice.ofSeed 1,stage := .main,a := {life := 80,summons := 1,hand := hand.map c,deck := [0,0,0,0],grave := grave.map c,field := (m.line 1 (mine.map c)).map ({· with ready := true}),vault := [c "Dragon"]},
    b := {life := 80,deck := [0,0,0],field := m.line 11 (theirs.map c),covers := down.zipIdx.map fun (x,i) => {id := 31+i,card := c x,turn := 2}}} : CardDuel).refresh m
def names (p : Seat) : List String := p.field.map fun b => m.nameOf b.card
/-- All ways to play this card, as the cards that go. -/
def ways (d : CardDuel) (x : String) : List (List (List Nat)) := (legal m d).filterMap fun | .play n _ paid => if n = c x then some paid else none | _ => none
/-- Make the first legal move that fits, for each entry. With `answers` the other player uses its first cover. Then all pass, and units arrive in attack. -/
def go (d : CardDuel) (l : List (Move → Bool)) (answers : Bool := false) : Option CardDuel :=
  let rest (d : CardDuel) : CardDuel := (List.range 14).foldl (fun d _ => if d.window.isSome then step m d .pass else if d.choosing then step m d ((legal m d).headD .pass) else d) d
  l.foldlM (fun d p => ((legal m d).find? p).map fun x =>
    let d := step m d x
    rest (match answers,(legal m d).find? (fun | .use .set .. => true | _ => false) with | true,some y => step m d y | _,_ => d)) d
def cast (x : String) : Move → Bool | .play n .. => n = c x | _ => false
def on_ (x : String) (t : Target) : Move → Bool | .play n y _ => n = c x && y == t | _ => false
def ability (id k : Nat) : Move → Bool | .use .field i _ j .. => i = id && j = k | _ => false
def ok (d : CardDuel) (l : List (Move → Bool)) (p : CardDuel → Bool) (answers : Bool := false) : Bool := (go d l answers).any p

/-! ## Costs that count -/

#guard ways (board ["King"] ["Pawn"] []) "King" == [] && ways (board ["King"] ["Calf"] []) "King" == [[[1]]] && ways (board ["King"] ["Pawn","Ox"] []) "King" == [[[1,2]]]
-- No tribute is superfluous: Calf and Pawn together are more than enough, so Pawn stays.
#guard ways (board ["King"] ["Calf","Pawn","Ox"] []) "King" == [[[1]],[[2,3]]]
#guard ok (board ["King"] ["Calf","Pawn"] []) [cast "King"] fun d => names d.a == ["Pawn","King"] && d.a.grave == [c "Calf"]
#guard ways (board ["Furnace"] [] [] [] ["Pawn","Ox","Calf"]) "Furnace" == [[[c "Calf",c "Ox"]]] && ways (board ["Furnace"] [] [] [] ["Pawn","Pawn","Calf"]) "Furnace" == []
#guard ok (board ["Furnace"] [] [] [] ["Pawn","Pawn","Ox","Calf"]) [cast "Furnace"] fun d => d.b.life = 78 || d.b.life = 77
-- A long grave does not stop the search.
#guard let l := ways (board ["Furnace"] [] [] [] ((List.range 40).flatMap fun _ => ["Pawn","Ox","Calf"])) "Furnace"; !l.isEmpty && l.length ≤ 200

/-! ## A second summon -/

#guard let d := board [] ["Twin Soul"] []; !(legal m d).any (ability 1 1) && ok d [ability 1 0] fun d => d.a.summons = 0 && (legal m d).any (ability 1 1) && d.a.field.all (·.words.double)
#guard ok (board ["Pawn"] ["Twin Soul"] []) [cast "Pawn"] fun d => !(legal m d).any (ability 1 0)
#guard ok (board ["Pawn"] ["Twin Soul"] []) [ability 1 0,ability 1 1] fun d => d.b.life = 75 && !(legal m d).any (cast "Pawn")

/-! ## Effects that stay firm -/

#guard ok (board ["Study"] [] [] ["Veto"]) [cast "Study"] (fun d => d.a.hand == []) true && ok (board ["Oath"] [] [] ["Veto"]) [cast "Oath"] (fun d => d.a.hand.length = 2) true
#guard ok (board ["Pawn"] [] [] ["Bar"]) [cast "Pawn"] (fun d => names d.a == []) true && ok (board ["Comet"] [] [] ["Bar"]) [cast "Comet"] (fun d => names d.a == ["Comet"]) true
-- The other player draws before the effect works.
#guard [("Bare",80),("Once Bare",71)].all fun (x,life) => ok (board [x] [] [] ["Gift"]) [cast x] (fun d => d.b.life = life && d.b.hand.length = 1) true
#guard ok (board ["Bare"] [] []) [cast "Bare"] fun d => d.b.life = 71

/-! ## Units that stay, and a rule for parts -/

#guard ok (board ["Bribe"] [] ["Vassal","Ox"]) [on_ "Bribe" (.body 11)] (fun d => names d.a == []) && ok (board ["Bribe"] [] ["Vassal","Ox"]) [on_ "Bribe" (.body 12)] fun d => names d.a == ["Ox"]
#guard ways (board ["Rite"] ["Idol"] []) "Rite" == [] && ways (board ["Rite"] ["Idol","Ox"] []) "Rite" == [[[2]]]
#guard ["Gale","Rift"].all fun x => ok (board [x] [] ["Oak","Ox"]) [on_ x (.body 11)] (fun d => names d.b == ["Oak","Ox"]) && ok (board [x] [] ["Oak","Ox"]) [on_ x (.body 12)] fun d => names d.b == ["Oak"]
#guard ok (board ["Axe"] [] ["Oak"]) [on_ "Axe" (.body 11)] fun d => names d.b == []
#guard ok (board ["Pawn"] [] [] ["Pit"]) [cast "Pawn"] (fun d => names d.a == []) true && ok (board ["Ghost"] [] [] ["Pit"]) [cast "Ghost"] (fun d => names d.a == ["Ghost"]) true
def dragon (hand mine : List String) : Bool := (legal m (board hand mine [])).any (· matches .build ..)
#guard dragon [] ["Ox","Ox"] && dragon ["Ox"] ["Guide"] && !dragon ["Ox"] ["Ox"] && !dragon ["Ox","Guide"] [] && !dragon ["Pawn"] ["Guide"]

/-! ## Whole duels, texts and faults -/

def deck : Deck := {name := "All",cards := ((List.range cards.size).filter fun k => !(cards.getD k default).vault).flatMap (List.replicate 2),vault := [c "Dragon"]}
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
#guard cards[c "Furnace"]!.text m {keys := [(level,"level")]} == ["Pay cards from your grave with level 7 in all. For each card that you paid: 1 damage to the enemy."]
#guard ["King","Furnace","Twin Soul"].all m.uncharted.contains
#guard ({m with customs := #[]} : Rules).issues == ["'Dragon' names a rule that the design does not have"]
#guard ({m with cards := #[unit "x" 5 4 [{moment := .act,does := [.burn 5],dormant := true}]]} : Rules).issues == ["'x' has a dormant ability that nothing gives"]
#guard ({m with summons := 0} : Rules).issues == ["'Twin Soul' has a cost that nobody can pay"]

end GamelibTest.CardDuelRites
