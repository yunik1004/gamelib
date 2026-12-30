import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! Duels in which mana comes from cards on the table and has colors, a player attacks with several units at once, and the other player blocks. Both players can answer everything. Each rule has a case that it
allows and one that it refuses. -/
namespace GamelibTest.CardDuelRanks
open Gamelib Gamelib.CardDuel Lab

def red := 1
def blue := 2
def green := 3
def source (name : String) (yields : List Nat) : Card := {name,kind := .spell,stay := .stands,ground := true,yields,copies := 20}
def man (name : String) (cost : Nat) (hues : List (Nat × Nat)) (attack health : Nat) (traits : Traits := {}) (abilities : List Ability := []) : Card :=
  {name,kind := .unit,cost,hues,attack,health,traits,abilities,copies := 4}
/-- A spell for the main phase. -/
def rite (name : String) (cost : Nat) (hues : List (Nat × Nat)) (does : List Effect) (aim : Aim := .none) (pays : List Pay := []) : Card :=
  {name,kind := .spell,cost,hues,copies := 4,abilities := [{moment := .play,source := .hand,aim,does,pays}]}
/-- A spell for any time. -/
def quick (name : String) (cost : Nat) (hues : List (Nat × Nat)) (does : List Effect) (aim : Aim := .none) (to : List Event := [.any]) : Card :=
  {name,kind := .spell,cost,hues,plain := false,copies := 4,abilities := [{moment := .answer to,source := .hand,aim,does,pays := [.tint cost hues,.self]}]}
def act (does : List Effect) (pays : List Pay) (aim : Aim := .none) : Ability := {moment := .act,does,pays,aim}
def cards : Array Card := #[
  source "Hill" [red],source "Lake" [blue],source "Wood" [green],source "Reef" [red,blue],
  man "Bear" 2 [(green,1)] 2 2,man "Ogre" 4 [(red,2)] 4 4,man "Hawk" 2 [(blue,1)] 1 1 {high := true},man "Spider" 3 [(green,1)] 1 3 {tall := true},
  man "Lancer" 2 [(red,1)] 2 1 {keen := true},man "Twin" 4 [(red,1)] 2 2 {double := true},man "Boar" 5 [(green,1)] 5 4 {pierce := true},man "Adder" 1 [(green,1)] 1 1 {venom := true},
  man "Gang" 3 [(red,1)] 3 3 {dread := true},man "Guard" 3 [(blue,1)] 2 4 {watchful := true},man "Leech" 2 [(red,1)] 2 2 {drain := true},man "Coward" 1 [(red,1)] 2 1 {meek := true},man "Shade" 3 [(blue,2)] 2 1 {leap := true},
  man "Runner" 1 [(red,1)] 1 1 {swift := true},{man "Sprout" 1 [(green,1)] 1 1 with yields := [green]},
  quick "Bolt" 1 [(red,1)] [.hurt 3] (.any .both),quick "Growth" 1 [(green,1)] [.swell 3 3] (.unit .both),quick "Shrink" 1 [(blue,1)] [.swell (-2) (-2)] (.unit .both),
  quick "Deny" 2 [(blue,2)] [.deny] .event [.link,.attempt],quick "Pin" 2 [(blue,1)] [.tire] (.unit .foe),
  rite "Study" 3 [(blue,1)] [.draw 2],rite "Blaze" 1 [(red,1)] [.per .paid (.hurt 1)] (.any .foe) [.surge 0 10],rite "Ritual" 1 [(red,1)] [.brew [red,red,red]],
  {man "Oracle" 4 [(blue,1)] 0 3 {post := true} with abilities := [{act [.grow 0 1,.draw 1] [] with once := true,each := true,share := some 0},{act [.bounce] [.wound 2] (.unit .foe) with once := true,each := true,share := some 0}]},
  man "Archer" 3 [(red,1)] 1 2 {} [act [.hurt 1] [.tap] (.any .foe)],man "Elder" 3 [(green,2)] 2 3 {} [{moment := .when .slays,does := [.draw 1]}],
  {source "Spring" [0] with ground := false,cost := 1,gush := 2,copies := 4,abilities := [{moment := .play,source := .hand,does := []}]},
  {name := "Banner",kind := .spell,stay := .stands,cost := 2,hues := [(green,1)],copies := 4,abilities := [{moment := .play,source := .hand,does := []}],auras := [{source := .stand,reach := .all,filter := {kind := some .unit},attack := 1}]},
  -- The player chooses when this one rests, and which color it gives.
  {name := "Prism",kind := .spell,stay := .stands,cost := 2,copies := 4,abilities := [{moment := .play,source := .hand,does := []},{moment := .act,source := .stand,pays := [.tap],does := [.brew [red]]},{moment := .act,source := .stand,pays := [.tap],does := [.brew [blue]]}]}]
def m : Rules := {cards,life := 20,hand := 7,second := 7,mana := 0,sources := true,ranks := true,mends := true,chain := true,both := true,watch := true,choose := true,slots := 40,covers := 40,full := 60,keep := some 7,dry := true,
                  firstDraw := false,order := true}
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
#guard m.issues == []

/-- The first player is in the third turn and has these sources. -/
def board (grounds hand mine theirs : List String) (foreign : List String := []) (their : List String := []) : CardDuel :=
  let lay (first : Nat) (l : List String) : List Cover := l.zipIdx.map fun (x,i) => {id := first+i,card := c x,turn := 1,up := true}
  ({turn := 3,fresh := 100,dice := Dice.ofSeed 1,a := {life := 20,hand := hand.map c,deck := [0,0,0,0,0],covers := lay 30 grounds,field := (m.line 1 (mine.map c)).map ({· with ready := true})}
    b := {life := 20,deck := [0,0,0],hand := their.map c,covers := lay 60 foreign,field := (m.line 11 (theirs.map c)).map ({· with ready := true})}} : CardDuel).refresh m
def can (d : CardDuel) (x : Move) : Bool := (legal m d).contains x
def go (d : CardDuel) (l : List Move) : Option CardDuel := l.foldlM (fun d x => if can d x then some (step m d x) else none) d
def ok (d : CardDuel) (l : List Move) (p : CardDuel → Bool) : Bool := (go d l).any p
def cast (name : String) (t : Target := .none) (paid : List (List Nat) := []) : Move := .play (c name) t paid
/-- An answer from the hand. -/
def fast (name : String) (t : Target) : Move := .use .hand (c name) (c name) 0 t
def names (p : Seat) : List String := p.field.map fun b => m.nameOf b.card
def life (d : CardDuel) : Nat × Nat := (d.a.life,d.b.life)
def resting (d : CardDuel) : List Nat := (d.a.covers.filter (·.rested)).map (·.id) ++ (d.a.field.filter (·.rested)).map (·.id)

/-! ## Sources -/

-- One source in each turn. It costs nothing, and nobody answers it.
#guard ok (board [] ["Hill","Lake"] [] [] ["Lake","Lake"] ["Deny"]) [cast "Hill"] fun d => d.a.covers.length = 1 && d.window.isNone && !can d (cast "Lake")
-- The color must fit, and there must be enough of any.
#guard can (board ["Wood","Hill"] ["Bear"] [] []) (cast "Bear") && !can (board ["Hill","Hill"] ["Bear"] [] []) (cast "Bear") && !can (board ["Wood"] ["Bear"] [] []) (cast "Bear")
#guard !can (board ["Hill","Lake","Lake","Lake"] ["Ogre"] [] []) (cast "Ogre") && can (board ["Hill","Reef","Lake","Lake"] ["Ogre"] [] []) (cast "Ogre")
-- The color of a source with one color goes first, and a color that the hand still needs stays.
#guard ok (board ["Reef","Hill","Lake"] ["Runner","Shrink"] ["Bear"] []) [cast "Runner"] fun d => resting d == [31] && can d (fast "Shrink" (.body 1))
#guard ok (board ["Hill","Lake","Wood"] ["Bear","Bolt"] ["Hawk"] []) [cast "Bear"] fun d => resting d == [31,32] && can d (fast "Bolt" (.player true))
-- A unit gives mana from its second turn on, and sources wake up in the next turn of their player.
#guard ok (board ["Wood"] ["Sprout","Adder"] [] []) [cast "Sprout"] fun d => !can d (cast "Adder")
#guard ok (board ["Hill"] ["Bear"] ["Sprout"] []) [cast "Bear"] fun d => resting d == [30,1] && ok d [.pass,.pass] fun d => d.turn = 5 && resting d == []
-- Two mana from one source: the rest flows until the turn ends.
#guard ok (board ["Spring","Hill"] ["Runner","Study","Archer"] [] []) [cast "Archer"] fun d => resting d == [30,31] && d.a.mana = 0 && d.a.pool == []
#guard ok (board ["Hill"] ["Ritual","Gang"] [] []) [cast "Ritual"] fun d => d.a.pool == [red,red,red] && ok d [cast "Gang"] (fun d => names d.a == ["Gang"]) && ok d [.pass] fun d => d.a.pool == []
#guard let use (k : Nat) : Move := .use .stand 30 (c "Prism") k
  let d := board ["Prism"] ["Runner"] [] []
  !can d (cast "Runner") && ok d [use 1] (fun d => can d (cast "Runner") && !can d (use 1) && !can d (use 2)) && ok d [use 2] fun d => !can d (cast "Runner")
-- As much mana as the player likes.
#guard let d := board ["Hill","Hill","Hill","Hill"] ["Blaze"] [] []
  ok d [cast "Blaze" (.player true) [[3]]] (fun d => life d == (20,17) && (resting d).length = 4) && ok d [cast "Blaze" (.player true) [[1]]] (fun d => life d == (20,19) && (resting d).length = 2) && !can d (cast "Blaze" (.player true) [[4]])

/-! ## Attacks and blocks -/

/-- Attack the other player with these units and block. -/
def war (d : CardDuel) (attackers : List Nat) (blocks : List (Nat × Nat)) (p : CardDuel → Bool) : Bool :=
  ok d (attackers.map (.attack · none) ++ [.pass] ++ blocks.map (fun (b,a) => .block b a)) fun d => if d.war.any (·.ask) && (legal m d).contains .pass then ok d [.pass] p else p d
#guard war (board [] [] ["Bear","Ogre"] []) [1,2] [] fun d => life d == (20,14) && d.a.field.all (·.rested) && !can d (.attack 1 none)
-- Both units die, and an ogre lives. All of them strike at once.
#guard war (board [] [] ["Bear","Ogre"] ["Bear","Bear"]) [1,2] [(11,1),(12,2)] fun d => names d.a == ["Ogre"] && names d.b == [] && life d == (20,20)
#guard war (board [] [] ["Bear","Ogre"] ["Bear","Bear"]) [1,2] [(11,2),(12,2)] fun d => ok d [.first 0] fun d => names d.a == ["Bear"] && names d.b == [] && life d == (20,18)
-- Units that rest or that cannot block do not block. A unit blocks one attacker.
#guard let d := board [] [] ["Bear","Bear"] ["Coward","Bear"]; let e := d.touch 12 ({· with rested := true})
  ok d [.attack 1 none,.attack 2 none,.pass] (fun d => legal m d == [.block 12 1,.block 12 2,.pass] && ok d [.block 12 1] fun d => names d.a == ["Bear"] && life d == (20,18)) && ok e [.attack 1 none,.pass] fun d => life d == (20,18)
-- High units, dread, and units that nobody blocks.
#guard ok (board [] [] ["Hawk"] ["Bear","Spider","Hawk"]) [.attack 1 none,.pass] fun d => legal m d == [.block 12 1,.block 13 1,.pass]
#guard ok (board [] [] ["Gang"] ["Bear","Bear"]) [.attack 1 none,.pass,.block 11 1] (fun d => legal m d == [.block 12 1]) && ok (board [] [] ["Gang"] ["Ogre"]) [.attack 1 none,.pass] fun d => life d == (20,17)
#guard ok (board [] [] ["Shade"] ["Bear"]) [.attack 1 none,.pass] fun d => life d == (20,18)
-- The first strike, and both strikes.
#guard war (board [] [] ["Lancer"] ["Bear"]) [1] [(11,1)] fun d => names d.a == ["Lancer"] && names d.b == []
#guard war (board [] [] ["Lancer"] ["Guard"]) [1] [(11,1)] fun d => names d.a == [] && names d.b == ["Guard"]
#guard war (board [] [] ["Twin"] []) [1] [] (fun d => life d == (20,16)) && war (board [] [] ["Twin"] ["Guard"]) [1] [(11,1)] fun d => names d.a == [] && names d.b == []
-- More damage than the blockers need goes on, and venom needs one point for each. Without the word nothing goes on.
#guard war (board [] [] ["Boar"] ["Bear"]) [1] [(11,1)] (fun d => life d == (20,17)) && war (board [] [] ["Ogre"] ["Bear"]) [1] [(11,1)] fun d => life d == (20,20)
#guard war ((board [] [] ["Boar"] ["Ogre"]).touch 1 fun b => {b with traits := {b.traits with venom := true}}) [1] [(11,1)] fun d => life d == (20,16) && names d.b == []
#guard war (board [] [] ["Leech"] ["Bear"]) [1] [(11,1)] (fun d => life d == (22,20)) && war (board [] [] ["Leech"] []) [1] [] (fun d => life d == (22,18)) && war (board [] [] ["Guard"] []) [1] [] fun d => !d.a.field.any (·.rested)
-- The attacker orders the blockers, and what it leaves alive heals when the turn ends.
#guard let d := board [] [] ["Ogre"] ["Guard","Bear"]
  ok d [.attack 1 none,.pass,.block 11 1,.block 12 1] fun d => legal m d == [.first 0,.first 1] && ok d [.first 1] (fun d => names d.b == ["Guard"] && names d.a == [] && d.b.field.map (·.health) == [2] && ok d [.pass] fun d => d.b.field.map (·.health) == [4]) &&
    ok d [.first 0] fun d => names d.b == ["Bear"]
-- A unit that arrived in this turn attacks only if it is swift.
#guard ok (board ["Hill","Wood","Hill"] ["Bear","Runner"] [] []) [cast "Bear",cast "Runner"] fun d => (legal m d).filter (· matches .attack ..) == [.attack 101 none]

/-! ## Answers in a fight -/

-- A blocked bear grows and wins. The other player answers with a bolt, and then it falls before the fight counts.
#guard let d := board ["Wood"] ["Growth"] ["Bear"] ["Ogre"] ["Hill"] ["Bolt"]
  ok d [.attack 1 none,.pass] fun d => ok d [.pass,.pass,.block 11 1,fast "Growth" (.body 1)] fun d =>
    ok d [.pass,.pass] (fun d => names d.a == ["Bear"] && names d.b == [] && (d.a.field.map (·.force)) == [5] && ok d [.pass,.pass] fun d => d.a.field.map (fun b => (b.force,b.health,b.most)) == [(2,2,2)]) &&
    ok d [fast "Bolt" (.body 1)] fun d => names d.a == [] && names d.b == ["Ogre"]
-- A blocked unit whose blocker has gone hurts nobody, but one with `pierce` does.
#guard let f (x : String) := board ["Hill"] ["Bolt"] [x] ["Bear"]
  let l := [Move.attack 1 none,.pass,.pass,.block 11 1,fast "Bolt" (.body 11)]
  ok (f "Ogre") l (fun d => life d == (20,20) && names d.b == []) && ok (f "Boar") l fun d => life d == (20,15)
-- An answer stops a unit on its way, and mana of the wrong color does not pay for it.
#guard ok (board ["Wood","Wood"] ["Bear"] [] [] ["Lake","Lake"] ["Deny"]) [cast "Bear",fast "Deny" .attempt] fun d => names d.a == [] && d.a.grave.length = 1 && !d.b.hand.contains (c "Deny")
#guard ok (board ["Wood","Wood"] ["Bear"] [] [] ["Lake","Hill"] ["Deny"]) [cast "Bear"] fun d => names d.a == ["Bear"]
-- A card that stays and is no unit meets the same answers. Without a text for its arrival nobody could stop it, and the check says so.
#guard let d := board ["Wood","Wood"] ["Banner"] ["Bear"] [] ["Lake","Lake"] ["Deny"]
  ok d [cast "Banner",.pass] (fun d => d.a.field.map (·.force) == [3]) && ok d [cast "Banner",fast "Deny" (.link 0)] fun d => d.a.field.map (·.force) == [2] && d.a.grave == [c "Banner"]
#guard ({m with cards := cards.modify (c "Banner") ({· with abilities := []})} : Rules).issues.length = 1
-- Less health for one turn: a bear dies, and an ogre gets it back.
#guard let d := board ["Lake"] ["Shrink"] [] ["Bear","Ogre"]
  ok d [fast "Shrink" (.body 11)] (fun d => names d.b == ["Ogre"]) && ok d [fast "Shrink" (.body 12)] fun d => d.b.field.map (·.health) == [2,2] && ok d [.pass] fun d => d.b.field.map (fun b => (b.health,b.most,b.force)) == [(2,2,2),(4,4,4)]
#guard ok (board ["Lake","Lake"] ["Pin"] ["Bear"] ["Ogre"]) [fast "Pin" (.body 11),.attack 1 none,.pass] fun d => life d == (20,18)

/-! ## Units that rest for a cost, and units with a post -/

#guard ok (board [] [] ["Archer"] []) [.use .field 1 (c "Archer") 0 (.player true)] fun d => life d == (20,19) && !can d (.attack 1 none) && !can d (.use .field 1 (c "Archer") 0 (.player true))
#guard ok (board ["Hill","Hill","Hill"] ["Archer"] [] []) [cast "Archer"] fun d => !(legal m d).any (· matches .use .field ..)
#guard let d := board [] [] ["Oracle","Bear"] ["Bear"]
  ok d [.use .field 1 (c "Oracle") 0] (fun d => d.a.hand.length = 1 && !(legal m d).any (· matches .use .field ..) && ok d [.pass] fun d => d.a.field.map (·.health) == [4,2]) &&
    ok d [.use .field 1 (c "Oracle") 1 (.body 11)] (fun d => names d.b == [] && d.a.field.map (·.health) == [1,2]) && (legal m d).filter (· matches .attack ..) == [.attack 2 none]
#guard ok (board [] [] ["Bear","Bear"] ["Oracle"]) [.attack 1 (some 11),.attack 2 none,.pass] fun d => life d == (20,18) && d.b.field.map (·.health) == [1]
-- An elder draws for a unit that it defeats.
#guard war (board [] [] ["Elder"] ["Bear"]) [1] [(11,1)] fun d => d.a.hand.length = 1 && names d.b == []

/-! ## Whole duels -/

def fire : Deck := {name := "Fire",cards := m.list [("Hill",20),("Runner",4),("Coward",4),("Lancer",4),("Leech",4),("Gang",4),("Archer",4),("Ogre",4),("Twin",4),("Bolt",4),("Blaze",4)]}
def tide : Deck := {name := "Tide",cards := m.list [("Lake",12),("Wood",10),("Hawk",4),("Guard",4),("Shade",4),("Oracle",2),("Bear",4),("Spider",4),("Elder",4),("Boar",4),("Study",4),("Deny",4)]}
def all : Deck := {name := "All",cards := (List.range cards.size) ++ (List.range cards.size) ++ m.list [("Reef",10),("Wood",8)]}
/-- Random play breaks no rule: no card is lost or made, and nothing breaks. -/
def wild (seed : Nat) : Bool := Id.run do
  let mut d := start m all (if seed % 2 = 0 then fire else tide) (fun _ => true) (fun _ => true) (Dice.ofSeed seed)
  let mut dice := Dice.ofSeed (seed+1000)
  let count (p : Seat) : Nat := p.deck.length+p.hand.length+p.field.length+p.covers.length+p.grave.length+p.exile.length+(p.field.map (·.below.length)).sum
  let size := count d.a + count d.b
  let mut good := true
  for _ in List.range 3000 do
    if d.over then break
    let l := legal m d
    let (i,x) := dice.roll l.length
    dice := x
    d := step m d (l.getD i .pass)
    good := good && !d.endless && (d.attempt.isSome || count d.a + count d.b = size) && d.a.sown ≤ 1 && [d.a,d.b].all fun p => p.field.all fun b => b.health ≤ b.most
  return good && d.over
#guard (sweep 60 wild).all id
/-- The same rules with four players, and with two teams of two: no state has a fault, and each duel ends. -/
def many (seed : Nat) : Bool := Id.run do
  let k : Rules := {m with players := 4,turns := 400,teams := if seed % 2 = 0 then [] else [1,2,1,2]}
  let mut d := startTable k ([all,fire,tide,all].map (·,fun _ => true)) (Dice.ofSeed seed)
  let mut dice := Dice.ofSeed (seed+1000)
  let mut good : Bool := d.width = 4
  for i in List.range 6000 do
    if d.over then break
    let l := legal k d
    if i % 10 = 0 && !d.choosing then good := good && d.faults k == []
    let (n,x) := dice.roll l.length
    dice := x
    d := step k d (l.getD n .pass)
  return good && d.over && !d.endless
#guard (sweep 16 many).all id
def games : List CardDuel := sweep 12 fun k => let x : Entry := ⟨fire,{beam := 2}⟩; let y : Entry := ⟨tide,{beam := 2}⟩; if k % 2 = 0 then play m x y (Dice.ofSeed k) else play m y x (Dice.ofSeed k)
#guard games.all fun d => d.over && !d.endless && d.result != some .tie

/-! ## Texts and faults -/

#guard m.unclear == [] && cards.all fun x => (x.text m).all fun t => (t.splitOn "  ").length == 1
def w : Words := {facts := [((0,1),"red"),((0,2),"blue"),((0,3),"green")]}
#guard cards[c "Reef"]!.text m w == ["This stays on the table.","This gives 1 red or blue."] && cards[c "Growth"]!.text m w == ["The cost needs 1 green.","Answer to anything, from the hand: Pay 1 mana (1 green) and this card. Give any unit +3 attack, +3 health this turn."]
def faults (x : Card) (k : Rules := m) : List String := ({k with cards := #[x]} : Rules).issues
def old : Rules := {m with sources := false,ranks := false,mana := 10}
#guard faults (source "a" []) != [] && faults (source "a" [red]) old != [] && faults (source "a" [red]) == [] && faults (man "b" 1 [(red,2)] 1 1) != [] && faults (man "b" 2 [(red,2)] 1 1) old != []
#guard faults (man "c" 1 [] 1 1 {high := true}) old != [] && faults (man "c" 1 [] 1 1) old == [] && ({m with clash := true} : Rules).issues != [] && ({m with mana := 10} : Rules).issues != []
end GamelibTest.CardDuelRanks
