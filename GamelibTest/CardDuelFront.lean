import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! Duels with one unit in front and others behind it: strikes that need colors, growth, retreat, weak points, ails, coins and prizes. One point is ten points of damage on a printed card. Each rule has a case
that it allows and one that it refuses. -/
namespace GamelibTest.CardDuelFront
open Gamelib Gamelib.CardDuel Lab

def fire := 1
def water := 2
def leaf := 3
def spark (name : String) (yields : List Nat) (gush : Nat := 1) : Card := {name,kind := .spell,stay := .stands,ground := true,yields,gush,copies := 60}
def strike (fuel : List (Nat × Nat)) (does : List Effect) (aim : Aim := .none) (pays : List Pay := []) : Ability := {moment := .act,strike := true,fuel,does,aim,pays}
/-- A unit of a color with a weak point: strikes of the color `weak` count two times. -/
def mon (name : String) (hue : Nat) (health retreat : Nat) (abilities : List Ability) (weak : Nat := 0) (base : Option Nat := none) : Card :=
  {name,kind := .unit,health,retreat,abilities,base,facts := [(0,(hue : Int))],weak := if weak = 0 then [] else [((weak : Int),2,0)],copies := 4}
def item (name : String) (does : List Effect) (aim : Aim := .none) (more : List Ability := []) : Card := {name,kind := .spell,copies := 4,abilities := {moment := .play,source := .hand,aim,does} :: more}
/-- Only one card with a helper in each turn, and none in the first turn of the duel. -/
def helper (name : String) (does : List Effect) (aim : Aim := .none) : Card := {item name does aim with abilities := [{moment := .play,source := .hand,aim,does,batch := some 1}]}
def cards : Array Card := #[
  spark "Fire" [fire],spark "Water" [water],spark "Leaf" [leaf],spark "Twin" [0] 2,
  mon "Emberling" fire 6 1 [strike [(0,1)] [.smite 1],strike [(fire,1),(0,1)] [.smite 3]] water,
  mon "Ashback" fire 9 2 [strike [(fire,2),(0,1)] [.smite 6]] water (some 4),
  mon "Pyrelord" fire 15 3 [strike [(fire,2),(0,2)] [.smite 15] .none [.unload 2]] water (some 5),
  mon "Puddler" water 7 1 [strike [(water,1)] [.smite 1,.ail .sleep] (.front .foe),strike [(water,1),(0,2)] [.smite 4]] leaf,
  mon "Thornkit" leaf 5 0 [strike [(leaf,1)] [.ail .poison] (.front .foe),strike [(leaf,1),(0,1)] [.toss 2 2],{moment := .follow,does := [.per .paid (.smite 2)]}] fire,
  {mon "Bulwark" water 13 3 [strike [(water,2)] [.smite 5],strike [(0,2)] [.hurt 2] (.bench .foe)] with prize := 2,weak := [((leaf : Int),2,0),((fire : Int),1,-3)]},
  {mon "Mossback" leaf 8 2 [strike [(leaf,2)] [.smite 3],{moment := .act,does := [.mend 2],aim := .unit .own,once := true,each := true}] with abilities := (strike [(leaf,2)] [.smite 3]) :: [{moment := .act,does := [.mend 2],aim := .unit .own,once := true,each := true}]},
  mon "Zapper" 0 6 1 [strike [(0,1)] [.ail .numb,.smite 1] (.front .foe),strike [(0,1)] [.ail .daze] (.front .foe),strike [(0,1)] [.ail .burn] (.front .foe)],
  item "Tonic" [.mend 3] (.unit .own),item "Swap" [.lead] (.bench .own),item "Remedy" [.cure] (.front .own),item "Seek" [.take] (.card .deck {kind := some .unit}),
  helper "Mentor" [.draw 3],helper "Rival" [.lead] (.bench .foe),item "Snuff" [.unload 1] (.front .foe),
  {name := "Charm",kind := .spell,stay := .worn,copies := 4,abilities := [{moment := .play,source := .hand,aim := .unit .own,does := [.wear]}],auras := [{source := .stand,reach := .wearer,attack := 1}]},
  {name := "Meadow",kind := .spell,stay := .ground,copies := 4,auras := [{source := .stand,reach := .all,whose := .both,filter := {facts := [.is 0 (leaf : Int)]},health := 2}]},
  {name := "Crater",kind := .spell,stay := .ground,copies := 4,auras := [{source := .stand,reach := .all,whose := .both,filter := {facts := [.is 0 (fire : Int)]},attack := 1}]}]
def m : Rules := {cards,life := 1,hand := 7,second := 7,mana := 0,lead := true,prizes := 6,slots := 6,covers := 20,full := 60,dry := true,mulligan := false,firstDraw := true,firstAttack := false,watch := true,choose := true,common := true,turns := 200}
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
#guard m.issues == []

/-- A unit with cards below it. -/
def unit (id : Nat) (name : String) (below : List String := []) (lost : Nat := 0) (side : Side := 0) : Body :=
  let b := (m.cards.getD (c name) default).body id (c name)
  {b with ready := true,health := b.health-lost,below := below.map fun x => (side,c x)}
/-- The first units stand in front. -/
def board (hand : List String) (mine theirs : List Body) (deck : List String := ["Fire","Fire","Fire","Fire","Fire"]) (seed : Nat := 1) : CardDuel :=
  ({turn := 3,fresh := 100,dice := Dice.ofSeed seed,a := {life := 1,hand := hand.map c,deck := deck.map c,field := mine,front := (mine.headD default).id,prizes := [0,0,0,0,0,0]}
    b := {life := 1,deck := [0,0,0,0,0],field := theirs,front := (theirs.headD default).id,prizes := [0,0,0,0,0,0]}} : CardDuel).refresh m
def can (d : CardDuel) (x : Move) : Bool := (legal m d).contains x
def go (d : CardDuel) (l : List Move) : Option CardDuel := l.foldlM (fun d x => if can d x then some (step m d x) else none) d
def ok (d : CardDuel) (l : List Move) (p : CardDuel → Bool) : Bool := (go d l).any p
def cast (name : String) (t : Target := .none) : Move := .play (c name) t
def hit (id : Nat) (name : String) (k : Nat) (t : Target := .none) : Move := .use .field id (c name) k t
def health (d : CardDuel) (id : Nat) : Nat := (d.body? id).elim 0 (·.2.health)
def foe : Body := unit 11 "Mossback" [] 0 true

/-! ## Cards that give colors -/

-- One in each turn, onto any own unit. It is a card below the unit.
#guard ok (board ["Fire","Fire"] [unit 1 "Emberling",unit 2 "Emberling"] [foe]) [cast "Fire" (.body 2)] fun d => (d.body? 2).any (·.2.below == [(0,c "Fire")]) && !can d (cast "Fire" (.body 1)) && ok d [.pass,.pass] fun d => can d (cast "Fire" (.body 1))
-- A strike needs its colors, and they stay below the unit. The strike ends the turn.
#guard let f (l : List String) := board [] [unit 1 "Emberling" l] [foe]
  !can (f []) (hit 1 "Emberling" 0) && can (f ["Water"]) (hit 1 "Emberling" 0) && !can (f ["Fire"]) (hit 1 "Emberling" 1) && !can (f ["Water","Water"]) (hit 1 "Emberling" 1) && !can (f ["Twin"]) (hit 1 "Emberling" 1) &&
    ok (f ["Water","Fire"]) [hit 1 "Emberling" 1] fun d => health d 11 = 5 && d.active = 1 && d.turn = 4 && (d.body? 1).any (·.2.below.length = 2)
-- Only the front unit strikes, and nobody strikes in the first turn of the duel.
#guard !(legal m (board [] [unit 1 "Emberling",unit 2 "Emberling" ["Fire","Fire"]] [foe])).any (· matches .use ..) && !can {board [] [unit 1 "Emberling" ["Fire"]] [foe] with turn := 1} (hit 1 "Emberling" 0)
-- This strike burns two cards.
#guard ok (board [] [unit 1 "Pyrelord" ["Fire","Fire","Twin"]] [unit 11 "Bulwark",foe |> ({· with id := 12})]) [hit 1 "Pyrelord" 0] fun d => health d 11 = 1 && (d.body? 1).any fun x => ((x.2.wells m).map (·.much)).sum = 2

/-! ## Growth -/

#guard let d := board ["Ashback","Pyrelord"] [unit 1 "Emberling" ["Fire"] 2] [foe]
  !can d (cast "Pyrelord" (.body 1)) && ok d [cast "Ashback" (.body 1)] fun d => (d.body? 1).any (fun x => m.nameOf x.2.card == "Ashback" && x.2.health = 7 && x.2.below == [(0,c "Emberling"),(0,c "Fire")]) &&
    !can d (cast "Pyrelord" (.body 1)) && ok d [.pass,.pass,cast "Pyrelord" (.body 1)] fun d => health d 1 = 13
-- Not in the first turns, and not in the turn of the arrival. A grown card never comes alone.
#guard !can {board ["Ashback"] [unit 1 "Emberling"] [foe] with turn := 2} (cast "Ashback" (.body 1)) && ok (board ["Emberling","Ashback"] [unit 1 "Puddler"] [foe]) [cast "Emberling"] fun d => legal m d == [.pass]
-- Growth ends an ail.
#guard ok (board ["Ashback"] [{unit 1 "Emberling" with ails := [.sleep,.poison]}] [foe]) [cast "Ashback" (.body 1)] fun d => (d.body? 1).any (·.2.ails == [])

/-! ## Changing places -/

#guard ok (board [] [unit 1 "Emberling" ["Fire","Fire"],unit 2 "Puddler",unit 3 "Puddler"] [foe]) [.retreat 2] fun d => d.a.front = 2 && (d.body? 1).any (·.2.below.length = 1) && d.a.grave == [c "Fire"] && !(legal m d).any (· matches .retreat _)
#guard !(legal m (board [] [unit 1 "Emberling",unit 2 "Puddler"] [foe])).contains (.retreat 2) && can (board [] [unit 1 "Thornkit",unit 2 "Puddler"] [foe]) (.retreat 2) && !can (board [] [{unit 1 "Thornkit" with ails := [.sleep]},unit 2 "Puddler"] [foe]) (.retreat 2)
#guard ok (board ["Swap"] [{unit 1 "Emberling" with ails := [.sleep,.burn]},unit 2 "Puddler"] [foe]) [cast "Swap" (.body 2)] fun d => d.a.front = 2 && (d.body? 1).any (·.2.ails == [])
#guard ok (board ["Rival","Mentor"] [unit 1 "Emberling"] [foe,unit 12 "Thornkit"]) [cast "Rival" (.body 12)] fun d => d.b.front = 12 && !can d (cast "Mentor")

/-! ## Damage -/

-- A weak point doubles, a strong one takes away, and only the front unit has them.
#guard ok (board [] [unit 1 "Puddler" ["Water","Water","Water"]] [unit 11 "Emberling",foe |> ({· with id := 12})]) [hit 1 "Puddler" 1] (fun d => (d.body? 11).isNone)
#guard ok (board [] [unit 1 "Emberling" ["Fire","Fire"]] [unit 11 "Bulwark"]) [hit 1 "Emberling" 1] (fun d => health d 11 = 13) && ok (board [] [unit 1 "Bulwark" ["Fire","Fire"]] [foe,unit 12 "Emberling"]) [hit 1 "Bulwark" 1 (.body 12)] fun d => health d 12 = 4
-- The charm and the crater add to a strike before the weak point counts, and not to other damage. A new ground takes the place of the old one of either player.
#guard ok (board ["Charm","Crater","Fire"] [unit 1 "Emberling" ["Fire"]] [unit 11 "Thornkit",foe |> ({· with id := 12})]) [cast "Charm" (.body 1),cast "Crater",hit 1 "Emberling" 0] fun d => (d.body? 11).isNone && d.a.covers.length = 2
#guard ok (board ["Crater"] [unit 1 "Emberling"] [foe]) [cast "Crater"] fun d => ok {d with b := {d.b with hand := [c "Meadow"]}} [.pass,cast "Meadow"] fun d => d.a.covers == [] && d.b.covers.length = 1 && health d 11 = 10

/-! ## Ails -/

#guard ok (board [] [unit 1 "Thornkit" ["Leaf"]] [foe]) [hit 1 "Thornkit" 0 (.body 11)] fun d => health d 11 = 7 && ok d [.pass] fun d => health d 11 = 6 && (d.body? 11).any (·.2.ails == [.poison])
-- A unit that sleeps does not strike. A coin wakes it up in about half of the duels.
def naps : List Bool := (List.range 200).map fun seed => (go (board [] [unit 1 "Puddler" ["Water"]] [unit 11 "Mossback" ["Leaf","Leaf"] 0 true] [] seed) [hit 1 "Puddler" 0 (.body 11)]).any fun d => can d (hit 11 "Mossback" 0)
#guard let n := naps.count true; 75 < n && n < 125
-- A numb unit misses exactly one turn.
#guard ok (board [] [unit 1 "Zapper" ["Fire"]] [unit 11 "Mossback" ["Leaf","Leaf"] 0 true]) [hit 1 "Zapper" 0 (.body 11)] fun d => !can d (hit 11 "Mossback" 0) && ok d [.pass,.pass] fun d => can d (hit 11 "Mossback" 0)
-- In a daze about half of the strikes hurt the unit itself, and the turn ends anyway.
def falls : List (Nat × Nat) := (List.range 200).map fun seed => (go (board [] [unit 1 "Zapper" ["Fire"]] [unit 11 "Mossback" ["Leaf","Leaf"] 0 true] ["Fire","Fire","Fire"] seed) [hit 1 "Zapper" 1 (.body 11),hit 11 "Mossback" 0]).elim (0,0) fun d => (health d 1,health d 11)
#guard falls.all (fun x => x == (3,8) || x == (6,5)) && 75 < falls.count (6,5) && falls.count (6,5) < 125
#guard ok (board ["Remedy"] [{unit 1 "Emberling" with ails := [.burn,.daze]}] [foe]) [cast "Remedy" (.body 1)] fun d => (d.body? 1).any (·.2.ails == [])
-- A new ail of the same kind takes the place of the old one, and poison stays beside it.
#guard ((unit 1 "Zapper").sicken .sleep |>.sicken .poison |>.sicken .numb).ails == [.numb,.poison]
-- Coins: zero, one or two heads.
def coins : List Nat := (List.range 300).map fun seed => (go (board [] [unit 1 "Thornkit" ["Leaf","Leaf"]] [unit 11 "Mossback"] [] seed) [hit 1 "Thornkit" 1]).elim 9 fun d => 8-health d 11
#guard coins.all [0,2,4].contains && 45 < coins.count 0 && coins.count 0 < 105 && 110 < coins.count 2 && coins.count 2 < 190

/-! ## Prizes and the end -/

-- Two prizes for a large unit, and its player names a new front unit before the next turn.
#guard ok (board [] [unit 1 "Pyrelord" ["Fire","Fire","Fire","Fire"]] [{unit 11 "Bulwark" with health := 10},foe |> ({· with id := 12}),foe |> ({· with id := 13})]) [hit 1 "Pyrelord" 0] fun d =>
  d.a.prizes.length = 4 && d.a.hand.length = 2 && d.turnOf = 1 && legal m d == [.aim (.body 12),.aim (.body 13)] && ok d [.aim (.body 13)] fun d => d.b.front = 13 && d.turn = 4
-- The last unit, and the last prize. Poison that takes both at once leaves no winner.
#guard ok (board [] [unit 1 "Emberling" ["Fire"]] [unit 11 "Thornkit" [] 4]) [hit 1 "Emberling" 0] fun d => d.result == some (.won false)
#guard let d := board [] [unit 1 "Emberling" ["Fire"]] [unit 11 "Thornkit" [] 4,foe |> ({· with id := 12})]; ok {d with a := {d.a with prizes := [0]}} [hit 1 "Emberling" 0] fun d => d.result == some (.won false)
#guard ok (board [] [{unit 1 "Emberling" [] 5 with ails := [.poison]}] [{unit 11 "Emberling" [] 5 with ails := [.poison]}]) [.pass] fun d => d.result == some .tie
#guard ok (board ["Snuff"] [unit 1 "Emberling"] [unit 11 "Mossback" ["Leaf","Leaf"] 0 true]) [cast "Snuff" (.body 11)] fun d => (d.body? 11).any (·.2.below.length = 1) && d.b.grave.length = 1
#guard ok (board [] [unit 1 "Mossback",unit 2 "Emberling" [] 5] [foe]) [hit 1 "Mossback" 1 (.body 2)] fun d => health d 2 = 3 && !can d (hit 1 "Mossback" 1 (.body 2))

/-! ## The start and whole duels -/

def blaze : Deck := {name := "Blaze",cards := m.list [("Fire",18),("Emberling",4),("Ashback",4),("Pyrelord",3),("Zapper",4),("Tonic",4),("Swap",3),("Seek",4),("Mentor",4),("Rival",3),("Charm",4),("Crater",2),("Twin",3)]}
def flood : Deck := {name := "Flood",cards := m.list [("Water",15),("Leaf",9),("Puddler",4),("Bulwark",4),("Thornkit",4),("Mossback",4),("Tonic",4),("Remedy",2),("Swap",2),("Seek",4),("Mentor",4),("Snuff",2),("Meadow",2)]}
def poor : Deck := {name := "Poor",cards := m.list [("Fire",54),("Emberling",4),("Mentor",2)]}
-- Each player lays units, the first one in front. A player without a unit draws again, and the other one gets a card for it.
#guard (List.range 20).all fun seed => let d := start m blaze poor (fun _ => true) (fun _ => true) (Dice.ofSeed seed)
  d.opening == [0,1] && d.a.prizes.length = 6 && 7 ≤ d.b.hand.length && 7 ≤ d.a.hand.length && (d.a.hand.length = 7 || d.b.hand.length = 7) && !(basics m d.b.hand).isEmpty && !(legal m d).contains .pass &&
    let d := step m d ((legal m d).headD .pass); d.a.field.length = 1 && d.a.front = 1 && (legal m d).contains .pass && ok d [.pass] fun d => d.turnOf = 1 && let d := step m (step m d ((legal m d).headD .pass)) .pass; d.turn = 1 && d.opening == [] && d.active = 0
#guard (List.range 20).any fun seed => 7 < (start m blaze poor (fun _ => true) (fun _ => true) (Dice.ofSeed seed)).a.hand.length
def wild (seed : Nat) : Bool := Id.run do
  let mut d := start m blaze flood (fun _ => true) (fun _ => true) (Dice.ofSeed seed)
  let mut dice := Dice.ofSeed (seed+1000)
  let count (p : Seat) : Nat := p.deck.length+p.hand.length+p.field.length+p.covers.length+p.grave.length+p.prizes.length+(p.field.map (·.below.length)).sum
  let mut good := count d.a = 60 && count d.b = 60
  for _ in List.range 4000 do
    if d.over then break
    let l := legal m d
    let (i,x) := dice.roll l.length
    dice := x
    d := step m d (l.getD i .pass)
    good := good && !d.endless && count d.a = 60 && count d.b = 60 && (d.over || !d.opening.isEmpty || d.choosing || ((d.front? false).isSome && (d.front? true).isSome)) && [d.a,d.b].all fun p => p.field.length ≤ 6 && p.field.all fun b => b.ails.isEmpty || b.id = p.front
  return good && d.over
#guard (sweep 60 wild).all id
-- In a common turn, a strike ends the part of one partner. The other one can still strike, and then the turn of the team is over.
#guard let r := {m with players := 4,teams := [1,1,2,2],joint := true}
  let d := board [] [unit 1 "Emberling" ["Fire"]] [unit 11 "Emberling" ["Fire"]]
  let rest (s : Nat) : Seat := {d.b with team := 2,field := [unit (10*s+1) "Mossback"],front := 10*s+1}
  let d := {d with a := {d.a with team := 1},b := {d.b with team := 1},more := [rest 2,rest 3],joint := true}
  let one := step r d (hit 1 "Emberling" 0)
  let two := step r one (hit 11 "Emberling" 0)
  r.issues == [] && one.active = 1 && one.turn = d.turn && health one 21 = 7 && !(legal r one).contains (.yield 0) && two.active = 2 && health two 21 = 6
/-- The same rules with four players, and with two teams of two: no state has a fault, and each duel ends. -/
def many (seed : Nat) : Bool := Id.run do
  let k : Rules := {m with players := 4,turns := 400,teams := if seed % 2 = 0 then [] else [1,2,1,2],joint := seed % 4 = 1}
  let mut d := startTable k ([blaze,flood,blaze,flood].map (·,fun _ => true)) (Dice.ofSeed seed)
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
def games : List (CardDuel × List Move) := sweep 12 fun k => let x : Entry := ⟨blaze,{beam := 2}⟩; let y : Entry := ⟨flood,{beam := 2}⟩; if k % 2 = 0 then playMoves m x y (Dice.ofSeed k) else playMoves m y x (Dice.ofSeed k)
#guard games.all fun (d,l) => d.over && !d.endless && 2 < l.countP fun | .use .field .. => true | _ => false
-- Computer players grow units and take prizes.
#guard 6 < games.countP fun (d,_) => d.a.prizes.length < 6 && d.b.prizes.length < 6
#guard games.any fun (_,l) => l.any fun | .play k (.body _) _ => k = c "Pyrelord" | _ => false

/-- A computer player against moves by chance. -/
def beats (deck other : Deck) (seat : Side) (seed : Nat) : Bool := Id.run do
  let mut d := start m (if seat = 1 then other else deck) (if seat = 1 then deck else other) (fun _ => true) (fun _ => true) (Dice.ofSeed seed)
  let mut dice := Dice.ofSeed (seed+1000)
  for _ in List.range 2000 do
    if d.over then break
    let l := legal m d
    if d.turnOf = seat then
      let x := if d.window.isSome || seat != d.active || !d.opening.isEmpty || d.choosing then reply m {} d else ((plans m {beam := 2} d).headD (0,[])).2.headD .pass
      d := step m d (if l.contains x then x else l.headD .pass)
    else
      let (i,x) := dice.roll l.length
      dice := x
      d := step m d (l.getD i .pass)
  return d.result == some (.won seat)
-- It puts its colors below units and does not draw its deck away.
#guard 17 < (sweep 20 fun k => beats (if k/2 % 2 = 0 then blaze else flood) (if k/2 % 2 = 0 then flood else blaze) ⟨k % 2⟩ k).count true

/-! ## Texts and faults -/

#guard m.unclear == [] && cards.all fun x => (x.text m).all fun t => (t.splitOn "  ").length == 1
def w : Words := {facts := [((0,0),"plain"),((0,1),"fire"),((0,2),"water"),((0,3),"leaf")]}
#guard cards[c "Emberling"]!.text m w == ["Strikes of water: times 2.","Retreat: 1.","Strike: With 1 of any color below this. 1 strike damage to the enemy front unit.","Strike: With 1 fire + 1 of any color below this. 3 strike damage to the enemy front unit."]
#guard cards[c "Ashback"]!.text m w |>.contains "Put this onto Emberling."
def faults (x : Card) (k : Rules := m) : List String := ({k with cards := #[x]} : Rules).issues
#guard faults (mon "a" 0 5 0 [strike [(0,1)] [.smite 1]]) == [] && faults (mon "a" 0 5 0 [strike [(0,1)] [.smite 1]]) {m with lead := false,prizes := 0} != [] && faults (mon "a" 0 5 0 [{strike [] [.smite 1] with source := .hand}]) != []
#guard faults (mon "a" 0 5 0 [] 0 (some 9)) != [] && faults (mon "a" 0 5 0 [strike [] [.toss 1 7]]) != [] && ({m with clash := true} : Rules).issues != [] && ({m with lead := false} : Rules).issues != []
end GamelibTest.CardDuelFront
