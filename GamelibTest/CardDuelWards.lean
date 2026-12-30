import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Pilot
import Gamelib.Simulation.CardDuel.Text

/-! Limits that depend on a cause: a unit that only some fights or some effects cannot destroy, places that nobody can use, cards that cannot lie face down, recipes with different parts, answers to an
effect that cancels, an effect that does something else, units that do not feel one kind of card, a play at once, answers from the hand, damage for both players, a card that waits for the vault, and a draw that a player gives up for another card. Each kind has a case that works and a case that must not work. -/
namespace GamelibTest.CardDuelWards
open Gamelib Gamelib.CardDuel Lab

def level := 1
def text (does : List Effect) (aim : Aim := .none) : Ability := {moment := .play,source := .hand,aim,does}
def unit (name : String) (attack : Nat) (auras : List Aura := []) (abilities : List Ability := []) : Card := {name,kind := .unit,attack,defense := 5,facts := [(level,4)],auras,abilities,worth := attack}
def spell (name : String) (abilities : List Ability) : Card := {name,kind := .spell,abilities}
def trap (name : String) (l : List Ability) : Card := {name,kind := .trap,abilities := l.map ({· with source := .set})}
def answer (to : Event) (does : List Effect) (aim : Aim := .event) : Ability := {moment := .answer [to],source := .set,aim,does}
def cards : Array Card := #[
  unit "Pawn" 10,unit "Ox" 20,unit "Giant" 30,
  -- Weak units cannot defeat it, effects of the enemy cannot destroy it, and traps cannot destroy its friends.
  unit "Saint" 8 [{keeps := [{fight := true,filter := {weak := some 20}}]}],unit "Idol" 8 [{keeps := [{whose := .foe}]}],unit "Banner" 5 [{reach := .others,keeps := [{filter := {kind := some .trap}}]}],
  spell "Smash" [text [.destroy] (.unit .both)],spell "Storm" [text [.destroyAll .both]],spell "Bolt" [text [.hurt 50] (.unit .both)],trap "Pit" [answer .strike [.destroy]],
  -- Places and face-down cards.
  spell "Fence" [text [.lock .foe (.fewer true 2) .next]],spell "Lock" [text [.lock .foe (.fewer false 1) .next]],unit "Warden" 5 [{whose := .both,bans := [.set .trap,.set .unit]}],
  spell "Ready" [text [.plant] (.card .deck {kind := some .trap})],
  -- Recipes.
  {unit "Trio" 40 with vault := true,recipes := [{parts := [{least := 3,most := 3}],apart := true}]},{unit "Mass" 40 with vault := true,recipes := [{parts := [{least := 3,most := 3}]}]},
  -- Answers.
  spell "Study" [text [.draw 2]],trap "Veto" [answer .link [.quiet]],trap "Counter Veto" [{answer (.linkDoes [.deny]) [.quiet] with speed := some 2}],
  trap "Dark Deal" [answer (.linkOf .spell) [.twist 1],{moment := .follow,does := [.burn 7]}],
  -- A card from the grave in place of the draw.
  unit "Ember" 6 [] [{moment := .when .dusk false .foe,source := .grave,may := true,once := true,does := [.lock .own .turnDraw .next,.next 1]},{moment := .follow,source := .grave,aim := .card .grave {only := some 21},does := [.take]}],
  unit "Skull" 1,
  -- Spells of any player do nothing to it, and neither does a spell that stays on the table.
  unit "Sky" 8 [{keeps := [{all := true,filter := {kind := some .spell}}]}],{spell "Anthem" [] with stay := .stands,auras := [{source := .stand,reach := .all,whose := .both,attack := 5}]},
  spell "Boost" [text [.lend 9] (.unit .both)],spell "Send Back" [text [.bounce] (.unit .both)],trap "Snare" [answer .strike [.lend (-6)]],
  -- A play at once, and a unit that is a part of one recipe only.
  unit "Herald" 5 [] [{moment := .act,source := .field,aim := .card .hand {kind := some .unit},does := [.enlist],once := true}],{unit "Duke" 25 with pays := [.use .field 1]},{unit "Mite" 1 with joins := some {only := some 14}},
  -- Traps from the hand, damage for both players, and a card that waits for the vault.
  {unit "Marshal" 5 [{whose := .own,filter := {kind := some .trap},opens := true}] with facts := []},{unit "Mirror" 6 with traits := {mirror := true}},
  {spell "Ledger" [{moment := .when .stored false .own,source := .stand,does := [.heal 3]}] with stay := .stands},{trap "Chapel" [answer .strike [.heal 4] .none] with stay := .stands}]
def m : Rules := {cards,life := 80,mana := 0,summons := 1,slots := 3,covers := 3,chain := true,clash := true,wall := true,poses := true,watch := true,choose := true,mulligan := false,both := true}
#guard m.issues == []
def c (name : String) : Nat := cards.toList.findIdx (·.name == name)
#guard c "Skull" == 21
def board (hand mine theirs : List String) (down : List String := []) (own : List String := []) (deck : List String := ["Pawn","Pawn","Pawn"]) : CardDuel :=
  let lay (first : Nat) (l : List String) : List Cover := l.zipIdx.map fun (x,i) => {id := first+i,card := c x,turn := 2}
  ({turn := 5,fresh := 60,dice := Dice.ofSeed 1,stage := .main,a := {life := 80,summons := 1,hand := hand.map c,deck := deck.map c,field := (m.line 1 (mine.map c)).map ({· with ready := true}),covers := lay 41 own,vault := [c "Trio",c "Mass"]},
    b := {life := 80,deck := deck.map c,field := m.line 11 (theirs.map c),covers := lay 31 down}} : CardDuel).refresh m
def can (d : CardDuel) (x : Move) : Bool := (legal m d).contains x
/-- Do these moves, and pass whenever a player can answer. -/
def go (d : CardDuel) (l : List Move) : Option CardDuel :=
  let rest (d : CardDuel) : CardDuel := (List.range 12).foldl (fun d _ => if d.window.isSome then step m d .pass else d) d
  l.foldlM (fun d x => if can d x then some (rest (step m d x)) else none) d
def ok (d : CardDuel) (l : List Move) (p : CardDuel → Bool) : Bool := (go d l).any p
def names (p : Seat) : List String := p.field.map fun b => m.nameOf b.card
def cast (name : String) (t : Target := .none) : Move := .play (c name) t

/-! ## Causes -/

-- An attacker with 20 does not defeat it, and one with 30 does. The damage to the player stays.
#guard ok (board [] ["Ox"] ["Saint"]) [.attack 1 (some 11)] fun d => names d.b == ["Saint"] && d.b.life = 68
#guard ok (board [] ["Giant"] ["Saint"]) [.attack 1 (some 11)] fun d => names d.b == []
#guard ok (board [] ["Saint"] ["Ox"]) [.attack 1 (some 11)] fun d => names d.a == ["Saint"]
#guard ok (board ["Smash","Storm","Bolt"] [] ["Saint"]) [cast "Smash" (.body 11)] fun d => names d.b == []
-- An effect of the enemy fails, and one of the owner works. Fights defeat it.
#guard ["Smash","Bolt"].all fun x => ok (board [x] ["Idol"] ["Idol"]) [cast x (.body 11)] (fun d => names d.b == ["Idol"]) && ok (board [x] ["Idol"] ["Idol"]) [cast x (.body 1)] fun d => names d.a == []
#guard ok (board ["Storm"] ["Idol"] ["Idol","Pawn"]) [cast "Storm"] fun d => names d.a == [] && names d.b == ["Idol"]
#guard ok (board [] ["Ox"] ["Idol"]) [.attack 1 (some 11)] fun d => names d.b == []
-- Only traps, only the friends, and only while the banner stands.
def pit (mine : List String) : Option CardDuel := do
  let d := step m (board [] mine [] ["Pit"]) (.attack 1 none)
  let x ← (legal m d).find? (· != .pass)
  pure (step m (step m d x) .pass)
#guard (pit ["Ox"]).any (fun d => names d.a == []) && (pit ["Ox","Banner"]).any (fun d => names d.a == ["Ox","Banner"]) && (pit ["Banner","Ox"]).any fun d => names d.a == ["Ox"]
#guard ok (board ["Smash"] ["Banner","Ox"] []) [cast "Smash" (.body 2)] fun d => names d.a == ["Banner"]

-- Not only a safe unit: no change of its numbers and no way home, also by its own player. Traps still work, and other units feel all of it.
def force (p : Seat) : List Nat := p.field.map (·.force)
#guard ok (board ["Boost"] ["Sky","Ox"] []) [cast "Boost" (.body 1)] (fun d => force d.a == [8,20]) && ok (board ["Boost"] ["Sky","Ox"] []) [cast "Boost" (.body 2)] fun d => force d.a == [8,29]
#guard ["Send Back","Smash","Bolt"].all fun x => ok (board [x] [] ["Sky","Idol"]) [cast x (.body 11)] fun d => names d.b == ["Sky","Idol"]
#guard ok (board ["Send Back"] [] ["Sky","Idol"]) [cast "Send Back" (.body 12)] fun d => names d.b == ["Sky"]
#guard ok (board ["Anthem"] ["Sky","Ox"] ["Pawn"]) [cast "Anthem"] fun d => force d.a == [8,25] && force d.b == [15]
#guard let d := step m (board [] ["Sky"] [] ["Snare"]) (.attack 1 none); ((legal m d).find? (· != .pass)).any fun x => (step m (step m d x) .pass).b.life = 78

/-! ## Answers from the hand, shared damage and the vault -/

/-- The second player attacks with an ox. The first one answers with this card from the hand. -/
def ambush (hand mine : List String) (x : String) (r : Rules := m) : Option CardDuel := do
  let d := step r {board hand mine ["Ox"] with active := true,a := {(board hand mine []).a with hand := hand.map c}} (.attack 11 none)
  let y ← (legal r d).find? fun | .use .hand _ n _ _ _ => n = c x | _ => false
  pure ((List.range 6).foldl (fun d _ => if d.window.isSome then step r d .pass else d) (step r d y))
def open_ (r : Rules) : Rules := {r with wall := false}
#guard (ambush ["Pit"] ["Marshal"] "Pit" (open_ m)).any fun d => d.b.field == [] && d.a.hand == [] && d.a.grave == [c "Pit"] && d.a.life = 80
#guard (ambush ["Pit"] ["Pawn"] "Pit" (open_ m)).isNone && (ambush ["Smash"] ["Marshal"] "Smash" (open_ m)).isNone
-- A trap that stays goes to the table, also in rules that keep each card there until the chain ends.
#guard [open_ m,{open_ m with linger := true}].all fun r => (ambush ["Chapel"] ["Marshal"] "Chapel" r).any fun d => d.a.hand == [] && d.a.covers.map (·.card) == [c "Chapel"] && d.a.life = 64
#guard (ambush ["Pit"] ["Marshal"] "Pit" {open_ m with linger := true}).any fun d => d.b.field == [] && d.a.hand == [] && d.a.covers == [] && d.a.grave == [c "Pit"]
-- Only the player who loses the fight sends the damage back.
#guard ok (board [] ["Ox"] ["Mirror"]) [.attack 1 (some 11)] fun d => (d.a.life,d.b.life) == (66,66)
#guard ok (board [] ["Ox"] ["Pawn"]) [.attack 1 (some 11)] (fun d => (d.a.life,d.b.life) == (80,70)) && ok (board [] ["Mirror"] ["Skull"]) [.attack 1 (some 11)] fun d => (d.a.life,d.b.life) == (80,75)
-- A vault card goes home. A card of the deck does not count.
def ledger (x : String) : CardDuel := let d := board ["Send Back"] [x] []; {d with a := {d.a with covers := [{id := 41,card := c "Ledger",turn := 2,up := true}]}}
#guard ok (ledger "Mass") [cast "Send Back" (.body 1)] (fun d => d.a.life = 83 && d.a.vault.count (c "Mass") = 2) && ok (ledger "Ox") [cast "Send Back" (.body 1)] fun d => d.a.life = 80

/-! ## Places and face-down cards -/

def after (name : String) (hand : List String) (field covers : List String := []) : Option CardDuel := (go (board [name] [] field covers) [cast name,.pass]).map fun d => {d with b := {d.b with hand := hand.map c}}
#guard (after "Fence" ["Pawn"] []).any (can · (cast "Pawn")) && (after "Fence" ["Pawn"] ["Ox"]).any (!can · (cast "Pawn")) && (after "Fence" ["Pawn"] ["Ox"]).any fun d => names d.b == ["Ox"]
#guard (after "Study" ["Pawn"] ["Ox"]).any (can · (cast "Pawn"))
#guard (after "Lock" ["Pit"] [] ["Pit"]).any (can · (.cover (c "Pit"))) && (after "Lock" ["Pit"] [] ["Pit","Pit"]).any (!can · (.cover (c "Pit")))
#guard let d := board ["Pit","Pawn","Smash"] ["Warden"] []; !can d (.cover (c "Pit")) && !can d (.cover (c "Pawn")) && can d (.cover (c "Smash")) && can d (cast "Pawn") && can (board ["Pit","Pawn"] ["Ox"] []) (.cover (c "Pit"))
#guard let deck := ["Pit","Pawn"]; ok (board ["Ready"] [] [] [] [] deck) [cast "Ready" (.card (c "Pit"))] (fun d => d.a.covers.length = 1) && ok (board ["Ready"] ["Warden"] [] [] [] deck) [cast "Ready" (.card (c "Pit"))] fun d => d.a.covers == []

/-! ## Recipes and answers -/

def makes (name : String) (mine : List String) : Bool := (legal m (board [] mine [])).any fun | .build n _ _ => n = c name | _ => false
#guard makes "Trio" ["Pawn","Ox","Giant"] && !makes "Trio" ["Pawn","Ox","Pawn"] && makes "Mass" ["Pawn","Ox","Pawn"]
-- `Mite` is a part of `Trio` only. Its number stands in the table.
#guard c "Trio" == 14 && makes "Trio" ["Pawn","Ox","Mite"] && !makes "Mass" ["Pawn","Ox","Mite"] && makes "Mass" ["Pawn","Ox","Ox"]
-- A play at once needs its cost and a place, and it leaves the normal summon of the turn.
def heralds (hand mine : List String) (x : String) : Option CardDuel := do
  let d := board hand mine []
  let y ← (legal m d).find? fun | .use .field 1 _ _ t _ => t == .card (c x) | _ => false
  let d ← go d [y]
  pure (if d.choosing then step m d (.put 0 .attack) else d)
#guard (heralds ["Ox","Pawn"] ["Herald"] "Ox").any fun d => names d.a == ["Herald","Ox"] && d.a.summons = 1 && d.a.brought == [] && can d (cast "Pawn")
#guard (heralds ["Duke"] ["Herald","Pawn","Ox"] "Duke").any fun d => names d.a == ["Pawn","Ox","Duke"] && d.a.grave == [c "Herald"]
#guard (heralds ["Pawn"] ["Herald","Ox","Ox"] "Pawn").all fun d => names d.a == ["Herald","Ox","Ox"] && d.a.hand == [c "Pawn"]
/-- One player plays Study, and then each named cover answers in turn. -/
def chain (theirs own : List String) (l : List Nat) : Option CardDuel := do
  let mut d := step m (board ["Study"] [] [] theirs own) (cast "Study")
  for id in l do
    if !(legal m d).any (fun | .use _ x _ _ _ _ => x = id | _ => false) then d := step m d .pass
    let x ← (legal m d).find? fun | .use _ x _ _ _ _ => x = id | _ => false
    d := step m d x
  pure ((List.range 8).foldl (fun d _ => if d.window.isSome then step m d .pass else d) d)
#guard (chain ["Veto"] [] []).any (·.a.hand.length = 2) && (chain ["Veto"] [] [31]).any (·.a.hand.length = 0) && (chain ["Veto"] ["Counter Veto"] [31,41]).any (·.a.hand.length = 2)
-- The draw itself cancels nothing.
#guard (chain [] ["Counter Veto"] [41]).isNone
-- The spell now does something else, still for the player who played it.
#guard (chain ["Dark Deal"] [] [31]).any fun d => d.a.hand == [] && d.a.life = 80 && d.b.life = 73

/-! ## Another card in place of the draw -/

/-- The end of the turn of the other player, with the choice of the second one. -/
def dawns (grave : List String) (yes : Bool) : CardDuel := Id.run do
  let d := board [] [] []
  let mut d := step m {d with b := {d.b with grave := grave.map c}} .pass
  for _ in List.range 12 do
    if d.active = 1 then return d
    d := step m d (if yes then ((legal m d).find? (· != .pass)).getD .pass else .pass)
  return d
#guard let d := dawns ["Ember","Skull"] true; d.active = 1 && d.b.hand == [c "Skull"] && d.b.deck.length = 3
#guard let d := dawns ["Ember","Skull"] false; d.active = 1 && d.b.hand == [c "Pawn"] && d.b.deck.length = 2

/-! ## Whole duels, texts and faults -/

def deck : Deck := {name := "All",cards := ((List.range cards.size).filter fun k => !(cards.getD k default).vault).flatMap (List.replicate 2),vault := [c "Trio",c "Mass"]}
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
    good := good && (faults m d).isEmpty && !d.endless && [d.a,d.b].all fun p => p.field.length ≤ 3 && p.covers.length ≤ 4
  return good && d.over
#guard (sweep 200 wild).all id
def games : List (CardDuel × List Move) := sweep 16 fun k => playMoves m ⟨deck,{beam := 3}⟩ ⟨deck,{beam := 3}⟩ (Dice.ofSeed k)
#guard games.all fun (d,_) => d.over && !d.endless
#guard m.unclear == []
#guard cards[c "Idol"]!.text m == ["Always: This: safe from enemy effects."] && cards[c "Dark Deal"]!.text m != []
#guard (({m with cards := #[trap "a" [answer .link [.twist 4]]]} : Rules).issues) == ["'a' changes an effect into an ability that it does not have"]
#guard cards[c "Marshal"]!.text m == ["Always: You can answer with a trap from the hand."]
#guard cards[c "Mite"]!.text m == ["This can be a part only for a Trio."]
#guard cards[c "Sky"]!.text m == ["Always: This: feels no effects of a spell."]
#guard (({m with cards := #[spell "b" [text [.enlist] (.card .grave)]]} : Rules).issues) == ["'b' plays a unit, but it does not aim at the own hand"]
#guard ["Idol","Herald","Trio","Dark Deal"].all m.uncharted.contains

end GamelibTest.CardDuelWards
