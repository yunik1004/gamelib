import Gamelib.Simulation.PartyBattle
import Gamelib.Verification.Balance.Stored

/-! Nine different rule sets for `PartyBattle`, the boundaries of the engine and a failing input for each check of the content. -/

namespace GamelibTest.PartyBattle
open Gamelib Gamelib.Lab Gamelib.PartyBattle

def dice : Dice := .ofSeed 5
/-- Attack against defense: values 0 and 1. -/
def ratio (h : Blow) : Int := h.ratio 0 1
/-- A battle of kinds at level one, the first list on the first side. -/
def set (r : Rules) (a b : List String) (slots : Nat := 4) (bag : List (String × Nat) := []) : Battle :=
  r.start ((a.map fun n => r.make n 1 0) ++ b.map fun n => r.make n 1 1) dice #[{slots,bag := r.items bag},{slots}]
/-- One turn of a unit with an order, outside of the queue. -/
def now (r : Rules) (b : Battle) (i : Nat) (o : Order) : Battle := r.turn (fun _ => default) b {unit := i,order := some o}
def use (r : Rules) (name : String) (t : Nat) (boost : Nat := 0) : Order := .use ((r.skillOf name).getD 1000) t boost
def rate (r : Rules) (hero foe : Brain) (start : Dice → Battle) (n : Nat := 40) : Nat := won (r.many (versus hero foe) start n)

/-- Nobody does anything. -/
def still : Brains := fun _ => {order := fun _ _ _ => .pass}

/-! ## 1. A duel of creatures with a bench: orders at the same time, elements, stages, weather, a shield, a leap and a forced change -/

namespace Duel
def wheel (e : String) (u : Fighter) : Int := u.kinds.foldl (init := 100) fun p k => match e,k with
  | "moss","brine" | "brine","coal" | "coal","moss" => p*2 | "moss","coal" | "brine","moss" | "coal","brine" => p/2 | "dust","bird" => 0 | _,_ => p
def asleep : State := {name := "asleep",group := "ailment",replaces := false,skips := 100,when := .closes,sticky := true,carries := true}
def scorched : State := {name := "scorched",group := "ailment",replaces := false,pulse := -12,values := [(0,-50)],sticky := true,carries := true}
def blight : State := {name := "blight",group := "ailment",replaces := false,pulse := -6,most := 15,grows := true}
def seeded : State := {name := "seeded",pulse := -12,feeds := true}
def shell : State := {name := "shell",wards := true,when := .round}
def aloft : State := {name := "aloft",hides := true,far := true}
def haze : State := {name := "haze",with_ := [("brine",50),("coal",150)]}
def burrs : State := {name := "burrs",enter := -12,spares := ["bird"]}
def veil : State := {name := "veil",immune := ["ailment"]}
/-- The hit comes at the end of the second round after this one. -/
def omen (b : Battle) (i j : Nat) : Battle := let s := (b.unit j).side; if (b.side s).states.any (·.state.name == "omen") then b else
  b.editAt ({state := {name := "omen",lastFlat := -20},left := some 3,by_ := i} :: ·) (.side s)
def nap : State := {asleep with name := "nap"}
def rules : Rules := {
  values := #["attack","guard","swift"],speed := 2,tempo := .together,swaps := true,luck := (85,100),limit := 100,factor := wheel,shown := {factors := true}
  -- The own element is worth one half more.
  amount := fun h => ratio h*(if (h.battle.unit h.user).kinds.contains h.skill.element then 150 else 100)/100
  sure := fun h => if h.skill.name == "Shell" then 100/2^(if (h.battle.unit h.user).last == some 7 then (h.battle.unit h.user).streak else 0) else h.skill.sure
  refuses := fun u s => s.name == "scorched" && u.kinds.contains "coal"
  skills := #[
    {name := "Bump",effects := [Act.harm 30]},
    {name := "Sprig",element := "moss",effects := [Act.harm 30]},
    {name := "Spout",element := "brine",effects := [Act.harm 30]},
    {name := "Cinder",element := "coal",effects := [Act.harm 26,{act := .give scorched 0,chance := 20}]},
    {name := "Lull",element := "moss",sure := 75,effects := [Act.give asleep 1 2]},
    {name := "Rush",priority := 1,effects := [Act.harm 16]},
    {name := "Sharpen",aim := .self,effects := [Act.stage 0 2]},
    {name := "Shell",aim := .self,priority := 4,effects := [Act.give shell 1]},
    {name := "Swoop",element := "bird",windup := 1,shelter := some aloft,effects := [Act.harm 45]},
    {name := "Bellow",priority := -6,effects := [Act.expel]},
    {name := "Haze",aim := .self,effects := [{act := .give haze 5,on := .field}]},
    {name := "Scatter Burrs",aim := .self,effects := [{act := .give burrs 0,on := .theirs}]},
    {name := "Veil",aim := .self,effects := [{act := .give veil 5,on := .ours}]},
    {name := "Omen",effects := [Act.run omen]},
    {name := "Blight",effects := [Act.give blight 0]},
    {name := "Sow",effects := [Act.give seeded 0]},
    {name := "Dust Up",element := "dust",effects := [Act.harm 30]},
    {name := "Deep Nap",aim := .self,effects := [Act.cure,Act.part 100,Act.give nap 2]}]
  kinds := #[
    {name := "Fernling",kinds := ["moss"],health := 100,healthGain := 300,values := #[50,50,45],gains := #[150,150,120],skills := [(1,"Bump"),(1,"Sprig"),(1,"Lull"),(5,"Sow")]},
    {name := "Coalpup",kinds := ["coal"],health := 90,values := #[55,42,60],skills := [(1,"Bump"),(1,"Cinder"),(1,"Rush"),(1,"Haze")]},
    {name := "Brinecap",kinds := ["brine"],health := 105,values := #[48,55,40],skills := [(1,"Bump"),(1,"Spout"),(1,"Shell"),(1,"Bellow")]},
    {name := "Gullet",kinds := ["bird"],health := 90,values := #[52,45,65],skills := [(1,"Bump"),(1,"Swoop"),(1,"Sharpen"),(1,"Dust Up")]},
    {name := "Oddbod",health := 100,values := #[50,50,50],skills := [(1,"Bump"),(1,"Omen"),(1,"Blight"),(1,"Veil"),(1,"Scatter Burrs"),(1,"Deep Nap")]}]}
#guard rules.issues ["omen"] == []
def start (d : Dice) : Battle := rules.start ((["Fernling","Coalpup","Brinecap"].map fun n => rules.make n 1 0) ++ ["Gullet","Brinecap","Fernling"].map fun n => rules.make n 1 1) d #[{slots := 1},{slots := 1}]
def one (a b : String) : Battle := set rules [a] [b] 1
#guard ((start dice).active,(start dice).bench 0,(start dice).bench 1) == ([0,3],[1,2],[4,5])
-- Elements, own element, stages and an element without effect.
#guard rules.expect (one "Fernling" "Brinecap") 0 1 (rules.skill 1) == 27*150/100*2*185/200
#guard let b := now rules (one "Gullet" "Gullet") 0 (use rules "Dust Up" 1); (b.unit 1).health == 90 && b.deed.nulled == 1
#guard let b := now rules (one "Gullet" "Coalpup") 0 (use rules "Sharpen" 0); rules.value b 0 0 == 104 && (b.unit 0).stages == #[2,0,0]
-- The shield stops the blow, and a second shield in a row has half the chance.
#guard let b := now rules (one "Brinecap" "Coalpup") 0 (use rules "Shell" 0); (now rules b 1 (use rules "Cinder" 0)).deed.nulled == 1 && rules.chance b 0 0 (rules.skill 7) == 50
-- Nothing reaches a creature in the air. It comes down in the next turn.
#guard let b := now rules (one "Gullet" "Coalpup") 0 (use rules "Swoop" 1); rules.targets b 1 (rules.skill 0) == [] && b.deed.damage == 0 &&
  (let c := now rules b 0 .pass; 0 < c.deed.damage && (c.unit 0).states.isEmpty && rules.targets c 1 (rules.skill 0) == [0])
-- One ailment keeps out the others, coal does not burn, and the veil of the side keeps out all.
#guard let b := rules.give (one "Oddbod" "Coalpup") (.unit 0) scorched 0 1; ((rules.give b (.unit 0) asleep 2 1).unit 0).states.length == 1 && rules.bounces b 1 scorched
#guard let b := now rules (one "Oddbod" "Coalpup") 0 (use rules "Veil" 0); rules.bounces b 0 blight && !rules.bounces b 1 blight
-- The burn halves the attack and hurts at the end of the turn. The blight grows.
#guard let b := rules.give (one "Oddbod" "Coalpup") (.unit 0) scorched 0 1; rules.value b 0 0 == 25 && ((now rules b 0 .pass).unit 0).health == 88
#guard let b := now rules (now rules (now rules (rules.give (one "Oddbod" "Coalpup") (.unit 1) blight 0 0) 1 .pass) 1 .pass) 1 .pass; (b.unit 1).health == 90-5-10-15
-- Seeds feed the one who gave them. Burrs hurt a creature that comes, except a bird.
#guard let b := rules.give ((one "Fernling" "Coalpup").change 0 (·.lose 50)) (.unit 1) seeded 0 0; let c := now rules b 1 .pass; ((c.unit 0).health,(c.unit 1).health) == (60,80)
#guard let b := (start dice).editAt (fun _ => [{state := burrs}]) (.side 0); let c := now rules b 0 (.swap 1); (c.unit 1).health == 80 && !(c.unit 0).here && c.active == [1,3]
-- The bellow sends the enemy away. A creature by chance takes its place.
#guard let b := now rules ((start dice).change 0 fun u => {u with skills := #[9],uses := #[0],cool := #[0]}) 0 (use rules "Bellow" 3); !(b.unit 3).here && b.active.length == 2
-- The omen falls at the end of the third round. The weather ends after five.
#guard let b := {now rules (one "Oddbod" "Coalpup") 0 (use rules "Omen" 1) with begun := true}; ((rules.steps still 6 b).unit 1).health == 90 && ((rules.steps still 7 b).unit 1).health == 70
#guard let b := now rules (one "Coalpup" "Oddbod") 0 (use rules "Haze" 0); bearing b 0 1 (rules.skill 3) == 150 && b.field.map (·.left) == [some 5]
#guard let b := now rules ((one "Oddbod" "Coalpup").change 0 (·.lose 60)) 0 (use rules "Deep Nap" 0); (b.unit 0).health == 100 && (now rules b 0 (use rules "Bump" 1)).idle == #[1,0]
-- Priority comes before speed, and speed before the order of the list. A change of places comes before both.
def acts_ (b : Battle) (l : List (Nat × Order)) : List Nat := (rules.arrange b l).queue.map (·.unit)
#guard acts_ (start dice) [(0,use rules "Bump" 3),(3,use rules "Bump" 0)] == [3,0] && acts_ (one "Coalpup" "Gullet") [(1,use rules "Bump" 0),(0,use rules "Rush" 1)] == [0,1]
#guard acts_ (start dice) [(3,use rules "Bump" 0),(0,.swap 1)] == [0,3]
-- The players: better ones win more, against the same fair enemy.
/-- Both sides hold the same three creatures. -/
def even (d : Dice) : Battle := rules.start ([0,1].flatMap fun s => ["Fernling","Coalpup","Brinecap"].map fun n => rules.make n 1 s) d #[{slots := 1},{slots := 1}]
def rates : List Nat := [Brain.chance rules,Brain.novice rules,Brain.fair rules,Brain.sharp rules 6].map fun p => rate rules p (.fair rules) even
-- A better player wins more against the same enemy.
#guard match rates with | [a,b,c,d] => a < c && b < c && c < d | _ => false
end Duel

/-! ## 2. A classic party with mana, rows, items and a fallen friend -/

namespace Classic
def poison : State := {name := "poison",pulse := -5,carries := true}
def silence : State := {name := "silence",bars := ["magic"]}
def cover : State := {name := "cover",draws := true,takes := 60,good := true,when := .opens}
def bless : State := {name := "bless",values := [(0,40)],good := true}
def daze : State := {name := "daze",control := .anyone,wakes := true}
def fury : State := {name := "fury",good := true,counter := some "Strike"}
def feather : State := {name := "feather",good := true,raises := 30}
def rules : Rules := {
  values := #["might","armor","wit","pace"],speed := 3,luck := (90,110),pools := #[{name := "mana",carries := true}],limit := 40
  amount := fun h => if h.skill.tags.contains "magic" then h.power*h.mine 2/20 else max 1 (h.power*h.mine 0/10-h.theirs 1)*(if (h.battle.unit h.target).row = 1 then 50 else 100)/100
  mend := fun h => if h.skill.item then h.power else h.power*h.mine 2/20
  flee := fun _ i => if i < 4 then some 50 else none
  skills := #[
    {name := "Strike",near := true,critical := 5,effects := [Act.harm 20]},
    {name := "Arrow",effects := [Act.harm 16]},
    {name := "Cover",aim := .self,effects := [Act.give cover 1]},
    {name := "Spark",element := "fire",tags := ["magic"],costs := [(0,5)],effects := [Act.harm 24]},
    {name := "Sheet of Rain",aim := .foes,element := "water",tags := ["magic"],costs := [(0,9)],effects := [Act.harm 16]},
    {name := "Mend",aim := .friend,tags := ["magic"],costs := [(0,5)],outside := true,effects := [Act.heal 40]},
    {name := "Call Back",aim := .fallen,tags := ["magic"],costs := [(0,14)],outside := true,effects := [Act.raise 40]},
    {name := "Bless",aim := .friends,tags := ["magic"],costs := [(0,8)],effects := [Act.give bless 3]},
    {name := "Hush",sure := 80,effects := [Act.give silence 3]},
    {name := "Tonic",aim := .friend,item := true,outside := true,effects := [Act.heal 50]},
    {name := "Bite",near := true,effects := [Act.harm 16,{act := .give poison 0,chance := 30}]},
    {name := "Wail",aim := .foes,effects := [Act.give daze 2]}]
  kinds := #[
    {name := "Warden",health := 120,values := #[14,12,4,8],skills := [(1,"Strike"),(1,"Cover")],caps := #[0]},
    {name := "Ranger",health := 80,values := #[15,6,6,14],skills := [(1,"Arrow"),(1,"Hush")],caps := #[0],row := 1},
    {name := "Sage",health := 60,values := #[6,4,20,10],skills := [(1,"Strike"),(1,"Spark"),(1,"Sheet of Rain")],caps := #[50],capGains := #[400],healthGain := 500,gains := #[0,0,150,20],row := 1},
    {name := "Healer",health := 70,values := #[6,6,16,9],skills := [(1,"Strike"),(1,"Mend"),(1,"Bless"),(3,"Call Back")],caps := #[60],row := 1},
    {name := "Hound",health := 65,values := #[16,4,0,12],skills := [(1,"Bite")],resists := [("fire",150)],prize := 10},
    {name := "Shade",health := 60,values := #[14,3,0,7],skills := [(1,"Strike"),(1,"Wail")],resists := [("fire",0),("water",150)],row := 1,prize := 15
     habits := [{skill := "Wail",when := fun b i => (b.unit i).turns % 3 = 0},{skill := "Strike",weight := 2}]}]}
#guard rules.issues == []
def party : List String := ["Warden","Ranger","Sage","Healer"]
def fight (l : List String := ["Hound","Hound","Shade"]) : Battle := set rules party l 4 [("Tonic",2)]
-- A near skill reaches the front row while it stands. The cover draws single skills.
#guard rules.targets fight 0 (rules.skill 0) == [4,5] && rules.targets fight 0 (rules.skill 1) == [4,5,6]
#guard let b := fight.change 4 (·.lose 99) |>.change 5 (·.lose 99); rules.targets (rules.settle b) 0 (rules.skill 0) == [6]
#guard let b := now rules fight 0 (use rules "Cover" 0); rules.targets b 4 (rules.skill 1) == [0] && (now rules b 4 (use rules "Bite" 2)).deed.damage < (now rules fight 4 (use rules "Bite" 0)).deed.damage
-- Mana: the skill takes it, an empty pool closes it, and silence closes the tag.
#guard let b := now rules fight 2 (use rules "Spark" 4); (b.unit 2).pool 0 == 45 && b.deed.weak == 1 && 0 < b.deed.damage && b.known == [(0,"Hound","fire")]
#guard let b := fight.change 2 (·.pour 0 (-46)); !rules.allows b 2 (use rules "Spark" 4) && rules.allows b 2 (use rules "Strike" 4)
#guard !rules.allows (rules.give fight (.unit 2) silence 2 6) 2 (use rules "Spark" 4)
-- Items leave the bag, and a unit without the skill can use them.
#guard let b := now rules (fight.change 0 (·.lose 70)) 1 (.item 9 0); (b.unit 0).health == 100 && (b.side 0).bag == #[(9,1)] && !rules.allows b 1 (use rules "Tonic" 0)
-- A fallen friend stands up again, and `raises` works by itself once.
#guard let b := rules.settle ((set rules ["Sage","Sage"] ["Hound"]).change 1 (·.lose 99)); (b.unit 1).down && b.active == [0,2] && (let c := rules.apply b 0 1 6 (rules.skill 6) (.raise 40); (c.unit 1).health == 24 && !(c.unit 1).down)
#guard let b := rules.settle ((rules.give fight (.unit 1) feather 0 1).change 1 (·.lose 999)); (b.unit 1).health == 24 && (b.unit 1).states.isEmpty
-- A trait stays after a fall, and a cure leaves it alone.
#guard let b := fight.change 0 fun u => {u with states := [{state := {name := "scar"},innate := true},{state := poison}]}; ((rules.apply b 3 0 5 (rules.skill 5) .cure).unit 0).states.map (·.state.name) == ["scar"] &&
  ((rules.settle (b.change 0 (·.lose 999))).unit 0).states.map (·.state.name) == ["scar"] && (rules.refresh 0 (b.unit 0)).states.length == 2
-- A daze takes the control and ends with a hit. Fury answers a near blow, and nobody answers an answer.
#guard let b := rules.give fight (.unit 0) daze 3 6; let c := now rules b 4 (use rules "Bite" 0); (b.unit 0).has "daze" && !(c.unit 0).has "daze"
#guard let b := rules.give (rules.give fight (.unit 0) fury 3 0) (.unit 4) fury 3 4; let c := now rules b 4 (use rules "Bite" 0); (c.unit 4).health < 65 && (rules.counted c.report "Strike").uses == 1 && (rules.counted c.report "Strike" 1).uses == 0
-- Escape is open for the party only.
#guard (List.range 20).any fun k => (now rules {fight with dice := .ofSeed k} 0 .flee).result == some (.fled 0)
#guard !rules.allows fight 4 .flee
def start (d : Dice) : Battle := {(fight ["Hound","Hound","Hound","Shade","Shade","Shade","Hound"]) with dice := d,mind := .ofSeed (d.state.toNat+7)}
def rates : List Nat := [Brain.chance rules,Brain.novice rules,Brain.fair rules,Brain.sharp rules 8].map fun p => rate rules p (.script rules) start
#guard match rates with | [a,b,c,d] => a < b && a < c && 36 ≤ d | _ => false
/-- A small dungeon with levels. -/
def dungeon : Journey := {
  rules,party := party.map (·,1),bag := [("Tonic",1)],stops := [.fight [("Hound",1),("Hound",1)],.find [("Tonic",1)],.fight [("Shade",1),("Hound",1)] [(3,"Hound",1)],.rest 50 50 true,.fight [("Shade",2),("Shade",1),("Hound",1)]]
  need := fun l => 20*l,rises := 10}
#guard dungeon.issues == []
def trip : Trip := dungeon.play (.fair rules) (.script rules) dice
#guard (trip.won,trip.cleared,trip.fights.length) == (true,3,3) && trip.party.units.all (3 ≤ ·.level) && (trip.party.units.map (·.skills.size)) == [2,2,3,4] && trip.party.known.contains (0,"Shade","water")
end Classic

/-! ## 3. Sides with shared icons: a weakness costs half an action, and a miss costs two -/

namespace Icon
def rules : Rules := {
  values := #["force","skin","swift"],speed := 2,tempo := .sides,amount := ratio,passes := true,pools := #[{name := "mana"}]
  skills := #[{name := "Claw",sure := 90,effects := [Act.harm 24]},{name := "Ember",element := "fire",costs := [(0,4)],effects := [Act.harm 26]},{name := "Frost",element := "ice",costs := [(0,4)],effects := [Act.harm 26]},
    {name := "Balm",aim := .friend,costs := [(0,4)],effects := [Act.heal 40]}]
  kinds := #[{name := "Imp",health := 80,values := #[10,10,10],caps := #[40],skills := [(1,"Claw"),(1,"Ember")],resists := [("ice",150),("fire",50)]},
    {name := "Rime",health := 80,values := #[10,10,9],caps := #[40],skills := [(1,"Claw"),(1,"Frost"),(1,"Balm")],resists := [("fire",150),("ice",0)]}]}
#guard rules.issues == []
-- The price of each result, with whole and half icons.
#guard (Icons.spend ⟨3,0⟩ {hit := 1,order := .flee},Icons.spend ⟨3,0⟩ {hit := 1,weak := 1,order := .flee},Icons.spend ⟨2,1⟩ {hit := 1,order := .flee},Icons.spend ⟨0,2⟩ {weak := 1,order := .flee},Icons.spend ⟨3,0⟩ {missed := 1,order := .flee},Icons.spend ⟨2,0⟩ {}) ==
  (⟨2,0⟩,⟨2,1⟩,⟨2,0⟩,⟨0,1⟩,⟨1,0⟩,⟨1,1⟩)
def start (d : Dice) : Battle := rules.start ([0,1].flatMap fun s => ["Imp","Rime","Imp"].map fun n => rules.make n 1 s) d
def hits (name : String) : Brain := {order := fun b i _ => if rules.allows b i (use rules name (b.foes i)[1]!) then use rules name (b.foes i)[1]! else .pass}
/-- The number of turns in the first phase of the first side. Three units have three icons, and half prices give six turns. -/
def turnsOf (p : Brain) : Nat := Id.run do
  let mut b := rules.step (versus p p) (start dice)
  let mut n := 0
  for _ in [0:40] do
    if b.phase = 0 then n := b.acts
    b := rules.step (versus p p) b
    if b.phase = 1 then return n
  return n
#guard (turnsOf (hits "Ember"),turnsOf (hits "Frost"),turnsOf {order := fun _ _ _ => .pass}) == (6,4,6)
def rates : List Nat := [Brain.chance rules,Brain.novice rules,Brain.fair rules,Brain.sharp rules 6].map fun p => rate rules p (.novice rules) start
#guard match rates with | [a,b,c,d] => a < b && a < c && a < d | _ => false
-- The player who thinks ahead in six imagined battles clearly wins more than 90 of 100 battles.
#guard (⟨won (rules.many (versus (.sharp rules 6 6) (.novice rules)) start 300 8000),300⟩ : Wins).above (90/100)
end Icon

/-! ## 4. A weakness knocks down and gives another action. When all enemies lie, the party strikes together -/

namespace Down
def down : State := {name := "down",skips := 100}
/-- Everybody who stands adds its force. -/
def rules : Rules := {
  values := #["force","skin","swift"],speed := 2,onWeak := [Act.give down 1],again := fun _ d => 0 < d.fresh,chain := 4,luck := (95,105)
  amount := fun h => ratio h*(if h.skill.name == "All Out" then (h.battle.friends h.user).length else 1)
  skills := #[{name := "Cut",critical := 5,effects := [Act.harm 24]},{name := "Bolt",element := "volt",effects := [Act.harm 20]},{name := "Gust",element := "wind",effects := [Act.harm 20]},
    {name := "All Out",aim := .foes,pierces := true,effects := [Act.harm 20,Act.cure ["down"]],needs := fun b i => (b.foes i).all fun j => (b.unit j).has "down"}]
  kinds := #[{name := "Rook",health := 100,values := #[10,10,10],skills := [(1,"Cut"),(1,"Bolt"),(1,"All Out")]},{name := "Lark",health := 100,values := #[10,9,14],skills := [(1,"Cut"),(1,"Gust"),(1,"All Out")]},
    {name := "Kite",health := 90,values := #[12,8,11],skills := [(1,"Cut")],resists := [("volt",150)]},{name := "Mole",health := 120,values := #[13,10,6],skills := [(1,"Cut")],resists := [("wind",150),("volt",0)]}]}
#guard rules.issues == []
def b : Battle := set rules ["Rook","Lark"] ["Kite","Mole"]
-- The blow gives a further action once. The same enemy on the ground gives none.
#guard let c := now rules b 0 (use rules "Bolt" 2); (c.unit 2).has "down" && c.queue.map (·.unit) == [0] && c.queue.all (·.extra) && (now rules {c with queue := []} 0 (use rules "Bolt" 2)).queue.isEmpty
-- The finisher waits until all enemies lie.
#guard !rules.allows b 0 (use rules "All Out" 2)
#guard let c := now rules (now rules b 0 (use rules "Bolt" 2)) 1 (use rules "Gust" 3); rules.allows c 1 (use rules "All Out" 2) && (now rules c 1 (use rules "All Out" 2)).deed.damage == 89 && !((now rules c 1 (use rules "All Out" 2)).unit 2).has "down"
-- A unit on the ground loses its next turn and stands up.
#guard let c := now rules (now rules b 0 (use rules "Bolt" 2)) 2 (use rules "Cut" 0); (c.unit 0).health == 100 && !(c.unit 2).has "down" && c.idle == #[0,1]
def start (d : Dice) : Battle := {(set rules ["Rook","Lark"] ["Kite","Mole"]) with dice := d,mind := .ofSeed (d.state.toNat+7)}
def rates : List Nat := [Brain.chance rules,Brain.novice rules,Brain.fair rules,Brain.sharp rules 6].map fun p => rate rules p (.script rules) start
#guard match rates with | [a,b,c,d] => a < c && b < c && 30 ≤ d | _ => false
end Down

/-! ## 5. A timeline: quick and slow actions, a spell that needs time, and a push back -/

namespace Line
def quick : State := {name := "quick",values := [(2,50)],good := true}
def rules : Rules := {
  values := #["force","skin","swift"],speed := 2,tempo := .timeline 10000,luck := (75,125),amount := ratio,limit := 80
  skills := #[{name := "Jab",delay := 60,effects := [Act.harm 14]},{name := "Slam",delay := 160,effects := [Act.harm 40]},{name := "Shove",effects := [Act.harm 8,Act.delay 60]},
    {name := "Comet",aim := .foes,windup := 1,charge := 150,delay := 50,effects := [Act.harm 50]},{name := "Hurry",aim := .friend,effects := [Act.give quick 3]},{name := "Stop",cool := 2,effects := [Act.give {name := "stopped",skips := 100,breaks := true} 1]}]
  kinds := #[{name := "Fencer",health := 90,values := #[10,10,15],skills := [(1,"Jab"),(1,"Slam"),(1,"Shove")]},{name := "Seer",health := 70,values := #[10,8,10],skills := [(1,"Jab"),(1,"Comet"),(1,"Hurry"),(1,"Stop")]},
    {name := "Ogre",health := 110,values := #[10,11,8],skills := [(1,"Jab"),(1,"Slam")]}]}
#guard rules.issues == []
def b : Battle := set rules ["Fencer","Seer"] ["Ogre","Ogre"]
#guard b.units.map (·.clock) == #[6666,10000,12500,12500]
-- The wait depends on the action and the speed, and the shove moves the enemy.
#guard ((now rules b 0 (use rules "Jab" 2)).unit 0).clock == 6666+4000 && ((now rules b 0 (use rules "Slam" 2)).unit 0).clock == 6666+10666 && ((now rules b 0 (use rules "Shove" 2)).unit 2).clock == 12500+7500
-- The comet falls after its preparation. A stop breaks it, and the stop needs two turns of rest.
#guard let c := now rules b 1 (use rules "Comet" 2); c.deed.damage == 0 && (c.unit 1).clock == 10000+15000 && 0 < (now rules c 1 .pass).deed.damage
#guard let c := now rules (now rules b 2 (use rules "Slam" 1)) 1 (use rules "Stop" 2); (c.unit 1).cool[3]! == 2 && !rules.allows c 1 (use rules "Stop" 2) && ((now rules (now rules b 1 (use rules "Comet" 2)) 1 .pass).unit 1).busy.isNone
#guard ((rules.give (now rules b 1 (use rules "Comet" 2)) (.unit 1) {name := "stopped",breaks := true} 1 2).unit 1).busy.isNone
def start (d : Dice) : Battle := rules.start (["Fencer","Seer"].map (rules.make · 1 0) ++ ["Ogre","Ogre"].map (rules.make · 1 1)) d
def rates : List Nat := [Brain.chance rules,Brain.novice rules,Brain.fair rules,Brain.sharp rules 8].map fun p => rate rules p (.fair rules) start
#guard match rates with | [a,b,c,d] => a < b && a < c && c < d | _ => false
end Line

/-! ## 6. A gauge that breaks, and points that one can save -/

namespace Break
def broken : State := {name := "broken",skips := 100,takes := 200,refills := [0],when := .closes}
def rules : Rules := {
  values := #["force","skin","swift"],speed := 2,amount := ratio,pools := #[{name := "gauge"},{name := "points",start := some 1,turn := 1}],luck := (98,102)
  gauge := some {pool := 0,state := broken,turns := 2},boost := some {pool := 1,most := 3,change := fun s n => {s with effects := s.effects.map fun e => {e with act := match e.act with | .harm p b m => .harm p (b+n) m | .heal p => .heal (p*(n+1)) | a => a}}}
  skills := #[{name := "Sword",element := "sword",effects := [Act.harm 20]},{name := "Bow",element := "bow",effects := [Act.harm 18]},{name := "Prayer",aim := .friends,effects := [Act.heal 18]},{name := "Crush",aim := .foes,effects := [Act.harm 26]}]
  kinds := #[{name := "Knight",health := 100,values := #[10,10,8],caps := #[0,5],skills := [(1,"Sword")]},{name := "Archer",health := 80,values := #[10,8,12],caps := #[0,5],skills := [(1,"Bow"),(1,"Prayer")]},
    {name := "Golem",health := 420,values := #[13,10,6],caps := #[4,0],skills := [(1,"Crush")],resists := [("bow",130)],phases := [{below := 50,effects := [Act.summon "Shard" 1],holds := true}]},
    {name := "Shard",health := 30,values := #[8,8,9],caps := #[0,0],skills := [(1,"Crush")]}]}
#guard rules.issues == []
def b : Battle := set rules ["Knight","Archer"] ["Golem"]
-- Three points give four blows, and four weak blows empty the gauge. A blow with another element leaves it full.
#guard let rich := b.change 1 (·.pour 1 5); let c := now rules rich 1 (use rules "Bow" 2 3); (c.deed.hit,(c.unit 2).has "broken",(c.unit 1).pool 1) == (4,true,3) && !rules.allows b 1 (use rules "Bow" 2 3)
#guard ((now rules b 0 (use rules "Sword" 2)).unit 2).pool 0 == 4 && ((now rules b 1 (use rules "Bow" 2)).unit 2).pool 0 == 3
-- A broken unit loses two turns and takes double damage. Then the gauge is full again.
#guard let c := now rules (now rules (rules.give (b.change 2 (·.pour 0 (-9))) (.unit 2) broken 2 1) 2 .pass) 2 .pass; c.idle == #[0,2] && (c.unit 2).pool 0 == 4 && !(c.unit 2).has "broken"
-- The phase stops a hit at its border and calls a helper, once.
#guard let c := now rules (b.change 2 (·.lose 205)) 0 (use rules "Sword" 2); (c.unit 2).health == 210 && c.units.size == 4 && c.active == [0,1,2,3] && (now rules c 0 (use rules "Sword" 2)).units.size == 4
def start (d : Dice) : Battle := rules.start (["Knight","Archer","Knight"].map (rules.make · 1 0) ++ ["Golem"].map (rules.make · 1 1)) d
def rates : List Nat := [Brain.chance rules,Brain.novice rules,Brain.fair rules,Brain.sharp rules 8].map fun p => rate rules p (.script rules) start
#guard match rates with | [a,b,c,d] => a < c && b < c && 36 ≤ d | _ => false
end Break

/-! ## 7. Effects that creature games often have: a skill of a sleeper, relay, copy, seal, repeat, and hooks -/

namespace Tricks
def slumber : State := {name := "slumber",skips := 100,except := ["dream"]}
def berry : State := {name := "berry",good := true}
def grudge : State := {name := "grudge",good := true,when := .opens}
def spent : State := {name := "spent",skips := 100}
def bold : State := {name := "bold",values := [(0,50)],good := true}
/-- Eat the berry at half of the health. -/
def eat (b : Battle) (p : Place) (_ : Active) : Battle := match p with
  | .unit i => let u := b.unit i; if 0 < u.health && 2*u.health ≤ u.most then (b.drop p "berry").change i (·.gain 30) else b
  | _ => b
/-- The one who fells the owner falls too. -/
def drag (b : Battle) (p : Place) (_ : Active) : Battle := match p with
  | .unit i => let j := b.deed.user; if (b.unit j).side != (b.unit i).side then b.sway j (-((b.unit j).health:Int)) "grudge" else b
  | _ => b
def steal (b : Battle) (i j : Nat) : Battle := match (b.unit j).states.find? (·.state.name == "berry") with
  | some a => (b.drop (.unit j) "berry").change i fun u => {u with states := u.states ++ [a]}
  | none => b
/-- The first friend who can still act joins the blow and loses the next turn. -/
def partner (b : Battle) (i : Nat) : Option Nat := (b.friends i).find? fun j => j != i && !(b.unit j).states.any (0 < ·.state.skips)
def joint (b : Battle) (i _ : Nat) : Battle := match partner b i with
  | some j => b.change j fun u => {u with states := u.states ++ [{state := spent,left := some 1,by_ := i}]}
  | none => b
/-- A catch works more often on a hurt creature. -/
def catch_ (b : Battle) (_ j : Nat) : Battle := let (ok,b) := b.luck (100-(b.unit j).share); if ok then b.change j fun u => {u with gone := true} else b
/-- A critical blow uses the bare values. Twice the power hits a unit that leaves in this round. -/
def amount (h : Blow) : Int :=
  let u := h.battle.unit h.user; let t := h.battle.unit h.target
  let twice := h.skill.name == "Chase" && h.battle.told.any fun (i,o) => i = h.target && o matches .swap _
  (if h.critical then (h.power:Int)*u.values[0]!/max (1:Int) t.values[1]! else h.ratio 0 1)*(if twice then 2 else 1)
def rules : Rules := {
  values := #["force","skin","swift"],speed := 2,tempo := .together,swaps := true,amount,criticals := 100
  hooks := [{state := "berry",on := .hurt,run := eat},{state := "grudge",on := .falls,run := drag}]
  phase := fun b _ o => match o with | .use 5 j _ => if b.told.any (fun (x,y) => x = j && y matches .swap _) then some 5 else none | _ => none
  skills := #[{name := "Hit",effects := [Act.harm 40]},{name := "Dream Bite",tags := ["dream"],effects := [Act.harm 30]},{name := "Hand Over",aim := .reserve,effects := [Act.trade true]},{name := "Mimic",effects := [Act.copy 3]},
    {name := "Gag",effects := [Act.seal {name := "gag"} 2]},{name := "Chase",effects := [Act.harm 40]},{name := "Again",effects := [Act.encore 2]},{name := "Snatch",effects := [Act.run steal]},{name := "Edge",critical := 100,effects := [Act.harm 40]},
    {name := "Twin Blow",needs := fun b i => (partner b i).isSome,effects := [Act.harm 90,Act.run joint]},{name := "Net",item := true,effects := [Act.run catch_]},{name := "Roar",aim := .self,effects := [Act.stage 0 1,Act.give bold 4]},{name := "Tooth",uses := 9,effects := [Act.harm 40]},
    {name := "Sleep Walk",tags := ["dream"],effects := [],calls := some fun b i => (b.unit i).skills.toList},{name := "Echo",effects := [],calls := some fun b i => (b.foes i).filterMap fun j => (b.unit j).last}]
  kinds := #[{name := "Fox",health := 100,values := #[10,10,12],skills := (["Hit","Dream Bite","Hand Over","Mimic","Gag","Chase","Again","Snatch","Edge","Twin Blow","Roar"]).map (1,·)},
    {name := "Owl",health := 100,values := #[10,10,9],skills := [(1,"Hit"),(1,"Edge"),(1,"Sleep Walk"),(1,"Echo")]},
    {name := "Bear",kinds := ["hill"],health := 200,values := #[20,20,5],skills := [(1,"Hit"),(1,"Tooth")],resists := [("ice",50)]}]}
#guard rules.issues ["berry","grudge"] == [.noElement "Bear" "ice"]
def b : Battle := set rules ["Fox","Fox"] ["Bear","Bear"] 1 [("Net",9)]
def wide : Battle := set rules ["Fox","Fox"] ["Bear"] 2
-- A sleeper can choose only the skill for sleepers, and it works. Without such a skill the unit is not asked.
def asleep : Battle := rules.give b (.unit 0) slumber 2 2
#guard (rules.orders asleep 0).toList == [use rules "Dream Bite" 2] ++ [.swap 1] && (now rules asleep 0 (use rules "Dream Bite" 2)).deed.damage == 15 && (now rules asleep 0 (use rules "Dream Bite" 2)).idle == #[0,0]
#guard !rules.allows asleep 0 (use rules "Hit" 2) && (now rules (rules.give b (.unit 0) {slumber with except := []} 2 2) 0 (use rules "Dream Bite" 2)).idle == #[1,0]
-- A sleeper can take one of its other skills by chance, and a skill can take the last skill of an enemy. Called skills cost no uses, and a skill that calls never calls itself.
def dreamer (seed : Nat) : Battle := rules.give {set rules ["Owl"] ["Bear"] with dice := .ofSeed seed} (.unit 0) slumber 9 1
#guard (rules.orders (dreamer 1) 0).toList == [use rules "Sleep Walk" 1] && ((List.range 20).map fun n => let b := dreamer n; (now rules b 0 (use rules "Sleep Walk" 1)).deed.critical).eraseDups.length = 2
#guard let c := now rules (set rules ["Owl"] ["Bear"]) 1 (use rules "Tooth" 0); let d := now rules c 0 (use rules "Echo" 1); d.deed.damage == 20 && (d.unit 0).last == rules.skillOf "Echo" && (now rules (set rules ["Owl"] ["Bear"]) 0 (use rules "Echo" 1)).deed.damage == 0
#guard 0 < rules.points (dreamer 1) 0 (use rules "Sleep Walk" 1) && (Brain.fair rules).order (dreamer 1) 0 dice == use rules "Sleep Walk" 1
-- The relay gives the stages and the buffs to the next one. The one who leaves loses them.
#guard let c := now rules (now rules b 0 (use rules "Roar" 0)) 0 (use rules "Hand Over" 1); c.active == [1,2] && rules.value c 1 0 == 22 && (c.unit 0).stages == #[0,0,0] && !(c.unit 0).has "bold"
-- A copy has the values, the elements and the skills of the target, with few uses, and its own health. It ends on the bench and after the battle.
def copied : Battle := now rules b 0 (use rules "Mimic" 2)
#guard let u := copied.unit 0; (u.values,u.kinds,u.skills,u.uses,u.health) == (#[20,20,5],["hill"],#[0,12],#[0,3],100) && (now rules copied 0 (use rules "Tooth" 2)).deed.damage == 40
#guard ((now rules copied 0 (.swap 1)).unit 0).skills.size == 11 && (rules.refresh 0 (copied.unit 0)).values == #[10,10,12] && (rules.refresh 0 (copied.unit 0)).self.isNone
-- The seal closes the last skill, and the repeat forces it. Neither works on a unit that has done nothing.
#guard let c := now rules (now rules b 2 (use rules "Tooth" 0)) 0 (use rules "Gag" 2); !rules.allows c 2 (use rules "Tooth" 0) && rules.allows c 2 (use rules "Hit" 0) && !((now rules b 0 (use rules "Gag" 2)).unit 2).has "gag"
#guard let c := now rules (now rules b 2 (use rules "Tooth" 0)) 0 (use rules "Again" 2); let d := now rules c 2 (use rules "Hit" 0); (d.unit 2).last == some 12 && (d.unit 2).busy.isSome && (now rules d 2 .pass |>.unit 2).busy.isNone && (now rules b 0 (use rules "Again" 2) |>.unit 2).busy.isNone
-- Hooks: a berry at half health, a stolen berry, and a grudge that takes the winner along.
#guard ((now rules (rules.give b (.unit 0) berry 0 0) 2 (use rules "Tooth" 0)).unit 0).health == 100-80+30
#guard let c := now rules (rules.give b (.unit 2) berry 0 2) 0 (use rules "Snatch" 2); (c.unit 0).has "berry" && !(c.unit 2).has "berry"
#guard let c := now rules (rules.give (b.change 0 (·.lose 60)) (.unit 0) grudge 1 0) 2 (use rules "Tooth" 0); (c.unit 0).down && (c.unit 2).down
-- A critical blow ignores the stages. A chase comes before a change of places and hits twice as hard.
#guard let c := b.change 2 fun u => {u with stages := #[0,6,0]}; (now rules c 0 (use rules "Edge" 2)).deed.damage == 20 && (now rules c 0 (use rules "Hit" 2)).deed.damage < 20
#guard let c := rules.arrange b [(0,use rules "Chase" 2),(2,.swap 3)]; c.queue.map (·.unit) == [0,2] && (rules.steps still 1 c).deed.damage == 40 && (rules.arrange b [(0,use rules "Hit" 2),(2,.swap 3)]).queue.map (·.unit) == [2,0]
-- A joint blow takes the turn of the partner. A catch takes a hurt creature out of the battle.
#guard let c := now rules wide 0 (use rules "Twin Blow" 2); c.deed.damage == 45 && (now rules c 1 (use rules "Hit" 2)).idle == #[1,0] && !rules.allows (rules.give wide (.unit 1) spent 1 0) 0 (use rules "Twin Blow" 2)
#guard let c := now rules (b.change 2 (·.lose 199)) 0 (.item 10 2); (c.unit 2).gone && !(now rules b 0 (.item 10 2) |>.unit 2).gone
#guard [Brain.fair rules,.sharp rules 6].all fun p => (rules.many (versus p (.chance rules)) (fun d => {b with dice := d}) 20).all (·.refused = 0)
-- A hidden value counts as the mean of the own side. The blow of a very strong unit corrects what the player expects of it, and of nobody else. The values stay hidden.
#guard let c := now rules (b.change 2 fun u => {u with values := #[80,20,5]}) 2 (use rules "Hit" 0); let (v,w) := (rules.view b 0 dice,rules.view c 0 dice)
  (v.unit 2).might == 100 && 300 < (w.unit 2).might && (w.unit 2).values == (v.unit 2).values && (w.unit 3).might == 100 && (c.unit 2).might == 100
end Tricks

/-! ## 8. A trainer with exact fractions: a last resort, a rest of the round that lapses, a figure, holds and blows with their own numbers -/

namespace Trainer
def dozing : State := {name := "dozing",skips := 100,except := ["murmur"],when := .opens}
def ember : State := {name := "ember",pulse := -1,whole := 8,when := .round}
def held : State := {name := "held",locks := true,bound := true}
def figure : State := {name := "figure",doll := true}
def eager : State := {name := "eager",first := 256}
def dying : State := {name := "dying",last := -1,whole := 2,when := .round}
/-- The hook of `tally` counts its calls in the first pool and makes the state longer. -/
def tally (m : Moment) : State := {name := "tally",when := match m with | .opens => .opens | .closes => .closes | _ => .round}
def rules : Rules := {
  values := #["force","skin","pace"],speed := 2,tempo := .together,swaps := true,trainer := true,lapses := true,limit := 60,parts := 256,luck := (255,255),luckOf := 255,resort := some 1
  pools := #[{name := "calls"}],amount := ratio,sure := fun h => 256*h.skill.sure/100
  -- If both last units fall at once, the side of the first turn loses.
  both := fun b => b.told.head?.map fun x => 1-(b.unit x.1).side
  hooks := [.opens,.closes,.round].map fun m => {state := "tally",on := m,run := fun b p _ => match p with | .unit i => b.change i fun u => {u with pools := #[u.pool 0+1],states := u.states.map fun a => {a with left := a.left.map (·+1)}} | _ => b}
  skills := #[
    {name := "Poke",uses := 2,effects := [Act.harm 20]},
    {name := "Flail",effects := [Act.harm 10,{act := .part (-25),on := .user,anyway := true}]},
    {name := "Volley",effects := [Act.flurry 10 [2,2,5]]},
    {name := "Even Bite",element := "bone",exact := some fun b _ j => (b.unit j).health/2,effects := [Act.harm 1]},
    {name := "Spite",force := some fun b i _ => (b.unit i).most-(b.unit i).health,effects := [Act.harm 1]},
    {name := "Hold",effects := [Act.give held 0]},
    {name := "Lean",effects := [Act.harm 20,Act.give ember 0]},
    {name := "Long Song",lasts := (3,0),effects := [Act.harm 5]},
    {name := "Murmur",tags := ["murmur"],effects := [Act.harm 5]},
    {name := "Wild Swing",sure := 0,effects := [Act.harm 40,{act := .part (-25),on := .user,anyway := true},{act := .part 100,on := .user}]},
    {name := "Broth",aim := .self,item := true,effects := [Act.heal 30]}]
  kinds := #[{name := "Imp",health := 100,values := #[50,50,50],skills := [(1,"Poke"),(1,"Volley"),(1,"Spite"),(1,"Long Song")],caps := #[9]},{name := "Slab",health := 100,values := #[50,50,20],skills := [(1,"Poke"),(1,"Even Bite"),(1,"Hold"),(1,"Lean")],caps := #[9]},
    {name := "Shade",health := 100,values := #[50,50,80],skills := [(1,"Poke"),(1,"Murmur"),(1,"Wild Swing")],resists := [("bone",0)],caps := #[9]}]}
#guard rules.issues ["tally"] == []
def two (l : List String := ["Imp","Shade"]) (r : List String := ["Slab","Imp"]) : Battle := set rules l r 1 [("Broth",2)]
def on (b : Battle) (i : Nat) (s : State) (left : Option Nat := none) (soak : Nat := 0) (by_ : Nat := 0) : Battle := b.change i fun u => {u with states := u.states ++ [{state := s,left,soak,by_}]}
/-- One round with these orders, and `pass` for all others. -/
def round (b : Battle) (l : List (Nat × Order)) (r : Rules := rules) : Battle := Id.run do
  let p : Brains := fun _ => {order := fun _ i _ => (l.lookup i).getD .pass}
  let mut c := r.step p b
  for _ in [0:20] do
    if c.result.isSome || c.round != b.round then break
    c := r.step p c
  return c
def u (n : String) (t : Nat) : Order := use rules n t
-- `whole`: one eighth of 100 is 12, and a part of 100 stays the usual rule. A loss is at least one.
#guard ((round (on (two) 0 ember) []).unit 0).health == 88 && ((round (on (two) 0 {ember with whole := 100}) []).unit 0).health == 99 && ((round (on (two) 0 {ember with whole := 1000}) []).unit 0).health == 99
#guard let c := on (two) 0 dying (some 2); ((round c []).unit 0).health == 100 && ((round (round c []) []).unit 0).health == 50
-- `odds`: no case, and every case without a roll.
#guard ((two).odds 0 256).1 == false && ((two).odds 256 256).1 && ((two).odds 256 256).2.dice == (two).dice && ((two).odds 255 256).2.dice != (two).dice
-- The resort is open only when no own skill is. It costs the user a quarter.
#guard let b := two; let c := b.change 0 fun x => {x with skills := #[0],uses := #[0],cool := #[0]}
  !rules.usable b 0 1 && rules.usable c 0 1 && (rules.orders c 0).contains (.use 1 2 0) && !(rules.orders b 0).contains (.use 1 2 0) && ((now rules c 0 (.use 1 2 0)).unit 0).health == 75 && ((now {rules with resort := none} c 0 (.use 1 2 0)).unit 2).health == 100
-- `anyway`: a miss costs the price, and the other effect on the user does not work.
#guard let b := now rules (set rules ["Shade"] ["Slab"] 1) 0 (u "Wild Swing" 1); (b.unit 0).health == 75 && (b.unit 1).health == 100 && b.deed.missed == 1
-- `flurry`: two or five blows, and two of three times it is two.
#guard let l := (List.range 60).map fun n => (now rules {two with dice := .ofSeed n} 0 (u "Volley" 2)).deed.hit; l.all [2,5].contains && 28 < l.count 2 && l.count 2 < 52
#guard rules.expect (two) 0 2 (rules.skill 2) == 30 && (now rules ((two).change 2 (·.lose 95)) 0 (u "Volley" 2)).deed.hit == 1
-- `exact` reads the battle, and an element without effect stops it. `force` replaces the power.
#guard ((now rules ((two).change 0 (·.lose 21)) 2 (u "Even Bite" 0)).unit 0).health == 79-39 && ((now rules (set rules ["Shade"] ["Slab"] 1) 1 (u "Even Bite" 0)).unit 0).health == 100
#guard (now rules (two) 0 (u "Spite" 2)).deed.damage < 2 && (now rules ((two).change 0 (·.lose 30)) 0 (u "Spite" 2)).deed.damage == 30
-- `doll`: the figure takes the whole blow, also the one that breaks it, and keeps out the ember. Then the way is open. An old barrier lets the rest of the blow through.
#guard let b := now rules (on (two) 0 figure none 15) 2 (u "Lean" 0); (b.unit 0).health == 100 && (b.unit 0).states.isEmpty && b.deed.damage == 20 && ((now rules b 2 (u "Lean" 0)).unit 0).has "ember"
#guard let b := now rules (on (two) 0 {figure with doll := false} none 15) 2 (u "Lean" 0); (b.unit 0).health == 95 && (b.unit 0).has "ember"
-- `bound`: the hold ends when its giver leaves or falls, and not when another one does.
#guard let b := now rules (two) 2 (u "Hold" 0); !rules.canLeave b 0 && !((now rules b 2 (.swap 3)).unit 0).has "held" && !((round (b.change 2 (·.lose 99)) [(0,u "Poke" 2)]).unit 0).has "held" && ((round b []).unit 0).has "held"
#guard ((now rules (on (two) 0 {held with bound := false} none 0 2) 2 (.swap 3)).unit 0).has "held"
-- A hold with a pulse still hurts at the end of the round of the fall if the round lapses, and not otherwise.
#guard let b := on ((two).change 2 (·.lose 95)) 0 {ember with bound := true} none 0 2; let c (r : Rules) := (round b [(0,u "Poke" 2)] r).unit 0
  (c rules).health == 88 && (c rules).states.isEmpty && (c {rules with lapses := false}).health == 100
-- `first`: a slow one with a sure chance acts first. Without a chance the pace decides, and a higher priority still wins.
#guard ((rules.arrange (on (two) 2 eager) [(0,u "Poke" 2),(2,u "Poke" 0)]).queue.map (·.unit)) == [2,0] && ((rules.arrange (on (two) 2 {eager with first := 0}) [(0,u "Poke" 2),(2,u "Poke" 0)]).queue.map (·.unit)) == [0,2]
#guard ((rules.arrange (on (two) 2 eager) [(0,.swap 1),(2,u "Poke" 0)]).queue.map (·.unit)) == [0,2] && ((rules.arrange (on (two) 2 eager) [(0,u "Poke" 2),(2,u "Poke" 0)]).told.map (·.1)) == [2,0]
-- `came` and `struck`: a unit that comes by an order chooses from the next round on. The last hurt keeps its round, skill and damage.
#guard let b := round (two) [(0,.swap 1),(2,u "Poke" 0)]; (b.unit 1).came == 2 && (b.unit 1).struck == (1,0,20) && (b.unit 2).came == 1 && (b.unit 2).struck == (0,0,0)
-- `trainer`: a sleeper gets broth and leaves, and this turn does not count for the sleep. Without a trainer it can do neither.
#guard let b := on ((two).change 0 (·.lose 50)) 0 dozing (some 2); let left (b : Battle) := (b.unit 0).states.map (·.left)
  ((round b [(0,.item 10 0)]).unit 0).health == 80 && left (round b [(0,.item 10 0)]) == [some 2] && (round b [(0,.swap 1)]).active == [1,2] && left (round b [(0,u "Poke" 2)]) == [some 1] && ((round b [(0,u "Poke" 2)]).unit 2).health == 100
#guard let r := {rules with trainer := false}; let b := on ((two).change 0 (·.lose 50)) 0 dozing (some 2); ((round b [(0,.item 10 0)] r).unit 0).health == 50
-- A busy unit only goes on or gets an item, and it does not leave.
#guard let b := now rules (two) 0 (u "Long Song" 2); (b.unit 0).busy.isSome && !rules.canLeave b 0 && (rules.orders b 0).all fun | .pass | .item .. => true | _ => false
-- `lapses`: after a fall the round goes on without turns, and a replacement does not act. The winner comes at the end of the round.
#guard let b := (two).change 2 (·.lose 95); let c := round b [(0,u "Poke" 2),(2,u "Poke" 0)]; (c.unit 0).health == 100 && c.active == [0,3] && c.result == none
#guard let b := set rules ["Imp"] ["Slab"] 1; let c := (on b 0 ember).change 1 (·.lose 95); let d := round c [(0,u "Poke" 1)]; d.result == some (.won 0) && (d.unit 0).health == 88 && (round c [(0,u "Poke" 1)] {rules with lapses := false} |>.unit 0).health == 100
-- `both`: a double fall is a loss for the side that acted first. The usual rule is a draw.
#guard let b := set rules ["Imp"] ["Slab"] 1; let c := (on (on b 0 ember) 1 ember).change 0 (·.lose 95) |>.change 1 (·.lose 95); (round c [] ).result == some (.won 1) && (round c [] {rules with both := Usual.both}).result == some .draw
-- A hook at the moment of the count runs once in each round, and it can make its state longer.
#guard [Moment.opens,.closes,.round].all fun m => let b := round (on (two) 0 (tally m) (some 1)) [] {rules with hooks := rules.hooks.filter (·.on == m)}; (b.unit 0).pool 0 == ((two).unit 0).pool 0+1 && (b.unit 0).states.map (·.left) == [some 1]
def start (d : Dice) : Battle := rules.start (["Imp","Shade","Slab"].flatMap fun n => [rules.make n 1 0,rules.make n 1 1]) d #[{slots := 1,bag := rules.items [("Broth",2)]},{slots := 1}]
end Trainer

/-! ## 9. Traits, forms and two units on each side -/

namespace Pairs
def trait (name : String) : State := {name,group := "trait",good := true,shown := false,sticky := true,carries := true}
def glad : State := trait "glad"
def proud : State := {trait "proud" with firm := [0]}
def odd : State := {trait "odd" with bends := -100}
def lure : State := {trait "lure" with pulls := ["spark"]}
def shy : State := {trait "shy" with name := "shy"}
def rope : State := {trait "rope" with group := "thing"}
/-- Half damage for all friends of the owner, while the owner stands on the field. -/
def roof : State := {name := "roof",good := true,takes := 50,bound := true,apart := true}
def guard_ : State := {name := "guard",good := true,when := .round}
def rules : Rules := {
  values := #["force","skin","swift"],speed := 2,tempo := .together,swaps := true,amount := fun h => h.ratio 0 1,spread := 50,live := true
  stops := fun b _ j s => if s.element == "spark" && (b.unit j).has "lure" then some "lure" else if s.sure ≤ 100 && (b.unit j).has "guard" then some "guard" else none
  hooks := [{state := "glad",on := .fells,does := [{act := .stage 0 1,on := .user}]},{state := "lure",on := .stopped,does := [{act := .stage 0 1,on := .user}]},{state := "rope",on := .hurt,does := [{act := .retreat,on := .user}],spends := true}]
  forms := [{name := "Tall",into := fun u => if u.name == "Fox" then some "Tall Fox" else none,able := fun b i => (b.unit i).name == "Fox"}]
  skills := #[{name := "Hit",effects := [Act.harm 40]},{name := "Wave",aim := .foes,effects := [Act.harm 40]},{name := "Bolt",element := "spark",effects := [Act.harm 40]},{name := "Growl",effects := [Act.stage 0 (-1)]},
    {name := "Leave",effects := [Act.harm 10,{act := .retreat,on := .user}]},{name := "Still",effects := [Act.hush ["trait"]]},{name := "Trade",effects := [Act.barter "trait"]},{name := "Take",effects := [Act.rob "thing" true]},
    {name := "Roof",aim := .self,effects := [{act := .give roof 0,on := .ours}]},{name := "Guard",aim := .self,priority := 3,effects := [Act.give guard_ 1]},{name := "Push",aim := .friend,effects := [Act.stage 2 4]},
    {name := "You Next",aim := .other,priority := 1,effects := [Act.hurry]},{name := "Wait Now",priority := 1,effects := [Act.hurry true]},{name := "Once Again",aim := .other,effects := [Act.redo]}]
  kinds := #[{name := "Fox",health := 100,values := #[10,10,12],skills := [(1,"Hit"),(1,"Wave"),(1,"Bolt"),(1,"Growl"),(1,"Leave"),(1,"Still"),(1,"Trade"),(1,"Take"),(1,"Roof"),(1,"Guard"),(1,"Push"),(1,"You Next"),(1,"Wait Now"),(1,"Once Again")]},
    {name := "Tall Fox",health := 100,values := #[20,10,12],skills := [(1,"Hit")],traits := [proud]},{name := "Owl",health := 100,values := #[10,10,9],skills := [(1,"Hit"),(1,"Guard"),(1,"You Next"),(1,"Once Again")]},{name := "Bear",health := 100,values := #[10,10,5],skills := [(1,"Hit"),(1,"Guard")]}]}
#guard rules.issues ["glad","lure","rope"] == []
#guard ({rules with forms := [{name := "None",uses := 0}]} : Rules).issues ["glad","lure","rope"] != []
/-- Units 0 and 1 against 3 and 4. The units 2 and 5 wait. -/
def b : Battle := let l := ["Fox","Owl","Bear"]; rules.start (l.map (rules.make · 1 0) ++ l.map (rules.make · 1 1)) dice #[{slots := 2},{slots := 2}]
def has (b : Battle) (i : Nat) (s : State) : Battle := b.change i fun u => {u with states := {state := s,innate := true} :: u.states}
def go (r : Rules) (b : Battle) (l : List (Nat × Order)) : Battle := Turns.run (·.queue.isEmpty) (r.step still) 12 (r.arrange {b with begun := true,choosing := true} (b.active.map fun i => (i,(l.lookup i).getD .pass)))
def f (b : Battle) (i : Nat) : Int := (b.unit i).stages.getD 0 0
def out (b : Battle) (i : Nat) : Nat := 100-(b.unit i).health
-- A skill for two units keeps half of its strength for each, and one target takes all of it.
#guard let c := go rules b [(0,use rules "Wave" 3)]; let d := go rules (b.change 4 ({· with gone := true})) [(0,use rules "Wave" 3)]; out c 3 == 20 && out c 4 == 20 && out d 3 == 40
#guard let c := go {rules with spread := 100} b [(0,use rules "Wave" 3)]; out c 3 == 40
-- Stages: a firm value, a turned change and a plain unit.
#guard [glad,proud,odd].map (fun s => f (go rules (has b 3 s) [(0,use rules "Growl" 3)]) 3) == [-1,0,1]
-- The bolt goes to the lure beside the target. The lure stops it, gains and is known from then on.
#guard let c := go rules (has b 4 lure) [(0,use rules "Bolt" 3)]; out c 3 == 0 && out c 4 == 0 && f c 4 == 1 && (c.unit 4).states.any (·.known)
#guard let c := go rules (has b 4 lure) [(0,use rules "Hit" 3)]; out c 3 == 40 && f c 4 == 0 && !(c.unit 4).states.any (·.known)
-- `fells` works for the one who felled, not for a hit that leaves the target standing.
#guard let b := has b 0 glad; f (go rules (b.change 3 (·.lose 90)) [(0,use rules "Hit" 3)]) 0 == 1 && f (go rules b [(0,use rules "Hit" 3)]) 0 == 0
-- A rope works once. The next order for this place hits the unit that came. Without a reserve nobody leaves.
#guard let c := go rules (has b 3 rope) [(0,use rules "Hit" 3),(1,use rules "Hit" 3)]; c.active (·.side == 1) == [4,5] && out c 3 == 40 && out c 5 == 40 && !(c.unit 3).has "rope"
#guard let c := go rules ((has b 3 rope).change 5 (·.lose 100)) [(0,use rules "Hit" 3)]; c.active (·.side == 1) == [3,4]
#guard (go rules b [(0,use rules "Leave" 3)]).active (·.side == 0) == [1,2]
-- Hushed traits come back with their owner. Traded ones too.
#guard let c := go rules (has b 3 proud) [(0,use rules "Still" 3)]; !(c.unit 3).has "proud" && ((go rules c [(3,.swap 5)]).unit 3).has "proud"
#guard let c := go rules (has (has b 0 glad) 3 proud) [(0,use rules "Trade" 3)]; (c.unit 0).has "proud" && (c.unit 3).has "glad" && ((go rules c [(0,.swap 2)]).unit 0).has "glad"
#guard let c := go rules (has b 3 rope) [(0,use rules "Take" 3)]; (c.unit 0).has "rope" && !(c.unit 3).has "rope" && !((go rules (has (has b 3 rope) 0 {rope with name := "bag"}) [(0,use rules "Take" 3)]).unit 0).has "rope"
-- The roof covers the partner, not its owner, and it leaves with the owner.
#guard let c := go rules b [(0,use rules "Roof" 0)]; out (go rules c [(3,use rules "Hit" 1)]) 1 == 20 && out (go rules c [(3,use rules "Hit" 0)]) 0 == 40 && out (go rules (go rules c [(0,.swap 2)]) [(3,use rules "Hit" 1)]) 1 == 40
-- A form comes before the first action and once for a side. It keeps the skills and the lost health.
#guard let c := go rules (b.change 0 (·.lose 30)) [(0,.shift 0 ((rules.skillOf "Hit").getD 0) 3)]; (c.unit 0).values == #[20,10,12] && (c.unit 0).has "proud" && (c.unit 0).health == 70 && out c 3 == 80 && (c.unit 0).skills == (b.unit 0).skills && (c.side 0).forms == [0]
#guard (rules.orders b 0).any (· matches .shift ..) && !(rules.orders b 1).any (· matches .shift ..) && !(rules.orders {b with sides := b.sides.modify 0 fun s => {s with forms := [0]}} 0).any (· matches .shift ..)
-- With `live`, a unit that got faster moves up in the same round.
#guard let b := b.change 1 fun u => {u with values := #[10,10,6]}; let run (r : Rules) := let c := r.arrange {b with begun := true,choosing := true} [(0,use r "Push" 1),(1,use r "Hit" 4),(3,.pass),(4,use r "Hit" 0)]; (r.step still c).queue.map (·.unit)
  run rules == [1,3,4] && run {rules with live := false} == [3,4,1]
-- A turn moves to the front or to the end, also when the waiting turns are sorted again. A turn that is over does not move.
def ranks (r : Rules) (l : List (Nat × Order)) : List Nat := let c := r.arrange {b with begun := true,choosing := true} (b.active.map fun i => (i,(l.lookup i).getD .pass)); (r.step still c).queue.map (·.unit)
#guard [rules,{rules with live := false}].all fun r => ranks r [(0,use r "You Next" 1)] == [1,3,4] && ranks r [(0,use r "Wait Now" 3)] == [1,4,3]
#guard (List.range 8).any fun n => let c := rules.arrange {b with begun := true,choosing := true,dice := .ofSeed n} [(0,.pass),(1,.pass),(3,.pass),(4,use rules "You Next" 0)]; c.queue.length == 4 && (go rules b [(4,use rules "You Next" 3)]).queue.isEmpty
-- The partner strikes a second time at the same target, and pays for it. Without a last skill nothing happens.
#guard let c := go rules b [(0,use rules "Hit" 4)]; let d := go rules c [(1,use rules "Once Again" 0)]; out c 4 == 40 && out d 4 == 80 && out d 3 == 0 && (d.unit 0).turns == 2
#guard out (go rules b [(1,use rules "Once Again" 0)]) 4 == 0
-- A unit in disguise looks like the last reserve to the other side only, until a hit.
def mask_ : State := {trait "mask" with mimics := true,wakes := true}
#guard let c := b.change 0 fun u => {u with states := [{state := mask_}]}; ((rules.view c 1 dice).unit 0).name == "Bear" && ((rules.view c 0 dice).unit 0).name == "Fox" && !((rules.view c 1 dice).unit 0).has "mask" &&
  ((rules.view (go rules c [(3,use rules "Hit" 0)]) 1 dice).unit 0).name == "Fox" && ((rules.view (c.change 2 (·.lose 100)) 1 dice).unit 0).name == "Fox"
-- A match of three battles ends with the second won battle.
#guard (List.range 12).all fun n => let x := bestOf 3 (fun _ _ d => (rules.play (versus (Brain.fair rules) (Brain.chance rules)) {b with dice := d,mind := d})) id (.ofSeed n); 2 ≤ x.games.length && x.games.length ≤ 6 && x.won.isSome
-- The negative speed turns the order round.
#guard let first (r : Rules) := ((r.arrange {b with begun := true,choosing := true} (b.active.map (·,use r "Hit" 0))).queue.map (·.unit)).head?; let slow := first {rules with haste := fun _ _ n => -n}; (slow == some 1 || slow == some 4) && (first rules == some 0 || first rules == some 3)
-- Two players who plan their pairs beat random play.
#guard let r := rate rules (Brain.partners rules) (Brain.chance rules) (fun d => {b with dice := d}) 40; 30 ≤ r
end Pairs

/-! ### The place in a team gives no advantage -/

namespace Place
/-- One strong unit and one weak unit with the same health and the same defense. Every blow at one of them has the same points. -/
def rules : Rules := {
  values := #["force","skin","swift"],speed := 2,tempo := .together,swaps := true,amount := fun h => h.ratio 0 1,skills := #[{name := "Hit",effects := [Act.harm 40]},{name := "Slap",effects := [Act.harm 40]}]
  kinds := #[{name := "Ace",health := 100,values := #[14,10,10],skills := [(1,"Hit"),(1,"Slap")],habits := [{skill := "Hit",pick := .weakest}]},{name := "Page",health := 100,values := #[4,10,10],skills := [(1,"Hit"),(1,"Slap")]},
    {name := "Guest",health := 100,values := #[9,10,10],skills := [(1,"Hit"),(1,"Slap")]}]}
def table (l : List String) (d : Dice) : Battle := rules.start (l.map (rules.make · 1 0) ++ ["Guest","Guest"].map (rules.make · 1 1)) d #[{slots := 2},{slots := 2}]
/-- The same two units in both orders against one enemy: 600 battles each, on other seeds. -/
def swapped (hero foe : Brain) : Gap := let go (l : List String) (first : Nat) : Wins := ⟨won (rules.many (versus hero foe) (table l) 600 first),600⟩; .apart (go ["Ace","Page"] 71000) (go ["Page","Ace"] 72000)
/-- A broken `fair`: it takes the first of equal orders. -/
def firstOne : Brain := {order := fun b i _ => (best? (rules.orders b i) (rules.points b i)).getD .pass}
-- The order of the team changes the rate by clearly less than 12 of 100. Against a player who takes the first of equal orders it changes the rate by more than 12.
#guard [Brain.fair rules,.novice rules].all fun p => (swapped (.fair rules) p).between (-12/100) (12/100)
#guard let g := swapped (.fair rules) firstOne; !g.between (-12/100) (12/100) && g.below (-12/100)
/-- How often of 1000 choices a player strikes the first one of two equal enemies. -/
def strikes (p : Brain) : Wins := ⟨(List.range 1000).countP fun n => let b := {table ["Ace","Page"] (.ofSeed n) with choosing := true}; match p.order (rules.view b 0 (.ofSeed n)) 0 (.ofSeed n) with | .use _ t _ => t = 2 | _ => false,1000⟩
#guard [Brain.novice rules,.fair rules,.sharp rules 2 1,.script rules].all fun p => (strikes p).between (40/100) (60/100)
#guard !(strikes firstOne).between (40/100) (60/100) && (strikes firstOne).won == 1000
-- Either unit of a pair thinks first, and the other one knows its order. A side with one unit needs no dice for this.
def early (l : List String) : Wins := ⟨(List.range 400).countP fun n => ((rules.chooseAll (fun _ => {order := fun b _ _ => if b.told.isEmpty then .use 1 2 else .use 0 2}) (table l (.ofSeed n))).told.lookup 0).any (· == .use 1 2),400⟩
#guard (early ["Ace","Page"]).between (40/100) (60/100) && (early ["Ace"]).won == 400
/-- A blow whose target has fallen goes to any of the two others. A lure beside the target takes it, and with two lures either one. -/
def lands (change : Battle → Battle) : List Nat := (List.range 40).map fun n =>
  let b := change (rules.start (["Ace"].map (rules.make · 1 0) ++ ["Guest","Guest","Guest"].map (rules.make · 1 1)) (.ofSeed n) #[{slots := 1},{slots := 3}])
  let c := now {rules with skills := rules.skills.map ({· with element := "spark"})} b 0 (.use 0 1); ((List.range' 1 3).find? fun j => (c.unit j).health < 100 && 0 < (c.unit j).health).getD 0
def lure (l : List Nat) (b : Battle) : Battle := l.foldl (fun b i => b.change i fun u => {u with states := {state := Pairs.lure,innate := true} :: u.states}) b
#guard let l := lands (·.change 1 (·.lose 100)); l.contains 2 && l.contains 3 && l.all (1 < ·)
#guard (lands (lure [3])).all (· == 3) && (lands (lure [1,3])).all (· == 1) && (let l := lands (lure [2,3]); l.contains 2 && l.contains 3 && !l.contains 1)
end Place

/-! ## What all rule sets share -/

/-- The same seed gives the same battle, a battle that somebody saved goes on in the same way, and no player breaks the rules. -/
def sound (r : Rules) (start : Dice → Battle) : Bool := (List.range 6).all fun n =>
  let b := start (.ofSeed n)
  let p := versus (if n % 2 = 0 then .chance r else .fair r) (.chance r)
  let x := r.play p b
  let y := (r.steps p (200*(r.limit+1)) (r.steps p 9 b)).report
  x.refused = 0 && x.ending == y.ending && x.falls == y.falls && x.units.map (·.health) == y.units.map (·.health) && x.units.all (fun u => u.health ≤ u.most) && x.ending != .stopped
#guard sound Duel.rules Duel.start && sound Classic.rules Classic.start && sound Icon.rules Icon.start && sound Down.rules Down.start && sound Line.rules Line.start && sound Break.rules Break.start && sound Trainer.rules Trainer.start
-- If nobody does anything, the battle stops at the limit of rounds.
#guard [Classic.rules,Line.rules].all fun r => let x := r.play still (set r [(r.kinds[0]!).name] [(r.kinds[1]!).name]); x.ending == .stopped && x.rounds = r.limit+1
#guard (Icon.rules.play still (Icon.start dice)).ending == .stopped
-- An order against the rules costs the turn and counts.
#guard (Classic.rules.play (versus {order := fun _ _ _ => .use 6 0} (.fair Classic.rules)) Classic.fight).refused > 0

/-! ### Defeats on a journey -/

/-- Two hounds, a camp, and a battle that nobody wins before the third try. -/
def climb (tries : Nat) : Journey := {Classic.dungeon with
  tries,need := fun _ => 0,rises := 100,tends := 0,stops := [.fight [("Hound",1)],.rest 100 100 true,.find [("Tonic",1)],.fight [("Shade",1)]]
  defeat := fun n p => if n < 2 then p else {p with units := p.units.map fun u => {u with values := u.values.map (·*40)}}}
def weak : Brain := {order := fun b i d => if (b.unit 0).values[0]! < 100 && b.units.any (·.name == "Shade") then .pass else (Brain.fair Classic.rules).order b i d}
def climbed (tries : Nat) : Trip := (climb tries).play weak (.script Classic.rules) dice
-- One try is the old rule. The third try begins at the camp with the items of the camp, and the first battle does not come back.
#guard ((climbed 1).won,(climbed 1).cleared,(climbed 1).tries,(climbed 1).defeats) == (false,1,1,[1]) && ((climbed 2).won,(climbed 2).tries,(climbed 2).fights.length) == (false,2,3)
#guard let t := climbed 5; (t.won,t.cleared,t.tries,t.defeats,t.fights.length) == (true,2,3,[1,1],4) && (t.party.bag.map (·.2)) == #[2]
#guard finishedIn [climbed 5,climbed 5] 2 == 0 && finishedIn [climbed 5,climbed 1] 3 == 50

/-! ### Views: a player does not see what the game hides -/

def seen : Battle := Classic.rules.view (Classic.fight.change 4 fun u => {u with states := [{state := {name := "secret",shown := false}},{state := Classic.poison}]}) 0 dice
#guard (seen.unit 4).states.map (·.state.name) == ["poison"] && (seen.unit 4).veil == some [] && (seen.unit 4).values == #[10,7,11,10] && (seen.unit 4).health == 65 && (seen.unit 2).values == (Classic.fight.unit 2).values
#guard Classic.rules.factorOf (seen.unit 4) "fire" == 100 && Classic.rules.factorOf (Classic.fight.unit 4) "fire" == 150
#guard let b := now Classic.rules Classic.fight 2 (use Classic.rules "Spark" 4); let v := Classic.rules.view b 0 dice; Classic.rules.factorOf (v.unit 4) "fire" == 150 && Classic.rules.factorOf (v.unit 6) "fire" == 100
-- The skills of the enemy: the first one and those that it has used. The reserves: only their number.
#guard let v := Classic.rules.view Classic.fight 1 dice; (v.unit 2).skills == #[0] && (v.side 0).bag.isEmpty && (Classic.rules.view (now Classic.rules Classic.fight 2 (use Classic.rules "Spark" 4)) 1 dice |>.unit 2).skills == #[0,3]
#guard let v := Duel.rules.view (Duel.start dice) 0 dice; (v.unit 4).name == "?" && (v.unit 4).kinds == [] && (v.unit 4).health == 98 && (v.unit 3).name == "Gullet"
-- With other hidden facts, the player gives the same order.
#guard let r := Classic.rules; let b := Classic.fight; let c := {b.change 4 (fun u => {u with resists := [("fire",0)],values := #[99,0,0,1],skills := u.skills ++ [11]}) with dice := .ofSeed 77}
  [Brain.novice r,.fair r,.sharp r 6].all fun p => (List.range 4).all fun i => p.order (r.view b 0 dice) i dice == p.order (r.view c 0 dice) i dice
-- With a very large lead, `sharp` takes an order with the most points, like `fair`. Without a lead, it takes another one at least once.
#guard let r := Classic.rules; let b := r.view Classic.fight 0 dice
  let plain (lead : Nat) : Bool := (List.range 4).all fun i => r.points b i ((Brain.sharp r (lead := lead)).order b i dice) == r.points b i ((Brain.fair r).order b i dice)
  plain 1000000 && !plain 0

/-! ### Mistakes in the content -/

def flawed : Rules := {
  values := #["force","skin"],amount := Blow.ratio 0 1,pools := #[{name := "mana"}],hooks := [{state := "ghost",on := .hurt,run := fun b _ _ => b}]
  skills := #[{name := "Hit",effects := [Act.harm 10]},{name := "Hit",effects := []},{name := "Nova",element := "sun",costs := [(0,50)],effects := [Act.harm 10]},{name := "Spare",effects := [Act.stage 7 1,Act.pool 3 1,Act.summon "Nobody" 1]},
    {name := "Grave",cool := 1,effects := [Act.give {name := "stone",skips := 100,when := .hurt,counter := some "Nope",against := [("son",50)],values := [(4,10)]} 0]}]
  kinds := #[{name := "Hero",health := 10,values := #[1],caps := #[20],skills := [(1,"Nova"),(2,"Hit"),(1,"Slap"),(1,"Grave")],resists := [("moon",50)],habits := [{skill := "Hit"}],phases := [{below := 20,effects := []},{below := 60,effects := []}]}]}
#guard flawed.issues == [.twice "Hit",.empty "Hit",.dear "Nova",.unused "Spare",.noValue "Spare" 7,.noPool "Spare" 3,.noKind "Spare" "Nobody",.noSkill "Hero" "Slap",.short "Hero",.helpless "Hero",.noElement "Hero" "moon",.phases "Hero",
  .silent "Hero" "Nova",.silent "Hero" "Slap",.silent "Hero" "Grave",.noValue "stone" 4,.noElement "stone" "son",.noSkill "stone" "Nope",.uncounted "stone",.forever "stone",.idleHook "ghost"]
#guard ({Classic.dungeon with party := [("Sage",1),("Nobody",1)],bag := [("Spark",1)],slots := 1,stops := [.fight [("Sun Eater",1)]]} : Journey).issues == [.noKind "Nobody",.noKind "Sun Eater",.noItem "Spark",.crowded]
-- An enemy that no attack of the party can hurt.
def wall : Rules := {Down.rules with kinds := Down.rules.kinds.push {name := "Wall",health := 10,values := #[1,1,1],skills := [(1,"Bolt")],resists := [("volt",0)]}}
#guard ({rules := wall,party := [("Wall",1)],stops := [.fight [("Wall",1)]]} : Journey).issues == [.endless 0 "Wall"] && ({rules := wall,party := [("Rook",1)],stops := []} : Journey).issues == [.noFight]
end GamelibTest.PartyBattle
