import Gamelib.Simulation.PartyBattle

/-! A catalog of the kinds of skills, traits and things that large games with battles from a menu use: mirrors, wounds that do not heal, layers on the ground, blows that come later, gifts to the next unit,
changes of stages, elements and traits, dances and more. Each kind has a case that works and a case that must not work. -/

namespace GamelibTest.PartyBattleCatalog
open Gamelib Gamelib.Lab Gamelib.PartyBattle

def dice : Dice := .ofSeed 5
def trait (name : String) : State := {name,group := "trait",good := true,shown := false}
def thing (name : String) : State := {name,group := "thing",good := true,shown := false}
def onSide (s : State) (on : Spot) (turns : Nat := 0) : Effect := {act := .give s turns,on}
def mine (act : Act) : Effect := {act,on := .user}

/-! ## The content -/

def mirror : State := {name := "mirror",good := true,mirrors := ["calm","spark"],when := .round}
def wound : State := {name := "wound",heals := 50}
def curse : State := {name := "curse",heals := 0}
def spring : State := {name := "spring",good := true,pulse := 20,when := .round}
def thorns : State := {name := "thorns",group := "ground",most := 3,whole := 24,enter := -3,layers := [-4,-6],spares := ["gale"]}
def shards : State := {name := "shards",group := "ground",enter := -10,sharp := "stone"}
def wall : State := {name := "wall",group := "wall",good := true,takes := 50}
def rain : State := {name := "rain",group := "weather"}
def grip : State := {name := "grip",locks := true}
/-- A blow that comes at the end of the round after the next one. The giver need not stand on the field then. -/
def omen : State := {name := "omen",when := .round,remains := true}
def wish : State := {name := "wish",when := .round,remains := true,good := true,last := 50}
def song : State := {name := "song",when := .round,last := -100}
def rules : Rules := {
  values := #["force","skin","swift"],speed := 2,tempo := .together,swaps := true,lapses := true,amount := fun h => h.ratio 0 1
  factor := fun e u => u.kinds.foldl (init := 100) fun p k => match e,k with | "stone","gale" => 2*p | "stone","iron" => p/2 | "spark","stone" => 0 | "spark","gale" => 2*p | _,_ => p
  turns := fun b i s n => if s.group == "weather" && (b.unit i).has "wet stone" then n+3 else n
  slips := fun b i => (b.unit i).kinds.contains "gloom"
  hooks := [
    {state := "omen",on := .ends,does := [Act.harm 60],giver := true,like := some "Star Fall"},
    {state := "dancer",on := .watches,does := [Act.mimic],when_ := fun b _ _ => match b.deed.order with | .use k _ _ => k == 9 | _ => false},
    {state := "greedy",on := .raised,does := [mine (.stage 2 1)],when_ := fun b _ _ => b.deed.order != .pass},
    {state := "berry",on := .hurt,does := [mine (.part 25)],when_ := fun b p _ => match p with | .unit i => (b.unit i).share ≤ 50 | _ => false,spends := true},
    {state := "harvest",on := .round,does := [mine (.regain "thing")]},
    {state := "last word",on := .falls,does := [Act.fall]}]
  skills := #[{name := "Hit",tags := ["touch"],effects := [Act.harm 40]},{name := "Bolt",element := "spark",effects := [Act.harm 40]},{name := "Dread",tags := ["calm"],effects := [Act.stage 0 (-2)]},
    {name := "Pierce",tags := ["calm"],pierces := true,effects := [Act.stage 0 (-2)]},{name := "Mirror",aim := .self,effects := [Act.give mirror 1]},{name := "Mend",aim := .self,effects := [Act.part 50]},
    {name := "Thorns",aim := .foes,tags := ["calm"],effects := [onSide thorns .theirs]},{name := "Shards",aim := .self,effects := [onSide shards .theirs]},{name := "Star Fall",element := "stone",effects := [Act.give omen 2]},
    {name := "Dance",aim := .self,effects := [Act.stage 0 1]},{name := "Wish",aim := .self,effects := [Act.give wish 2]},{name := "Song",aim := .everyone,effects := [Act.give song 2,mine (.give song 2)]},
    {name := "Sweep",aim := .self,effects := [{act := .lift ["ground"],on := .ours}]},{name := "Clear Air",aim := .self,effects := [{act := .lift [],on := .ours},{act := .lift [],on := .theirs},{act := .lift ["weather"],on := .field}]},
    {name := "Turn Court",aim := .self,effects := [mine (.exchange ["ground","wall"])]},{name := "Wall",aim := .self,effects := [onSide wall .ours 5]},{name := "Rain",aim := .self,effects := [onSide rain .field 5]},
    {name := "Level",aim := .everyone,effects := [Act.restage .clear,mine (.restage .clear)]},{name := "Upside",effects := [Act.restage .flip]},{name := "Mimic Mood",effects := [Act.restage .copy]},
    {name := "Swap Mood",effects := [Act.restage .swap]},{name := "Take Mood",effects := [Act.restage .steal,Act.harm 10]},{name := "Soak",effects := [Act.retype ["brine"]]},
    {name := "Rust",effects := [Act.retype ["iron"] (some [])]},{name := "Give Things",effects := [Act.barter "thing" true]},{name := "Seed",effects := [Act.imbue (trait "dull")]},{name := "Step",aim := .self,effects := [Act.row 1]},
    {name := "Grip",effects := [Act.give grip 0]},{name := "Wear",effects := [Act.copy]},{name := "Echo",aim := .other,effects := [Act.mimic]},{name := "Once More",aim := .other,effects := [Act.redo]}]
  kinds := #[{name := "Fox",health := 100,values := #[10,10,12],skills := []},{name := "Owl",kinds := ["gale"],health := 100,values := #[10,10,9],skills := []},
    {name := "Bear",kinds := ["iron"],health := 100,values := #[20,10,5],skills := []},{name := "Wisp",kinds := ["gloom"],health := 100,values := #[10,10,3],skills := []}]}
def ready : Rules := {rules with kinds := rules.kinds.map fun k => {k with skills := rules.skills.toList.map fun s => (1,s.name)}}
def loose : List String := ["dancer","greedy","berry","harvest","last word"]
#guard ready.issues loose == []
-- A mirror and a sharp ground name elements, and a hook names a skill.
#guard let bad (s : State) : Rules := {ready with skills := ready.skills.push {name := "Hit 2",effects := [Act.give s 1]}}
  (bad {name := "x",mirrors := ["sun"]}).issues ("Hit 2" :: loose) == [.noElement "x" "sun"] && (bad {name := "x",sharp := "sun"}).issues ("Hit 2" :: loose) == [.noElement "x" "sun"]
#guard ({ready with hooks := {state := "omen",on := .ends,like := some "Nope"} :: ready.hooks} : Rules).issues loose == [.noSkill "omen" "Nope"]

/-- The first side has the units 0 to 2, and the second one the units 3 to 5. -/
def start (mine theirs : List String) (slots : Nat := 1) : Battle := ready.start (mine.map (ready.make · 1 0) ++ theirs.map (ready.make · 1 1)) dice #[{slots},{slots}]
def b : Battle := start ["Fox","Owl","Bear"] ["Fox","Owl","Bear"]
def pairs : Battle := start ["Fox","Owl","Bear"] ["Fox","Owl","Bear"] 2
def use (name : String) (t : Nat) : Order := .use ((ready.skillOf name).getD 1000) t
def still : Brains := fun _ => {order := fun _ _ _ => .pass}
/-- One whole round. Units without an order pass. The first unit of a bench takes a free place. -/
def round (b : Battle) (l : List (Nat × Order) := []) (r : Rules := ready) : Battle :=
  let b := Turns.run (·.queue.isEmpty) (r.step still) 20 (r.arrange {b with begun := true,choosing := true} (b.active.map fun i => (i,(l.lookup i).getD .pass)))
  if b.result.isSome then b else r.endRound still b
def has (b : Battle) (i : Nat) (s : State) : Battle := b.change i fun u => {u with states := u.states ++ [{state := s,innate := true}]}
def out (b : Battle) (i : Nat) : Nat := 100-(b.unit i).health
def stage (b : Battle) (i v : Nat) : Int := (b.unit i).stages.getD v 0
def lies (b : Battle) (s : Nat) (name : String) : Bool := (b.side s).states.any (·.state.name == name)

/-! ## Mirrors and wounds -/

-- Skills with the word go back to their user. Others pass, and a piercing one too.
#guard let c := round b [(3,use "Mirror" 3),(0,.pass)]; !(c.unit 3).has "mirror"
def glass : Battle := has b 3 mirror
#guard let c := round glass [(0,use "Dread" 3)]; stage c 0 0 == -2 && stage c 3 0 == 0
#guard let c := round glass [(0,use "Bolt" 3)]; out c 0 == 40 && out c 3 == 0
#guard let c := round glass [(0,use "Hit" 3)]; out c 0 == 0 && out c 3 == 40
#guard stage (round glass [(0,use "Pierce" 3)]) 3 0 == -2
-- Thorns for the other side fall on the own side. Two mirrors do not play ball.
#guard let c := round glass [(0,use "Thorns" 3)]; lies c 0 "thorns" && !lies c 1 "thorns"
#guard let c := round (has glass 0 mirror) [(0,use "Dread" 3)]; stage c 0 0 == -2 && stage c 3 0 == 0
-- Half of the health, and none of it. States and skills heal alike.
def hurt : Battle := b.change 0 (·.lose 80)
#guard [hurt,has hurt 0 wound,has hurt 0 curse].map (fun b => out (round b [(0,use "Mend" 0)]) 0) == [30,55,80]
#guard [hurt,has hurt 0 wound,has hurt 0 curse].map (fun b => out (round (has b 0 spring)) 0) == [60,70,80]

-- Only blows hurt a calm unit: no poison, no thorns under its feet and no recoil. The end of a song still takes it.
def calm : State := {trait "calm mind" with unhurt := true}
def sting : State := {name := "sting",pulse := -20,when := .round}
#guard out (round (has (has b 0 calm) 0 sting)) 0 = 0 && out (round (has b 0 sting)) 0 = 20 && out (round (has (has b 0 calm) 0 sting) [(3,use "Hit" 0)]) 0 = 40
#guard let c := has {b with sides := b.sides.modify 0 fun s => {s with states := [{state := thorns}]}} 1 calm; out (round c [(0,.swap 1)]) 1 = 0 && out (round c [(0,.swap 2)]) 2 = 12
#guard let r := {ready with skills := ready.skills.push {name := "Wild",effects := [Act.harm 40,mine (.share (-50))]}}
  let hit : List (Nat × Order) := [(0,.use (r.skills.size-1) 3)]
  let known (b : Battle) := b.change 0 fun u => {u with skills := u.skills.push (r.skills.size-1),uses := u.uses.push 0,cool := u.cool.push 0}
  out (round (known b) hit r) 0 = 20 && out (round (known (has b 0 calm)) hit r) 0 = 0
#guard ((round (round (has b 0 calm) [(3,use "Song" 0)])).unit 0).health = 0

-- Exact thirds, of the full health and of the damage. A percentage gives another number.
def more (l : List Skill) : Rules := {ready with skills := ready.skills ++ l.toArray}
def learned (r : Rules) (b : Battle) : Battle := b.change 0 fun u => {u with most := 160,health := 40,skills := u.skills ++ (List.range' ready.skills.size (r.skills.size-ready.skills.size)).toArray,uses := u.uses ++ #[0,0,0],cool := u.cool ++ #[0,0,0]}
def thirds : Rules := more [{name := "Third",aim := .self,effects := [Act.part 1 3]},{name := "Percent",aim := .self,effects := [Act.part 33]},{name := "Recoil",effects := [Act.harm 40,mine (.share (-1) 3)]}]
#guard (List.range 3).map (fun k => ((round (learned thirds b) [(0,.use (ready.skills.size+k) (if k = 2 then 3 else 0))] thirds).unit 0).health) == [93,92,27]
-- A thing that saves its owner from a blow on full health is gone then, and a trait stays. On less health nothing helps.
def saver (group : String) (spent : Bool) : State := {name := "saver",group,good := true,holds := true,spent}
def frail (s : State) (lost : Nat := 0) : Battle := (has b 3 s).change 3 fun u => {u with most := 30,health := 30-lost}
#guard let c := round (frail (saver "thing" true)) [(0,use "Hit" 3)]; (c.unit 3).health = 1 && !(c.unit 3).has "saver" && (c.unit 3).spent.length = 1 && ((round (c.change 3 fun u => {u with health := 30}) [(0,use "Hit" 3)]).unit 3).health = 0
#guard let c := round (frail (saver "trait" false)) [(0,use "Hit" 3)]; (c.unit 3).health = 1 && (c.unit 3).has "saver" && ((round (frail (saver "thing" true) 1) [(0,use "Hit" 3)]).unit 3).health = 0
-- A surprise works only in the first turn after an arrival: at the start and again after a change of places.
def surprise : Rules := {ready with skills := ready.skills.map fun s => if s.name == "Hit" then {s with needs := fun b i => b.debut i} else s}
#guard let hit (b : Battle) (i : Nat) := round b [(i,use "Hit" 3)] surprise; let c := hit b 0; out c 3 = 40 && out (hit c 0) 3 = 40 && 40 < out (hit (round c [(0,.swap 1)] surprise) 1) 3
-- The other side does not see a hidden trait that is away for a while, but it knows a thing that saved its owner.
#guard let c := round (has b 3 (trait "greedy")) [(0,use "Seed" 3)]; (c.unit 3).aside.length = 1 && ((ready.view c 0 dice).unit 3).aside.isEmpty && ((ready.view c 1 dice).unit 3).aside.length = 1
#guard let c := round (frail (saver "thing" true)) [(0,use "Hit" 3)]; ((ready.view c 0 dice).unit 3).spent.length = 1
-- The trait saves the owner first, and the thing waits.
#guard let c := round (has (frail (saver "trait" false)) 3 {saver "thing" true with name := "sash"}) [(0,use "Hit" 3)]; (c.unit 3).health = 1 && (c.unit 3).has "sash"

/-! ## The ground and the sides -/

-- Three layers, not four. A bird does not feel them.
def layers (n : Nat) : Battle := (List.range n).foldl (fun b _ => round b [(0,use "Thorns" 3)]) (start ["Fox"] ["Fox","Bear","Owl"])
#guard (List.range 5).map (fun n => out (round (layers n) [(1,.swap 2)]) 2) == [0,12,16,25,25] && out (round (layers 2) [(1,.swap 3)]) 3 == 0
-- Sharp stones hurt by their element.
#guard let c := round (start ["Fox"] ["Fox","Bear","Owl"]) [(0,use "Shards" 0)]; out (round c [(1,.swap 2)]) 2 == 5 && out (round c [(1,.swap 3)]) 3 == 20
-- Sweep the own ground, clear everything, or turn the court round.
def covered : Battle := round (round b [(0,use "Thorns" 3),(3,use "Shards" 3)]) [(0,use "Rain" 0),(3,use "Wall" 3)]
#guard lies covered 1 "thorns" && lies covered 0 "shards" && lies covered 1 "wall" && covered.field.length == 1
#guard let c := round covered [(3,use "Sweep" 3)]; !lies c 1 "thorns" && lies c 1 "wall" && lies c 0 "shards"
#guard let c := round covered [(3,use "Clear Air" 3)]; (c.side 0).states.isEmpty && (c.side 1).states.isEmpty && c.field.isEmpty
#guard let c := round covered [(3,use "Turn Court" 3)]; lies c 0 "thorns" && lies c 0 "wall" && lies c 1 "shards" && c.field.length == 1
-- A thing makes the weather longer, and nothing else.
#guard let left (b : Battle) := (round b [(0,use "Rain" 0)]).field.map (·.left); left b == [some 4] && left (has b 0 (thing "wet stone")) == [some 7] && (round (has b 0 (thing "wet stone")) [(0,use "Wall" 0)]).sides[0]!.states.map (·.left) == [some 4]
-- A ghost slips out of a grip.
#guard let c := round b [(0,use "Grip" 3)]; !ready.canLeave c 3 && let g := round (start ["Fox"] ["Wisp","Bear"]) [(0,use "Grip" 1)]; (g.unit 1).has "grip" && ready.canLeave g 1

/-! ## What stays at the place -/

-- The star hits at the end of the second round, with the element of its skill, also when the caster sits on the bench or has fallen.
#guard let c := round b [(0,use "Star Fall" 3)]; out c 3 == 0 && out (round c) 3 == 60 && out (round c [(0,.swap 1)]) 3 == 60 && out (round (c.change 0 (·.lose 95)) [(3,use "Hit" 0)]) 3 == 60
-- It hits the one who stands there then: a bird takes twice as much.
#guard let c := round (round b [(0,use "Star Fall" 3)]) [(3,.swap 4)]; out c 3 == 0 && (c.unit 4).health == 0
#guard let c := round (round (b.change 3 (·.lose 95)) [(0,use "Star Fall" 3),(3,use "Hit" 0)]) [(3,.swap 5)]; out c 5 == 30
-- The wish heals the next unit too.
#guard let w := round (b.change 1 (·.lose 80)) [(0,use "Wish" 0)]; out (round w [(0,.swap 1)]) 1 == 30 && out (round w [(0,.pass)]) 1 == 80
-- After a fall, the place waits for the next unit and goes on to count.
#guard let w := round (b.change 0 (·.lose 95)) [(0,use "Wish" 0),(3,use "Hit" 0)]; w.active (·.side == 0) == [1] && (w.unit 1).has "wish" == false && (w.side 0).left == []
-- The song takes all who heard it and stayed.
#guard let c := round b [(0,use "Song" 3)]; let d := round c [(3,.swap 4)]; (d.unit 0).health == 0 && (d.unit 3).health == 100 && (d.unit 4).health == 100

/-! ## Stages -/

def moods : Battle := (b.change 0 fun u => {u with stages := #[-2,0,1]}).change 3 fun u => {u with stages := #[3,-1,0]}
def after (name : String) (t : Nat := 3) : List (Array Int) := let c := round moods [(0,use name t)]; [(c.unit 0).stages,(c.unit 3).stages]
#guard after "Level" == [#[0,0,0],#[0,0,0]] && after "Upside" == [#[-2,0,1],#[-3,1,0]] && after "Mimic Mood" == [#[3,-1,0],#[3,-1,0]] && after "Swap Mood" == [#[3,-1,0],#[-2,0,1]] && after "Take Mood" == [#[1,0,1],#[0,-1,0]]
-- The blow comes after the theft and feels it: 10 with 15 against 6.
#guard out (round moods [(0,use "Take Mood" 3)]) 3 == 25
-- An unmoved unit feels no stage of the other one, on both sides of a blow. Its own stages still count.
def calm_ : State := {trait "unmoved" with unmoved := true}
#guard let m := moods.change 0 fun u => {u with stages := #[2,0,0]}; out (round m [(0,use "Hit" 3)]) 3 == 100 && out (round (has m 3 calm_) [(0,use "Hit" 3)]) 3 == 66 && out (round (has m 0 calm_) [(0,use "Hit" 3)]) 3 == 80
-- A greedy unit gains from its rise, and it does not go on for ever.
#guard let c := round (has b 0 (trait "greedy")) [(0,use "Dance" 0)]; stage c 0 0 == 1 && 1 ≤ stage c 0 2 && stage c 0 2 ≤ 6 && stage (round (has b 0 (trait "greedy")) [(3,use "Dread" 0)]) 0 2 == 0

/-! ## Elements, traits and things -/

#guard let c := round b [(0,use "Soak" 3)]; (c.unit 3).kinds == ["brine"] && ((round c [(3,.swap 4)]).unit 3).kinds == []
-- A second change does not forget the first self, and a copy gives it back too.
#guard let c := round (round b [(0,use "Soak" 3)]) [(0,use "Rust" 3)]; (c.unit 3).kinds == ["iron"] && ((round c [(3,.swap 4)]).unit 3).kinds == [] && let d := round c [(3,use "Wear" 0)]; (d.unit 3).self.isSome && ((round d [(3,.swap 4)]).unit 3).kinds == []
-- An exchange of things stays after a change of places, and one of the usual kind does not.
def goods : Battle := has (has b 0 (thing "stick")) 3 (thing "crown")
#guard let c := round (round goods [(0,use "Give Things" 3)]) [(0,.swap 1),(3,.swap 4)]; (c.unit 0).has "crown" && !(c.unit 0).has "stick" && (c.unit 3).has "stick"
#guard let c := round (has b 0 (thing "stick")) [(0,use "Give Things" 3)]; !(c.unit 0).has "stick" && (c.unit 3).has "stick"
-- A lent trait works until the unit leaves.
#guard let c := round (has b 3 (trait "greedy")) [(0,use "Seed" 3)]; (c.unit 3).has "dull" && !(c.unit 3).has "greedy" && let d := round c [(3,.swap 4)]; (d.unit 3).has "greedy" && !(d.unit 3).has "dull"
-- A berry works once. A unit with a harvest finds it again, but not while it has another thing.
def bush : Battle := has b 3 (thing "berry")
#guard let c := round (bush.change 3 (·.lose 20)) [(0,use "Hit" 3)]; out c 3 == 35 && !(c.unit 3).has "berry" && (c.unit 3).spent.length == 1
#guard let c := round (has (bush.change 3 (·.lose 20)) 3 (trait "harvest")) [(0,use "Hit" 3)]; (c.unit 3).has "berry" && (c.unit 3).spent.isEmpty
#guard let c := round (has (has b 3 (thing "stick")) 3 (trait "harvest")) [(0,use "Hit" 3)]; !(c.unit 3).has "berry"
-- The last word takes the one who felled its owner.
#guard let c := round (has (b.change 3 (·.lose 95)) 3 (trait "last word")) [(0,use "Hit" 3)]; (c.unit 0).health == 0 && (c.unit 3).health == 0
#guard ((round b [(0,use "Step" 0)]).unit 0).row == 1

/-! ## Skills of others -/

-- A dancer joins each dance of the others, once, without costs. Two dancers do not go on for ever.
#guard let c := round (has pairs 4 (trait "dancer")) [(0,use "Dance" 0)]; stage c 0 0 == 1 && stage c 4 0 == 1 && stage c 1 0 == 0 && (c.unit 4).turns == 1
#guard let c := round (has (has pairs 4 (trait "dancer")) 1 (trait "dancer")) [(0,use "Dance" 0)]; [0,1,3,4].map (stage c · 0) == [1,1,0,1]
#guard stage (round (has pairs 4 (trait "dancer")) [(0,use "Hit" 3)]) 4 0 == 0
-- An echo works the last skill of the partner at the same target.
#guard let c := round pairs [(0,use "Hit" 4),(1,use "Echo" 0)]; out c 4 == 80 && out (round pairs [(1,use "Echo" 0)]) 4 == 0
-- Units that repeat each other stop after one skill. The round ends, and a normal skill still comes a second time.
#guard ["Echo","Once More"].all fun x => ["Echo","Once More"].all fun y =>
  let c := {pairs with begun := true,choosing := true}; let c := round c [(0,use x 3),(3,use y 0),(1,use x 4),(4,use y 1)]; let l := c.active.map fun i => (i,use (if i < 3 then x else y) (if i < 3 then i+3 else i-3))
  (Turns.run (·.queue.isEmpty) (ready.step still) 60 (ready.arrange {c with choosing := true} l)).queue.isEmpty
#guard let c := round pairs [(0,use "Hit" 4)]; out (round c [(1,use "Once More" 0)]) 4 == 80

/-! ## Traits that change the own skills, and traits between units -/

/-- `Rules.recast` gives a unit its own form of a skill. `Rules.drain` makes an order cost more uses. -/
def forms : Rules := {ready with
  recast := fun b i s =>
    let on (n : String) : Bool := (b.unit i).has n
    let s := if on "gale skin" && s.element.isEmpty then {s with element := "gale"} else s
    let s := if on "quick calm" && s.tags.contains "calm" then {s with priority := s.priority+1} else s
    let s := if on "long arm" then {s with tags := s.tags.filter (· != "touch")} else s
    if on "twin" then {s with effects := s.effects.map fun e => match e.act with | .harm p 1 0 => {e with act := .harm p 2} | _ => e} else s
  drain := fun b _ j _ => if (b.unit j).has "press" then 2 else 1
  factor := fun e u => if e == "gale" then (if u.kinds.contains "gloom" then 200 else if u.kinds.contains "iron" then 0 else 100) else rules.factor e u
  hooks := ready.hooks ++ [
    {state := "prickle",on := .hurt,does := [Act.part (-10)],when_ := fun b _ _ => match b.deed.order with | .use k _ _ => (ready.skill k).tags.contains "touch" && !(b.unit b.deed.user).has "long arm" | _ => false},
    -- Every second turn is lost.
    {state := "sloth",on := .acts,does := [mine (.give {name := "loafing",skips := 100,when := .closes} 1)],when_ := fun b _ _ => b.deed.order != .pass},
    {state := "defiant",on := .lowered,does := [mine (.stage 0 2)]},
    {state := "timid",on := .hurt,does := [mine .retreat],when_ := fun b p _ => match p with | .unit i => let u := b.unit i; u.share ≤ 50 && 100*(u.health+b.deed.damage) > 50*u.most | _ => false},
    {state := "tracer",on := .enters,run := fun b p _ => match p with
      | .unit i => match (b.foes i).head?.bind fun j => (b.unit j).states.find? (·.state.group == "trait") with
        | some a => ready.apply b i i 0 default (.imbue a.state)
        | none => b
      | _ => b},
    {state := "gas",on := .enters,run := fun b p _ => match p with | .unit i => (b.active.filter (· != i)).foldl (fun b j => ready.apply b i j 0 default (.hush ["trait"])) b | _ => b},
    {state := "doomed",on := .hurt,does := [Act.give song 2,mine (.give song 2)]}]}
def with_ (l : List (Nat × String)) (b : Battle := b) : Battle := l.foldl (fun b (i,n) => has b i (trait n)) b
def fight (b : Battle) (l : List (Nat × Order)) : Battle := round b l forms
-- The element of the user counts for the damage, and only for that unit.
def wisp : Battle := start ["Fox"] ["Wisp"]
def iron : Battle := start ["Fox"] ["Bear"]
#guard out (fight wisp [(0,use "Hit" 1)]) 1 = 40 && out (fight (with_ [(0,"gale skin")] wisp) [(0,use "Hit" 1)]) 1 = 80 && out (fight (with_ [(1,"gale skin")] wisp) [(0,use "Hit" 1)]) 1 = 40
#guard out (fight (with_ [(0,"gale skin")] iron) [(0,use "Hit" 1)]) 1 = 0 && out (fight (with_ [(0,"gale skin")] iron) [(0,use "Bolt" 1)]) 1 = 40
-- The computer player knows its own form.
#guard let p (b : Battle) := forms.pointsOf b 0 (use "Hit" 1); p wisp < p (with_ [(0,"gale skin")] wisp) && p (with_ [(0,"gale skin")] iron) < p iron
-- A calm skill of the slow unit comes first, and a blow does not.
#guard let last := (b.change 3 fun u => {u with health := 1,values := #[10,10,1]}); let b := with_ [(3,"quick calm")] last
  stage (fight b [(0,use "Hit" 3),(3,use "Dread" 0)]) 0 0 = -2 && stage (fight last [(0,use "Hit" 3),(3,use "Dread" 0)]) 0 0 = 0 && out (fight b [(0,use "Hit" 3),(3,use "Hit" 0)]) 0 = 0
#guard out (fight (with_ [(0,"twin")]) [(0,use "Hit" 3)]) 3 = 80 && out (fight (with_ [(3,"prickle")]) [(0,use "Hit" 3)]) 0 = 10 && out (fight (with_ [(3,"prickle"),(0,"long arm")]) [(0,use "Hit" 3)]) 0 = 0
-- Uses go twice as fast against one trait. The last use still works.
#guard let r : Rules := {forms with skills := forms.skills.modify 0 ({· with uses := 5})}
  let left (b : Battle) (n : Nat) : Nat := ((n.repeat (fun b => round (b.change 3 ({· with health := 100})) [(0,use "Hit" 3)] r) (b.change 0 fun u => {u with uses := u.uses.set! 0 5})).unit 0).uses.getD 0 9
  (List.range 4).map (left b) == [5,4,3,2] && (List.range 4).map (left (with_ [(3,"press")])) == [5,3,1,0]
-- It works in every second turn.
#guard let turn (b : Battle) := fight b [(0,use "Hit" 3)]; let x := with_ [(0,"sloth")] (b.change 3 ({· with health := 400,most := 400})); let lost (n : Nat) : Nat := 400-((n.repeat turn x).unit 3).health; (List.range 5).map lost == [0,40,40,80,80]
-- An enemy lowers a value, and it comes back stronger. The own side does not count.
#guard stage (fight (with_ [(3,"defiant")]) [(0,use "Dread" 3)]) 3 0 = 0 && stage (fight b [(0,use "Dread" 3)]) 3 0 = -2
-- It leaves when a blow takes it through the half, and not above it or below it.
#guard let after (h : Nat) := ((fight ((with_ [(3,"timid")]).change 3 ({· with health := h})) [(0,use "Hit" 3)]).unit 3).here; after 100 && !after 80 && after 45
-- The trait of the enemy, until the unit leaves the field. Without a trait nothing changes.
#guard let c := fight (with_ [(1,"tracer"),(3,"prickle")]) [(0,.swap 1)]; let d := fight c [(1,.swap 0)]; (c.unit 1).has "prickle" && !(c.unit 1).has "tracer" && (d.unit 1).has "tracer" && !(d.unit 1).has "prickle"
#guard (fight (with_ [(1,"tracer")]) [(0,.swap 1)] |>.unit 1).has "tracer"
#guard let c := fight (with_ [(1,"gas"),(3,"prickle")]) [(0,.swap 1)]; !(c.unit 3).has "prickle" && out (fight c [(1,use "Hit" 3)]) 1 = 0
-- Both fall later, and a change of places saves one of them.
#guard let c := fight (with_ [(3,"doomed")]) [(0,use "Hit" 3)]; let d := fight c []; (c.unit 0).has "song" && ((fight d []).unit 0).health = 0 && ((fight (fight c [(0,.swap 1)]) []).unit 0).health = 100

/-! ## Players and whole battles -/

/-- The best order of `fair` among a few. -/
def picks (b : Battle) (l : List String) (t : Nat) : String :=
  let l := l.map fun n => (n,ready.pointsOf b 0 (use n (if (ready.skill ((ready.skillOf n).getD 1000)).aim == .self then 0 else t)))
  (l.foldl (fun x y => if x.2 < y.2 then y else x) (l.headD ("",0))).1
-- The computer player clears a strong enemy, does not throw a skill at a mirror that it sees, and sweeps only a wall of the other side.
#guard picks moods ["Hit","Swap Mood"] 3 == "Swap Mood" && picks (glass.change 3 fun u => {u with states := u.states.map ({· with known := true})}) ["Bolt","Hit"] 3 == "Hit"
#guard ready.pointsOf covered 0 (use "Clear Air" 0) > ready.pointsOf b 0 (use "Clear Air" 0)
-- It lays thorns only against a side with a bench that feels them, and not a fourth time.
#guard let p (b : Battle) := ready.pointsOf b 0 (use "Thorns" 3); let full := start ["Fox"] ["Fox","Bear","Bear"]; p (start ["Fox"] ["Fox"]) ≤ 0 && 0 < p full && p (layers 3) == p (start ["Fox"] ["Fox"])
-- A change of places helps against a strong element, and not over ground that hurts too much.
#guard let c := (start ["Owl","Bear"] ["Fox"]).change 0 fun u => {u with turns := 2}; let sharp := {c with sides := c.sides.modify 0 fun s => {s with states := [{state := {name := "pit",enter := -50}}]}};
  ready.pointsOf c 0 (.swap 1) != -1000 && ready.pointsOf sharp 0 (.swap 1) == -1000
-- Random battles with all skills, traits and things end, stay in their bounds and come out equal for the same seed.
def wild (n : Nat) : Battle :=
  let traits := [trait "dancer",trait "greedy",trait "harvest",trait "last word",calm_,mirror]
  let things := [thing "berry",thing "wet stone",thing "stick"]
  let b := start ["Fox","Owl","Bear","Wisp"] ["Wisp","Bear","Owl","Fox"] 2
  {(List.range 8).foldl (fun b i => has (has b i (traits.getD ((n+i)%6) default)) i (things.getD ((n*i)%3) default)) b with dice := .ofSeed n,mind := .ofSeed (n+7)}
#guard (List.range 60).all fun n =>
  let e := ready.steps (versus (.chance ready) (.chance ready)) 4000 (wild n)
  let x := ready.play (versus (if n%2 = 0 then .chance ready else .fair ready) (.chance ready)) (wild n)
  let y := ready.play (versus (if n%2 = 0 then .chance ready else .fair ready) (.chance ready)) (wild n)
  e.result.isSome && x.refused == 0 && x.ending == y.ending && x.rounds == y.rounds && x.units.all fun u => u.health ≤ u.most && u.kinds.length ≤ 1 && u.stages.all fun s => -6 ≤ s && s ≤ 6
end GamelibTest.PartyBattleCatalog
