import Gamelib.Tactic.Brief.World.Guard
import Gamelib.World
import Gamelib.World.Check.Pace
import Gamelib.World.Check.Reach

/-! Checks for any world and any list of rules. Each check finds a mistake that somebody planted, and passes without it. -/

open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.Fight Gamelib.World.Check
open Blockout (Vec)

private def person (name side : String) (at_ : Vec) (goods : List (String × Nat) := []) : Thing where
  name
  side
  goods
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.3 1.4,grip := 0}]
  frame := {at_}
  stats := [("walk",5)]
  meters := [("health",⟨30,30,0⟩)]
private def floor : Thing := {name := "floor",frame := {at_ := ⟨0,0,-0.5⟩},parts := #[{shape := .box ⟨40,40,1⟩}]}

/-- The order `punch` takes a few points from the nearest enemy, by chance, times the stat `power`. -/
private def blows : Rule Unit := .of "blows" fun w => Id.run do
  let mut dice := w.dice "blows"
  let mut out := #[]
  for o in w.orders do
    if o.verb != "punch" then continue
    let (k,d) := dice.roll 5
    dice := d
    if let some t := w.thing? o.who then
      if let some (j,_) := (w.near t.at_ 2 fun j _ => w.hostile o.who j)[0]? then
        out := out.push (.hit {source := some o.who,target := j,amount := k.toFloat*w.stat o.who "power" 1})
  return out

private def rules := walk ++ blows ++ trade ++ mortal

/-- Walk to the nearest enemy and strike with `verb`. -/
private def brute (verb : String) : Rule Unit := .each "mind" (0 < ·.legs) fun w i t =>
  let foe := (w.all.filter fun (j,_) => w.hostile i j).foldl (init := (none : Option Vec)) fun m (_,u) =>
    let d := u.at_ - t.at_; if m.all (d.length < ·.length) then some d else m
  match foe with
  | none => #[]
  | some d => if d.flat.length < 1.4 then #[.order {who := i,verb,aim := d}] else #[.order {who := i,verb := "go",aim := d.flat.unit}]

/-- The last side with somebody in the world wins. -/
private def last (sides : List String) (w : World) : Option (List String) :=
  let l := sides.filter fun s => w.all.any fun (_,t) => t.side == s
  if l.length < 2 then some l else none

/-- Three sides on one floor. The seed turns their places. -/
private def start (more : Array Thing) (seed : Nat) : World :=
  let p (k : Nat) : Vec := Vec.heading ((120*k + 37*seed : Nat).toFloat) |>.scale 3 |> (· + ⟨0,0,1.1⟩)
  {things := #[floor,person "a" "x" (p 0),person "b" "y" (p 1),person "c" "z" (p 2)] ++ more}
private def standing (w : World) (s : String) : Float := w.all.foldl (fun n (_,t) => if t.side == s then n + t.level "health" else n) 0
private def fight (verb : String) (more : Array Thing := #[]) :=
  ({rules := rules ++ brute verb,start := start more,limit := 20,over := last ["x","y","z"],sides := ["x","y","z"],worth := standing} : Game _)

/-! ## Runs -/

private def keys (l : List Fault) : List String := l.map (·.key)

-- A whole fight has no problem except the rule that nobody uses.
#guard let g := fight "punch"; keys (g.faults (g.look [1,2])) == ["rule trade"]
-- A typing mistake in a verb, a boat that nobody uses, goods that nobody moves, and a game without an end.
#guard let g := fight "punhc" #[{name := "boat",stats := [("seats",2)],goods := [("rope",1)]}]
  keys (g.faults (g.look [1] {still := 30})) == ["rule blows","rule trade","rule mortal health","verb punhc","thing boat","meter health","good rope","game end"]
-- Somebody walks off the floor and falls out of the world. Somebody else runs against a wall.
private def hold (who : Id) (o : Order) : Rule Unit := .of s!"hold {who} {o.verb}" fun _ => #[.order {o with who}]
private def walks (things : Array Thing) (places : List Place := []) : List String :=
  let g : Game _ := {rules := walk ++ hold 0 {who := 0,verb := "go",aim := ⟨1,0,0⟩},start := fun _ => {things},limit := 12,over := fun w => if 11 < w.time then some [] else none}
  keys (g.faults (g.look [0] {room := 30,still := 4,places}))
#guard walks #[person "a" "" ⟨15,0,1.1⟩,floor] == ["lost a","meter health"]
#guard walks #[person "a" "" ⟨0,0,1.1⟩,floor,{name := "wall",frame := {at_ := ⟨3,0,1⟩},parts := #[{shape := .box ⟨0.2,9,3⟩}]}] [⟨"near",⟨2,0,1⟩,1⟩,⟨"far",⟨9,0,1⟩,1⟩] ==
  ["held a","place far","meter health"]
-- Two rules with one name.
#guard let g : Game _ := {rules := walk ++ walk,start := fun _ => {things := #[floor]},over := fun _ => none,limit := 1}; (keys (g.faults (g.look [0]))).contains "double walk"

/-! ## Trials with any number of sides -/

private def strong := ({fight "punch" with start := fun k => let w := start #[] k; {w with things := w.things.modify 1 fun t => {t with stats := ("power",3) :: t.stats}}} : Game _)
#guard (strong.claim "x" 20 (·.above (1/2))).verdict && !((fight "punch").claim "x" 20 (·.above (1/2))).verdict
#guard let r := (fight "punch").results 4; r.all (·.won.isSome) && (unfinished r).won == 0 && ((fight "punhc").play 1).won.isNone
-- Stored trials of `Lab` take a game as it is.
#guard let rows : List (Lab.Stored Float) := [{name := "power",setup := 3,games := 4,won := 0,head := 0}]
  (Lab.StoredTrials.measure rows (fun _ k => strong.wins "x" k) 4).map (·.1) == ["power"]
-- The same game with players of `Lab` in the seats. The player of `a` strikes, and the others stand still.
private def seats : List String := ["a","b","c"]
private def table := (({fight "punch" with rules := rules} : Game _)).party seats 0.25 fun w i => (w,i)
private def active : Lab.Player (World × Id) Move := .rule "active" fun (w,i) =>
  (((w.all.filter fun (j,_) => w.hostile i j)[0]?).bind fun (_,u) => (w.thing? i).map (u.at_ - ·.at_)).map fun d =>
    if d.flat.length < 1.4 then {once := #[{who := 0,verb := "punch",aim := d}]} else {hold := #[{who := 0,verb := "go",aim := d.flat.unit}]}
#guard let g := ({fight "punch" with rules := rules} : Game _)
  (table.play #[active] (g.both 1) (.ofSeed 1) 120).won == some [0] && (table.play #[] (g.both 1) (.ofSeed 1) 20).won == none

-- Choices: three times the power is always the best, and no power at all is dead. With one power for all, nobody is the best.
private def armed (power : Float) (rival : Float) (seed : Nat) : Bool :=
  ({strong with start := fun k => let w := start #[] k; {w with things := w.things.mapIdx fun i t => {t with stats := ("power",if i == 1 then power else rival) :: t.stats}}} : Game _).wins "x" seed
#guard let r := Rates.of [("hammer",(3:Float)),("fist",1),("straw",0)] [("weak",(0.5:Float)),("even",1)] 20 armed; r.best == ["hammer"] && (r.dead).map (·.1) == ["fist","straw"]
#guard keys (Rates.of [("one",(1:Float)),("other",1)] [("even",(1:Float))] 20 armed).faults == []
#guard keys (Rates.of [("one",(1:Float))] [("even",(1:Float))] 2 armed).faults == ["choices games"]

/-! ## Situations -/

/-- A hall with a shop and a door. A coin buys a key or a cake, and the door wants the key. `goal` is the good `prize`. -/
private def hall (coins : Nat) (mint : Bool := false) := ({
  rules := trade ++ Rule.of "hall" fun w => w.orders.flatMap fun o =>
    let pay (a b : String) : Change := .deal [⟨some o.who,none,a,1⟩,⟨none,some o.who,b,1⟩]
    match o.verb with
    | "buy" => #[pay "coin" o.what]
    | "sell" => #[pay o.what "coin"]
    | "open" => #[pay "key" "prize"]
    | "mint" => if mint then #[.deal [⟨none,some o.who,"coin",1⟩]] else #[]
    | _ => #[]
  start := {things := #[{name := "a",goods := [("coin",coins)]}]}
  choices := #[.once "buy the key" 0.1 #[{who := 0,verb := "buy",what := "key"}],.once "buy a cake" 0.1 #[{who := 0,verb := "buy",what := "cake"}],
    .once "open" 0.1 #[{who := 0,verb := "open"}]] ++ if mint then #[.once "mint" 0.1 #[{who := 0,verb := "mint"}]] else #[]
  key w := ", ".intercalate (((w.things.getD 0 default).goods.filter fun (g,_) => !(mint && g == "coin")).map fun (g,n) => s!"{n} {g}")
  goal w := 0 < (w.things.getD 0 default).count "prize"
  most := 60} : Search _)
-- With one coin, a cake is a dead end. Two coins do not help somebody who buys two cakes. The way to the prize is certain.
#guard let x := hall 1; let f := x.explore; (x.reach? f).map x.names == some ["buy the key","open"] && keys (f.faults x) == ["stuck 1 cake"]
#guard let x := hall 2; keys (x.explore.faults x) == ["stuck 2 cake"]
-- Without a coin nobody gets there. A mint makes coins without end, unless the design wants it.
#guard let x := hall 0; (keys (x.explore.faults x)).contains "search goal"
#guard let x := hall 1 true; let f := x.explore; (keys (f.faults x)).contains "loop coin" && !(keys (f.faults x ["coin"])).contains "loop coin"
example {f : Found} {way : List Nat} (h : (hall 1).reach? f = some way) : (hall 1).goal ((hall 1).replay way).1 = true := (hall 1).reach?_sound h

/-! ## Pace -/

#guard let x := (fight "punch").look [1]
  keys (({quiet := 0.5,crowd := 2,within := 1} : Pace).faults x) == ["pace quiet","pace crowd"] && keys (({counts := (·.kind == "gone")} : Pace).faults x) == []
-- The standing changes at second 2 and then for a long time no more.
#guard ({won := none,seconds := 9,course := #[#[1,1],#[1,1],#[2,1],#[2,1],#[2,1],#[2,1]],last := {}} : Result).stalls 3 == [(2,6)]
-- The one who led after half of the game won each time in the first list, and never in the second one.
private def led (winner : String) : Result := {won := some [winner],seconds := 2,course := #[#[0,0],#[3,1],#[9,1]],last := {}}
#guard (leaders ["x","y"] (1/2) [led "x",led "x"]).rate == 1 && (leaders ["x","y"] (1/2) [led "y"]).rate == 0

/-! ## Habits -/

private def shown : Seen := (fight "punch").look [1,2]
-- Nobody ever kicks, and everybody always punches. A list of choices with its names in the events finds both.
private def tell (verbs : List String) : Rule Unit := .of "tell" fun w =>
  w.orders.filterMap fun o => if verbs.contains o.verb then some (.event {kind := "used",who := some o.who,what := o.verb}) else none
private def told : Seen := ({fight "punch" with rules := rules ++ brute "punch" ++ tell ["punch","kick"]} : Game _).look [1]
#guard keys (({event := "used",names := ["punch","kick"]} : Habit).faults told) == ["unused kick","only punch"]
#guard keys (({event := "used",names := ["punch"]} : Habit).faults told) == [] && keys (({event := "used",names := []} : Habit).faults told) == ["unused used"]
-- The blows come without a break, so the chain of hits at one target is long.
#guard keys (({name := "blows",counts := (·.kind == "hit"),most := 5,seconds := 60} : Chains).faults shown) == ["chain blows"]
#guard keys (({name := "blows",counts := (·.kind == "hit"),most := 5,gap := 0.001} : Chains).faults shown) == []
private def two : Tape where
  result := {won := none,seconds := 9,last := {things := #[{name := "a"},{name := "b"}]}}
  events := #[(1,{kind := "used",who := some 0,whom := some 1}),(1.2,{kind := "used",who := some 0,whom := some 1}),
    (3,{kind := "used",who := some 1,whom := some 1}),(4,{kind := "gone",who := some 1})]
#guard (two.chains 0.5 (·.kind == "used")).map (fun c => (c.at_,c.count)) == [(1,2),(1,1)] && (two.chains 0.5 (·.kind == "used") (·.who)).map (·.count) == [2,1]
-- The seat `a` waits from second 1.2 to the end. The seat `b` is out after second 4.
#guard two.idle 0 == ((7.8,1.2),0) && two.idle 1 == ((3,0),5)
#guard keys (({names := ["a","b","c"],wait := 5,out := 3} : Seats).faults ⟨[two],{}⟩) == ["wait a","out b","seat c"]
-- A rule that gives coins without end. Somebody uses one of ten.
private def mint (uses : Nat) : Rule Unit := .of "mint" fun _ => #[.deal [⟨none,some 0,"coin",10⟩],.deal [⟨some 0,none,"coin",uses⟩]]
private def coins (uses : Nat) : Seen := ({rules := mint uses,start := fun _ => {things := #[{name := "a"}]},limit := 1} : Game _).look [0]
#guard (coins 1).traffic == [⟨"coin",400,40,400⟩] && keys ((coins 1).floods ["coin"]) == ["flood coin"] && (coins 9).floods ["coin"] == [] && (coins 1).floods ["rope"] == []

/-! ## Sides, skill and levels -/

private def done (w : List String) (l : Array (Array Float) := #[]) : Result := {won := some w,seconds := 2,course := l,last := {}}
private def even : List Result := (List.range 60).map fun k => done [if k % 2 == 0 then "x" else "y"] #[#[0,0],#[if k % 3 == 0 then 1 else 0,if k % 3 == 1 then 1 else 0],#[1,1]]
#guard keys (({sides := ["x","y"]} : Fair).faults even) == []
#guard keys (({sides := ["x","y"]} : Fair).faults (List.replicate 120 (done ["x"] #[#[0,0],#[3,1],#[9,1]]))) == ["fair x","fair y","fair lead"]
#guard keys (({sides := ["x","y"]} : Fair).faults (List.replicate 60 (done []))) == ["fair x","fair y","fair open"]
#guard keys (({sides := ["x","y"]} : Fair).faults (even.take 9)) == ["fair games"]
private def table_ : Rates := ⟨["weak","middle","strong"],["one","two","three"],[[⟨90,100⟩,⟨70,100⟩,⟨10,100⟩],[⟨92,100⟩,⟨70,100⟩,⟨10,100⟩],[⟨99,100⟩,⟨90,100⟩,⟨97,100⟩]]⟩
#guard keys table_.climbs == ["climb middle"]
#guard keys table_.steps == ["wall three","wall three"] && keys (({table_ with rows := [[⟨10,100⟩,⟨90,100⟩,⟨90,100⟩]],choices := ["weak"]} : Rates).steps) == ["easier two"]
#guard keys (table_.inside [("weak","one",⟨1/2,3/4⟩),("strong","one",⟨1/2,1⟩),("weak","four",⟨0,1⟩)]) == ["target weak one","target weak four"]
-- The length of a game, and the time of the first lesson.
#guard keys (({shortest := 100,crowd := 1000} : Pace).faults shown) == ["pace short","pace short"] && keys (({longest := 0.5,crowd := 1000} : Pace).faults shown) == ["pace long","pace long"]
#guard keys (({news := 1,crowd := 1000} : Pace).faults told) == ["pace news"]

/-! ## What the player gets -/

open Gamelib.World.Show (Row Scheme Binding Texts) in
private def views (row : List Row) (verbs : List String := ["punch"]) : List Fault :=
  let g := fight "punch"
  ({schemes := [{name := "pad",devices := ["pad"],bindings := [{verb := "punch",control := "a",on := .press}]}],verbs,rows := row,silent := ["dealt","empty"],target := .meter "health"
    texts := some (.read [("en",[("hit","Hit")]),("fr",[])])} : Views).faults (g.reel 1)
-- A kick has no key, a loss has no sign, and the word for a hit is missing in one language.
#guard (keys (views [{on := .event "hit",channel := "sound",asset := "thud"}] ["punch","kick"])).filter (!·.startsWith "sudden") == ["key pad kick","mute gone a","mute gone b","texts issues"]

/-! ## Words and topics -/

/- A ship on the sea with people of three sides, blows and trade, out of the five first rules. No list of topics for ships, fights or shops is named anywhere. -/
private def sea : Area := {name := "sea",kind := "water",at_ := ⟨0,0,-20⟩,size := ⟨200,200,40⟩,density := 1000,drag := 0.3}
private def hull : Float := 20000
private def ship : Thing where
  name := "ship"
  mass := hull
  frame := {at_ := ⟨0,0,0.5⟩}
  parts := #[{shape := .box ⟨10,4,2⟩}]
  stats := [("seats",1),("engine",30000),("rudder",60000),("draft",1)]
private def shove : Attack := {verb := "shove",amount := 15,reach := 1,knock := 1}
private def sailor (name side : String) (x y : Float) : Thing := {person name side ⟨x,y,2.7⟩ [("rope",3),("coin",3)] with stats := [("walk",5),("swim",2)]}
private def deal : Order := {who := 2,verb := "offer",target := some 3,what := "1 rope for 1 coin"}
/-- The first one steers, the second one sells a rope to the third one, and then these two fight. -/
private def crew (verb : String) : Rule Unit := .of "crew" fun w =>
  let at_ (t : Float) := (w.time - t).abs < w.tick/2
  (if at_ 1 then #[.order {who := 1,verb := "board",target := some 0},.order deal] else #[]) ++
  (if at_ 1.1 then #[.order {who := 3,verb := "accept",target := some 2}] else #[]) ++
  (if 2 < w.time then #[.order {who := 1,verb := "go",aim := ⟨1,0,0⟩},.order {who := 2,verb,aim := ⟨0,1,0⟩},.order {who := 3,verb,aim := ⟨0,-1,0⟩}] else #[])
private def three : List String := ["x","y","z"]
private def voyage (verb : String) :=
  ({rules := walk ++ fluid ++ strikes [shove] ++ ride ++ trade ++ mortal ++ crew verb,limit := 30,sides := three
    start := fun _ => {things := #[ship,sailor "a" "x" (-3) 0,sailor "b" "y" (-4) (-0.5),sailor "c" "z" (-4) 0.5],areas := #[sea]}
    over := fun w => if w.all.size < 4 then some ["x"] else none} : Game _)
private def sail := voyage "shove"
private def seen : Seen := sail.look [0]
#guard seen.tapes.all (·.result.won.isSome) && (sail.faults seen) == []

private def no (why : String) : Gamelib.DesignDoc.Brief.Has := .no why
open Gamelib.DesignDoc in
private def parts : Brief.Shown where
  screen := .yes
  sound := .no "a test"
  figures := .no "a test"
  network := .no "a test"
  table := .no "a test"
  headset := .no "a test"
  story := .no "a test"
  freeTalk := .no "a test"
  music := .no "a test"
  growth := .no "a test"
  money := .no "a test"
  levels := .no "a test"
  together := .no "a test"
  collection := .no "a test"

open Gamelib.DesignDoc

-- The topics follow from the words. The same list asks about water, vehicles, blows and deals.
private def asked (s : Seen) (shown : Brief.Shown := parts) : List String :=
  let c : Brief.Contents := ⟨s,shown,[]⟩; ((Brief.Ask.choose Brief.Ask.all c).map (·.1.title)).drop Brief.Ask.every.length ++ (Brief.Ask.rest Brief.Ask.all c).map (·.title)
#guard asked seen == ["Camera","Screens and ways between them","Signs and answers to input","Places and ways","Bodies and their movement","Water and swimming","Vehicles",
  "Harm and healing","Attacks and moves","Money and prices","Deals between two","Sides","Other orders","Goods"]
-- People on land who only walk get none of the topics for ships and water.
private def quiet : Seen := ({rules := walk ++ hold 0 {who := 0,verb := "go",aim := ⟨1,0,0⟩},start := fun _ => {things := #[person "a" "" ⟨0,0,1.1⟩,floor]},limit := 1} : Game _).look [0]
#guard asked quiet {parts with screen := .no "a test"} == ["Places and ways","Bodies and their movement","Harm and healing"]
-- A game at a screen must show its table of keys. A game without a screen needs none.
#guard let a := (Brief.Ask.all.find? (·.title == "Controls")).getD default
  a.wants ⟨seen,parts,[]⟩ == [``Gamelib.World.Show.Scheme] && a.wants ⟨seen,{parts with screen := .no "a test"},[]⟩ == []
-- Each topic has its own title and a question, and a pattern names one of the tables.
#guard let all := Brief.Ask.all; (all.map (·.title)).eraseDups.length == all.length && all.all fun a => a.asks.endsWith "?" &&
  a.on.all fun p => ["verb ","stat ","meter ","good ","fact ","tie ","event ","area "].any fun t => p.startsWith t

/- A brief for a few of the topics. -/
private def few : List Brief.Ask := Brief.Ask.all.filter (["Start, end and what comes next","Vehicles","Water and swimming","Deals between two"].contains ·.title) ++
  [{title := "People",asks := "How strong and how fast is each one?",on := ["stat *","meter *","verb *"]}]
private def rows : List (Brief Nat) := [
  ⟨1,"Ship",[``ship,``sea],[.sample "the ship swims with half of its hull" (2*ship.mass ≤ 10*4*2*sea.density && 10000 < ship.mass)]⟩,
  ⟨2,"Crew",[``sailor,``crew],[.sample "each one has ropes and coins for three deals" (((sailor "a" "x" 0 0).goods.map (·.2)) == [3,3]),
    .sample "the offer names a rope and a price" ((Offer.read? deal.what) == some ([("rope",1)],[("coin",1)]) && deal.verb == "offer")]⟩,
  ⟨3,"End",[``sail],[.sample "three sides play" (three.length == 3)]⟩]
private def paper : Brief.Game Nat where
  keys := [1,2,3]
  rows := rows
  root := ``rows
  game := [``sail]
  seen := seen
  faults := sail.faults seen
  shown := parts
  answers := [("Start, end and what comes next",[3]),("Vehicles",[1]),("Water and swimming",[1]),("Deals between two",[2]),("People",[2]),("Goods",[2])]

run_cmd guardWorldBrief paper few

-- A topic of every game needs rows, a topic without a row says what it asks, and a topic of another game is a mistake.
/--
error: nobody can waive the topic 'Start, end and what comes next', because every game needs it
the waived topic 'Vehicles' has no reason
topic 'Money' does not follow from anything in this game
topic 'Start, end and what comes next' has no row, but every game needs it. How many people play and with what, how does a game start, who wins, loses or draws,
  what ends it in any case, and what follows an end and a defeat?
-/
#guard_msgs (whitespace := lax) in run_cmd guardWorldTopics {paper with answers := paper.answers.drop 2 ++ [("Money",[1])],waived := [("Start, end and what comes next","too long"),("Vehicles","")]} few
-- Rows without the data of their topic do not count.
/--
error: no sample of topic 'Vehicles' reads a definition with one of its words: seats, engine, rudder, board, seat
no sample of topic 'People' reads a definition with one of its words: seats, engine, rudder, draft, walk, swim, health, accept
topic 'Goods' says nothing about 'rope'. Link a definition that holds it
topic 'Goods' says nothing about 'coin'. Link a definition that holds it
no sample of topic 'Goods' reads a definition with one of its words: rope, coin
topic 'Start, end and what comes next' links no definition with a value of the type Gamelib.World.Check.Game. A link to the type itself is not enough
-/
#guard_msgs in
run_cmd guardWorldTopics {paper with answers := [("Start, end and what comes next",[1]),("Vehicles",[2]),("Water and swimming",[1]),("Deals between two",[2]),("People",[3]),("Goods",[1])]} few
-- A failed sample and a sample that passes for every design.
private def feeble : List (Brief Nat) := [⟨1,"Ship",[``ship],[.sample "heavy" (ship.mass < 3),.sample "a ship" (ship.parts.size < 9 || true)]⟩]
private def one : List Brief.Ask := [{title := "All",asks := "What is it?",on := ["stat *","meter *","verb *","good *","area *"]}]
/--
error: row '1' failed sample 'heavy'
sample 'a ship' passed after 58 changes of the design
-/
#guard_msgs in run_cmd guardWorldBrief {paper with keys := [1],rows := feeble,root := ``feeble,answers := [("All",[1])]} one

/- A typing mistake in a verb breaks a rule without an error of Lean. The check finds it in the source and in the runs. -/
private def wrong := voyage "shvoe"
private def wrongSeen : Seen := wrong.look [0]
/--
error: no rule reads the verb shvoe. Did you mean 'shove'? (key: verb shvoe)
shove asks for the verb shove, but nobody gives this order. Did you mean 'shvoe'? (key: missing verb shove)
the meter 'health' never changes (key: meter health)
the excuse for 'rule ride' is about no problem
the excuse for 'rule mortal health' has no reason
-/
#guard_msgs in run_cmd guardWorldWords [``wrong] wrongSeen (wrong.faults wrongSeen) [] [("game end","a test"),("rule strikes","a test"),("rule mortal health",""),("rule ride","a test")]
-- The same for a stat of a thing and for a meter that a rule of the design asks for.
private def tired : Rule Unit := .each "tired" (0 < ·.legs) fun _ i t => if t.level "breth" < 1 then #[.mark {who := i,stat := "wlak",times := 0.5}] else #[]
private def slow := ({rules := walk ++ tired,start := fun _ => {things := #[{person "a" "" ⟨0,0,1.1⟩ with meters := [("breath",⟨3,3,0⟩)]},floor]},limit := 1} : Game _)
/--
error: no rule reads the meter breath. Did you mean 'breth'? (key: meter breath)
no rule reads the stat wlak. Did you mean 'walk'? (key: stat wlak)
tired asks for the meter breth, but nobody writes it. Did you mean 'breath'? (key: missing meter breth)
-/
#guard_msgs in run_cmd guardWorldWords [``slow] (slow.look [0]) []
