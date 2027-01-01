import Gamelib.Simulation.BlockWorld

/-! Small worlds for `Gamelib.BlockWorld`. Each check has a case that must fail. -/
namespace GamelibTest.BlockWorlds
open Gamelib Gamelib.BlockWorld

private def small : BlockWorld := {
  blocks := [
    {name := "dirt",hard := some 4,drops := [("dirt",1)]},
    {name := "rock",hard := some 12,tool := some "pick",tier := 1,drops := [("rock",1)]},
    {name := "sand",hard := some 2,falls := true,weight := 7,drops := [("sand",1)]},
    {name := "slab",hard := some 2,span := some 2,drops := [("slab",1)]},
    {name := "tree",hard := some 4,drops := [("wood",1)]},
    {name := "gem",hard := some 12,tool := some "pick",tier := 1,glow := 3,drops := [("gem",1)]},
    {name := "torch",solid := false,dims := 0,glow := 14,hard := some 1,drops := [("torch",1)]},
    {name := "water",solid := false,dims := 2,hard := none,fluid := some {reach := 4,pace := 1,meets := some ("lava","glass")}},
    {name := "lava",solid := false,dims := 0,glow := 10,hard := none,harm := 9,fluid := some {reach := 2,pace := 2}},
    {name := "glass",hard := some 3,drops := []},
    {name := "table",hard := some 2,drops := [("table",1)]}]
  items := [{name := "dirt",puts := some "dirt"},{name := "rock",puts := some "rock"},{name := "sand",puts := some "sand"},{name := "slab",puts := some "slab"},{name := "wood"},{name := "gem"},
    {name := "torch",puts := some "torch"},{name := "table",puts := some "table"},
    {name := "pick",stack := 1,tool := some "pick",tier := 1,speed := 300,uses := some 40},{name := "club",stack := 1,harm := 8,uses := some 50},{name := "loaf",food := 20}]
  crafts := [{name := "table",takes := [("wood",2)],gives := [("table",1)]},{name := "pick",takes := [("wood",1)],gives := [("pick",1)],at_ := some "table"},
    {name := "club",takes := [("wood",1)],gives := [("club",1)]},
    {name := "torch",takes := [("wood",1)],gives := [("torch",2)]},{name := "slab",takes := [("rock",1)],gives := [("slab",1)]},
      {name := "sand",takes := [("rock",1)],gives := [("sand",1)]}]
  creatures := [{name := "rat",health := 10,harm := 5,drops := [("loaf",1)]}]
  land := {wide := 24,deep := 24,high := 30,ground := 16,hills := 0,layers := [⟨"dirt",3⟩,⟨"rock",100⟩],veins := [⟨"gem",["rock"],4,8,40,3⟩],plants := [⟨"tree",["dirt"],30,3,none,none⟩]}
  rules := {every := 0}
  owns := [("gem",3)]}
private def g := small.game
/-- The start, on flat ground, with goods. -/
private def start (bag : Bill := []) (g := g) : World := {({small with bag} : BlockWorld).game.begin_ 1 with bag := bag.foldl (fun b (n,k) => add b (g.itemOf n) k) (.replicate g.items.size 0)}
/-- Change cells at offsets from the player, and light the world again. -/
private def with_ (w : World) (l : List ((Int × Int × Int) × String)) (g := g) : World :=
  l.foldl (fun w (d,k) => match w.grid.offset? w.at_ d with | some i => w.change g i (g.kindOf k) (((g.block (g.kindOf k)).fluid.map (·.reach+1)).getD 0) | none => w) w
private def cell (w : World) (d : Int × Int × Int) : Nat := (w.grid.offset? w.at_ d).getD 0
private def ticks (w : World) (n : Nat) (o : Order := .wait) (g := g) : World := n.fold (fun _ _ w => w.tick g o) w
/-- The kind of block at an offset from a fixed cell. -/
private def at_ (w : World) (c : Nat) (d : Int × Int × Int) : String := (g.block (w.grid.kind ((w.grid.offset? c d).getD 0))).name

/-! Digging needs the tool of the block for its goods. -/
private def dug (bag : Bill) (n : Nat) : World := let w := with_ (start bag) [((1,0,0),"rock")]; ticks w n (.dig (cell w (1,0,0)))
#guard (dug [("pick",1)] 4).have_ g "rock" = 1
#guard (dug [("pick",1)] 3).have_ g "rock" = 0
#guard (dug [] 12).have_ g "rock" = 0 && (dug [] 12).grid.kind (cell (dug [] 12) (1,0,0)) = air
#guard World.digTicks g (dug [("pick",1)] 0).bag (g.kindOf "rock") = some 4 && World.digTicks g #[] (g.kindOf "rock") = some 12
-- A cell out of reach is refused.
#guard (let w := start; (w.tick g (.dig (cell w (3,0,-1)))).book.refused) = 1

/-! A block goes from the bag into the world, once. -/
private def put_ : World := let w := start [("dirt",1)]; w.tick g (.put (cell w (1,0,0)) (g.itemOf "dirt"))
#guard put_.have_ g "dirt" = 0 && at_ put_ put_.at_ (1,0,0) == "dirt"
#guard (put_.tick g (.put (cell put_ (0,1,0)) (g.itemOf "dirt"))).book.refused = 1
-- No place in the own body and none without a neighbor.
#guard (let w := start [("dirt",1)]; (w.tick g (.put w.at_ (g.itemOf "dirt"))).have_ g "dirt") = 1

/-! Sand falls at once. A slab holds up to two cells from a carried block. -/
private def sand : World := with_ start [((2,0,3),"sand")]
#guard at_ (ticks sand 1) sand.at_ (2,0,2) == "sand" && at_ (ticks sand 5) sand.at_ (2,0,0) == "sand"
#guard (ticks (with_ start [((0,0,5),"sand")]) 6).health = 93
private def bridge (n : Nat) : World := with_ start (((List.range 3).map fun (z : Nat) => ((2,0,(z : Int)),"dirt")) ++ (List.range n).map fun (x : Nat) => ((3+(x : Int),0,2),"slab"))
#guard (let w := ticks (bridge 2) 4; at_ w w.at_ (4,0,2) == "slab")
#guard (let w := ticks (bridge 3) 4; at_ w w.at_ (5,0,2) == "air" && at_ w w.at_ (5,0,0) == "slab" && at_ w w.at_ (4,0,2) == "slab")

/-! Water loses strength with each step and goes back when its source is gone. Water beside lava turns into glass. -/
private def spring : World := with_ start [((2,0,0),"water")]
#guard (let w := ticks spring 12; at_ w w.at_ (6,0,0) == "water" && at_ w w.at_ (7,0,0) != "water")
#guard (let w := ticks spring 12; let w := ticks (with_ w [((2,0,0),"dirt")]) 14; [3,4,5,6].all fun x => at_ w w.at_ (x,0,0) == "air")
#guard (let w := ticks (with_ start [((2,0,0),"water"),((6,0,0),"lava")]) 20; (w.grid.tally g.blocks.size).getD (g.kindOf "glass") 0 > 0)

/-! The light after a change is the same as a new calculation. -/
private def lit (l : List ((Int × Int × Int) × String)) : Bool := let w := ticks (with_ start l) 6; w.faults g (w.bag,w.grid.tally g.blocks.size) |>.all fun s => !(s.startsWith "the light")
#guard lit [((2,0,0),"torch"),((3,0,0),"dirt"),((2,0,0),"air")]
#guard lit [((0,2,2),"rock"),((0,2,1),"torch"),((1,2,1),"dirt"),((0,2,2),"air"),((4,0,0),"lava")]
-- The books find a good that comes from nowhere.
#guard ({start [("gem",1)] with bag := #[]}.faults g (#[],#[])).isEmpty = false

/-! The body climbs one block and not two, and pays for a long fall. -/
#guard (let w := with_ start [((1,0,0),"dirt")]; let w' := ticks w 1 (.go 0); (w'.at_ : Int)-w.at_ = 1+w.grid.up)
#guard (let w := with_ start [((1,0,0),"dirt"),((1,0,1),"dirt")]; (ticks w 1 (.go 0)).at_ = w.at_)
private def drop (n : Nat) : Nat := let w := start; (ticks {w with at_ := w.at_+n*w.grid.up} 12).health
#guard drop 3 = 100 && drop 5 = 80

/-! A recipe needs its station and its goods. -/
private def craft (n : String) : Order := .craft ((small.crafts.findIdx? (·.name == n)).getD 99)
#guard ((start [("wood",1)]).tick g (craft "pick")).have_ g "pick" = 0
#guard ((ticks (let w := start [("wood",1),("table",1)]; w.tick g (.put (cell w (1,0,0)) (g.itemOf "table"))) 1 (craft "pick"))).have_ g "pick" = 1

/-! A rat comes to the player and bites. Walls of rock stop it. -/
private def rat (walls : Bool) : World :=
  let w := with_ start (if walls then [(1,0),(-1,0),(0,1),(0,-1)].flatMap fun (x,y) => [((x,y,0),"rock"),((x,y,1),"rock")] else [])
  let w := if walls then with_ w [((0,0,2),"rock")] else w
  ticks {w with beasts := #[{kind := 0,at_ := cell w (5,0,0),health := 10}]} 40
#guard (rat false).health < 100 && (rat true).health = 100

/-! A player finds the way from the first tree to the gems, and the books agree in each audited state. -/
private def won : List Report := g.games {name := "plain"} [.own "gem" 3] [0,1,2] true
#guard won.all fun r => r.won && r.faults == [] && (r.first? g "pick").isSome
/-! One short game with an audit after each tick, so after each action. A good that comes from nowhere for some ticks shows only there. -/
private def flash (w : World) : World := if w.time = 30 then {w with bag := add w.bag 5 1} else if w.time = 34 then {w with bag := w.bag.modify 5 (·-1)} else w
#guard (let r := g.play {name := "plain"} [.own "gem" 3] 0 true (pace := 1); r.won && r.faults == [])
#guard (g.play {name := "plain"} [.own "gem" 3] 0 true flash).faults == [] && (g.play {name := "plain"} [.own "gem" 3] 0 true flash 1).faults == ["the book of gem"]
#guard (g.play {name := "idle",slow := 100} [.own "gem" 3] 0).won = false

/-! A hole that opens into a cave has no wall for a block to stick to. Then the player gives the hole up and does not try for ever. On flat ground, the player closes it. -/
private def hides (tower : Bool) : Order × Mind :=
  let w := if tower then with_ (start [("dirt",9)]) ((List.range 3).map fun (z : Nat) => ((0,0,(z : Int)),"dirt")) else start [("dirt",9)]
  let w := if tower then {w with at_ := w.at_+3*w.grid.up} else w
  Mind.think g {name := "plain",hides := true} {w with time := g.rules.day-300} {goals := [.own "gem" 3],hole := w.at_+3*w.grid.up,dice := .ofSeed 1,natural := g.natural}
#guard (hides true).2.hole = 0 && (hides true).1 == .wait && (hides false).2.hole ≠ 0 && match (hides false).1 with | .put .. => true | _ => false

/-! The checks of the data. -/
private def ask (change : BlockWorld → BlockWorld) : List Issue := (change small).issues
-- The fluids stand only in the scenes above.
#guard ask id == [.absent "water",.absent "lava"]
#guard (ask fun b => {b with items := b.items.map fun (i : Item) => if i.name == "pick" then {i with tier := 0} else i}).contains (.sealed "rock")
#guard (ask fun b => {b with crafts := b.crafts ++ [{name := "split",takes := [("dirt",1)],gives := [("dirt",2)]}]}).any (· matches .free "dirt" _)
#guard (ask fun b => {b with crafts := b.crafts ++ [{name := "melt",takes := [("snow",1)],gives := [("rock",1)]}]}).contains (.unknown "melt" "snow")
#guard (ask fun b => {b with land := {b.land with veins := [⟨"gem",["rock"],0,1,40,3⟩]}}).contains (.barren "gem")
#guard (ask fun b => {b with crafts := b.crafts.filter (·.name != "torch")}).contains (.blocked "item" "torch")
#guard (ask fun b => {b with creatures := b.creatures.map fun (c : Creature) => {c with light := 15}}).contains (.undaunted "rat")
/-! Seeds without enough gems, and the first one with enough. -/
#guard g.shorts 1 == [] && (g.shorts 1 1000).map (·.1) == ["wood","gem"]
#guard (g.fair? 1).any fun s => g.shorts s == []
#guard ({small with land := {small.land with veins := []}}.game.fair? 1) = none
end GamelibTest.BlockWorlds
