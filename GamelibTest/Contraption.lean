import Gamelib.Simulation.Contraption

/-! Tests of the solver of `Contraption` against results that you can calculate: a fall, a rolling wheel, a beam, a chain, a rocket, a spring, a circular orbit, and the laws of momentum and
energy. -/

namespace GamelibTest.Contraption
open Gamelib Gamelib.Contraption

def rod : Kind := {name := "rod",mass := 5,strength := 10000}
def block : Kind := {name := "block",mass := 20,strength := 100000}
def wheel : Kind := {name := "wheel",mass := 10,wide := 2,tall := 2,round := true,strength := 100000}
def jet : Kind := {name := "jet",mass := 5,strength := 100000,engine := some {thrust := 1000,burns := "oil",flow := 1}}
def tank : Kind := {name := "tank",mass := 5,strength := 100000,tank := some ("oil",50)}
def pin (strength : Float) : Kind := {name := "pin",mass := 5,strength,link := some {side := .up}}
def strut : Kind := {name := "strut",mass := 5,strength := 100000,link := some {side := .right,slides := true,spring := 2000,travel := 1}}
def coupling : Kind := {name := "coupling",mass := 5,strength := 100000,frees := some (.up,30)}
def wing : Kind := {name := "wing",mass := 5,wide := 4,strength := 10000,drag := ⟨0.01,4⟩}
def shop (pins : Float := 100000) : Shop := {kinds := [rod,block,wheel,jet,tank,pin pins,strut,coupling,wing],fuels := [{name := "oil",weight := 1,energy := 600000}]}
#guard shop.issues == []

/-- A mission without a goal, so a start runs for its whole time. -/
def lab (w : World := {gravity := 0}) (limit : Float := 10) (start : Vec := {}) (cargo : String := "block") : Mission :=
  {name := "lab",world := w,cargo,start,opens := [],budget := 0,goal := fun _ => false,limit,near := fun _ => 0,still := none}
def at_ (kind : String) (x y : Int) (turn : Nat := 0) (key : Nat := 0) : Placed := {kind,x,y,turn,key}
def go : Plan := {orders := [.begin_ [(1,1)]]}
def near (a b : Float) (error : Float := 0.001) : Bool := (a-b).abs ≤ error*max 1 b.abs

/-! ## One body -/

/-- A fall of two seconds is exact for each tick. -/
def fall (tick : Float) : View := ((lab {} 2).run shop {parts := [at_ "block" 0 0]} {tick}).view
#guard [(1/120 : Float),1/10].all fun t => near (fall t).at_.y (0.25-20) 1e-9 && near (fall t).vel.y (-20) 1e-9
/-- A block rests on the ground and does not sink. -/
def flat : World := {ground := [{a := ⟨-1000,0⟩,b := ⟨1000,0⟩}]}
def rest : Report := (lab flat 3).run shop {parts := [at_ "block" 0 0]}
#guard near rest.view.at_.y 0.25 0.001 && near rest.view.vel.y 0 1e-6 && rest.view.touches = 2 && rest.surplus ≤ 0
/-- A solid wheel on a slope of 45 degrees rolls with two thirds of the acceleration of a slide without friction. With little grip it slips and is faster. -/
def slope (grip : Float) : Float := ((lab {ground := [{a := ⟨-10,10⟩,b := ⟨1000,-1000⟩}],grip} 2 ⟨0,0.2071068⟩ "wheel").run shop {parts := [at_ "wheel" (-1) 0]}).view.vel.x
#guard near (slope 3) (2*10*2/3/2) 0.001
#guard near (slope 0.1) (2*10*(1-0.1)/2) 0.001
/-- A body behind a thin wall stands in front of its other side. An older version pushed such a body out of the wall with a great force. -/
def thin : World := {gravity := 0,ground := terrain [(-20,0),(12,0),(12.1,4.5),(13,4.5),(13.1,0),(200,0)]}
#guard ((lab thin 1 ⟨9.85,4.2⟩).run shop {parts := [at_ "block" 0 0]}).view.vel.size == 0

/-! ## Loads. A jet pushes the middle of a beam in free space, so the load of the first joint has a formula -/

def beam (n : Nat) : Build := {plan := go,parts := [at_ "block" 0 1,at_ "tank" 0 2,at_ "jet" 0 0 0 1]++(List.range n).flatMap fun (i : Nat) => let k : Int := i; [at_ "rod" (k+1) 1,
  at_ "rod" (-k-1) 1]}
/-- The shear force of `n` rods plus their bending moment, both divided by the limits of a joint with half a length of 0.25 meters. -/
def load (n : Nat) : Float := let a := 1000/(80+10*n.real); 5*n.real*a/10000+5*a*0.25*n.real*n.real/(10000*0.25)
#guard [2,3,4,5].all fun n => near ((lab (limit := 0.02)).run shop (beam n)).peak (load n) 0.0005
/-- A beam that is too long breaks at the middle, where the load is greatest. Then the machine turns, the other arm lags behind, and its joint holds. The arm of five rods flies on alone. -/
def long : Report := (lab (limit := 0.1)).run {shop with kinds := {rod with strength := 800} :: shop.kinds} (beam 5) {debris := true}
#guard long.view.breaks = 1 && long.events.all fun (_,e) => match e with | .broke a b => a = 0 && b = 3 | _ => false

/-! ## Joints that move -/

/-- A chain of three links hangs on a jet that pulls with an acceleration of ten: the first pin carries all three links. -/
def chain (limit : Float) : Nat :=
  let l := [at_ "block" 0 4,at_ "tank" 0 5,at_ "jet" 0 6 0 1,at_ "pin" 0 3,at_ "pin" 0 2,at_ "pin" 0 1]
  ((lab (limit := 0.1)).run (shop limit) {parts := l,plan := go}).view.breaks
#guard chain (15*1000/95*1.01) = 0 && chain (15*1000/95*0.99) = 1

def free (parts : List Placed) (motion : List (Vec × Float)) (h : Float) (n : Nat) (w : World := {gravity := 0}) : List State := Id.run do
  let m := shop.assemble "block" parts
  let mut s := State.begin_ m {}
  s := {s with bodies := s.bodies.mapIdx fun i b => let (v,t) := motion.getD i ({},0); {b with vel := v,spin := t}}
  let mut out := [s]
  for _ in [0:n] do
    s := (step m w #[] h s).1
    out := s :: out
  return out.reverse
def kept (parts : List Placed) (l : List State) (from_ : Nat) (error : Float) : Bool :=
  let m := shop.assemble "block" parts
  let first := l.getD from_ default
  let (p,t) := momentum m first
  l.drop from_ |>.all fun s =>
    let (q,u) := momentum m s
    (p.sub q).size ≤ 1e-6 && near u t 0.001 && near (energy m {gravity := 0} s) (energy m {gravity := 0} first) error
/-- Two bodies on a pin keep their momentum and their energy for five seconds. The first tick makes the pins agree. -/
def pair : List Placed := [at_ "block" 0 0,at_ "pin" 0 1 2,at_ "rod" 0 2]
#guard kept pair (free pair [({},2),({},0)] (1/120) 600) 1 0.005
/-- A mass of 5 and one of 20 kilograms on a spring swing with the frequency of the mass 4, and keep their energy. -/
def swing : List Placed := [at_ "strut" 0 0,at_ "block" 1 0]
def swings (h : Float) (n : Nat) : List State := free swing [({},0),(⟨1,0⟩,0)] h n
#guard kept swing (swings (1/480) 2400) 1 0.005
/-- After half of a period the spring has its first length again, and the speeds of both bodies have changed sides. -/
def half : State := (swings (3.14159265*(4/2000 : Float).sqrt/100) 100).getLastD default
#guard near (half.bends.get! 0) 0 0.001 && near half.bodies[1]!.vel.x 0.6 0.005 && near half.bodies[0]!.vel.x 1.6 0.005
/-- A joint opens on a command. The impulse of 30 gives the block 1.5 meters per second and the coupling the rest. -/
def opened : Report := (lab (limit := 1)).run shop {parts := [at_ "block" 0 1,at_ "coupling" 0 0 0 1],plan := go}
#guard near opened.view.vel.y 1.5 1e-9 && near opened.work (30*30/20/2+30*30/5/2) 1e-9 && opened.view.breaks = 0 && opened.events.length = 1

/-! ## Air, fuel and orbit -/

/-- The end speed of a rocket is the speed of the jet times the logarithm of the masses before and after. -/
def rocket : Report := (lab (limit := 60)).run shop {parts := [at_ "block" 0 2,at_ "tank" 0 1,at_ "jet" 0 0 0 1],plan := go}
#guard near rocket.view.vel.y (1000*(80/30 : Float).log) 0.0005 && rocket.fill == [("oil",0)] && rocket.view.dry == [1] && rocket.gain.abs ≤ 0.001
/-- A wing only slows a machine down, so a glider never has more energy than at the start. -/
def glide : Report := (lab {air := fun _ => 1.2} 20).run shop {parts := [at_ "block" 4 0,at_ "wing" 0 0]}
#guard glide.surplus < 0 && glide.view.vel.y > -170
/-- One round on a circle at a height of a third of the radius takes the time of the formula, and the height stays the same. -/
def round_ : World := {radius := some 30000}
def orbit : List State :=
  let r : Float := 40000
  let v := (10*30000*30000/r).sqrt
  let m := shop.assemble "block" [at_ "block" 0 0]
  let s := State.begin_ m {}
  let s := {s with bodies := s.bodies.map fun b => {b with at_ := ⟨0,10000⟩,vel := ⟨v,0⟩}}
  (List.range 5000).foldl (fun l _ => (step m round_ #[] (2*3.141592653589793*r/v/5000) (l.headD s)).1 :: l) [s]
#guard orbit.all fun s => near (round_.above s.bodies[0]!.at_).1 10000 1e-5
#guard ((orbit.headD default).bodies[0]!.at_.sub ⟨0,10000⟩).size ≤ 1
#guard let v := (orbit.getLastD default).view (shop.assemble "block" [at_ "block" 0 0]) round_ 0; near v.low 10000 1e-4 && near v.high 10000 1e-4

/-! ## Mistakes -/

/-- An engine whose fuel is too weak for its thrust, a wheel that is not round, and a motor that turns nothing. -/
def bad : Shop := {kinds := [{jet with engine := some {thrust := 1000,burns := "oil",flow := 0.1}},tank,{wheel with tall := 1},
  {rod with name := "idle",motor := some {torque := 1,top := 1,burns := "oil"}}],fuels := shop.fuels}
#guard bad.issues == [.fromNothing "jet",.oval "wheel",.idleMotor "idle"]
/-- A propeller that uses all of its fuel in air with a density of one. In denser air it would make energy. -/
def screw : Shop := {kinds := [{jet with name := "screw",engine := some {thrust := 400,burns := "charge",flow := 4,top := some 40}},
  {tank with tank := some ("charge",30)}],fuels := [{name := "charge",energy := 1000}]}
#guard screw.issues == [] && screw.issues 1.2 == [.fromNothing "screw"]
def small : Mission := {lab with opens := [("rod",1),("jet",1)],budget := 1,room := (3,3)}
#guard small.issues shop == [.dryShop "jet"]
#guard small.faults shop [at_ "block" 0 0,at_ "rod" 0 0,at_ "rod" 2 3,at_ "wheel" 1 1] == [.tooMany "rod",.closed "wheel",.overlap 0 1,.outside 2,.loose 1,.loose 2,.loose 3]
/-- A flame needs a free way, but a coupling can stand in it. -/
def hot : Shop := {shop with kinds := {jet with engine := jet.engine.map ({· with flame := true})} :: (shop.kinds.filter (·.name != "jet"))}
#guard ({small with opens := [("rod",1),("jet",1),("coupling",1)]}).faults hot [at_ "block" 0 2,at_ "jet" 0 1,at_ "rod" 0 0] == [.flame 1 2]
#guard ({small with opens := [("rod",1),("jet",1),("coupling",1)]}).faults hot [at_ "block" 0 2,at_ "jet" 0 1,at_ "coupling" 0 0] == []
theorem turns_round (s : Side) : s.turned 4 = s := by cases s <;> rfl

/-! ## Builders -/

/-- Roll down a slope. The draft has one wheel, and the builder must find the second one. -/
def cart : Bench where
  shop := {shop with kinds := [{block with strength := 3000},rod,{wheel with cost := 5}]}
  first := {parts := [at_ "block" 0 2,at_ "rod" 1 2,at_ "rod" 2 2,at_ "wheel" 0 0]}
  mission := {
    name := "slope",world := {stiff := 40000,damping := 1000,ground := terrain [(-10,1),(100,-10)]},cargo := "block",opens := [("rod",3),("wheel",2)],budget := 10
    goal := fun v => 20 ≤ v.at_.x,limit := 8,near := fun v => between 0 1 ((v.at_.x+1)/21)}
def person : Builder := {name := "person",starts := 40}
/-- Some person finds a machine. The report of each search is true, and a lean machine needs a wheel or has only four parts. -/
def finds : Bool :=
  let found := cart.many person 6
  !cart.wins cart.first && 1 ≤ found.countP (·.won) && found.all fun s =>
    s.won == cart.wins s.draft && s.starts ≤ 40 && (!s.won || (let x := cart.lean s.draft; cart.needs x == ["wheel"] || x.parts.length = 4))
#guard finds
/-- A builder starts a shown draft as it is after the given number of failed starts. Without it the same builder gives up. -/
def shown : Bool :=
  let hasty := {person with starts := 3}
  match (cart.many person 6).find? (·.won) with
  | some good => (List.range 4).all fun seed =>
    let s := cart.search hasty seed (helps := [(2,good.draft)])
    let own := cart.search hasty seed
    s.won && (own.won || s.starts = 3 && s.draft == good.draft)
  | none => false
#guard shown

end GamelibTest.Contraption
