import Gamelib.Space.Blockout.Brawl
import Gamelib.Tactic.Brief.Puppets
import Gamelib.Tactic.Brief.Probe

/-!
# Wren of the Pole Ferry | A fighter in side view

Wren guards a river ferry with the long pole that also moves it. The game shows her from the side. Bones move flat pictures, and she wears a light guard
suit or a winter coat. The fight rules decide what hits. The clips must show the same time and the same reach.

One meter is 200 pixels. The first axis points to the right, where Wren looks, and the second one up. Her feet stand at height zero. Clips count 30 ticks in a second.
The checks compare numbers. An artist must judge the weight, the style and the readability of each motion.
-/
namespace GamelibTest.Wren
open Gamelib Puppet Gamelib.DesignDoc

def meter : Float := 200

/-! ## Bones. A joint angle grows to the left, so an arm that hangs down moves forward with a positive angle. -/

def bone (name : String) (parent : Option String) (joint tip : Pt) (low : Float := -180) (high : Float := 180) (only : List String := []) : Bone :=
  {name, parent, joint, tip, low, high, only}
def bones : List Bone := [
  bone "root" none ⟨0,180⟩ ⟨0,200⟩ (-20) 20,bone "torso" (some "root") ⟨0,185⟩ ⟨4,290⟩ (-45) 30,bone "head" (some "torso") ⟨6,292⟩ ⟨10,345⟩ (-35) 35,
  bone "upper back" (some "torso") ⟨10,278⟩ ⟨14,220⟩ (-70) 170,bone "fore back" (some "upper back") ⟨14,220⟩ ⟨20,166⟩ (-10) 150,
  bone "upper front" (some "torso") ⟨-6,278⟩ ⟨-4,220⟩ (-70) 170,bone "fore front" (some "upper front") ⟨-4,220⟩ ⟨4,166⟩ (-10) 150,
  bone "pole" (some "fore front") ⟨4,166⟩ ⟨150,166⟩,
  bone "thigh back" (some "root") ⟨6,180⟩ ⟨12,96⟩ (-60) 110,bone "shin back" (some "thigh back") ⟨12,96⟩ ⟨6,14⟩ (-140) 12,bone "foot back" none ⟨6,14⟩ ⟨32,4⟩ (-60) 60,
  bone "thigh front" (some "root") ⟨-4,180⟩ ⟨2,96⟩ (-60) 110,bone "shin front" (some "thigh front") ⟨2,96⟩ ⟨-4,14⟩ (-140) 12,bone "foot front" none ⟨-4,14⟩ ⟨22,4⟩ (-60) 60,
  bone "scarf 1" (some "torso") ⟨-14,284⟩ ⟨-14,244⟩ (-120) 120,bone "scarf 2" (some "scarf 1") ⟨-14,244⟩ ⟨-14,204⟩ (-120) 120,
  bone "hem" (some "root") ⟨-16,180⟩ ⟨-20,120⟩ (-60) 60 ["winter"]]
def b (name : String) : Bone := (bones.find? (·.name == name)).getD default

/-! ## Pictures -/

def limb (slot first second : String) (w : Float) (soft : Float := 20) : Part :=
  let (u,l) := (b first,b second)
  let line : List (Pt × Float) := ((List.range 6).map fun i : Nat => (u.joint.lerp u.tip (i.toFloat/6),w)) ++
    (List.range 7).map fun i : Nat => (l.joint.lerp l.tip (i.toFloat/6),w*(1-0.3*i.toFloat/6))
  let shape := Shape.band line
  {slot, name := "body", shape, weights := Skeleton.soft u l (-soft) soft shape}
/-- One stiff piece from joint to tip. `over` pixels of paint go on beyond the joint, under or over the neighbor. -/
def stiff (slot : String) (w : Float) (over : Float := 8) (name : String := "body") : Part :=
  let x := b slot
  let d := (over/(x.tip-x.joint).norm)*(x.tip-x.joint)
  {slot, name, shape := .band [(x.joint-d,w*0.8),(x.joint,w),(x.tip,w*0.85),(x.tip+d,w*0.6)]}
def suit (w : Float) (soft : Float := 20) : List Part := [
  stiff "upper back" w,stiff "fore back" (w-1),limb "arm front" "upper front" "fore front" w soft,limb "leg back" "thigh back" "shin back" (w+4),limb "leg front" "thigh front" "shin front" (w+4)]
/-- The belt of the guard suit is stiff. The long hem of the coat follows the front thigh with a bone of its own. -/
def belt : Part := {slot := "hem", name := "body", shape := .grid ⟨-20,166⟩ ⟨20,178⟩}
def hem : Part :=
  let shape : Shape := .grid ⟨-30,118⟩ ⟨26,182⟩ 2 4
  {slot := "hem", name := "body", shape, weights := shape.points.map fun p => let k := max 0 (min 1 ((176-p.y)/40)); if k ≤ 0 then [("root",1)] else if 1 ≤ k then [("hem",1)] else [("root",1-k),("hem",k)]}
def torso (w : Float) : Part := {slot := "torso", name := "body", shape := .fan [⟨-w,172⟩,⟨w,172⟩,⟨w+5,240⟩,⟨w,286⟩,⟨8,304⟩,⟨-w+4,290⟩,⟨-w-3,230⟩]}
def scarf : Part :=
  let shape : Shape := .band ((List.range 7).map fun i : Nat => (⟨-14,288-14*i.toFloat⟩,7-0.5*i.toFloat))
  {slot := "scarf", name := "body", shape, weights := Skeleton.soft (b "scarf 1") (b "scarf 2") (-10) 10 shape}
def common : List Part := [
  {slot := "head", name := "body", shape := .oval ⟨12,322⟩ 24 28 12},{slot := "pole", name := "body", shape := .band [(⟨-70,166⟩,4),(⟨40,166⟩,4),(⟨150,166⟩,5)]},
  {slot := "foot back", name := "body", shape := .fan [⟨-8,0⟩,⟨36,0⟩,⟨34,8⟩,⟨14,24⟩,⟨-6,24⟩]},{slot := "foot front", name := "body", shape := .fan [⟨-18,0⟩,⟨26,0⟩,⟨24,8⟩,⟨4,24⟩,⟨-16,24⟩]},
  scarf,
  {slot := "elbow", name := "place", shape := .oval ⟨14,220⟩ 5 5 8, drawn := false},{slot := "hip", name := "place", shape := .oval ⟨1,180⟩ 10 6 8, drawn := false},
  {slot := "chest air", name := "place", shape := .grid ⟨40,200⟩ ⟨90,290⟩, drawn := false},
  {slot := "pole box", name := "box", shape := .grid ⟨60,156⟩ ⟨152,176⟩, drawn := false}]
def slot (name : String) (bone : String := name) (part : Option String := some "body") : Slot := ⟨name,bone,part⟩
def slots : List Slot := [
  slot "upper back",slot "fore back",slot "leg back" "thigh back",slot "foot back",slot "scarf" "scarf 1",slot "leg front" "thigh front",slot "foot front",
  slot "hem" "root",slot "torso",slot "head",slot "pole",slot "arm front" "upper front",
  slot "elbow" "upper back" (some "place"),slot "hip" "root" (some "place"),slot "chest air" "torso" (some "place"),slot "pole box" "pole" none]
def guardSuit (soft : Float := 20) : Skin := ⟨"guard",torso 22 :: belt :: suit 9 soft⟩
/-- The coat of the first draft had limbs that were half a pixel wider on each side. It did not fit into one page. -/
def coat (w : Float := 10.5) : Skin := ⟨"winter",torso 27 :: hem :: suit w⟩
/-- A share of the motion of the body pulls the scarf. With the whole motion it would fly around her neck. -/
def scarfSwing (share : Float := 0.35) (drag : Float := 7) : Hang where
  name := "scarf"
  pulls := [{channel := "scarf 1", shift := share},{channel := "torso turn", lean := 1}]
  against := .above
  gravity := 1960
  links := [{out := "scarf 1", length := 40, drag},{out := "scarf 2", length := 40, drag}]
def wren : Skeleton where
  bones
  slots
  skins := [guardSuit,coat]
  copies := [⟨"hem","thigh front",0.35,true⟩]
  common
  reaches := [{name := "back leg", upper := "thigh back", lower := "shin back", target := "foot back", left := false},{name := "front leg", upper := "thigh front", lower := "shin front", target := "foot front", left := false}]
  hangs := [scarfSwing]

/-! ## Clips -/

def soft (bone : String) (keys : List (Nat × Float)) (part : Joint.Part := .turn) : Joint × Curve := (⟨bone,part⟩,keys.map fun (t,x) => ⟨t,x,.soft⟩)
def even (bone : String) (keys : List (Nat × Float)) (part : Joint.Part := .x) : Joint × Curve := (⟨bone,part⟩,keys.map fun (t,x) => ⟨t,x,.line⟩)
/-- Both hands hold the pole before the body. The numbers are the angles of the front arm, of the back arm and of the pole against the ground. -/
def hold (l : List (Nat × Float × Float × Float × Float × Float)) : List (Joint × Curve) := [
  soft "upper front" (l.map fun (t,a,_,_,_,_) => (t,a)),soft "fore front" (l.map fun (t,_,a,_,_,_) => (t,a)),soft "upper back" (l.map fun (t,_,_,a,_,_) => (t,a)),
  soft "fore back" (l.map fun (t,_,_,_,a,_) => (t,a)),soft "pole" (l.map fun (t,a,c,_,_,p) => (t,p-a-c))]
def ready : Float × Float × Float × Float × Float := (20,70,45,55,25)
def idle : Motion where
  clip := {name := "idle", length := 60, loops := true, tracks := hold [(0,ready),(30,22,68,47,53,27),(60,ready)] ++
  [soft "root" [(0,-6),(30,-9),(60,-6)] .y,soft "torso" [(0,-4),(30,-6),(60,-4)],soft "head" [(0,3),(30,5),(60,3)],soft "foot front" [(0,-14)] .x,soft "foot back" [(0,16)] .x]}
/-- A gait of four quarters. The front foot leaves the ground after the first quarter and comes back after the third one. `stride` is half a step in pixels. The pace follows from the
time of a stance. -/
def gait (name : String) (quarter : Nat) (stride lift : Float) (more : Float := 1) : Motion where
  clip := {name, length := 4*quarter, loops := true, events := [⟨quarter,"step back"⟩,⟨3*quarter,"step front"⟩],
           tracks := hold [(0,ready),(2*quarter,16,74,49,51,22),(4*quarter,ready)] ++
    [even "foot front" [(0,0),(quarter,-stride),(3*quarter,stride),(4*quarter,0)],soft "foot front" [(0,0),(quarter,0),(2*quarter,lift),(3*quarter,0),(4*quarter,0)] .y,
     even "foot back" [(0,0),(quarter,stride),(3*quarter,-stride),(4*quarter,0)],soft "foot back" [(0,lift),(quarter,0),(3*quarter,0),(4*quarter,lift)] .y,
     soft "root" [(0,-6),(quarter,-15),(2*quarter,-6),(3*quarter,-15),(4*quarter,-6)] .y,soft "torso" [(0,-6),(2*quarter,-8),(4*quarter,-6)],soft "head" [(0,4),(2*quarter,6),(4*quarter,4)]]}
  stances := [⟨"foot front",⟨4,0⟩,0,quarter⟩,⟨"foot front",⟨4,0⟩,3*quarter,4*quarter⟩,⟨"foot back",⟨14,0⟩,quarter,3*quarter⟩]
  speed := more*2*stride/(2*quarter.toFloat/30)
def walk : Motion := gait "walk" 6 34 16
def trot : Motion := gait "trot" 4 44 24
/-- `lunge` is the way of the body in pixels and `arm` the angle of the front arm in the hit. -/
def thrust (lunge : Float := 6) (arm : Float := 50) (hit : Nat := 6) : Motion where
  clip := {name := "thrust", length := 20, events := [⟨hit,"hit"⟩], tracks := hold [(0,ready),(4,-25,100,10,95,0),(6,arm,30,arm+15,30,2),(9,arm,30,arm+15,30,0),(20,ready)] ++
    [soft "root" [(0,-6),(4,-10),(6,-18),(9,-18),(20,-6)] .y,soft "root" [(0,0),(4,-8),(6,lunge),(9,lunge),(20,0)] .x,soft "torso" [(0,-4),(4,4),(6,-16),(9,-16),(20,-4)],
     soft "head" [(0,3),(6,12),(9,12),(20,3)],soft "foot front" [(0,-14),(4,-14),(6,lunge+24),(12,lunge+24),(20,-14)] .x,soft "foot front" [(0,0),(4,4),(6,0),(12,0),(16,6),(20,0)] .y,
     soft "foot back" [(0,16),(4,16),(6,lunge-32),(12,lunge-32),(20,16)] .x]}
  swaps := [("pole box",[(0,none),(6,some "box"),(9,none)])]
def sweep : Motion where
  clip := {name := "sweep", length := 30, events := [⟨12,"hit"⟩], tracks := hold [(0,ready),(9,95,60,120,30,100),(12,58,15,70,20,-30),(16,30,15,45,30,-55),(30,ready)] ++
    [soft "root" [(0,-6),(9,-4),(12,-34),(16,-34),(30,-6)] .y,soft "root" [(0,0),(9,-6),(12,14),(16,14),(30,0)] .x,soft "torso" [(0,-4),(9,6),(12,-26),(16,-28),(30,-4)],
     soft "head" [(0,3),(9,-4),(12,20),(16,20),(30,3)],soft "foot front" [(0,-14),(9,-14),(12,36),(20,36),(30,-14)] .x,soft "foot front" [(0,0),(9,3),(12,0),(20,0),(25,5),(30,0)] .y,soft "foot back" [(0,16),(9,16),(12,-18),(20,-18),(30,16)] .x]}
  swaps := [("pole box",[(0,none),(12,some "box"),(15,none)])]
def hurt : Motion where
  clip := {name := "hurt", length := 14, tracks := hold [(0,ready),(4,-10,60,5,40,55),(14,ready)] ++
  [soft "root" [(0,-6),(4,-14),(14,-6)] .y,soft "root" [(0,0),(4,-18),(14,0)] .x,soft "torso" [(0,-4),(4,18),(14,-4)],soft "head" [(0,3),(4,20),(14,3)],
   soft "foot front" [(0,-14)] .x,soft "foot back" [(0,16)] .x]}
/-- The pole makes a whole turn over her head after a won fight. -/
def salute : Motion where
  clip := {name := "salute", length := 45, tracks := hold [(0,ready),(12,120,30,60,40,25),(33,120,30,60,40,385),(45,20,70,45,55,385)] ++
    [soft "root" [(0,-6),(12,-2),(33,-2),(45,-6)] .y,soft "torso" [(0,-4),(12,2),(33,2),(45,-4)],soft "head" [(0,3)],soft "foot front" [(0,-14)] .x,soft "foot back" [(0,16)] .x]}
def motions : List Motion := [idle,walk,trot,thrust,sweep,hurt,salute]
def go (a b : Motion) (fade : Float) (soonest : Float := 0) : Motion.Route := ⟨a,b,fade,soonest⟩
def routes : List Motion.Route := [go idle walk 0.2,go walk idle 0.2,go walk trot 0.2,go trot walk 0.2,go trot idle 0.2,go idle thrust 0.08,go walk thrust 0.1,go trot thrust 0.1,
  go idle sweep 0.1,go walk sweep 0.12,go thrust sweep 0.12 0.35,go thrust idle 0.15 0.35,go sweep idle 0.15 0.6,go idle salute 0.2,go salute idle 0.2 1.5,
  go idle hurt 0.07,go walk hurt 0.07,go trot hurt 0.07,go thrust hurt 0.12,go sweep hurt 0.13,go hurt idle 0.15]

/-! ## Demands -/

def limits : Motion.Limits := {kink := 60, slip := 2, lift := 2}
def poses : Demands where
  step := 6
  least := 0.25
  most := 1.9
  own := [("arm front",0.1,2.6),("leg front",0.1,2.6),("leg back",0.1,2.6)]
  hole := none
  rules := [.covered "elbow" ["upper back","fore back"],.covered "hip" ["torso","leg front"],.before "arm front" "pole",.before "pole" "torso",.apart "scarf" "chest air"]
def stills : List (String × Frame) := Motion.stills motions routes


/-! ## Fight rules. The rules come first, and the clips follow them. -/

abbrev Strike := Blockout.Brawl.Strike
def thrustRule : Strike := {name := "thrust", area := .line 1.25 0.5, damage := 12, windup := 0.2, recover := 0.467}
def sweepRule : Strike := {name := "sweep", area := .line 1.05 0.5, damage := 9, windup := 0.4, recover := 0.6, stagger := 0.5}
/-- A strike hits for a tenth of a second. -/
def active : Float := 0.1
def attack (m : Motion) (rule : Strike) : Attack where
  motion := m
  start := rule.windup
  stop := rule.windup+active
  reach := match rule.area with | .line length _ _ => length*meter | _ => 0
  box := "pole box"
  event := "hit"
  by_ := ["pole"]
def attacks : List (Attack × Strike) := [(attack thrust thrustRule,thrustRule),(attack sweep sweepRule,sweepRule)]

/-! ## Scarf -/

/-- Wren waits, trots to the enemy, strikes and waits again. The answer is the frame and her way over the ground. -/
def fight (t : Float) : Frame × Float :=
  let run := 1.6
  if t < 1 then (idle.at_ t,0)
  else if t < 1+run then (Motion.mix (idle.at_ t) (trot.at_ (t-1)) (min 1 ((t-1)/0.2)),trot.speed*(t-1))
  else if t < 1+run+(thrust).seconds then let u : Float := t-1-run; (Motion.mix (trot.at_ (run+u)) ((thrust).at_ u) (min 1 (u/0.1)),trot.speed*run)
  else (idle.at_ (t-1-run-(thrust).seconds),trot.speed*run)
def swayed (s : Skeleton := wren) (dts : List Float := Hang.uneven 5) : List (Float × Frame) :=
  s.sway ((dts.foldl (fun (t,l) dt => (t+dt,(let (f,x) := fight t; (t,s.carry f x)) :: l)) (0.0,[])).2.reverse)
def swinging (s : Skeleton := wren) : List (String × Frame) := (swayed s).zipIdx.filterMap fun ((t,f),i) => if i%2 == 0 then some (s!"fight at {t}",f) else none

/-! ## Drafts and lists for the checks -/

def shown : List (String × Option String) := motions.flatMap fun m => m.swaps.flatMap fun (l,k) => k.map fun e => (l,e.2)
def faults (m : Motion) (skin : String := "guard") : List Motion.Fault := m.faults wren skin limits
/-- A clip that swings the hem of the coat by hand. The guard suit has no such bone. -/
def swish : Motion := {idle with clip := {idle.clip with tracks := idle.clip.tracks ++ [soft "hem" [(0,0),(30,10),(60,0)]]}}
def hardJoints : Skeleton := {wren with skins := [guardSuit 1]}
def wildScarf : Skeleton := {wren with hangs := [scarfSwing 1]}
def rates : List (List Float) := [Hang.steady 60 2,Hang.steady 30 2,Hang.steady 13 2,Hang.uneven 2]
/-- The hits of the strike that a route starts, at one frame rate. -/
def hits (r : Motion.Route) (dts : List Float) : Nat := (mixEvents r.from_.clip r.to_.clip r.soonest r.fade 1.5 false dts).countP fun e => e.2.1 == r.to_.clip.name && e.2.2 == "hit"
/-- The events that a game finds if it looks only at the tick of each picture, at 12 pictures a second. -/
def byTick (m : Motion) : List String := m.clip.sampled ((List.range 12).map fun i : Nat => i.toFloat/12)
/-- Feet that step twice within a tenth of a second while the walk becomes a trot. -/
def doubleSteps (echo : Bool) : Nat := ((List.range 8).map fun i : Nat => (doubled (mixEvents walk.clip trot.clip (i.toFloat/10) 0.2 0.5 echo (Hang.steady 60 1)) 0.1).length).sum
def swingWish : Hang.Wish := {soonest := 0.2, latest := 1.6, most := 60, calm := 3, differ := 0.3}
def swingFaults (h : Hang) : List Hang.Fault := h.faults (.split (1/240)) (Hang.nudge "scarf 1" 0 80) swingWish
def budget : Budget := {points := 200, draws := 2, masks := 0, side := 256}
def order : List Margin := margins (wren.pose "guard") (stills.map fun e => wren.pose "guard" e.2) 6
def margin (name : String) : Margin := (order.find? (·.layer == name)).getD {layer := name, need := 999, painted := 0}

/-! ## Flow of the first lesson. The times and the strain are estimates of the designer. -/

def flow : Flow := {beats := [
  {name := "On the ferry", seconds := 15, role := .story, strain := 1, story := "The other bank burns, and the ferry must cross.", art := ["idle","river","creaking wood"]},
  {name := "First thrust", seconds := 15, role := .teach, skill := "keep the distance of the pole", strain := 2, reward := "a free deck", art := ["thrust","straw doll","knock on wood"]},
  {name := "Two raiders", seconds := 20, role := .test, skill := "keep the distance of the pole", strain := 4, reward := "their boat", art := ["trot","sweep","hurt","splash"]},
  {name := "Quiet water", seconds := 12, role := .rest, strain := 1, reward := "the winter coat", story := "Her father wore the coat.", art := ["salute","coat","snow"]}]}
/-- The fastest exercise: trot to each target and strike it. -/
def exercise (targets : Nat) (rule : Strike) (way : Float := 3) : Float := targets.toFloat*(way*meter/trot.speed+rule.windup+rule.recover)
def measures : List Flow.Measure := [{beat := "First thrust", best := some (exercise 3 thrustRule)},{beat := "Two raiders", best := some (exercise 4 thrustRule + exercise 2 sweepRule)}]

def brief : List (Brief Nat) := [
  ⟨1,"Bones and slots",[``wren],[
    .sample "The figure has no fault in both skins" (wren.faults shown == []),
    .sample "A coat without a hem leaves its slot empty" (({wren with skins := [guardSuit,{coat with parts := (coat).parts.filter (·.slot != "hem")}]}).faults shown == [.empty "winter" "hem" "body"])]⟩,
  ⟨2,"Clips",[``motions,``limits],[
    .sample "Each clip fits both skins" (motions.all fun m => ["guard","winter"].all fun k => faults m k == []),
    .sample "A clip for the hem fails in the guard suit" (faults swish == [.bone "hem"] && faults swish "winter" == []),
    .review "Watch each clip in the engine without numbers. Ask whether she looks heavy enough for the pole."]⟩,
  ⟨3,"Feet",[``gait,``walk,``trot],[
    .sample "The feet stay on the ground in walk and trot" ([walk,trot].all fun m => faults m == [] && !m.stances.isEmpty),
    .sample "A walk that moves half as fast again slides" ((faults (gait "walk" 6 34 16 1.5)).any (· matches .slides ..)),
    .sample "Steps of a meter are too long for the legs" ((faults (gait "walk" 6 100 16)).any (· matches .short ..))]⟩,
  ⟨4,"Mixes",[``routes],[
    .sample "No listed change snaps, bends a joint too far or turns the long way" (Motion.allMixes wren routes == []),
    .sample "A straight mix turns the pole back through a whole circle after the salute" ((Motion.mixFaults wren salute idle 1.5 0.2 .straight 1e6).any (· matches .long "pole" _))]⟩,
  ⟨5,"Events",[``thrust,``sweep,``trot],[
    .sample "Each strike hits once at four frame rates and from each clip" ((routes.filter fun r => r.to_.clip.events.any (·.event == "hit")).all fun r => rates.all fun d => hits r d == 1),
    .sample "Steps do not double if the old clip becomes silent" (doubleSteps false == 0 && 0 < doubleSteps true),
    .sample "A game that looks only at the tick of a picture loses the hit at 12 pictures a second" ((byTick thrust).isEmpty)]⟩,
  ⟨6,"Poses",[``poses,``stills],[
    .sample "The sampled poses of both skins have no flaw" (["guard","winter"].all fun k => wren.audit k stills poses == []),
    .sample "An elbow without a soft zone folds together" ((hardJoints.audit "guard" stills poses).any (·.2 matches .shrinks "arm front" ..))]⟩,
  ⟨7,"Scarf",[``scarfSwing,``swingWish],[
    .sample "The scarf calms down in time at each frame rate" (swingFaults scarfSwing == []),
    .sample "The scarf never blows through the chest in the fight" (wren.audit "guard" swinging poses == []),
    .sample "With the whole motion of the body it does" ((wildScarf.audit "guard" (swinging wildScarf) poses).any (·.2 matches .breaks (.apart "scarf" "chest air") _))]⟩,
  ⟨8,"Skins",[``guardSuit,``coat],[
    .sample "The coat changes at most a quarter of the outline" (wren.outline "guard" "winter" (stills.map (·.2)) 6 ≤ 0.25),
    .review "Show both skins as black shapes. Ask players to name the figure."]⟩,
  ⟨9,"Budget",[``budget],[
    .sample "Each skin fits into one page of 256 pixels with one or two draw calls" (["guard","winter"].all fun k => budget.over (wren.cost k).1 == [] && (wren.cost k).2.1 ≤ 2),
    .sample "The first coat did not fit" (budget.over (({wren with skins := [coat 11]}).cost "winter").1 == ["texture"])]⟩,
  ⟨10,"Work order for the artist",[``order],[
    .sample "The sampled poses need more hidden leg than a joint of 16 pixels" (16 < (margin "leg back").need && (margin "leg back").need < (margin "leg back").painted),
    .sample "Some pose shows the whole lower back arm" ((margin "fore back").need == (margin "fore back").painted),
    .review "Paint the hidden parts of the list and look at the sweep and the hurt clip."]⟩,
  ⟨11,"Hits",[``attacks,``thrustRule,``sweepRule],[
    .sample "The pictures agree with the time and the reach of the rules" (attacks.all fun (a,_) => a.faults wren "guard" == []),
    .sample "Each clip is as long as its strike in the rules" (attacks.all fun (a,r) => (a.motion.seconds-r.windup-r.recover).abs < 0.034),
    .sample "The first draft of the thrust reached farther than the rules" ((attack (thrust 26 70) thrustRule).faults wren "guard" matches [.reach _]),
    .sample "A hit at tick 9 comes too late" ((attack (thrust 6 50 9) thrustRule).faults wren "guard" matches [.clock "event" _])]⟩,
  ⟨12,"First lesson",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" ((flow.clashes measures).isEmpty)]⟩]

/-! ## Aims. No person has played this figure yet, so no aim is confirmed. -/

def version : String := Brief.version (wren,motions,thrustRule,sweepRule)
def fit : Brief.Basis := .fitted "The limit repeats a result of the calculation."
def choice : Brief.Basis := .assumed "The limit is a choice of the designer."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Sees one woman with a pole.",[.limit "The figure has no fault in both skins" (.derived [``slots] "Each slot must show a picture."),.limit "A coat without a hem leaves its slot empty" fit],[]⟩,
  ⟨2,"Reads the intention of each clip from its first pictures.",[.limit "Each clip fits both skins" choice,.limit "A clip for the hem fails in the guard suit" fit],[]⟩,
  ⟨3,"Feels the deck under her feet.",[.limit "The feet stay on the ground in walk and trot" choice,.limit "A walk that moves half as fast again slides" fit,
    .limit "Steps of a meter are too long for the legs" (.derived [``bones] "The bones set the length of a step.")],[]⟩,
  ⟨4,"Gets an answer to each button at once.",[.limit "No listed change snaps, bends a joint too far or turns the long way" choice,
    .limit "A straight mix turns the pole back through a whole circle after the salute" fit],[]⟩,
  ⟨5,"Hears each step and each hit once.",[.limit "Each strike hits once at four frame rates and from each clip" (.derived [``thrustRule] "The rules count one hit."),
    .limit "Steps do not double if the old clip becomes silent" (.derived [``gait] "Each foot steps once in a round."),.limit "A game that looks only at the tick of a picture loses the hit at 12 pictures a second" fit],[]⟩,
  ⟨6,"Never sees an open elbow.",[.limit "The sampled poses of both skins have no flaw" choice,.limit "An elbow without a soft zone folds together" fit],[]⟩,
  ⟨7,"Sees from the scarf that she has just stopped.",[.limit "The scarf calms down in time at each frame rate" choice,.limit "The scarf never blows through the chest in the fight" choice,
    .limit "With the whole motion of the body it does" fit],[]⟩,
  ⟨8,"Knows her in every coat.",[.limit "The coat changes at most a quarter of the outline" choice],[]⟩,
  ⟨9,"Waits for no loading.",[.limit "Each skin fits into one page of 256 pixels with one or two draw calls" choice,.limit "The first coat did not fit" fit],[]⟩,
  ⟨10,"Sees no blank edge.",[.limit "The sampled poses need more hidden leg than a joint of 16 pixels" fit,.limit "Some pose shows the whole lower back arm" fit],[]⟩,
  ⟨11,"Trusts the tip of the pole.",[.limit "The pictures agree with the time and the reach of the rules" (.derived [``thrustRule,``sweepRule] "The rules decide the hit."),
    .limit "Each clip is as long as its strike in the rules" (.derived [``thrustRule,``sweepRule] "The player waits as long as the rules say."),
    .limit "The first draft of the thrust reached farther than the rules" fit,.limit "A hit at tick 9 comes too late" fit],[]⟩,
  ⟨12,"Wants to cross the river again in the coat.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 12) rows
  guardBriefSamples rows ``brief (tries := 200) (tools := [``rates,``hits,``doubleSteps,``margin,``measures,``go,``byTick])
    (broken := [("A game that looks only at the tick of a picture loses the hit at 12 pictures a second",(byTick (thrust 6 50 5)).isEmpty)])
  guardBriefMap rows (Brief.PuppetTopic.figure ++ Brief.PuppetTopic.fighter ++ Brief.MapTopic.direction) [("Bones and slots",[1]),("Clips",[2]),("Feet and targets",[3]),
    ("Mixes",[4]),("Events",[5]),("Sampled poses",[6]),("Hanging parts",[7]),("Skins",[8]),("Budget",[9]),("Work order",[10]),("Hits and rules",[11]),("Flow of play",[12])]
  guardBriefFlow aims 12 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 12)
end GamelibTest.Wren
