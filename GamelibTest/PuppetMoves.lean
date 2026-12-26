import Gamelib.Presentation.Puppet.Moves

/-! Clips, bones, soft meshes, legs that reach a target, mixes, events and hits. -/
namespace GamelibTest.PuppetMoves
open Gamelib Puppet

private def near (a b : Float) (by_ : Float := 1e-6) : Bool := (a-b).abs < by_
private def close (a b : Pt) (by_ : Float := 1e-6) : Bool := (a-b).norm < by_

/-! ## Curves and loops -/
private def curve (ease : Ease) : Curve := [⟨0,0,ease⟩,⟨10,20,ease⟩]
#guard near ((curve .line).at_ 5) 10 && near ((curve .soft).at_ 2.5) 3.125 && (curve .hold).at_ 9 == 0 && (curve .hold).at_ 10 == 20 && (curve .line).at_ 99 == 20 && Curve.at_ [] 3 == 0
private def loop (keys : Curve) : Clip String := {name := "loop", length := 10, loops := true, tracks := [("a",keys)], events := [⟨0,"start"⟩,⟨7,"step"⟩]}
private def check (c : Clip String) := c.issues (fun _ => 0.5) (fun _ => 10)
#guard check (loop [⟨0,0,.soft⟩,⟨5,3,.soft⟩,⟨10,0,.soft⟩]) == []
#guard check (loop [⟨0,0,.soft⟩,⟨5,3,.soft⟩]) == [.jump "a" 3]
-- The position closes, but the curve turns at the seam.
#guard check (loop [⟨0,0,.line⟩,⟨5,3,.line⟩,⟨10,0,.line⟩]) matches [.kink "a" _] && check {loop [⟨0,0,.line⟩,⟨5,3,.line⟩,⟨10,0,.line⟩] with loops := false} == []
#guard check (loop [⟨0,0,.line⟩,⟨10,360,.line⟩]) == [.jump "a" 360] && (loop [⟨0,0,.line⟩,⟨10,360,.line⟩]).issues (fun _ => 0.5) (fun _ => 10) (fun _ => true) == []
#guard check {loop [⟨5,0,.soft⟩,⟨5,1,.soft⟩] with loops := false, events := [⟨10,"late"⟩]} == [.keys "a",.event "late"]
#guard check {loop [] with length := 0} == [.empty] && check {loop [⟨0,0,.soft⟩] with tracks := [("a",[⟨0,1,.soft⟩]),("a",[⟨0,1,.soft⟩])]} == [.twice "a",.twice "a"]

/-! ## Events -/
private def names (l : Timeline Nat String) : List (Nat × String) := l.map fun e => (e.atTime,e.event)
private def steps := loop [⟨0,0,.soft⟩]
#guard names (steps.fired 0 11) == [(0,"start"),(7,"step"),(10,"start")] && names (steps.fired 7 7) == []
#guard names ({steps with loops := false}.fired 0 99) == [(0,"start"),(7,"step")]
-- An event at the end never happens, and it does not appear in the next round.
#guard names ({steps with events := [⟨10,"end"⟩]}.fired 0 99) == []
/-- The split of the time into pictures never changes the events. -/
example (a b d : Nat) (h : a ≤ b) (k : b ≤ d) : steps.fired a b ++ steps.fired b d = steps.fired a d := steps.fired_append h k
-- A game that looks only at the tick of each picture misses events at ten pictures per second.
private def times (rate n : Nat) : List Float := (List.range n).map fun i => i.toFloat/rate.toFloat
#guard (steps.sampled (times 30 30)).countP (· == "step") == 3 && (steps.sampled (times 10 10)).countP (· == "step") < 3
private def swing : Clip String := {name := "swing", length := 20, tracks := [("a",curve .soft)], events := [⟨2,"step"⟩,⟨9,"hit"⟩]}
private def mixed (echo : Bool) (dts : List Float) := mixEvents steps swing 0.1 0.25 2 echo dts
#guard (mixed false (Hang.steady 60 2)).map (·.2.2) == ["step","hit"] && (mixed false (Hang.uneven 2)).map (·.2.2) == ["step","hit"] && (mixed false (Hang.steady 7 2)).map (·.2.2) == ["step","hit"]
-- The old clip still sends its step, so one foot steps twice.
#guard doubled (mixed false (Hang.steady 60 2)) 0.2 == [] && (doubled (mixed true (Hang.steady 60 2)) 0.2).map (·.2) == ["step"]

/-! ## Bones -/
private def bones : List Bone := [
  {name := "hip", joint := ⟨0,100⟩, tip := ⟨0,120⟩},{name := "thigh", parent := some "hip", joint := ⟨0,100⟩, tip := ⟨3,50⟩, low := -80, high := 80},
  {name := "shin", parent := some "thigh", joint := ⟨3,50⟩, tip := ⟨0,0⟩, low := -140, high := 10},{name := "goal", joint := ⟨0,0⟩, tip := ⟨10,0⟩},
  {name := "cape", parent := some "hip", joint := ⟨0,120⟩, tip := ⟨0,80⟩, only := ["coat"]}]
private def limb (slot part bone : String) (b : List Bone := bones) : Part :=
  let x := (b.find? (·.name == bone)).getD default
  {slot, name := part, shape := .band [(x.joint,6),(x.tip,5)]}
private def slots : List Slot := [⟨"thigh","thigh",some "skin"⟩,⟨"shin","shin",some "skin"⟩,⟨"blade","shin",none⟩]
private def parts : List Part := [limb "thigh" "skin" "thigh",limb "shin" "skin" "shin",limb "blade" "long" "shin"]
private def leg (free : Bool := false) : Skeleton :=
  {bones, slots, skins := [⟨"plain",parts⟩,⟨"coat",parts⟩], reaches := if free then [] else [{name := "leg", upper := "thigh", lower := "shin", target := "goal", left := false}]}
#guard (leg).issues [("blade",some "long")] == [] && (leg).issues == [.unused "plain" "blade" "long",.unused "coat" "blade" "long"]
#guard (leg).issues [("blade",some "long"),("hat",some "red")] == [.unknown "clip" "hat",.empty "plain" "hat" "red",.empty "coat" "hat" "red"]
#guard {leg with bones := bones.reverse}.issues [("blade",some "long")] |>.contains (.unknown "shin" "thigh")
#guard {leg with bones := bones.map fun (b : Bone) => if b.name == "shin" then {b with only := ["coat"]} else b}.issues [("blade",some "long")] == [.bone "plain" "shin" "shin",.bone "plain" "blade" "shin"]
-- At rest a figure shows the drawing.
#guard ((leg).pose "plain").all fun q => ((((leg).part? "plain" q.name "skin").map (·.shape.points)).getD #[]).zip q.shape.points |>.all fun (a,b) => close a b 1e-3
private def tip (s : Skeleton) (joints : List (Joint × Float)) : Pt := ((s.solve joints).1.getD "shin" {}).at_ ⟨0,0⟩
#guard close (tip (leg true) [(⟨"thigh",.turn⟩,90)]) ⟨100,100⟩ && close (tip (leg true) [(⟨"hip",.y⟩,7),(⟨"hip",.x⟩,-2)]) ⟨-2,7⟩
-- The foot follows the target while the hip sinks, and the knee keeps its side.
#guard close (tip leg [(⟨"goal",.x⟩,20),(⟨"goal",.y⟩,10),(⟨"hip",.y⟩,-15)]) ⟨20,10⟩ 1e-3
#guard let k := ((leg).solve [(⟨"hip",.y⟩,-20)]).1.getD "shin" {} |>.at_ ⟨3,50⟩; 20 < k.x
#guard let k := ({leg with reaches := (leg).reaches.map fun (r : Reach) => {r with left := true}}.solve [(⟨"hip",.y⟩,-20)]).1.getD "shin" {} |>.at_ ⟨3,50⟩; k.x < -20
#guard ((leg).solve [(⟨"goal",.x⟩,200)]).2.2 matches [("leg",_)] && (((leg).solve [(⟨"goal",.y⟩,-20)]).2.2.headD default).2 > 19
#guard close (tip {leg true with copies := [⟨"shin","thigh",-1,false⟩]} [(⟨"thigh",.turn⟩,90)]) (((leg true).solve [(⟨"thigh",.turn⟩,90)]).1.getD "thigh" {} |>.at_ ⟨3,50⟩ |> (· + ⟨-3,-50⟩))
-- A late copy reads the angle that the constraint gives to the thigh.
private def flap (late : Bool) : Float := ({leg with copies := [⟨"cape","thigh",0.5,late⟩]}.solve [(⟨"hip",.y⟩,-20)]).2.1.getD ⟨"cape",.turn⟩ 0
#guard flap false == 0 && near (flap true) (((leg).solve [(⟨"hip",.y⟩,-20)]).2.1.getD ⟨"thigh",.turn⟩ 0/2) && 5 < flap true

/-! ## Soft meshes -/
private def upper : Bone := {name := "upper", joint := ⟨0,0⟩, tip := ⟨50,0⟩}
private def lower : Bone := {name := "lower", parent := some "upper", joint := ⟨50,0⟩, tip := ⟨100,0⟩}
private def sleeve : Shape := .grid ⟨0,-10⟩ ⟨100,10⟩ 10 1
private def arm (weights : Array (List (String × Float))) : Skeleton :=
  {bones := [upper,lower], slots := [⟨"arm","upper",some "a"⟩], skins := [⟨"plain",[{slot := "arm", name := "a", shape := sleeve, weights}]⟩]}
private def soft (width : Float) := Skeleton.soft upper lower (-width) width sleeve
#guard (arm (soft 20)).issues == [] && ((arm (soft 20)).cost "plain").2 == (2,2) && (arm (soft 20 |>.pop)).issues == [.weights "plain" "arm" 21]
#guard (arm ((soft 20).set! 3 [("upper",0.4)])).issues == [.weights "plain" "arm" 3] && (arm ((soft 20).set! 3 [("lost",1)])).issues == [.unknown "arm" "lost"]
-- A wide soft zone survives a bend that turns the triangles of a hard joint over.
private def bend (width : Float) := (arm (soft width)).audit "plain" [("bent",{joints := [(⟨"lower",.turn⟩,100)]})] {step := 5, least := 0.1, most := 3}
#guard bend 30 == [] && bend 1 matches ("bent",.shrinks "arm" ..) :: _

/-! ## Clips of a figure -/
private def lines (l : List (Nat × Float)) : Curve := l.map fun (t,x) => ⟨t,x,.line⟩
private def walk (way : Float := 40) : Motion :=
  { clip := {name := "walk", length := 20, loops := true, tracks := [(⟨"goal",.x⟩,lines [(0,20),(10,20-way),(20,20)]),(⟨"goal",.y⟩,Curve.of [(0,0),(10,0),(15,8),(20,0)]),(⟨"hip",.y⟩,Curve.of [(0,-6)])]}
    stances := [⟨"goal",⟨0,0⟩,0,10⟩], speed := 120 }
private def loose : Motion.Limits := {kink := 1000}
#guard (walk).issues leg "plain" loose == []
-- The foot goes back by 30 pixels, but the figure moves on by 40.
#guard (walk 30).issues leg "plain" loose matches [.slides "goal" 10 _]
#guard ({walk with stances := [⟨"goal",⟨0,0⟩,0,13⟩]}.issues leg "plain" loose).any (· matches .lifts ..) && {walk with stances := [⟨"goal",⟨0,0⟩,5,5⟩]}.issues leg "plain" loose == [.stance "goal"]
#guard (walk).issues leg "plain" matches [.clip (.kink ⟨"goal",.x⟩ _)]
private def one (bone : String) (keys : Curve) (more : Motion := default) : Motion := {more with clip := {name := bone, length := 20, tracks := [(⟨bone,.turn⟩,keys)]}}
#guard (one "thigh" (Curve.of [(0,0),(20,90)])).issues (leg true) "plain" matches [.bent "thigh" _ _] && (one "thigh" (Curve.of [(0,0),(20,79)])).issues (leg true) "plain" == []
#guard (one "tail" (Curve.of [(0,0)])).issues leg "plain" == [.bone "tail"] && (one "cape" (Curve.of [(0,0)])).issues leg "plain" == [.bone "cape"] && (one "cape" (Curve.of [(0,0)])).issues leg "coat" == []
#guard (one "hip" (Curve.of [(0,0)]) {(default : Motion) with swaps := [("blade",[(0,none),(5,some "short")])]}).issues leg "plain" == [.part "blade" "short"]
#guard {walk with clip := {(walk).clip with tracks := [(⟨"hip",.y⟩,Curve.of [(0,0),(10,30),(20,0)])]}, stances := []}.issues leg "plain" loose matches [.short "leg" 10 _]

/-! ## Mixes -/
private def turned (angle : Float) (name : String := "thigh") : Motion := {clip := {name := s!"{angle}", length := 20, loops := true, tracks := [(⟨name,.turn⟩,lines [(0,angle)])]}}
#guard (Motion.mix ((turned 170).frame 0) ((turned (-170)).frame 0) 0.5).joints.map (·.2) == [180] && (Motion.mix ((turned 170).frame 0) ((turned (-170)).frame 0) 0.5 .straight).joints.map (·.2) == [0]
private def free : Skeleton := {leg true with bones := bones.map fun (b : Bone) => {b with low := -180, high := 180}}
#guard Motion.mixIssues free (turned 170) (turned (-170)) 0 0.2 == []
#guard (Motion.mixIssues free (turned 170) (turned (-170)) 0 0.2 .straight 99999).map (fun | .long b s => (b,s.round) | _ => ("",0)) == [("thigh",340)]
#guard Motion.mixIssues free (turned 0) (turned 60) 0 0 matches .snap "thigh" _ _ :: _
-- A joint without a curve goes back to rest.
#guard (Motion.mix ((turned 40).frame 0) {} 1).joints.map (·.2) == [0]
#guard (Motion.mixIssues (leg true) (turned 70) (turned 100) 0 0.3).any (· matches .bent "thigh" _ _)
#guard (Motion.allMixes free [⟨turned 170,turned (-170),0.2,0⟩,⟨turned 0,turned 60,0,0⟩] 2).map (fun (a,b,_,_) => (a,b)) == [("0.000000","60.000000"),("0.000000","60.000000")]
#guard (Motion.stills [walk] [⟨walk,walk,0.2,0⟩] 5).length == 5 + 3

#guard ({from_ := walk, to_ := walk, fade := 0.2, soonest := 0.2} : Motion.Route).ages 3 |>.map (fun x => (x*30).round) |> (· == [6,13,20])

/-! ## Hanging bones -/
private def caped : Skeleton := {leg true with hangs := [{name := "cape", pulls := [{channel := "hip", shift := 1},{channel := "hip turn", lean := 1}], links := [⟨"cape",40,8,1⟩]}]}
private def dash : Motion := {clip := {name := "dash", length := 10, tracks := [(⟨"hip",.x⟩,Curve.of [(0,0),(10,200)])]}}
private def swayed := caped.sway ((times 60 120).map fun t => (t,dash.at_ t))
private def cape (f : Frame) : Float := ((f.joints.find? (·.1 == ⟨"cape",.turn⟩)).map (·.2)).getD 0
#guard (swayed.any fun (_,f) => cape f < -20) && (swayed.getLast?).any fun (_,f) => (cape f).abs < 3
-- The cape keeps its direction when the hip turns.
#guard (((caped.sway [(0,{joints := [(⟨"hip",.turn⟩,30)]}),(1,{joints := [(⟨"hip",.turn⟩,30)]})]).getLast?).map fun (_,f) => cape f).any (near · (-30) 1)

/-! ## Skins and hits -/
#guard near ((leg).outline "plain" "coat" [{}] 4) 0 && 0.05 < ({leg with skins := [⟨"plain",parts⟩,⟨"coat",parts.map fun (p : Part) => {p with shape := p.shape.map fun (q : Pt) => ⟨2*q.x,q.y⟩}⟩]}.outline "plain" "coat" [{}] 4)
private def fighter (reach : Float := 100) : Skeleton :=
  { bones := [{name := "root", joint := ⟨0,0⟩, tip := ⟨0,50⟩},{name := "arm", parent := some "root", joint := ⟨0,50⟩, tip := ⟨100,50⟩}]
    slots := [⟨"sword","arm",some "s"⟩,⟨"box","root",none⟩]
    skins := [⟨"plain",[{slot := "sword", name := "s", shape := .grid ⟨0,45⟩ ⟨100,55⟩}]⟩]
    common := [{slot := "box", name := "b", shape := .grid ⟨30,40⟩ ⟨reach,65⟩, drawn := false}] }
private def cut (event stop : Nat) : Motion where
  clip := {name := "cut", length := 30, tracks := [(⟨"arm",.turn⟩,Curve.of [(0,60),(9,60),(12,0),(30,0)])], events := [⟨event,"hit"⟩]}
  swaps := [("box",[(0,none),(12,some "b"),(stop,none)])]
private def attack (event : Nat := 12) (stop : Nat := 15) : Attack := {motion := cut event stop, start := 0.4, stop := 0.5, reach := 100, box := "box", event := "hit", by_ := ["sword"]}
#guard (attack).issues (fighter) "plain" == []
#guard (attack 16).issues (fighter) "plain" matches [.clock "event" _] && (attack 12 24).issues (fighter) "plain" matches [.clock "box ends" _]
#guard {attack with event := "clang"}.issues (fighter) "plain" == [.event 0] && (attack 12 12).issues (fighter) "plain" == [.noBox]
#guard (attack).issues (fighter 140) "plain" matches [.reach _,.empty _] && (attack).issues (fighter 60) "plain" matches [.reach _,.past _]
end GamelibTest.PuppetMoves
