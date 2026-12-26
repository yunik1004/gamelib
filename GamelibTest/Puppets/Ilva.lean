import Gamelib.Tactic.Brief.Puppets
import Gamelib.Tactic.Brief.Probe

/-!
# Ilva of Station Nine | A talking portrait

Ilva reads the weather over the radio of a lonely station. The player sees her from the chest up while she talks. The portrait consists of flat layers
that bend with parameters, so she can turn her head, look at the player, blink, breathe and speak.

Lengths are pixels of a drawing that is 800 wide and 1000 high. The first axis points to the right and the second one up. A positive head turn goes to the right of the picture.
The checks find torn meshes, gaps, conflicts and wrong times. They do not judge whether her face looks alive or fits the story. An artist must look at each form.
-/
namespace GamelibTest.Ilva
open Gamelib Puppet Gamelib.DesignDoc

/-! ## Parameters -/

def params : List Param := [
  {name := "turn"},{name := "nod"},{name := "tilt"},{name := "lean"},{name := "breath", low := 0},
  {name := "eye left", low := 0, rest := 1},{name := "eye right", low := 0, rest := 1},{name := "look x"},{name := "look y"},{name := "brows"},
  {name := "lips form"},{name := "lips open", low := 0},
  {name := "lock left", low := -20, high := 20},{name := "lock right", low := -20, high := 20},{name := "fringe", low := -12, high := 12}]

/-! ## Deformers. The chest carries the head, and the head carries three planes that move by different amounts. -/

/-- A round head: its middle moves more than its edge. -/
def bulge (a b : Pt) (x y : Float) (p : Pt) : Pt :=
  let u := 2*(p.x-a.x)/(b.x-a.x)-1
  let v := 2*(p.y-a.y)/(b.y-a.y)-1
  ⟨p.x+x*30*(1-u*u),p.y+y*22*(1-v*v)+x*u*(1-v*v)*4⟩
def box : Pt × Pt := (⟨200,360⟩,⟨600,820⟩)
def skull : Keyed := .across "turn" [-1,0,1] "nod" [-1,0,1] fun x y => (Bend.net box.1 box.2 4 4).map (bulge box.1 box.2 x y)
def plane (name : String) (x y : Float) : Deformer :=
  {name, parent := some "tilt", bend := .turn ⟨400,560⟩ (.across "turn" [-1,1] "nod" [-1,1] fun a b => #[⟨x*a,y*b⟩,⟨0,0⟩])}
def deformers (head : Keyed := skull) : List Deformer := [
  {name := "lean", bend := .turn ⟨400,0⟩ (.along "lean" [-1,1] fun a => #[⟨12*a,0⟩,⟨-3*a,0⟩])},
  {name := "chest", parent := some "lean", bend := .warp ⟨60,-40⟩ ⟨740,480⟩ 4 4 (.along "breath" [0,1] fun b =>
    (Bend.net ⟨60,-40⟩ ⟨740,480⟩ 4 4).map fun p => ⟨p.x+(p.x-400)*0.012*b,p.y+(if 80 < p.y then 7*b else 0)⟩)},
  {name := "tilt", parent := some "lean", bend := .turn ⟨400,420⟩ (.across "tilt" [-1,1] "breath" [0,1] fun a b => #[⟨0,5*b⟩,⟨-10*a,0⟩])},
  {name := "head", parent := some "tilt", bend := .warp box.1 box.2 4 4 head},
  plane "features" 34 24,plane "front" 24 12,plane "back" (-16) (-8)]

/-! ## Layers from the back to the front -/

/-- A lock of hair from its root down. The swing bends it more and more toward its tip. -/
def lock (name : String) (x : Float) (long : Float := 205) : Layer :=
  let line (angle : Float) : Shape := .band ((List.range 7).map fun i : Nat =>
    let k := i.toFloat/6
    (⟨x,690⟩ + ((⟨0,-long*k⟩ : Pt).turn (angle*(0.4+0.6*k))),22-13*k))
  {name, parent := some "front", tris := (line 0).tris, form := .along name [-20,0,20] fun a => (line a).points}
/-- The line of the lashes between the open eye and the closed one. -/
def lashLine (x e : Float) : Shape := .band [(⟨x-38,566+6*e⟩,3),(⟨x-18,556+34*e⟩,5),(⟨x+18,556+34*e⟩,5),(⟨x+38,566+6*e⟩,3)]
/-- A draft that mirrors the open lashes to close the eye. This turns their triangles over. -/
def lashMirror (x e : Float) : Shape := (lashLine x 1).map fun p => ⟨p.x,p.y-(1-e)*(p.y-565)*2⟩
def eye (side : String) (x : Float) (lash : Float → Float → Shape := lashLine) : List Layer :=
  let name := s!"eye {side}"
  let white : Shape := .oval ⟨x,572⟩ 36 23 12
  let iris : Shape := .oval ⟨x,572⟩ 19 21 12
  [{name := s!"white {side}", parent := some "features", tris := white.tris, form := .along name [0,1] fun e => white.points.map fun p => ⟨p.x,560+(p.y-560)*(0.1+0.9*e)⟩},
   {name := s!"iris {side}", parent := some "features", tris := iris.tris, clip := [s!"white {side}"], form := .across "look x" [-1,1] "look y" [-1,1] fun a b => iris.points.map (· + ⟨15*a,8*b⟩)},
   {name := s!"lash {side}", parent := some "features", tris := (lash x 1).tris, form := .along name [0,1] fun e => (lash x e).points}]
def brow (side : String) (x way : Float) : Layer :=
  let s : Shape := .band [(⟨x-38,622⟩,5),(⟨x,632⟩,7),(⟨x+38,622⟩,5)]
  {name := s!"brow {side}", parent := some "features", tris := s.tris, form := .along "brows" [-1,0,1] fun b => s.points.map fun p => ⟨p.x,p.y+12*b+way*b*(p.x-x)*0.15⟩}
/-- The dark inside of the mouth. It opens downward and becomes wide for i and narrow for o. The corners rise for a smile. -/
def mouth (form open_ : Float) (p : Pt) : Pt :=
  let x := p.x-400
  ⟨400+x*(1+0.25*form),455+(p.y-455)*(0.25+0.75*open_)-(if p.y < 455 then 14*open_ else 0)+form*0.0025*x*x⟩
def inside : Shape := .oval ⟨400,455⟩ 42 20 12
/-- The artist paints the mouth wide open, although it rests closed. The lines of the lips keep their thickness. -/
def lips (name : String) (draw : Float → Float → Shape) : Layer where
  name
  parent := some "features"
  tris := (draw 0 1).tris
  form := .across "lips form" [-1,0,1] "lips open" [0,1] fun a b => (draw a b).points
  paper := some (draw 0 1).points
def lipLine (y : Float) (form open_ : Float) : Shape :=
  .band ([(-44,0,3),(-22,0.8,5),(0,1,6),(22,0.8,5),(44,0,3)].map fun (x,k,w) => (mouth form open_ ⟨400+x,455+y*k⟩,w))
/-- A draft that squeezes the painted lips together with the mouth, so they become a hair. -/
def lipSqueezed (y form open_ : Float) : Shape := (lipLine y 0 1).map fun p => mouth form open_ ⟨p.x,(if p.y < 441 then p.y+14 else p.y)⟩
def jaw : Shape := .oval ⟨400,560⟩ 132 165 20 4
def face : Layer where
  name := "face"
  parent := some "head"
  tris := jaw.tris
  form := .along "lips open" [0,1] fun b => jaw.points.map fun p => if p.y < 480 then ⟨p.x,p.y-10*b⟩ else p
def fringe : Layer :=
  let s : Shape := .grid ⟨262,640⟩ ⟨538,790⟩ 6 2
  let round (p : Pt) : Pt := let u := (p.x-400)/138; ⟨400+(p.x-400)*(1-0.25*(p.y-640)/150*(1-u*u*0.2)),p.y-(if 700 < p.y then 55*u*u else 25*u*u)⟩
  {name := "fringe", parent := some "front", tris := s.tris, form := .along "fringe" [-12,12] fun a =>
    s.points.map fun p => let q := round p; ⟨q.x+a*(790-p.y)/150,q.y⟩}
/-- The neck goes on under the chin, because the head turns away from it. -/
def neck (top : Float := 500) : Layer := .of "neck" (some "lean") (.grid ⟨350,250⟩ ⟨450,top⟩ 2 4)
def layers (neck : Layer := neck) (lash : Float → Float → Shape := lashLine) (lip : Float → Float → Float → Shape := lipLine) : List Layer := [
  .of "back hair" (some "back") (.oval ⟨400,600⟩ 172 208 20),neck,
  .of "coat" (some "chest") (.fan [⟨90,-30⟩,⟨710,-30⟩,⟨690,190⟩,⟨560,285⟩,⟨462,330⟩,⟨400,250⟩,⟨338,330⟩,⟨240,285⟩,⟨110,190⟩]),
  face,lips "mouth" (fun a b => inside.map (mouth a b)),lips "upper lip" (lip 20),lips "lower lip" (lip (-20)),
  .of "nose" (some "features") (.fan [⟨388,505⟩,⟨412,505⟩,⟨404,545⟩])] ++
  eye "left" 338 lash ++ eye "right" 462 lash ++ [lock "lock left" 280,lock "lock right" 520,fringe,brow "left" 338 1,brow "right" 462 (-1),
  .region "throat" (some "lean") (.grid ⟨368,300⟩ ⟨432,430⟩),.region "forehead" (some "head") (.grid ⟨330,625⟩ ⟨470,690⟩),
  .region "crown" (some "tilt") (.oval ⟨400,700⟩ 95 70)]

/-! ## Hair that follows -/

def swing (name : String) : Hang :=
  {name, pulls := [{channel := "turn", shift := 24},{channel := "tilt", shift := 45, lean := -10},{channel := "lean", shift := 40, lean := -3}],
   links := [{out := name, length := 200, drag := 5}], gravity := 9000}
def hangs : List Hang := [swing "lock left",swing "lock right",{name := "fringe", pulls := [{channel := "turn", shift := 24}], links := [{out := "fringe", length := 90, drag := 14, gain := 0.5}], gravity := 9000}]
def solver : Hang.Solver := .split (1/240)
/-- The hair answers a quick turn of the head within a quarter of a second and rests after less than two seconds. -/
def calm (part : String) : Hang.Wish := if part == "fringe" then {soonest := 0.05, latest := 1, most := 12, calm := 0.5} else {soonest := 0.25, latest := 1.8, most := 20}
def model : Model := {params, deformers := deformers, layers := layers, hangs}
def poses : Demands where
  step := 8
  least := 0.35
  most := 1.8
  own := [("white left",0.08,1.4),("white right",0.08,1.4),("mouth",0.05,1.8),("upper lip",0.35,1.8),("lower lip",0.35,1.8)]
  rules := [.covered "throat",.covered "forehead" ["face"],.covered "crown",.before "fringe" "face",.before "brow left" "fringe",
    .within "mouth" "face",.apart "lock left" "mouth",.apart "lock right" "mouth"]



/-! ## One line of the story. The caller gives the sounds and their times. -/

def say (start : Float) (sounds : List (String × Float × Float × Option (Float × Float))) : List Phone :=
  (sounds.foldl (fun (t,l) (name,time,level,mouth) => (t+time,l ++ [{name, start := t, stop := t+time, level, mouth}])) (start,[])).2
/-- "Storm by noon. Stay inside." -/
def line : List Phone := say 1.5 [("s",0.09,0.3,some (0.4,0.12)),("t",0.05,0.2,some (0.3,0.15)),("o",0.17,0.9,some (-0.8,0.7)),("m",0.1,0.6,none),
  ("b",0.08,0.5,none),("ai",0.2,0.9,some (0.3,0.9)),("n",0.08,0.5,some (0.2,0.2)),("oo",0.25,0.8,some (-1,0.45)),("n",0.1,0.5,some (0.2,0.15)),
  ("pause",0.5,0,none),("s",0.09,0.3,some (0.4,0.12)),("t",0.05,0.2,some (0.3,0.15)),("ay",0.21,0.9,some (0.7,0.6)),("i",0.12,0.7,some (1,0.35)),
  ("n",0.07,0.5,some (0.2,0.2)),("s",0.09,0.3,some (0.4,0.12)),("ai",0.25,0.9,some (0.3,0.9)),("d",0.07,0.3,some (0.2,0.2))]
def spoken : Float := ((line.getLast?).map (·.stop)).getD 0
def voice : Lips := {delay := 0, rise := 0.03, fall := 0.035}

/-! ## Acting. Two motions take turns, and everything else adds to them. -/

def scene : Float := 9
def listen : Clip String := {name := "listen", length := 180, loops := true, tracks := [
  ("turn",[⟨0,-0.1,.soft⟩,⟨80,0.12,.soft⟩,⟨180,-0.1,.soft⟩]),("tilt",[⟨0,0,.soft⟩,⟨100,0.25,.soft⟩,⟨180,0,.soft⟩]),
  ("nod",[⟨0,0,.soft⟩,⟨60,-0.08,.soft⟩,⟨180,0,.soft⟩]),("lean",[⟨0,0,.soft⟩,⟨90,0.15,.soft⟩,⟨180,0,.soft⟩]),
  ("breath",[⟨0,0,.soft⟩,⟨40,1,.soft⟩,⟨90,0,.soft⟩,⟨130,1,.soft⟩,⟨180,0,.soft⟩])]}
def report : Clip String := {name := "report", length := 120, loops := true, tracks := [
  ("turn",[⟨0,0,.soft⟩,⟨50,-0.2,.soft⟩,⟨120,0,.soft⟩]),("tilt",[⟨0,0,.soft⟩,⟨30,-0.15,.soft⟩,⟨120,0,.soft⟩]),
  ("nod",[⟨0,0,.soft⟩,⟨15,-0.3,.soft⟩,⟨35,0.05,.soft⟩,⟨70,-0.25,.soft⟩,⟨120,0,.soft⟩]),("lean",[⟨0,0.05,.soft⟩,⟨60,-0.2,.soft⟩,⟨120,0.05,.soft⟩]),
  ("breath",[⟨0,0,.soft⟩,⟨45,0.8,.soft⟩,⟨120,0,.soft⟩])]}
/-- She looks at the map beside the radio before she speaks. The angle is in degrees to the right. -/
def glance (t : Float) : Float := if 0.8 ≤ t && t < 3 then 24 else 0
def gaze : Gaze := {}
def winks : List (Float × Float) := [(6.4,7.1)]
def blink : Blink := {soonest := 1.6, latest := 4.8}
/-- A draft that blinks every three seconds. -/
def clockBlink : Blink := {blink with soonest := 3, latest := 3}
def blinks (seed : Nat := 9) (until_ : Float := scene) : List Float := blink.starts seed until_ winks
/-- The faces of the scene: a small smile at the end and a wink. -/
def smile : Actor := .face "smile" [("lips form",0.4),("brows",0.4)] 5 8.5 0.3
def wink : Actor := .face "wink" [("eye right",0)] 6.4 7.1 0.12 .scale
def pictures (time : Float := scene) : List Float := Hang.steady 60 time
def cast (voice : Lips := voice) (blinks : List Float := blinks) (more : List Actor := []) : List Actor :=
  [.clip listen 0 1.7 0.4,.clip report 1.3 5 0.4,.clip listen 4.6 99 0.4,gaze.actor glance (pictures) ["look x"] "turn",
   voice.actor line (pictures) "lips form" "lips open" 0.6,smile,wink,blink.actor blinks ["eye left","eye right"]] ++ more
/-- A draft whose smile sets the whole mouth and so stops the speech. -/
def frozenSmile : Actor := .face "grin" [("lips form",0.6),("lips open",0.1)] 2 4 0.2 .set
def fast : List (String × Float) := [("eye left",20),("eye right",20),("lips open",25),("lips form",25),("look x",14)]
/-- Every third picture of the scene in a game that stutters, with the hair. -/
def shown : List (String × Picture) :=
  ((model.play cast (Hang.uneven scene) solver).toList.zipIdx.filter (·.2 % 3 == 0)).map fun ((t,v),_) => (s!"{t}",model.pose v)
def lipFaults (v : Lips) : List Lips.Fault := Lips.faults (v.follow line (pictures 5)) line
def mouthOnly : Lips := {voice with source := .level}

/-! ## Paint and memory -/

def budget : Budget := {points := 400, draws := 6, masks := 2, side := 1024}
def order : List Margin := margins (model.pose []) (model.poses 40) 8
def margin (name : String) : Margin := (order.find? (·.layer == name)).getD {layer := name, need := 999, painted := 0}
/-- Layers that never move against each other. -/
def glued (m : Model := model) : List (String × String) := joinable (m.pose []) (m.poses 20) 8 2
/-- A draft with freckles on a layer of their own. They always move with the face. -/
def freckled : Model := {model with layers := layers ++ [.of "freckles" (some "head") (.grid ⟨380,570⟩ ⟨420,590⟩)]}
/-- Every corner of the box that the head, the body, the open mouth and the hair can reach together. Random poses seldom hit such a corner. -/
def corners : List (String × List (String × Float)) :=
  ["turn","nod","tilt","lean","lips form","locks"].foldl (fun l n => l.flatMap fun (t,v) => [-1.0,1].map fun x =>
    (s!"{t} {n} {x}",if n == "locks" then ("lock left",20*x) :: ("lock right",20*x) :: v else (n,x) :: v)) [("",[("lips open",1)])]
def cornerFlaws (m : Model := model) : List (String × Flaw) := Picture.audit (m.pose []) (corners.map fun (t,v) => (t,m.pose v)) poses m.paper
/-- A draft whose locks are 20 pixels longer. Random poses with one seed passed it. Other seeds and the corners showed that a lock covers the open mouth. -/
def longLocks : Model :=
  let long (l : Layer) : Layer := if l.name == "lock left" then lock l.name 280 225 else if l.name == "lock right" then lock l.name 520 225 else l
  {model with layers := layers.map long}
def tightNeck : List Flaw := (Model.audit {model with layers := layers (neck 396)} poses 0).map (·.2)
def random : Nat := 300

/-! ## Flow of the first call. The times and the strain are estimates of the designer. -/

def flow : Flow := {beats := [
  {name := "Static", seconds := 10, role := .story, strain := 1, story := "The station has been silent for two days.", art := ["radio hiss","dark window","portrait asleep"]},
  {name := "Ilva answers", seconds := 12, role := .teach, skill := "read her eyes", strain := 2, reward := "the forecast",
    story := "She looks at a map that the player cannot see.", art := ["line 1","portrait: report","paper rustle"]},
  {name := "Ask again", seconds := 15, role := .test, skill := "read her eyes", strain := 4, reward := "the truth about the harbor",
    story := "She looks away when she speaks about the harbor.", art := ["three answers","portrait: listen"]},
  {name := "Wink", seconds := 8, role := .rest, strain := 1, reward := "a friend on the radio", art := ["portrait: smile, wink","click of the switch"]}]}
/-- The eyes need this time to reach the map, and the line lasts this long. -/
def seen : Option Float := gaze.arrival? 24 2
def measures : List Flow.Measure := [{beat := "Ilva answers", best := some spoken},{beat := "Ask again", best := seen.map (spoken + ·)}]

def brief : List (Brief Nat) := [
  ⟨1,"Layers and parameters",[``model],[
    .sample "The data has no fault" (model.faults poses == []),
    .sample "Each layer moves against its neighbors" (glued == []),
    .sample "Freckles need no layer of their own" (glued freckled == [("face","freckles")])]⟩,
  ⟨2,"Key forms",[``poses,``skull,``lashMirror,``lipSqueezed],[
    .sample "The head has a form for each corner of turn and nod" ((skull.faults {points := Bend.net box.1 box.2 4 4, tris := #[(0,1,6)]} 0.35 1.8) == []),
    .sample "A head without the corner form fails" (((skull.without 2 2).broken).contains (.corner 1 1)),
    .sample "Mirrored lashes turn over" (({model with layers := layers neck lashMirror}).faults poses matches [.form "lash left" (.shrinks ..),.form "lash right" (.shrinks ..)]),
    .sample "Squeezed lips become too thin" ((({model with layers := layers neck lashLine lipSqueezed}).faults poses).any (· matches .form "upper lip" (.shrinks ..))),
    .review "Look at each key form and at each corner in the drawing program. Ask whether the head still looks round."]⟩,
  ⟨3,"Poses",[``poses],[.sample "The sampled poses have no flaw" (model.audit poses random == []),
    .sample "No corner of head, body, mouth and hair has a flaw" (cornerFlaws == []),
    .sample "Longer locks cover the open mouth at a corner" ((cornerFlaws longLocks).any (·.2 matches .breaks (.apart "lock right" "mouth") _))]⟩,
  ⟨4,"Places behind the layers",[``neck,``poses],[
    .sample "A neck that ends at the chin opens at the throat" (tightNeck.any (· matches .breaks (.covered "throat" _) _))]⟩,
  ⟨5,"Hair",[``calm,``hangs],[
    .sample "The hair calms down in time at each frame rate" (model.hangFaults solver calm == ([],[])),
    .sample "Short hair with one step for each picture explodes" ((({swing "lock left" with links := [⟨"lock left",12,5,1⟩]}).faults .frame (Hang.nudge "turn" (-1) 1) (calm "lock left")).any (· matches .explodes _))]⟩,
  ⟨6,"Acting",[``cast,``listen,``report],[
    .sample "Both motions close their loops" ([listen,report].all fun c => c.faults (fun _ => 0.01) (fun _ => 0.1) == []),
    .sample "No two parts fight and no value passes its range" (model.actFaults cast scene 5 fast == []),
    .sample "A smile that sets the mouth stops the speech" ((model.actFaults (cast voice blinks [frozenSmile]) scene 5 fast).any (· matches .fight "lips" "grin" "lips open" _)),
    .sample "The scene has no torn or open picture" (Picture.audit (model.pose []) shown poses model.paper == []),
    .review "Play the scene to a person who does not know the story. Ask what Ilva hides."]⟩,
  ⟨7,"Blinks",[``blink,``winks],[
    .sample "The blinks are uneven and avoid the wink" (blink.faults (blinks 9 60) winks == []),
    .sample "Blinks at equal times look like a clock" (clockBlink.faults (clockBlink.starts 9 60) [] matches [.regular _])]⟩,
  ⟨8,"Lips",[``voice,``line],[
    .sample "The lips close for m and b and in silence" (lipFaults voice == []),
    .sample "Lips that follow the loudness stay open for m and b" ((lipFaults mouthOnly).filterMap (fun | .open_ n .. => some n | _ => none) == ["m","b"]),
    .sample "Lips that start a fifth of a second late fail" ((lipFaults {voice with delay := 0.2}).any (· matches .off _)),
    .review "Record the line and write the true times of the sounds into the list."]⟩,
  ⟨9,"Gaze",[``gaze,``glance],[
    .sample "The eyes reach the map in less than a fifth of a second" (seen.any (· < 0.2)),
    .sample "Eyes and head together reach 50 degrees" ((gaze.arrival? 50 2).isSome),
    .sample "The eyes alone do not reach 50 degrees" (({gaze with share := 0}).arrival? 50 2 == none)]⟩,
  ⟨10,"Budget",[``budget],[.sample "The portrait fits into one page of 1024 pixels" (budget.over model.cost.1 == [])]⟩,
  ⟨11,"Work order for the artist",[``order],[
    .sample "Each layer has more paint under its neighbor than any sampled pose needs" (["back hair","neck","face"].all fun n => (margin n).need + 8 ≤ (margin n).painted),
    .sample "No sampled pose shows the upper end of the neck" ((margin "neck").ends.all (·.y < 450)),
    .review "Paint the hidden parts as far as the list says. Then look at the extreme poses."]⟩,
  ⟨12,"First call",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time" ((flow.clashes measures).isEmpty)]⟩]

/-! ## Aims. No person has watched this portrait yet, so no aim is confirmed. -/

def version : String := Brief.version (model,line,blink,voice,gaze)
def fit : Brief.Basis := .fitted "The limit repeats a result of the calculation."
def choice : Brief.Basis := .assumed "The limit is a choice of the designer."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Sees one person and not a pile of pictures.",[.limit "The data has no fault" (.derived [``poses] "A torn mesh shows the trick."),
    .limit "Each layer moves against its neighbors" choice,.limit "Freckles need no layer of their own" fit],[]⟩,
  ⟨2,"Believes that the head is round.",[.limit "The head has a form for each corner of turn and nod" (.derived [``params] "Both parameters move at the same time."),
    .limit "A head without the corner form fails" fit,.limit "Mirrored lashes turn over" fit,.limit "Squeezed lips become too thin" fit],[]⟩,
  ⟨3,"Never sees a torn face.",[.limit "The sampled poses have no flaw" choice,.limit "No corner of head, body, mouth and hair has a flaw" choice,
    .limit "Longer locks cover the open mouth at a corner" fit],[]⟩,
  ⟨4,"Never sees through the body.",[.limit "A neck that ends at the chin opens at the throat" fit],[]⟩,
  ⟨5,"Feels the weight of the hair.",[.limit "The hair calms down in time at each frame rate" choice,.limit "Short hair with one step for each picture explodes" fit],[]⟩,
  ⟨6,"Notices that Ilva looks at something before she speaks.",[.limit "Both motions close their loops" choice,
    .limit "No two parts fight and no value passes its range" (.derived [``params] "A value at the end of its range stops the motion."),
    .limit "A smile that sets the mouth stops the speech" fit,.limit "The scene has no torn or open picture" choice],[]⟩,
  ⟨7,"Does not notice the blinks.",[.limit "The blinks are uneven and avoid the wink" choice,.limit "Blinks at equal times look like a clock" fit],[]⟩,
  ⟨8,"Hears and sees one voice.",[.limit "The lips close for m and b and in silence" choice,.limit "Lips that follow the loudness stay open for m and b" fit,
    .limit "Lips that start a fifth of a second late fail" fit],[]⟩,
  ⟨9,"Follows the eyes of Ilva to the map.",[.limit "The eyes reach the map in less than a fifth of a second" choice,
    .limit "Eyes and head together reach 50 degrees" choice,.limit "The eyes alone do not reach 50 degrees" fit],[]⟩,
  ⟨10,"Waits for no loading.",[.limit "The portrait fits into one page of 1024 pixels" choice],[]⟩,
  ⟨11,"Sees no blank edge.",[.limit "Each layer has more paint under its neighbor than any sampled pose needs" choice,
    .limit "No sampled pose shows the upper end of the neck" (.derived [``neck] "The end of the neck is a straight cut.")],[]⟩,
  ⟨12,"Wants to call the station again.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 12) rows
  guardBriefSamples rows ``brief (tries := 200) (tools := [``pictures,``random,``measures,``lipFaults,``margin])
    (broken := [("Each layer moves against its neighbors",glued freckled == [])])
  guardBriefMap rows (Brief.PuppetTopic.portrait ++ Brief.MapTopic.direction) [("Layers and parameters",[1]),("Key forms",[2]),("Sampled poses",[3]),
    ("Covered places",[4]),("Hanging parts",[5]),("Motions and expressions",[6]),("Blinks",[7]),("Lips",[8]),("Gaze",[9]),("Budget",[10]),("Work order",[11]),
    ("Flow of play",[12])]
  guardBriefFlow aims 12 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 12)
end GamelibTest.Ilva
