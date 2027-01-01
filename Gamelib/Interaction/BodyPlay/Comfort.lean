import Gamelib.Interaction.BodyPlay.Travel

/-! Discomfort in a headset over a whole session: it builds up while the eyes see a movement that the body does not feel, and it fades in a rest. `Unease` in `Travel` counts points for one short
way and compares ways. `Comfort` follows a person through scenes, breaks and the time after the game, and asks who must stop, when a break is due and which option helps.

Discomfort goes from 0 to 10 in thousandths. The scale has the steps of the Misery Scale (MISC; Bos and others, 2005), in which 6 is the first nausea. Many studies stop at 6 or 7.

**Where the shape comes from.** Each line is an assumption about the eyes in a game, also if the source measured it.
* `slide`, `push`, `turn`: sickness comes from a conflict between the senses (Reason and Brand, 1975). That the parts add up is a choice of this library.
* `turnHalf`: turning pictures make people more sick up to about 60 degrees in a second (Hu and others, 1989). Here the effect flattens and does not fall again.
* `sway`: slow vertical shaking makes people sick, most near 0.2 cycles in a second (O'Hanlon and McCauley, 1974; the dose of ISO 2631-1). Those people were moved and did not look at a picture.
* `full`: a wider field makes people more sick, and it flattens near 140 degrees (Lin and others, 2002). A dark edge that closes during a movement helps some people (Fernandes and Feiner, 2016).
* `fast`, `slow`, `lift`: a quick and a slow part with about one and ten minutes, and the slow part makes the person more sensitive (the model of Oman, 1990). The formula here is a simpler one.
* `frame`, `snap`, `cabin`: a late picture, a jump of the view and a fixed cabin around the player change the discomfort. The direction is widely reported. The numbers are guesses.
* `strain`: the eyes turn to a near thing and focus at the distance of the lenses (Hoffman and others, 2008). Discomfort that grows with the time of reading is a guess.
* `learns`: people get used to it over sessions, best with some days between them (Stanney and Kennedy, reviews around 2000). The number is a guess.

**No default is a measurement.** All numbers are parameters. Measure your own people and set `Feeler.tender` with `Comfort.fitted`. The sum cannot show that a game is safe or that a person feels well.
Everybody must be able to stop at any moment, whatever this calculation says. It gives no medical advice. -/

namespace Gamelib.BodyPlay

/-- A stretch of a session. All movements are the ones that the eyes see and the body does not feel. Real steps and real turns count nothing. -/
structure Scene where
  name : String
  seconds : Nat
  /-- Speed in millimeters in a second, and the mean change of the speed in a second. -/
  speed : Nat := 0
  push : Nat := 0
  /-- Smooth turning in degrees in a second. -/
  turn : Nat := 0
  /-- Slow vertical shaking of the view in millimeters in a second, each second. -/
  sway : Nat := 0
  /-- The thousandths of the time with these movements. -/
  moves : Nat := 1000
  /-- Turns by jumps of the view in one minute. -/
  snaps : Nat := 0
  /-- The width of the picture that moves, in degrees. A dark edge makes it smaller. -/
  field : Nat := 100
  /-- The time of one picture in microseconds. -/
  frame : Nat := 11111
  /-- A cabin or a helmet that stands still in the view. -/
  cabin : Bool := false
  /-- The thousandths of the time in which the player reads, and the distance of the text in millimeters. -/
  reads : Nat := 0
  text : Nat := 1500
  /-- The player takes the headset off or looks at a still world. -/
  rest : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A person. `tender` is the sensitivity in thousandths of a middle person, and `eyes` the one of the eyes for near things. `warn` is the discomfort at which this person wants a break. `before`
counts the earlier sessions with this movement. -/
structure Feeler where
  name : String
  tender : Nat := 1000
  eyes : Nat := 1000
  warn : Nat := 3000
  before : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The coefficients. See the head of this file for the source of each one. The conflict has the unit of thousandths: a lasting conflict of 1000 brings a middle person to `quick*(1+lift)+deep`. -/
structure Comfort where
  /-- The conflict of a very fast movement, and the speed that gives half of it. -/
  slide : Nat := 300
  slideHalf : Nat := 1500
  /-- For a change of the speed by one meter in a second, each second. -/
  push : Nat := 200
  /-- The conflict of very fast turning, and the rate that gives half of it. -/
  turn : Nat := 900
  turnHalf : Nat := 60
  sway : Nat := 400
  /-- For one jump of the view in each second. -/
  snap : Nat := 60
  /-- From this field on, in degrees, the whole conflict counts. -/
  full : Nat := 140
  /-- A picture that takes longer than `smooth` microseconds makes the conflict greater by `frame` thousandths for each millisecond. -/
  smooth : Nat := 11112
  frame : Nat := 60
  /-- The thousandths of the conflict that stay with a cabin. -/
  cabin : Nat := 700
  /-- The time of the quick and of the slow part in seconds, and their weights in thousandths of a point. `lift` is how much a slow part of 1000 raises the quick one, in thousandths. -/
  fast : Nat := 60
  slow : Nat := 600
  quick : Nat := 2000
  lift : Nat := 1000
  deep : Nat := 6000
  /-- Points of the eyes for an hour of reading with a clash of one diopter, and the seconds in which a rest takes most of them away. -/
  strain : Nat := 6000
  eyeRest : Nat := 900
  optics : Optics := {}
  /-- The share of the sensitivity that each earlier session leaves, and the least share. -/
  learns : Nat := 900
  least : Nat := 500
  /-- At this discomfort, a person must stop. -/
  stop : Nat := 6000
  deriving Repr, DecidableEq, Inhabited

namespace Comfort
variable (c : Comfort)

/-- `top*x/(x+half)`: it grows with `x` and stays below `top`. -/
def bent (top half x : Nat) : Nat := if x = 0 then 0 else top*x/(x+half)
theorem bent_le (top half x : Nat) : bent top half x ≤ top := by
  unfold bent
  split
  · exact Nat.zero_le _
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_add_right ..))

/-- The conflict of a scene in thousandths, as the mean over its time. -/
def conflict (s : Scene) : Nat :=
  if s.rest then 0 else
  let moving := (bent c.slide c.slideHalf s.speed+c.push*s.push/1000+bent c.turn c.turnHalf s.turn+c.sway*s.sway/1000)*s.moves/1000
  let all := moving+c.snap*s.snaps/60
  let wide := all*min s.field c.full/max 1 c.full
  let late := wide*(1000+c.frame*(s.frame-c.smooth)/1000)/1000
  if s.cabin then late*c.cabin/1000 else late
/-- A rest has no conflict, and a scene without a seen movement has none. -/
theorem conflict_rest (s : Scene) (h : s.rest = true) : c.conflict s = 0 := by simp [conflict,h]
theorem conflict_still (s : Scene) (speed : s.speed = 0) (push : s.push = 0) (turn : s.turn = 0) (sway : s.sway = 0) (snaps : s.snaps = 0) : c.conflict s = 0 := by
  simp [conflict,bent,speed,push,turn,sway,snaps]

/-- What a person carries: the quick and the slow part of the conflict in millionths, and the strain of the eyes in millionths of a point. -/
structure Load where
  quick : Nat := 0
  slow : Nat := 0
  eyes : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- One second of a value that follows `goal` with the time `span`. -/
def follow (x goal span : Nat) : Nat := x-x/max 1 span+goal/max 1 span
theorem follow_zero (x span : Nat) : follow x 0 span ≤ x := by unfold follow; simp
/-- More conflict never gives less. -/
theorem follow_mono (x span : Nat) {a b : Nat} (h : a ≤ b) : follow x a span ≤ follow x b span := by
  have := Nat.div_le_div_right (c := max 1 span) h
  unfold follow
  omega

/-- The sensitivity of a person after the earlier sessions. -/
def tender (p : Feeler) : Nat := p.tender*(p.before.fold (fun _ _ n => max (min c.least 1000) (n*c.learns/1000)) 1000)/1000
/-- One second of a scene with this conflict. -/
def second (conflict : Nat) (s : Scene) (x : Load) : Load where
  quick := follow x.quick (1000*conflict) c.fast
  slow := follow x.slow (1000*conflict) c.slow
  eyes :=
    let more := if s.rest then 0 else c.strain*1000/3600*c.optics.clash s.text/1000*s.reads/1000
    if more = 0 then follow x.eyes 0 c.eyeRest else x.eyes+more
/-- The discomfort of a person from 0 to 10000. -/
def feels (p : Feeler) (x : Load) : Nat :=
  let (a,b) := (x.quick/1000,x.slow/1000)
  min 10000 (c.tender p*(c.quick*a/1000*(1000+c.lift*b/1000)/1000+c.deep*b/1000)/1000)
/-- The strain of the eyes from 0 to 10000. -/
def sore (p : Feeler) (x : Load) : Nat := min 10000 (p.eyes*(x.eyes/1000)/1000)
theorem feels_le (p : Feeler) (x : Load) : c.feels p x ≤ 10000 := Nat.min_le_left ..

/-- In a rest, no part of the load grows. -/
theorem second_rest (s : Scene) (x : Load) (h : s.rest = true) :
    (c.second 0 s x).quick ≤ x.quick ∧ (c.second 0 s x).slow ≤ x.slow ∧ (c.second 0 s x).eyes ≤ x.eyes := by
  simp only [second,h]
  exact ⟨follow_zero ..,follow_zero ..,by simpa using follow_zero ..⟩
/-- A smaller load never feels worse. -/
theorem feels_mono (p : Feeler) {x y : Load} (quick : x.quick ≤ y.quick) (slow : x.slow ≤ y.slow) : c.feels p x ≤ c.feels p y := by
  have a : x.quick/1000 ≤ y.quick/1000 := Nat.div_le_div_right quick
  have b : x.slow/1000 ≤ y.slow/1000 := Nat.div_le_div_right slow
  have f : c.quick*(x.quick/1000)/1000 ≤ c.quick*(y.quick/1000)/1000 := Nat.div_le_div_right (Nat.mul_le_mul_left _ a)
  have g : 1000+c.lift*(x.slow/1000)/1000 ≤ 1000+c.lift*(y.slow/1000)/1000 := Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ b)) _
  have h : c.deep*(x.slow/1000)/1000 ≤ c.deep*(y.slow/1000)/1000 := Nat.div_le_div_right (Nat.mul_le_mul_left _ b)
  have all := Nat.div_le_div_right (c := 1000) (Nat.mul_le_mul_left (c.tender p) (Nat.add_le_add (Nat.div_le_div_right (c := 1000) (Nat.mul_le_mul f g)) h))
  simp only [feels]
  omega

/-! ## A session -/

/-- One scene of a played session. Times count in seconds from the start. -/
structure Step where
  scene : String
  rest : Bool
  /-- The seconds before the scene, and its seconds. -/
  start : Nat
  long : Nat
  /-- The discomfort at the start, at the worst second and at the end. -/
  before : Nat
  peak : Nat
  after : Nat
  /-- The first second of the whole session in this scene with at least `warn` and with at least `stop`. -/
  warned : Option Nat
  stopped : Option Nat
  eyes : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Follow one person through the scenes. Nobody stops here, so the steps after a `stopped` show what would happen. -/
def session (p : Feeler) (scenes : List Scene) (start : Load := {}) : List Step × Load := Id.run do
  let mut x := start
  let mut time := 0
  let mut out := #[]
  for s in scenes do
    let k := c.conflict s
    let before := c.feels p x
    let mut peak := before
    let mut warned := none
    let mut stopped := none
    for i in [0:s.seconds] do
      x := c.second k s x
      let d := c.feels p x
      peak := max peak d
      if p.warn ≤ d && warned.isNone then warned := some (time+i+1)
      if c.stop ≤ d && stopped.isNone then stopped := some (time+i+1)
    out := out.push {scene := s.name,rest := s.rest,start := time,long := s.seconds,before,peak,after := c.feels p x,warned,stopped,eyes := sore p x}
    time := time+s.seconds
  return (out.toList,x)

/-- The second and the scene in which a person must stop. -/
def stops (p : Feeler) (scenes : List Scene) : Option (Nat × String) := (c.session p scenes).1.findSome? fun s => s.stopped.map (·,s.scene)
/-- The second by which a break is due: the first one with the discomfort `warn`. -/
def due (p : Feeler) (scenes : List Scene) : Option Nat := (c.session p scenes).1.findSome? (·.warned)
def peak (p : Feeler) (scenes : List Scene) : Nat := ((c.session p scenes).1.map (·.peak)).foldl max 0
/-- The seconds of rest until the discomfort is at most `goal`, up to `limit` seconds. -/
def recovery (p : Feeler) (x : Load) (goal : Nat) (limit : Nat := 7200) : Option Nat := Id.run do
  let mut x := x
  for i in [0:limit+1] do
    if c.feels p x ≤ goal then return some i
    x := c.second 0 {name := "rest",seconds := 1,rest := true} x
  return none
/-- The sensitivity, in steps of 10, with which a person has to stop in this scene after `seconds`, as in your own test. It is the least one that stops in time, or nothing up to 20 times the
middle. -/
def fitted (p : Feeler) (s : Scene) (seconds : Nat) : Option Nat := Id.run do
  let hit (n : Nat) : Bool := (c.stops {p with tender := 10*n} [{s with seconds}]).isSome
  let mut (low,high) := (0,2000)
  if !hit high then return none
  for _ in [0:12] do
    if high ≤ low+1 then break
    let mid := (low+high)/2
    if hit mid then high := mid else low := mid
  return some (10*high)

/-! ## Audit of a plan -/

/-- What a session must keep. All numbers are choices of the designer. -/
structure Care where
  /-- The longest time without a rest, in seconds. -/
  stretch : Nat := 1800
  /-- A rest must bring the discomfort down to this level. -/
  rested : Nat := 1500
  /-- After the last scene, the discomfort is at most `rested` within so many seconds. -/
  tail : Nat := 1200
  eyes : Nat := 4000
  /-- The longest time of one picture in microseconds. -/
  frame : Nat := 13900
  deriving Repr, DecidableEq, Inhabited

inductive Concern where
  /-- The person reaches the level at which one must stop. -/
  | stop (who scene : String) (second : Nat)
  /-- The person wants a break in the middle of this scene, and the next rest comes so many seconds later. Nothing means that no rest comes. -/
  | due (who scene : String) (second : Nat) (rest : Option Nat)
  /-- The break is too short for this person. -/
  | short (who scene : String) (left : Nat)
  | tail (who : String) (after : Option Nat)
  | eyes (who scene : String) (points : Nat)
  /-- The scenes up to this one have no rest for so many seconds. -/
  | long (scene : String) (seconds : Nat)
  | frame (scene : String) (micros : Nat)
  deriving Repr, DecidableEq, Inhabited
def Concern.kind : Concern → String
  | .stop .. => "stop" | .due .. => "due" | .short .. => "short" | .tail .. => "tail" | .eyes .. => "eyes" | .long .. => "long" | .frame .. => "frame"

/-- The concerns for a session and some people. An empty list shows only that the calculation with these coefficients stays below these limits. -/
def concerns (people : List Feeler) (scenes : List Scene) (care : Care := {}) : List Concern := Id.run do
  let mut out := #[]
  let mut busy := 0
  for s in scenes do
    if s.rest then busy := 0
    else
      if busy ≤ care.stretch && care.stretch < busy+s.seconds then out := out.push (.long s.name (busy+s.seconds))
      busy := busy+s.seconds
      if care.frame < s.frame then out := out.push (.frame s.name s.frame)
  for p in people do
    let (steps,x) := c.session p scenes
    if let some (t,n) := steps.findSome? fun s => s.stopped.map (·,s.scene) then out := out.push (.stop p.name n t)
    for (s,i) in steps.zipIdx do
      if let some t := s.warned then
        -- One concern for each time that the person passes the level.
        if !s.rest && s.before < p.warn then
          out := out.push (.due p.name s.scene t (((steps.drop (i+1)).find? (·.rest)).map (·.start-t)))
      if s.rest && care.rested < s.after then out := out.push (.short p.name s.scene s.after)
    if let some s := steps.find? (care.eyes < ·.eyes) then out := out.push (.eyes p.name s.scene s.eyes)
    let t := c.recovery p x care.rested
    if t.all (care.tail < ·) then out := out.push (.tail p.name t)
  return out.toList

/-- A setting that a player can choose, and what it does to each scene. -/
structure Option_ where
  name : String
  change : Scene → Scene
/-- Turn by jumps of `step` degrees. The same turns need this many jumps. -/
def Option_.snap (step : Nat) : Option_ := ⟨s!"turn by jumps of {step} degrees",fun s => {s with turn := 0,snaps := s.snaps+s.turn*60*s.moves/1000/max 1 step}⟩
/-- A dark edge that leaves this width while the picture moves. -/
def Option_.edge (width : Nat) : Option_ := ⟨s!"dark edge, {width} degrees stay",fun s => {s with field := min s.field width}⟩
/-- Jump from place to place instead of gliding. The view does not move on the way. -/
def Option_.blink : Option_ := ⟨"jump from place to place",fun s => {s with speed := 0,push := 0}⟩
def Option_.cabin : Option_ := ⟨"a fixed frame around the view",fun s => {s with cabin := true}⟩
/-- No shaking and no soft starts. -/
def Option_.calm : Option_ := ⟨"steady speed and a still view",fun s => {s with push := 0,sway := 0}⟩

/-- For each option, the worst discomfort without and with it, and the seconds until the person must stop. The option that helps most comes first. Options with the same effect keep their order. -/
def helps (p : Feeler) (scenes : List Scene) (options : List Option_) : List (String × Nat × Nat × Option Nat) :=
  let old := c.peak p scenes
  let rows := options.map fun o => let l := scenes.map o.change; (o.name,old,c.peak p l,(c.stops p l).map (·.1))
  rows.foldr insert []
where
  insert (x : String × Nat × Nat × Option Nat) : List (String × Nat × Nat × Option Nat) → List (String × Nat × Nat × Option Nat)
    | [] => [x]
    | y :: l => if x.2.2.1 ≤ y.2.2.1 then x :: y :: l else y :: insert x l

end Comfort

/-! ## Tests with people -/

/-- The sums of the answers to the three groups of the Simulator Sickness Questionnaire (Kennedy and others, 1993), each answer from 0 to 3. Use it to record a test, and compare the order of
your scenes with `Comfort`. The scale of the questionnaire is not the scale of `Comfort`. -/
structure SicknessScore where
  nausea : Nat
  oculomotor : Nat
  disorientation : Nat
  deriving Repr, DecidableEq, Inhabited
/-- The weighted scores in hundredths: nausea, oculomotor, disorientation and the total, with the published weights 9.54, 7.58, 13.92 and 3.74. -/
def SicknessScore.scores (s : SicknessScore) : Nat × Nat × Nat × Nat := (954*s.nausea,758*s.oculomotor,1392*s.disorientation,374*(s.nausea+s.oculomotor+s.disorientation))

end Gamelib.BodyPlay
