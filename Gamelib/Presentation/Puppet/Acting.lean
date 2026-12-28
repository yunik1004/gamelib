import Gamelib.Core.Decimal
import Gamelib.Presentation.Puppet.Model
import Gamelib.Presentation.Puppet.Track

/-! Let motions, expressions, blinks, lips and the gaze act on the parameters of a puppet at the same time. Find two parts that fight for one parameter, values beyond a range, lips that
are open in silence, and blinks like a clock.

Times are seconds. The sound level and the vowels come from the caller, so the checks do not hear a recording. -/

namespace Gamelib.Puppet

/-- How a part of the acting changes a parameter. `scale` multiplies, for example so that a blink closes an eye that already smiles. -/
inductive Mode where | set | add | scale deriving Repr, BEq, DecidableEq, Inhabited

/-- One part of the acting. The parts work from the first one to the last one. Parts of one `group` replace each other, such as two motions during a crossfade, and
they do not count as a fight. -/
structure Actor where
  name : String
  group : String := name
  mode : Mode := .set
  /-- From zero to one. -/
  weight : Float → Float := fun _ => 1
  value : Float → Values
  deriving Inhabited

namespace Actor

/-- One from `start` to `stop`, with a slope of `fade` seconds inside each end. -/
def slope (start stop fade : Float) (t : Float) : Float :=
  if t < start || stop < t then 0 else if fade ≤ 0 then 1 else max 0 (min 1 (min ((t-start)/fade) ((stop-t)/fade)))

def clip (c : Clip String) (start stop : Float) (fade : Float := 0.25) (group : String := "motion") (mode : Mode := .set) : Actor where
  name := c.name
  group
  mode
  weight := slope start stop fade
  value t := c.tracks.map fun (n,k) => (n,k.at_ (c.local_ ((t-start)*c.rate.real)))

/-- An expression holds its values between two times. -/
def face (name : String) (values : Values) (start stop : Float) (fade : Float := 0.2) (mode : Mode := .add) : Actor :=
  {name, group := "face", mode, weight := slope start stop fade, value := fun _ => values}

/-- Read a table of times and values. Between two rows the values move on a line. -/
def table (name : String) (rows : Array (Float × Values)) (mode : Mode := .set) : Actor where
  name
  mode
  value t := Id.run do
    if rows.isEmpty then return []
    let mut (a,b) := (0,rows.size-1)
    while a+1 < b do
      let k := (a+b)/2
      if (rows[k]!).1 ≤ t then a := k else b := k
    let ((x,v),(y,w)) := (rows[a]!,rows[b]!)
    let s := if y ≤ x then 0 else max 0 (min 1 ((t-x)/(y-x)))
    return (v.zip w).map fun ((n,p),(_,q)) => (n,p+(q-p)*s)
end Actor

/-! ## The whole act -/

/-- The values before any limit. A parameter that no part writes stays at its rest. -/
def Model.act (m : Model) (actors : List Actor) (t : Float) : Values :=
  actors.foldl (init := m.rest) fun v a =>
    let w := a.weight t
    if w ≤ 0 then v else
    let l := a.value t
    v.map fun (n,x) => match l.find? (·.1 == n) with
      | none => (n,x)
      | some (_,y) => (n,match a.mode with | .set => x+w*(y-x) | .add => x+w*y | .scale => x*(1+w*(y-1)))

inductive Actor.Issue where
  /-- The part writes a parameter that the puppet lacks. -/
  | unknown (actor param : String)
  /-- Two parts set one parameter at this time. The later one wins. -/
  | fight (a b param : String) (time : Float)
  /-- A later part sets the parameter, so the change of the first part is lost. -/
  | lost (a by_ param : String) (time : Float)
  /-- The sum passes the range, so the motion stops at the end of it. -/
  | beyond (param : String) (time value : Float)
  /-- The parameter jumps between two pictures. The speed counts whole ranges per second. -/
  | snap (param : String) (time speed : Float)
  deriving Repr, BEq

/-- Look at each picture until the end, `rate` times in a second. `quick` is the greatest speed of a parameter in whole ranges per second, with other numbers for the names in `own`.
Report the first time for each pair of parts and each parameter. -/
def Model.actIssues (m : Model) (actors : List Actor) (until_ : Float) (quick : Float := 8) (own : List (String × Float) := []) (rate : Nat := 60) : List Actor.Issue := Id.run do
  let mut out := #[]
  let push (out : Array Actor.Issue) (f : Actor.Issue) : Array Actor.Issue :=
    let like : Actor.Issue → Actor.Issue → Bool
      | .unknown a p,.unknown b q => a == b && p == q
      | .fight a b p _,.fight c d q _ | .lost a b p _,.lost c d q _ => a == c && b == d && p == q
      | .beyond p _ _,.beyond q _ _ | .snap p _ _,.snap q _ _ => p == q
      | _,_ => false
    if out.any (like f) then out else out.push f
  let mut last := m.act actors 0
  for i in [0:(until_*rate.real).ceil.toUInt64.toNat+1] do
    let t := i.real/rate.real
    let on := (actors.filter fun a => 0 < a.weight t).map fun a => (a,a.weight t,(a.value t).map (·.1))
    for ((a,_,l),k) in on.zipIdx do
      for n in l do if (m.param? n).isNone then out := push out (.unknown a.name n)
      for (b,w,r) in on.drop (k+1) do
        unless a.group == b.group || b.mode != .set do
          for n in l do if r.contains n then
            if a.mode == .set then out := push out (.fight a.name b.name n t)
            else if 0.5 ≤ w then out := push out (.lost a.name b.name n t)
    let now := m.act actors t
    for ((n,x),(_,y)) in now.zip last do
      if let some p := m.param? n then
        let slack := (p.high-p.low)*0.001
        if !(p.low-slack ≤ x && x ≤ p.high+slack) then out := push out (.beyond n t x)
        let speed := (x-y).abs/(p.high-p.low)*rate.real
        if ((own.find? (·.1 == n)).map (·.2)).getD quick < speed then out := push out (.snap n t speed)
    last := now
  return out.toList

/-- Play the act picture by picture with the hanging parts. The answer holds the values that the game shows. -/
def Model.play (m : Model) (actors : List Actor) (dts : List Float) (solver : Hang.Solver := .split (1/240)) : Array (Float × Values) := Id.run do
  let get (v : Values) (n : String) : Float := ((v.find? (·.1 == n)).map (·.2)).getD 0
  let first := m.clamp (m.act actors 0)
  let mut states := m.hangs.map fun h => (h,h.still (get first))
  let mut t := 0
  let mut out := #[(0.0,first)]
  for dt in dts do
    t := t+dt
    let mut v := m.clamp (m.act actors t)
    let read := get v
    states := states.map fun (h,s) => (h,h.step solver s read dt)
    for (h,s) in states do
      let o := h.out s read
      v := v.map fun (n,x) => (n,((o.find? (·.1 == n)).map (·.2)).getD x)
    out := out.push (t,m.clamp v)
  return out

/-! ## Blinks -/

/-- A blink closes, stays shut and opens. `soonest` and `latest` limit the time between two starts. -/
structure Blink where
  soonest : Float := 2
  latest : Float := 6
  close : Float := 0.07
  shut : Float := 0.05
  open_ : Float := 0.13
  deriving Repr, BEq, Inhabited

namespace Blink
def length (b : Blink) : Float := b.close+b.shut+b.open_
/-- Starts of the blinks up to a time. A blink that would touch one of the `busy` times waits until this time is over. -/
def starts (b : Blink) (seed : Nat) (until_ : Float) (busy : List (Float × Float) := []) : List Float := Id.run do
  let mut gen := Lab.Dice.ofSeed seed
  let mut t := 0
  let mut out := #[]
  while out.size < 10000 do
    let (n,g) := gen.roll 1001
    gen := g
    t := t+b.soonest+(b.latest-b.soonest)*n.real/1000
    for (x,y) in busy do if x < t+b.length && t < y then t := y+0.1
    if until_ < t then break
    out := out.push t
    if b.latest ≤ 0 then break
  return out.toList
/-- How far the eye is open, from zero to one. -/
def open_At (b : Blink) (starts : List Float) (t : Float) : Float :=
  starts.foldl (init := 1) fun x s =>
    let u := t-s
    min x (if u < 0 || b.length ≤ u then 1 else if u < b.close then 1-u/b.close else if u < b.close+b.shut then 0 else (u-b.close-b.shut)/b.open_)
def actor (b : Blink) (starts : List Float) (eyes : List String) : Actor :=
  {name := "blink", mode := .scale, value := fun t => eyes.map fun n => (n,b.open_At starts t)}

inductive Issue where
  /-- The times between the blinks are nearly equal. The number is the spread as a share of the mean. -/
  | regular (spread : Float)
  | rare (start wait : Float)
  | hasty (start wait : Float)
  /-- The blink touches a time at which the eyes do something else, for example a wink. -/
  | during (start : Float)
  | few
  deriving Repr, BEq

/-- Check a list of blinks. Less than three blinks give no answer about the rhythm. -/
def issues (b : Blink) (starts : List Float) (busy : List (Float × Float)) (spread : Float := 0.15) : List Issue :=
  let gaps := (starts.zip (starts.drop 1)).map fun (x,y) => (x,y-x)
  let n := gaps.length.real
  let mean := gaps.foldl (fun s (_,g) => s+g) (0 : Float)/n
  let var := gaps.foldl (fun s (_,g) => s+(g-mean)*(g-mean)) (0 : Float)/n
  let long := busy.foldl (fun s (x,y) => s+y-x+0.2) (0 : Float)
  (if starts.length < 3 then [.few] else if var.sqrt/mean < spread then [.regular (var.sqrt/mean)] else []) ++
  (gaps.filterMap fun (x,g) => if g < b.soonest-1e-6 then some (.hasty x g) else if b.latest+long < g then some (.rare x g) else none) ++
  starts.filterMap fun s => if busy.any fun (x,y) => x < s+b.length && s < y then some (.during s) else none
end Blink

/-! ## Lips -/

/-- One sound of a line. `mouth` holds the form and the opening of the lips from zero to one. A sound without them needs closed lips, such as m, b and p. Silence is a
sound with the level zero. -/
structure Phone where
  name : String
  start : Float
  stop : Float
  level : Float := 0.7
  mouth : Option (Float × Float) := none
  deriving Repr, BEq, Inhabited

/-- How the lips follow the line. `level` opens them by the loudness alone, so a loud m opens them too. `vowels` uses the mouth of each sound. -/
inductive Lips.Source where | level | vowels deriving Repr, BEq, DecidableEq, Inhabited

/-- `delay` is the time between the sound and the start of the motion. `rise` and `fall` are the times in which the lips do about two thirds of the way. -/
structure Lips where
  source : Lips.Source := .vowels
  delay : Float := 0
  rise : Float := 0.03
  fall : Float := 0.04
  deriving Repr, BEq, Inhabited

namespace Lips
/-- The form and the opening that the line asks for at a time. -/
def target (source : Source) (line : List Phone) (t : Float) : Float × Float :=
  match line.find? fun p => p.start ≤ t && t < p.stop with
  | none => (0,0)
  | some p => match source with
    | .level => (0,p.level)
    | .vowels => if p.level ≤ 0 then (0,0) else p.mouth.getD (0,0)

/-- The time, the form and the opening after each picture. The motion does not depend on the frame rate apart from the times at which the game looks at the line. -/
def follow (l : Lips) (line : List Phone) (dts : List Float) : Array (Float × Float × Float) := Id.run do
  let mut (t,f,o) := (0.0,0.0,0.0)
  let mut out := #[(t,f,o)]
  for dt in dts do
    t := t+dt
    let (f',o') := target l.source line (t-l.delay)
    let tau := if o < o' then l.rise else l.fall
    let k := if tau ≤ 0 then 1 else 1-(-dt/tau).exp
    f := f+k*(f'-f)
    o := o+k*(o'-o)
    out := out.push (t,f,o)
  return out

/-- Write the form and the opening to two parameters. `wide` scales the form. -/
def actor (l : Lips) (line : List Phone) (dts : List Float) (form open_ : String) (wide : Float := 1) : Actor :=
  .table "lips" ((l.follow line dts).map fun (t,f,o) => (t,[(form,wide*f),(open_,o)]))

inductive Issue where
  /-- The lips never close during this sound. The number is their least opening. -/
  | open_ (phone : String) (start least : Float)
  /-- The lips are still open in a silence that has lasted for the given time. -/
  | silence (time opening : Float)
  /-- The motion fits best if the sound moves by this time. A positive number means that the lips are late. -/
  | off (seconds : Float)
  /-- The lips hardly move during the line. -/
  | still (range : Float)
  deriving Repr, BEq

/-- Compare the opening of the lips with the line. `shut` is the greatest opening of closed lips, `calm` the time that the lips may need after the start of a silence, and `late` the greatest
delay in either direction. The delay is the shift with the least squared difference, in steps of a hundredth of a second. -/
def issues (rows : Array (Float × Float × Float)) (line : List Phone) (shut : Float := 0.15) (calm : Float := 0.15) (late : Float := 0.08) : List Issue :=
  let opening := rows.map fun (t,_,o) => (t,o)
  let closed := line.filter fun p => 0 < p.level && p.mouth.isNone
  let least (p : Phone) := opening.foldl (fun m (t,o) => if p.start ≤ t && t ≤ p.stop+late then min m o else m) 1
  let quiet (t : Float) := !(line.any fun p => 0 < p.level && p.start-late ≤ t && t < p.stop+calm)
  let error (shift : Float) := opening.foldl (fun s (t,o) => let d := o-(target .vowels line (t-shift)).2; s+d*d) 0
  let best := ((List.range 61).map fun i => (i.real-20)/100).foldl (fun (e,x) s => let f := error s; if f < e then (f,s) else (e,x)) (1e18,0)
  let top := opening.foldl (fun m (_,o) => max m o) (0 : Float)
  let low := opening.foldl (fun m (_,o) => min m o) (1 : Float)
  (closed.filterMap fun p => if shut < least p then some (.open_ p.name p.start (least p)) else none) ++
  ((opening.find? fun (t,o) => quiet t && shut < o).map fun (t,o) => .silence t o).toList ++
  (if top-low < 0.2 then [.still (top-low)] else if late < best.2.abs then [.off best.2] else [])
end Lips

/-! ## Gaze -/

/-- The eyes and the head follow a target. `eye` and `head` are degrees for one unit of their parameters. The head takes `share` of the way and moves slowly. The eyes take the rest and
move quickly. `eyeTime` and `headTime` are the times for about two thirds of the way. -/
structure Gaze where
  eye : Float := 25
  head : Float := 30
  share : Float := 0.6
  eyeTime : Float := 0.05
  headTime : Float := 0.25
  deriving Repr, BEq, Inhabited

namespace Gaze
/-- The time, the eye parameter and the head parameter for one axis after each picture. `target` is an angle in degrees. -/
def follow (g : Gaze) (target : Float → Float) (dts : List Float) : Array (Float × Float × Float) := Id.run do
  let unit (x : Float) := max (-1) (min 1 x)
  let mut (t,e,h) := (0.0,0.0,0.0)
  let mut out := #[(t,e,h)]
  for dt in dts do
    t := t+dt
    let want := target t
    h := h+(1-(-dt/g.headTime).exp)*(unit (g.share*want/g.head)-h)
    e := e+(1-(-dt/g.eyeTime).exp)*(unit ((want-h*g.head)/g.eye)-e)
    out := out.push (t,e,h)
  return out

def actor (g : Gaze) (target : Float → Float) (dts : List Float) (eyes : List String) (head : String) (mode : Mode := .add) : Actor :=
  .table "gaze" ((g.follow target dts).map fun (t,e,h) => (t,(eyes.map fun n => (n,e)) ++ [(head,h)])) mode

/-- The time until the sum of both stays within `near` degrees of a target that jumps to `angle`. No answer means that the gaze does not get there in ten seconds. -/
def arrival? (g : Gaze) (angle near : Float) (rate : Nat := 60) : Option Float :=
  let l := g.follow (fun _ => angle) (Hang.steady rate 10)
  let last := l.foldl (fun m (t,e,h) => if near < (e*g.eye+h*g.head-angle).abs then t else m) (-1)
  if ((l.back?).map (·.1)).getD 0 ≤ last then none else some (max 0 last)
end Gaze

end Gamelib.Puppet
