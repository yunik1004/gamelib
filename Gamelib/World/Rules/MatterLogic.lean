import Gamelib.World.Rules.MatterGoods

/-! Plates, switches, keys, doors and wires. A signal is the fact `on` of a thing, with the value `yes` or `no`. Every rule can read it: a lamp, a motor, a trap or a person. So these rules do not know
what they switch.

* `plates`: a thing with the stat `plate` is on while at least so many kilograms press on it. Stacked loads count, and an impact counts for a moment.
* `switches`: the order `press` turns a thing with the stat `switch` or `door` over. A value of `switch` below one is the time in seconds after which it goes back.
  The order `throttle` with an `amount` adds to the stat `throttle` of a machine in reach. `unlock` opens the fact `lock` of a thing with the good or the fact that it names, and `lock` closes it
  again.
* `logic`: the fact `logic` of a thing is a text that sets its own `on`.
* `doors`: a thing with the stat `door` opens while it is on and not locked. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- The signal of a thing. -/
def isOn (t : Thing) : Bool := t.fact? "on" == some "yes"

private def signal (w : World) (i : Id) (t : Thing) (now : Bool) : Array Change := if (t.fact? "on").isSome && isOn t == now then #[] else
  #[.learn i "on" (if now then "yes" else "no"),.event {kind := "switched",who := some i,at_ := t.at_,what := if now then "yes" else "no",amount := w.time}]

def plates : Rule Unit := .each "plates" (fun t => 0 < t.base "plate") fun w i t =>
  let force := w.touches.foldl (init := (0 : Float)) fun s c => if c.b == i && 0.5 < c.normal.z || c.a == i && c.normal.z < -0.5 then s + c.force else s
  let load := force/(w.tick*max 1e-6 w.gravity)
  -- The contacts shake a little, so a plate lets go at half of the load.
  signal w i t (w.stat i "plate"*(if isOn t then 0.5 else 0.98) ≤ load)

/-- With `spend` a key that is a good is used up. -/
def switches (reach : Float := 0.8) (spend : Bool := false) : Rule Unit := .of "switches" fun w => (acts w).flatMap fun o => Id.run do
  if !["press","throttle","unlock","lock"].contains o.verb then return #[]
  let (some i,some t) := (o.target,w.thing? o.who) | return #[]
  let some u := w.thing? i | return #[]
  let no : Array Change := #[.event {kind := "refused",who := some o.who,whom := some i,at_ := t.at_,what := o.verb}]
  if !reaches w o.who i reach then return no
  let lock := (u.fact? "lock").getD ""
  let holds (key : String) : Bool := 0 < t.count key || ((t.fact? key).getD "") != ""
  match o.verb with
  | "throttle" => return #[.mark {who := i,stat := "throttle",plus := o.amount}]
  | "unlock" =>
    if lock == "" || !holds lock then return no
    let pay : Array Change := if spend && 0 < t.count lock then #[.deal [⟨some o.who,none,lock,1⟩]] else #[]
    return pay ++ #[.learn i "lock" "",.learn i "key" lock,.event {kind := "unlocked",who := some o.who,whom := some i,at_ := u.at_}]
  | "lock" =>
    let key := (u.fact? "key").getD ""
    if lock != "" || key == "" || !holds key then return no
    return #[.learn i "lock" key,.event {kind := "locked",who := some o.who,whom := some i,at_ := u.at_}]
  | _ =>
    let s := u.base "switch"
    if s ≤ 0 && u.base "door" ≤ 0 || lock != "" then return no
    let back : Array Change := if 0 < s && s < 1 then #[.later s (.learn i "on" "no")] else #[]
    return #[Change.event {kind := "pressed",who := some o.who,whom := some i,at_ := u.at_}] ++ signal w i u (0 < s && s < 1 || !isOn u) ++ back

/-! ## Logic -/

/-- What a condition compares: a signal, a number with a limit, or a fact with a text. Without a name it is the time of the world in seconds. -/
inductive Test where
  | on
  | less (key : String) (limit : Float)
  | more (key : String) (limit : Float)
  | fact (key value : String)
  deriving Repr, BEq, Inhabited

structure Atom where
  flip : Bool
  name : String
  test : Test
  deriving Repr, BEq, Inhabited

/-- Read a decimal number with an optional sign. -/
def number? (s : String) : Option Float :=
  let s := s.trimAscii.toString
  let (sign,s) := if s.startsWith "-" then ((-1 : Float),(s.drop 1).toString) else (1,s)
  match s.splitOn "." with
  | [a] => a.toNat?.map fun n => sign*n.real
  | [a,b] => do some (sign*((← a.toNat?).real + (← b.toNat?).real/Float.pow 10 b.length.real))
  | _ => none

private def side (s : String) : String × String := match s.trimAscii.toString.splitOn "." with
  | name :: key :: rest => (name.trimAscii.toString,(".".intercalate (key :: rest)).trimAscii.toString)
  | _ => ("",s.trimAscii.toString)

/-- Read one condition: `a`, `!a`, `tank.fuel < 2`, `boat.z > 1.5`, `time > 3` or `gate.lock = red key`. -/
def Atom.read? (s : String) : Option Atom := do
  let s := s.trimAscii.toString
  let (flip,s) := if s.startsWith "!" then (true,(s.drop 1).trimAscii.toString) else (false,s)
  guard (s != "")
  match s.splitOn "<",s.splitOn ">",s.splitOn "=" with
  | [a,b],_,_ => let (n,k) := side a; some ⟨flip,n,.less k (← number? b)⟩
  | _,[a,b],_ => let (n,k) := side a; some ⟨flip,n,.more k (← number? b)⟩
  | _,_,[a,b] => let (n,k) := side a; some ⟨flip,n,.fact k b.trimAscii.toString⟩
  | _,_,_ => some ⟨flip,s,.on⟩

/-- Read a text such as `a & !b | tank.fuel < 2`. `|` joins groups, and `&` binds more strongly. There are no brackets. -/
def wires? (text : String) : Option (List (List Atom)) := (text.splitOn "|").mapM fun g => (g.splitOn "&").mapM Atom.read?

/-- A number of a thing: `x`, `y`, `z`, `speed`, a meter, a good or a stat. -/
def measure (w : World) (i : Id) (t : Thing) (key : String) : Float := match key with
  | "x" => t.at_.x | "y" => t.at_.y | "z" => t.at_.z | "speed" => t.velocity.length
  | _ => match t.meter? key with
    | some m => m.value
    | none => if 0 < t.count key then (t.count key).real else w.stat i key

/-- A text that the rule has read, with the numbers of the things, and since when its value is new. -/
structure Gate where
  who : Id
  text : String
  groups : List (List (Atom × Option Id))
  since : Float := 0
  deriving Inhabited

/-- The fact `logic` of a thing joins the signals, meters, goods, places and facts of other things, which it calls by their names, or `self`. An unknown name is never on.
With the stat `delay` a new value must hold for so many seconds. With the stat `latch` the signal stays on after the first time. A text that nobody can read gives the event `unclear`, once. -/
def logic : Rule (Array Gate) := .keep "logic" (fun _ => #[]) fun w s => Id.run do
  let mut out : Array Change := #[]
  let mut next : Array Gate := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty then continue
    let some text := t.fact? "logic" | continue
    let find (n : String) : Option Id := if n == "self" then some i else if n == "" then none else w.find? n
    let old := s.find? fun g => g.who == i && g.text == text
    let g : Gate := match old with
      | some g => {g with groups := g.groups.map (·.map fun (a,j) => (a,if (j.bind w.thing?).isSome then j else find a.name))}
      | none => {who := i,text,groups := ((wires? text).getD []).map (·.map fun a => (a,find a.name)),since := w.time}
    if old.isNone && (wires? text).isNone then out := out.push (.event {kind := "unclear",who := some i,at_ := t.at_,what := text})
    let holds (a : Atom) (j : Option Id) : Bool :=
      let thing := j.bind fun j => (w.thing? j).map (j,·)
      let value (key : String) : Option Float := if a.name == "" then (if key == "time" then some w.time else none) else thing.map fun (j,u) => measure w j u key
      a.flip != match a.test with
        | .on => thing.any (isOn ·.2)
        | .less k x => (value k).any (· < x)
        | .more k x => (value k).any (x < ·)
        | .fact k v => thing.any fun (_,u) => (u.fact? k).getD "" == v
    let now := g.groups.any fun l => l.all fun (a,j) => holds a j
    let now := now || isOn t && 0 < t.base "latch"
    let g := if now == isOn t then {g with since := w.time} else g
    if t.base "delay" ≤ w.time - g.since + 1e-9 then out := out ++ signal w i t now
    next := next.push g
  return (out,next)

/-! ## Doors -/

/-- Doors, gates, lifts and hatches. The stat `door` is the time in seconds to open. Open, the thing stands `slidex`, `slidey` and `slidez` meters away in its own axes, or turned
by `swing` degrees around the up axis through `hingex` and `hingey`. The meter `open` goes from 0 to 1. A door that closes waits for a body in its way. A door of a ship stays at its ship. -/
def doors : Rule Unit := .each "doors" (fun t => 0 < t.base "door") fun w i t => Id.run do
  let some m := t.meter? "open" | return #[.meter i "open" (some ⟨0,1,0⟩)]
  let want := isOn t && ((t.fact? "lock").getD "") == ""
  let step := w.tick*w.pace i/w.stat i "door"
  let v := if want then min 1 (m.value + step) else max 0 (m.value - step)
  if v == m.value then return #[]
  let part := v - m.value
  let f := t.frame
  let slide := f.dir ⟨t.base "slidex",t.base "slidey",t.base "slidez"⟩
  let moved := {f with at_ := f.at_ + slide.scale part}
  let angle := t.base "swing"
  let g : Frame := if angle == 0 then moved else (moved.turn (f.toWorld ⟨t.base "hingex",t.base "hingey",0⟩) f.ez (angle*part)).tidy
  if part < 0 then
    let way := if angle == 0 then slide.scale part else g.at_ - f.at_
    let blocked := w.touches.any fun c =>
      let other := if c.a == i then c.b else c.a
      (c.a == i || c.b == i) && ((w.thing? other).any (0 < ·.mass)) && 0.3*way.length < way.dot (if c.a == i then -c.normal else c.normal)
    if blocked then return #[]
  let fix : Array Change := match t.on with | some (j,_) => #[.fix i j] | none => #[]
  let tell : Array Change := if v == 1 then #[.event {kind := "opened",who := some i,at_ := t.at_}] else if v == 0 then #[.event {kind := "closed",who := some i,at_ := t.at_}] else #[]
  return #[Change.place i g,.fill i "open" part] ++ fix ++ tell

end Gamelib.World.Matter
