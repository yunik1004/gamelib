import Gamelib.Space.Viewpoint
import Gamelib.World.Show.Cue

/-! What an ear hears of a source in the world: the loudness after distance, walls and water, the side it comes from, the delay, the change of the pitch by speed, the way around a corner, the echo
from a wall and how long a room rings. The bodies of the world are the walls. So a door that opens lets the sound through, and a ship carries its own rooms.

Levels are decibels and a source is given by its level at one meter. Each doubling of the distance takes six decibels. The stat `mute` of a thing is the loss of a sound that goes through it.

Limits: sounds are points, all pitches travel alike except for `dull`, a way around a corner bends once, and an echo bounces twice at most, from walls that the ear sees. The room is measured by 26
rays, so its ring is an estimate after Sabine. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- The numbers of the air and the walls. `wall` is the loss through a thing without the stat `mute`, `bend` the loss at a corner, `surface` the loss between air and water and `bounce` the loss at a
wall, in decibels. `air` and `water` are the speeds of sound in meters per second. `soak` is the part of a sound that a wall keeps. `least` is the level that nobody hears. `far` is how far walls are
looked for, and `bounces` is 1 or 2, the number of walls of an echo. -/
structure Acoustic where
  wall : Float := 25
  bend : Float := 8
  surface : Float := 28
  bounce : Float := 2
  air : Float := 343
  water : Float := 1480
  soak : Float := 0.1
  least : Float := 10
  far : Float := 40
  bounces : Nat := 2
  deriving Repr, BEq, Inhabited

/-- `side` goes from -1 at the left to 1 at the right. `behind` is true for a source behind the ear. `dull` goes from 0 to 1, where 1 leaves only the low tones. `pitch` is the factor on the tone.
`way` is the length in meters of the loudest way, and `around` tells that it goes around a corner. `echoes` are the delays after the first sound in seconds and the levels, the loudest one first. -/
structure Heard where
  level : Float
  side : Float := 0
  behind : Bool := false
  delay : Float := 0
  dull : Float := 0
  pitch : Float := 1
  way : Float := 0
  around : Bool := false
  echoes : List (Float × Float) := []
  deriving Repr, BEq, Inhabited

private def log10 (x : Float) : Float := x.log/2.302585092994046
/-- The loss over a way in decibels. -/
def fade (way : Float) : Float := 20*log10 (max 1 way)

/-- The things between two places that a sound goes through, up to eight, with the loss of each one. -/
def through (w : World) (o : Acoustic) (a b : Vec) (skip : Id → Bool) : Float := Id.run do
  let d := b - a
  let n := d.length
  if n < 1e-6 then return 0
  let mut loss := 0
  let mut seen : List Id := []
  for _ in [0:8] do
    match w.ray a (d.scale (1/n)) n fun i => skip i || seen.contains i with
    | none => break
    | some s =>
      loss := loss + w.stat s.id "mute" o.wall
      seen := s.id :: seen
  return loss

/-- 26 directions around a point. -/
def around : Array Vec := Id.run do
  let mut out := #[]
  for x in [-1,0,1] do for y in [-1,0,1] do for z in [-1,0,1] do
    if x != 0 || y != 0 || z != 0 then out := out.push (Vec.unit ⟨x,y,z⟩)
  return out

private def wet (w : World) (p : Vec) : Bool := !(w.areasAt "water" p).isEmpty

/-- A flat piece of a wall: the thing, a place on it and its direction. -/
private structure Mirror where
  id : Id
  at_ : Vec
  normal : Vec

private def Mirror.image (m : Mirror) (p : Vec) : Vec := p - m.normal.scale (2*(p - m.at_).dot m.normal)
private def Mirror.before (m : Mirror) (p : Vec) : Bool := 1e-3 < (p - m.at_).dot m.normal

/-- The ways of a sound from `p` to the ear over one wall or two: the length and the number of walls. The source seems to stand behind the walls, as in mirrors, and the way must be free. -/
def reflections (w : World) (o : Acoustic) (ear p : Vec) (skip : Id → Bool) : List (Float × Nat) := Id.run do
  let mut walls : List Mirror := []
  for e in around do
    if let some s := w.ray ear e o.far skip then
      if !walls.any fun m => m.id == s.id && 0.999 < m.normal.dot s.normal && ((s.at_ - m.at_).dot m.normal).abs < 0.01 then walls := ⟨s.id,s.at_,s.normal⟩ :: walls
  -- Go from a place toward an image and meet this wall first.
  let meets (from_ to : Vec) (m : Mirror) : Option Vec :=
    let d := to - from_
    match w.ray from_ d.unit d.length skip with
    | some t => if t.id == m.id && 0.99 < t.normal.dot m.normal then some (t.at_ + t.normal.scale 0.01) else none
    | none => none
  let mut out := []
  for a in walls do
    if a.before p then
      let q := a.image p
      if let some x := meets ear q a then
        if clear w x p skip then out := ((q - ear).length,1) :: out
    if o.bounces < 2 then continue
    for b in walls do
      if (b.id == a.id && 0.99 < a.normal.dot b.normal) || !b.before p then continue
      let q := b.image p
      let r := a.image q
      if let some x := meets ear r a then
        if let some y := meets x q b then
          if clear w y p skip then out := ((r - ear).length,2) :: out
  return out

/-- What an ear at the place of a camera hears. `level` is the level of the source at one meter. The velocities are those of the source and of the ear. `skip` leaves out things that do not stop the
sound, for example the source and the listener. `echoes` is the greatest number of echoes to look for. The answer is nothing below the least level. -/
def hear (w : World) (o : Acoustic) (ear : Viewpoint) (p : Vec) (level : Float) (skip : Id → Bool := fun _ => false) (source listener : Vec := {})
    (echoes : Nat := 0) : Option Heard := Id.run do
  let d := p - ear.at_
  let n := d.length
  let (a,b) := (wet w ear.at_,wet w p)
  let c := if a && b then o.water else o.air
  let cross := if a != b then o.surface else 0
  let most := level - fade n - cross
  if most < o.least then return none
  let walls := through w o ear.at_ p skip
  -- The best way: straight, or around one corner.
  let mut best : Float × Float × Vec × Bool := (most - walls,n,d,false)
  if 0 < walls then
    for e in around do
      let hit := ((w.ray ear.at_ e o.far skip).map (·.way)).getD o.far
      for k in [0.15,0.3,0.6,1,2,4,8,16,32] do
        -- Places along the ray in the open, and the last one before the wall.
        let x := min k (hit - 0.1)
        if x ≤ 0 then break
        let q := ear.at_ + e.scale x
        let way := x + (p - q).length
        let l := level - fade way - cross - o.bend
        if best.1 < l && clear w q p skip then best := (l,way,e,true)
        if x < k then break
  if best.1 < o.least then return none
  let (l,way,from_,bent) := best
  let (r,_,f) := ear.axes
  let u := if from_.length < 0.01 then f else from_.unit
  let toward (v : Vec) : Float := v.dot u
  let clamp (x : Float) := max (-0.5*c) (min (0.5*c) x)
  return some {
    level := l
    side := u.dot r
    behind := u.dot f < 0
    delay := way/c
    dull := min 1 ((if bent then o.bend else walls)/40 + cross/40 + way/400)
    pitch := (c + clamp (toward listener))/(c + clamp (toward source))
    way
    around := bent
    echoes := if echoes == 0 then [] else ((reflections w o ear.at_ p skip).filterMap fun (long,n) =>
      let x := level - fade long - cross - n.real*o.bounce
      if o.least ≤ x then some ((long - way)/c,x) else none).mergeSort (fun a b => b.2 ≤ a.2) |>.take echoes}

/-- How long a room rings: the seconds until a sound is 60 decibels lower. The open part of the directions lets the sound out. Zero means the open air. -/
def ring (w : World) (o : Acoustic) (p : Vec) (skip : Id → Bool := fun _ => false) : Float :=
  let l := around.filterMap fun e => (w.ray p e o.far skip).map (·.way)
  if l.size*2 < around.size then 0 else
  let mean := (l.foldl (· + ·) 0)/l.size.real
  let shut := l.size.real/around.size.real
  0.161*(4/3*mean)/(4*(shut*o.soak + 1 - shut))

/-- A voice that the player hears. -/
structure Voice where
  cue : Cue
  heard : Heard
  deriving Repr, Inhabited

/-- The sounds that an ear hears, at most `most` of them. A higher priority comes first and then a louder one. `level` gives the level of a sound at one meter. The body of the listener and the thing
that makes the sound stop nothing. -/
def mix (w : World) (o : Acoustic) (ear : Viewpoint) (listener : Option Id) (level : String → Float) (plays : Array Cue) (most : Nat := 32) : List Voice :=
  let speed (i : Option Id) : Vec := ((i.bind w.thing?).map (·.velocity)).getD {}
  let l := plays.toList.filterMap fun c => if c.channel != "sound" then none else
    if c.everywhere then some ⟨c,{level := level c.asset + 20*log10 (max 0.01 c.strength)}⟩ else
    (hear w o ear c.at_ (level c.asset + 20*log10 (max 0.01 c.strength)) (fun i => some i == listener || some i == c.follows || some i == c.who) (speed c.follows) (speed listener)).map (⟨c,·⟩)
  (l.mergeSort fun a b => b.cue.priority < a.cue.priority || a.cue.priority == b.cue.priority && b.heard.level ≤ a.heard.level).take most

/-- The side of a sound for a caption, for players who do not hear it. -/
def Heard.place (h : Heard) : String := if h.side < -0.5 then "left" else if 0.5 < h.side then "right" else if h.behind then "behind" else "ahead"

/-- Sounds that the listener could not hear in a run: the sound and the time. Rows with a priority below `least` do not count. Use it for warnings. -/
def unheard (reel : Array World) (shown : Array Cues) (o : Acoustic) (ear : World → Option (Viewpoint × Id)) (level : String → Float) (least : Nat := 2) : List (String × Float) := Id.run do
  let mut out := #[]
  for w in reel, s in shown do
    let some (v,i) := ear w | continue
    for c in s.begins do
      if c.channel == "sound" && least ≤ c.priority && (mix w o v (some i) level #[c]).isEmpty then out := out.push (c.asset,w.time)
  return out.toList

end Gamelib.World.Show
