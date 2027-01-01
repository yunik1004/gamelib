import Gamelib.World.Rule

/-! Small questions that several rules of a fight ask in the same way: how firm is a body, where is its weak place, and where was somebody seen. They only read the world. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- It can do something on purpose. -/
def able (w : World) (i : Id) : Bool := 0 < w.stat i "act" 1 && 0 < w.pace i

/-- It is in the middle of an act of another rule. `mine` tells that the asking rule has set the mark `busy` itself. -/
def busy (w : World) (i : Id) (mine : Bool := false) : Bool := (if mine then 1 else 0) < w.stat i "busy"

/-- No blow stuns or pushes it: it has the stat `firm`, or some of its `poise` is left. -/
def firm (w : World) (i : Id) : Bool := 0 < w.stat i "firm" || (w.thing? i).any (0 < ·.level "poise")

/-- The factor of harm while poise is left: the stat `shell`, one without it. -/
def shell (w : World) (i : Id) : Float := if (w.thing? i).any (0 < ·.level "poise") then w.stat i "shell" 1 else 1

/-- The direction up where a thing is. -/
def over (w : World) (t : Thing) : Vec := w.up t.at_

/-- Turn an upright thing toward a direction. -/
def turned (w : World) (i : Id) (aim : Vec) : Array Change := match w.thing? i with
  | some t => let up := over w t; if 0.01 < (level up aim).length then #[.face i (World.heading up aim)] else #[]
  | none => #[]

/-- The lowest and the highest point of a body over a place, along the direction up. Legs count. -/
def extent (w : World) (t : Thing) (p : Vec) : Float × Float :=
  let up := over w t
  let h := (t.at_ - p).dot up
  if t.upright then (h - t.stand,h + t.stand - t.legs) else (h - t.reach,h + t.reach)

/-- The factor of a hit at a weak place: `head` in the upper fifth of an upright body, and `back` from behind. -/
def weak (w : World) (t : Thing) (p from_ : Vec) (head back : Float) : Float :=
  let up := over w t
  (if head != 1 && t.upright && 0.6*(t.stand - t.legs) < (p - t.at_).dot up then head else 1) * if back != 1 && (level up (from_ - t.at_)).dot t.frame.ex < 0 then back else 1

/-- Points for a side go to the thing that stands for it, as the good `point`. The event `score` tells about them, also without such a thing. -/
def award (w : World) (side : String) (points : Nat) : Array Change :=
  if side == "" || points == 0 then #[] else
  #[.event {kind := "score",who := w.head? side,what := side,amount := points.real}] ++ match w.head? side with
    | some h => #[.deal [⟨none,some h,"point",points⟩]]
    | none => #[]

/-! ## Memories of others -/

/-- Write a time and a place as a fact, in hundredths. -/
def sighting (time : Float) (p : Vec) : String :=
  let n (x : Float) : String := toString (x*100).round.toInt64.toInt
  s!"{n time} {n p.x} {n p.y} {n p.z}"

/-- The time and the place at which `t` last noticed the thing `j`. -/
def sighted? (t : Thing) (j : Id) : Option (Float × Vec) := do
  let text ← t.fact? s!"seen:{j}"
  match (text.splitOn " ").filterMap String.toInt? with
  | [a,x,y,z] => some (a.real/100,⟨x.real/100,y.real/100,z.real/100⟩)
  | _ => none

/-- Write a place as text in hundredths of a meter. -/
def placed (p : Vec) : String :=
  let n (x : Float) : String := toString (x*100).round.toInt64.toInt
  s!"{n p.x} {n p.y} {n p.z}"
/-- Read a place from such a text. -/
def place? (text : String) : Option Vec := match (text.splitOn " ").filterMap String.toInt? with
  | [x,y,z] => some ⟨x.real/100,y.real/100,z.real/100⟩
  | _ => none

/-- Turn a direction by up to `degrees` to each side and half as much up and down. -/
def astray (aim : Vec) (degrees : Float) (d : Lab.Dice) (up : Vec := Vec.up) : Vec × Lab.Dice :=
  if degrees ≤ 0 then (aim,d) else
  let (a,d) := d.roll 2001
  let (b,d) := d.roll 2001
  let part (n : Nat) : Float := (n.real - 1000)/1000
  let side := Blockout.Frame.spin up (degrees*part a) aim
  let flat := (aim.cross up).unitOr (up.cross ⟨0.6,0.8,0⟩) 1e-6
  (Blockout.Frame.spin flat (degrees*part b/2) side,d)

/-- A chance between 0 and 1. -/
def chance (p : Float) (d : Lab.Dice) : Bool × Lab.Dice := if 1 ≤ p then (true,d) else if p ≤ 0 then (false,d) else let (n,d) := d.roll 10000; (n.real < p*10000,d)

/-- The direction of a shot with this speed that meets a body at `to` from `here`. It leads a body with a steady speed. `drop` is the fall of the shot in meters per second squared. Without an answer
it aims at the body. -/
def lead (here to velocity : Vec) (speed drop : Float) (up : Vec := Vec.up) : Vec := Id.run do
  let mut aim := (to - here).unitOr ⟨1,0,0⟩
  if speed ≤ 0 then return aim
  let mut time := (to - here).length/speed
  for _ in [0:4] do
    let way := to + velocity.scale time - here + up.scale (drop*time*time/2)
    aim := way.unitOr aim
    time := way.length/speed
  return aim

end Gamelib.World.Rules.Fight
