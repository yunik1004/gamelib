import Gamelib.World.Rule

/-! A stroke by three presses. `gauge` turns them into the power and the error of a stroke, and gives the order of any other rule. Acts at times of a list belong to `Show.calls`.

Limits: orders come once in each tick, so an error is exact to one tick. -/

namespace Gamelib.World.Rules.Contest
open Blockout (Vec)

/-- A player at a gauge: the seconds since the first press, and the power after the second one. -/
structure Needle where
  who : Id
  age : Float := 0
  power : Option Float := none
  aim : Vec := {}
  deriving Repr, Inhabited

/-- Three presses of the order `press`. The first one starts a needle, which goes up in `time` seconds and comes back. The second press takes the power. The third one must come when the needle is
back at zero, and its error in seconds turns the stroke by `wide` degrees for each tenth of a second. Then the rule gives the order `verb` with the aim of the second press and the target of the last
one. Without a third press the error is a quarter of a second. Without a second one nothing happens. The meter `needle` shows the place from 0 to 1. -/
def gauge (press verb : String) (time : Float := 0.9) (wide : Float := 4) : Rule (List Needle × List Id) := .keep s!"gauge {press}" (fun _ => ([],[])) fun w (l,down) => Id.run do
  let now := (w.orders.filter (·.verb == press)).toList
  let edge (i : Id) : Option Order := if down.contains i then none else now.find? (·.who == i)
  let mut out : Array Change := #[]
  let mut next := []
  for n in l do
    let age := n.age + w.tick*w.pace n.who
    let place := max 0 (1 - (age/time - 1).abs)
    let shoot (power error : Float) (target : Option Id) : Array Change :=
      #[.order {who := n.who,verb,aim := Blockout.Frame.spin Vec.up (error*10*wide) n.aim,amount := power,target},.meter n.who "needle" none]
    match n.power,edge n.who with
    | none,some o => next := {n with age,power := some place,aim := o.aim} :: next
    | none,none => if 2*time < age then out := out.push (.meter n.who "needle" none) else next := {n with age} :: next
    | some p,some o => out := out ++ shoot p (max (-0.25) (min 0.25 (age - 2*time))) o.target
    | some p,none => if 2*time + 0.25 < age then out := out ++ shoot p 0.25 none else next := {n with age} :: next
    if next.any (·.who == n.who) then out := out.push (.meter n.who "needle" (some ⟨place,1,0⟩))
  for o in now do if (edge o.who).isSome && !l.any (·.who == o.who) then next := {who := o.who} :: next
  return (out,(next,now.map (·.who)))

end Gamelib.World.Rules.Contest
