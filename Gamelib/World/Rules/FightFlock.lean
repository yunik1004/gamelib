import Gamelib.World.Rules.FightTool

/-! Birds, fish and crowds that move together. Each one looks only at its neighbors and gives the order `go`, so the rules for walking, swimming or flying carry it.

Limits: the members look at all others of their flock, so a flock of a thousand is slow. They do not see walls. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- How the members of a flock behave. They see neighbors up to `view` meters and want `space` meters for themselves. `cohere` pulls to the middle of the neighbors, `align` takes over their
velocity, `part` pushes away from those who are too near, and `seek` pulls to the place in the fact `post`. -/
structure Flock where
  name : String
  view : Float := 6
  space : Float := 1.5
  cohere : Float := 0.1
  align : Float := 0.3
  part : Float := 1
  seek : Float := 0.5
  deriving Repr, BEq, Inhabited

/-- A thing whose fact `flock` names one of these moves with the others of the same flock. -/
def flocks (list : List Flock) : Rule Unit := .of "flocks" fun w => Id.run do
  let mut out := #[]
  for f in list do
    let l := w.things.zipIdx.filter fun (t,_) => !t.gone && !t.facts.isEmpty && t.fact? "flock" == some f.name
    for (t,i) in l do
      let mut mid : Vec := {}
      let mut flow : Vec := {}
      let mut away : Vec := {}
      let mut n : Float := 0
      for (u,j) in l do
        if i == j then continue
        let d := u.at_ - t.at_
        let far := d.length
        if f.view < far then continue
        n := n + 1
        mid := mid + d
        flow := flow + (u.velocity - t.velocity)
        if far < f.space then away := away - (d.unitOr (Vec.heading (i.real*77))).scale (1 - far/f.space)
      let goal : Vec := match (t.fact? "post").bind place? with | some p => (p - t.at_).unitOr {} |>.scale (min 1 (p - t.at_).length) | none => {}
      let want := (if n == 0 then {} else mid.scale (f.cohere/n) + flow.scale (f.align/n) + away.scale f.part) + goal.scale f.seek
      if 0.05 < want.length then out := out.push (.order {who := i,verb := "go",aim := if 1 < want.length then want.unit else want})
  return out

end Gamelib.World.Rules.Fight
