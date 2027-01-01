import Gamelib.World.Rules.FightTool

/-! What bodies see, hear and remember of each other. The result is knowledge in the world: the tie `notice` from 0 to 1 says how sure somebody is, and the fact `seen:ID` holds the time and
the place of the last sign. Computer players, doors, alarms and goals can read both.

Somebody takes part with the stat `sight` in meters or `hearing` as a factor on loudness. `cone` is the whole angle of the view. Bodies stop a view and make a sound half as loud. The stat
`hide` and darkness of the other one make the view shorter.

Limits: eyes are in the middle of the body, and one line to the middle of the other one decides. Sound goes straight. A wall halves the distance of a sound and does not bend it. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- Somebody looks each `every` seconds. A body at the full distance is known after `time` seconds in the view, and a nearer one earlier in proportion. Without a sign the knowledge goes away
in `forget` seconds. Everybody notices a body within `touch` meters from edge to edge that it has a free line to. `sounds` gives events their loudness in meters, and the event `fire` brings
its own. A walk is heard `steps` meters far for each meter per second. A sound gives a part `heard` of the knowledge, and the place of it is wrong by up to the part `blur` of the distance.
Friends within `shares` meters tell each other what they know. `dark` is the part of the view toward a thing whose meter `light` is zero. Nobody sees through areas of the kinds `veils`.
`minds` chooses who matters to whom. -/
structure Senses where
  every : Float := 0.2
  time : Float := 0
  forget : Float := 5
  touch : Float := 1
  sounds : List (String × Float) := [("swing",6),("jump",4),("hit",12),("burst",80),("dodge",4)]
  steps : Float := 1.5
  heard : Float := 0.5
  blur : Float := 0.2
  shares : Float := 0
  dark : Float := 0.25
  veils : List String := ["smoke"]
  minds : World → Id → Id → Bool := World.hostile

/-- Something hides the line between two places. -/
private def veiled (w : World) (s : Senses) (p q : Vec) : Bool :=
  let l := w.areas.filter fun a => s.veils.contains a.kind
  !l.isEmpty && (List.range 9).any fun k => let r := p + (q - p).scale (k.real/8); l.any (·.holds w.gravity w.time r)

/-- `i` sees `j` now. The number is the distance as a part of the greatest one. -/
def Senses.looks (s : Senses) (w : World) (i j : Id) : Option Float := do
  let t ← w.thing? i
  let u ← w.thing? j
  let d := u.at_ - t.at_
  let n := d.length
  let light : Float := match u.meter? "light" with | some m => s.dark + (1 - s.dark)*max 0 (min 1 m.value) | none => 1
  let far := w.stat i "sight"*w.stat j "hide" 1*light
  let close := n ≤ s.touch + t.reach + u.reach
  guard (close || n ≤ far && (360 ≤ w.stat i "cone" 360 || d.within t.frame.ex (w.stat i "cone" 360/2)))
  guard (w.sees i j && (close || !veiled w s t.at_ u.at_))
  some (if close then 0 else n/max 1e-6 far)

/-- The rule of eyes and ears. Each thing with the stat `sight` or `hearing` learns about the others through the tie `notice` and the facts `seen:ID`. -/
def senses (s : Senses := {}) : Rule Unit := .of "senses" fun w => Id.run do
  let mut out := #[]
  let mut dice := w.dice "senses"
  let turn := w.ticks s.every
  -- The loud events of the last tick.
  let noise : Array (Id × Vec × Float) := w.events.filterMap fun e => do
    let i ← e.who
    let loud := if e.kind == "fire" then e.amount else (s.sounds.lookup e.kind).getD 0
    if 0 < loud then some (i,e.at_,loud) else none
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.parts.isEmpty then continue
    let eyes := 0 < t.base "sight"
    let ears := w.stat i "hearing"
    if !eyes && ears ≤ 0 || w.stat i "act" 1 ≤ 0 then continue
    let mut signs : Array (Id × Float × Vec) := #[]
    if 0 < ears then
      for (j,p,loud) in noise do
        if i == j || !s.minds w i j then continue
        let d := p - t.at_
        if loud*ears < d.length then continue
        let free := (w.ray t.at_ (d.unitOr Vec.up) d.length fun k => k == i || k == j || root w.things k == i).isNone
        if free || d.length ≤ loud*ears/2 then
          let (q,e) := astray (d.unitOr ⟨1,0,0⟩) (Angle.degrees s.blur) dice (over w t)
          dice := e
          signs := signs.push (j,s.heard,t.at_ + q.scale d.length)
    let looks := (w.steps + i) % turn == 0
    for h' : j in [0:w.things.size] do
      let u := w.things[j]
      if i == j || u.gone || u.parts.isEmpty || !s.minds w i j then continue
      let old := t.tie j "notice"
      let sound := signs.find? (·.1 == j)
      let mut sure := old
      let mut place : Option Vec := none
      if let some (_,part,p) := sound then
        sure := max old part
        place := some p
      if looks then
        match (if eyes then s.looks w i j else none) with
        | some part =>
          sure := min 1 (max sure (if s.time ≤ 0 || part ≤ 0 then 1 else old + s.every/(s.time*max 0.05 part)))
          place := some u.at_
        | none =>
          let ground : Vec := (u.support.map (·.velocity)).getD {}
          let walks := (level (over w u) (u.velocity - ground)).length*s.steps*ears
          if 0 < walks && (u.at_ - t.at_).length ≤ walks then
            sure := max old s.heard
            place := some u.at_
          else if sound.isNone then
            -- A friend near by knows more.
            let told := if s.shares ≤ 0 || t.side == "" then none else w.things.findSome? fun f => do
              guard (!f.gone && f.side == t.side && 1 ≤ f.tie j "notice" && (f.at_ - t.at_).length ≤ s.shares)
              let (time,p) ← sighted? f j
              guard (((sighted? t j).map (·.1)).getD (-1e9) + s.every < time && w.time - time < s.forget/2)
              some p
            match told with
            | some p => sure := 1; place := some p
            | none => sure := max 0 (old - s.every/max 1e-6 s.forget)
      if sure != old then out := out.push (.tie i j "notice" (sure - old))
      if let some p := place then out := out.push (.learn i s!"seen:{j}" (sighting w.time p))
      if old < 1 && 1 ≤ sure then out := out.push (.event {kind := "noticed",who := some i,whom := some j,at_ := t.at_})
      else if 0 < old && sure ≤ 0 then out := out.push (.event {kind := "forgot",who := some i,whom := some j,at_ := t.at_})
  return out

end Gamelib.World.Rules.Fight
