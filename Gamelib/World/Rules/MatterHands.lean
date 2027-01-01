import Gamelib.World.Rules.MatterGoods

/-! Pick up things with the hands, carry them, put them down, throw them, lay them on a shelf and hand them over. Everybody with the stat `lift` can do this: a person, a crane or an ape.

Orders: `take` picks up `target`. `drop` puts down the last thing. `throw` throws it along `aim`, and `amount` from 0 to 1 is the part of the full speed.
`put` lays it on `target`, which needs the stat
`shelf`. `hand` gives it to `target`, who needs free hands and must not be an enemy.
Stats: `lift` is the heaviest load in kilograms, `hands` the number of things at once (1), `toss` the speed of a throw without weight in meters per second. A load of `lift` kilograms gets half of it.

What the hands hold is fixed to the holder before the body, so everybody can see it, it stops at walls, and it falls down if the holder leaves the world.
Nobody can let a load go if a wall stands between it
and the holder. Two people cannot carry one thing together by this rule: join it to both of them with the rule `joints`. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame)

/-- The place of a load before the body, over the loads that are already there. -/
private def grasp (w : World) (t u : Thing) (below : Float) : Frame :=
  let up := w.up t.at_
  let high := max 0 ((t.foot - t.at_).dot up + edge u (-up) + 0.1) + below
  {u.frame with at_ := t.at_ + t.frame.ex.scale (edge t t.frame.ex + edge u (-t.frame.ex) + 0.05) + up.scale high}

/-- The first free place on a shelf. -/
private def berth (w : World) (j : Id) (s u : Thing) (taken : Nat) : Option Vec :=
  let n := whole (w.stat j "shelf")
  let all := (w.things.filter fun v => !v.gone && v.on.any (·.1 == j)).map (·.at_)
  let top := edge s s.frame.ez + edge u (-s.frame.ez)
  let wide := 2*edge s s.frame.ex
  if n ≤ all.size + taken then none else
  let free := (List.range n).filterMap fun k =>
    let p := s.at_ + s.frame.ez.scale top + s.frame.ex.scale (wide*((k.real+0.5)/n.real - 0.5))
    if all.any fun q => ((q - p) - s.frame.ez.scale ((q - p).dot s.frame.ez)).length < wide/n.real/2 then none else some p
  free[taken]?

/-- `reach` is the length of an arm in meters. `slow` is the part of the speed of a walk that stays under a full load. -/
def carry (reach : Float := 0.8) (slow : Float := 0.5) : Rule Unit := .of "carry" fun w => Id.run do
  let mut out : Array Change := #[]
  let mut claimed : Array Id := #[]
  for o in acts w do
    if !["take","drop","throw","put","hand"].contains o.verb then continue
    let some t := w.thing? o.who | continue
    let lift := w.stat o.who "lift"
    if lift ≤ 0 then continue
    let no : Change := .event {kind := "refused",who := some o.who,whom := o.target,at_ := t.at_,what := o.verb}
    if o.verb == "take" then
      let some j := o.target | continue
      let some u := w.thing? j | continue
      let own := held w o.who
      let full := w.stat o.who "hands" 1 ≤ own.size.real
      -- Somebody else's hands do not let go. A shelf does.
      let free := match u.on with | none => true | some (k,_) => k != o.who && w.stat k "lift" ≤ 0 && u.legs ≤ 0
      if 0 < u.base "pile" then continue
      if u.mass ≤ 0 || lift < u.mass || full || !free || claimed.contains j || root w.things o.who == j || !reaches w o.who j reach then out := out.push no else
        claimed := claimed.push j
        let below := own.foldl (fun h k => h + match w.thing? k with | some v => edge v (w.up t.at_) + edge v (-w.up t.at_) | none => 0) 0
        out := out ++ #[.place j (grasp w t u below),.fix j o.who,.event {kind := "taken",who := some o.who,whom := some j,at_ := u.at_,what := u.name}]
    else
      if o.verb == "drop" && o.what != "" then continue
      let some j := (held w o.who).back? | continue
      let some u := w.thing? j | continue
      if claimed.contains j then continue
      claimed := claimed.push j
      let way := u.at_ - t.at_
      let clear := (w.ray t.at_ way.unit (way.length + edge u way.unit) fun k => k == o.who || root w.things k == root w.things o.who).isNone
      let tell (kind : String) (whom : Option Id) : Change := .event {kind,who := some o.who,whom,at_ := u.at_,what := u.name}
      match o.verb with
      | "drop" => if clear then out := out ++ #[.free j,tell "dropped" (some j)] else out := out.push no
      | "throw" =>
        if !clear then out := out.push no else
          let v := (o.aim.unitOr t.frame.ex).scale (w.stat o.who "toss" 8*max 0 (min 1 o.amount)/(1 + u.mass/lift))
          out := out ++ #[.free j,.kick j v,tell "thrown" (some j)]
          -- Somebody without a hold flies back.
          if t.support.isNone && 0 < t.mass then out := out.push (.kick o.who (v.scale (-u.mass/t.mass)))
      | "put" =>
        let some k := o.target | continue
        let some s := w.thing? k | continue
        let n := (claimed.filter fun c => out.any fun | .fix a b => a == c && b == k | _ => false).size
        match if reaches w o.who k reach && root w.things k != j then berth w k s u n else none with
        | some p => out := out ++ #[.place j {u.frame with at_ := p},.fix j k,tell "put" (some k)]
        | none => out := out.push no
      | _ =>
        let some k := o.target | continue
        let some v := w.thing? k | continue
        if k == o.who || w.hostile k o.who || w.stat k "lift" < u.mass || w.stat k "hands" 1 ≤ (held w k).size.real || !reaches w o.who k reach then out := out.push no else
          out := out ++ #[.place j (grasp w v u 0),.fix j k,tell "handed" (some k)]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "lift" ≤ 0 then continue
    let load := (held w i).foldl (fun m j => m + ((w.thing? j).map (·.mass)).getD 0) 0
    if 0 < load then out := out.push (.mark {who := i,stat := "walk",times := 1 - (1 - slow)*min 1 (load/max 1e-6 (w.stat i "lift"))})
  return out

end Gamelib.World.Matter
