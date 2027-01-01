import Gamelib.World.Rules.PeopleBase

/-! New towns, claims to land, heirs, and the traits of a ruler.

Land, its deeds and the families themselves belong to other rules. Here are only the steps by which a realm grows and is handed on. -/

namespace Gamelib.World.Rules.People
open Blockout (Vec)

/-- No land is nearer to a place than `gap` meters. -/
def vacant (w : World) (p : Vec) (gap : Float) : Bool := !w.things.any fun t => !t.gone && 0 < t.base "land" && (t.at_ - p).length < gap

/-- Somebody with the stat `settler` founds a town by the order `settle` with its name in `what`. The place needs `gap` meters to other land, and `fits` must accept it. `next` makes the town, which
gets the side of the settler. The settler becomes a part of the town and leaves the world. The event is `founded`. -/
structure Founding where
  gap : Float := 30
  fits : World → Vec → Bool := fun _ _ => true
  next : World → Id → Thing

def foundings (c : Founding) : Rule Unit := .of "foundings" fun w => Id.run do
  let mut out := #[]
  let mut new : List (Vec × String) := []
  for o in w.orders do
    if o.verb != "settle" then continue
    let some t := w.thing? o.who | continue
    if t.base "settler" ≤ 0 || o.what == "" || (w.find? o.what).isSome || !vacant w t.at_ c.gap || !c.fits w t.at_ || new.any fun (p,n) => n == o.what || (p - t.at_).length < c.gap then
      out := out.push (.event {kind := "unable",who := some o.who,at_ := t.at_,what := "settle"})
      continue
    new := (t.at_,o.what) :: new
    let town := c.next w o.who
    out := out ++ #[.spawn {town with name := o.what,side := t.side,frame := {town.frame with at_ := t.at_}},.remove o.who,
      .event {kind := "founded",who := some o.who,whom := w.head? t.side,at_ := t.at_,what := o.what}]
  return out

/-- A computer settler: each thing with the stat `settler` and the fact `mind` equal to `mind` goes to the best of the places in `spots` by the order `march`, and founds a town there. `worth` judges a
place, and each meter of the way costs `far`. -/
def settlers (mind : String) (gap : Float) (spots : World → Id → List Vec) (worth : World → Id → Vec → Float) (far : Float := 0.01) (every : Float := 2) (reach : Float := 2) : Rule Unit :=
    .of s!"settlers {mind}" fun w => if !due w every then #[] else w.things.zipIdx.filterMap fun (t,i) => if t.gone || t.base "settler" ≤ 0 || t.fact? "mind" != some mind then none else
  let best := (spots w i).foldl (init := (none : Option (Float × Vec))) fun b p =>
    let v := worth w i p - far*(p - t.at_).length
    if vacant w p gap && b.all (·.1 < v) then some (v,p) else b
  best.map fun (_,p) => if (World.level (w.up t.at_) (p - t.at_)).length ≤ reach then .order {who := i,verb := "settle",what := s!"{if t.side == "" then "town" else t.side} {w.steps}"}
    else .order {who := i,verb := "march",aim := p}

/-- The order `demand` of a nation, or of somebody who decides for it, claims the land `target` of another side for the `price`. The nation then has the fact `claim:NAME`. The event is `claimed`. -/
def claims (price : Bill) : Rule Unit := .of "claims" fun w => w.orders.filterMap fun o => if o.verb != "demand" then none else do
  let j ← o.target
  let u ← w.thing? j
  let h ← stateOf w o.who
  let t ← w.thing? h
  let key := s!"claim:{u.name}"
  if u.base "land" ≤ 0 || u.side == t.name || t.fact? key == some "yes" || !holds t price then return .event {kind := "unable",who := some o.who,whom := some j,what := "demand"}
  return .pay (gifts (some h) none price) #[.learn h key "yes",.event {kind := "claimed",who := some h,whom := some j,what := u.name}]

/-! ## Heirs and traits -/

/-- The traits of a child. Each one is the trait of one of the parents, or the mean of both, and up to `drift` more or less. -/
def inherit (a b : Thing) (traits : List String) (drift : Float) (dice : Lab.Dice) : List (String × Float) × Lab.Dice := traits.foldl (init := ([],dice)) fun (l,d) s =>
  let (k,d) := d.roll 3
  let (r,d) := luck d
  let x := if k == 0 then a.base s else if k == 1 then b.base s else (a.base s + b.base s)/2
  ((s,x + drift*(2*r - 1)) :: l,d)

/-- The order `entitle` of a nation, or of somebody who decides for it, makes the member `target` the heir. With `worth`, a nation with the stat `statesman` itself names the best child of the ruler
each
`every` seconds, or the best member without a child. -/
def heirs (worth : Option (World → Id → Float) := none) (every : Float := 60) : Rule Unit := .of "heirs" fun w => Id.run do
  let mut out := #[]
  let name (h j : Id) : Array Change := match w.thing? h with
    | some t => ((t.ties.filterMap fun (k,a,x) => if a == "heir" && 0 < x && k != j then some (setTie w h k "heir" 0) else none).toArray).push (setTie w h j "heir" 1) |>.push
        (.event {kind := "entitled",who := some j,whom := some h})
    | none => #[]
  for o in w.orders do
    if o.verb != "entitle" then continue
    let (some h,some j) := (stateOf w o.who,o.target) | continue
    out := if 0 < rank w j h && (w.thing? h).bind (tied? · "ruler") != some j then out ++ name h j else out.push (.event {kind := "unable",who := some o.who,whom := some j,what := "entitle"})
  if let some f := worth then if due w every then
    for h in w.heads do
      let some t := w.thing? h | continue
      if t.base "statesman" ≤ 0 then continue
      let some r := tied? t "ruler" | continue
      let all := ((members w h).map (·.1)).filter (· != r)
      let own := all.filter fun i => (w.thing? i).any (0 < ·.tie r "parent")
      let best := (if own.isEmpty then all else own).foldl (init := (none : Option (Float × Id))) fun b i => let v := f w i; if b.all (·.1 < v) then some (v,i) else b
      if let some (_,i) := best then if tied? t "heir" != some i then out := out ++ name h i
  return out

/-- The traits of a ruler help the whole nation: for each entry, the stat `trait` of the one to whom the nation has the tie `ruler`, times the factor, is added to a stat of the nation and of all
things
of its side. To teach somebody a trait, let a task end with `Change.stat`. -/
def reigns (l : List (String × String × Float)) : Rule Unit := .of "reigns" fun w => w.heads.flatMap fun h => Id.run do
  let some t := w.thing? h | return #[]
  let some u := (tied? t "ruler").bind w.thing? | return #[]
  let marks := l.filterMap fun (trait,stat,x) => let v := x*u.base trait; if v == 0 then none else some (stat,v)
  if marks.isEmpty then return #[]
  let mut out := #[]
  for h' : i in [0:w.things.size] do
    let v := w.things[i]
    if !v.gone && (i == h || v.side == t.name) then for (stat,x) in marks do out := out.push (.mark {who := i,stat,plus := x})
  return out

end Gamelib.World.Rules.People
