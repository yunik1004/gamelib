import Gamelib.World.Rules.PeopleBase

/-! What people copy from each other, which group they want to be in, and steps of a relation.

A choice is a fact, such as the plan `build` with the value `tank`, a dress or a favorite place. Nobody compares all choices of the world: people see only the ones of friends, of near people and of
the guides that they follow. -/

namespace Gamelib.World.Rules.People

/-- People look around each `every` seconds with the chance `looks`. They take the choice with the highest `worth` of all that they see, and misjudge each one by up to the part `error`. The own choice
counts `loyal` more. They see the choices of friends, by the tie `axis` above zero, of those within `near` meters, and of those to whom they have the tie `guide`. A guide sees the choices of its
followers, so a channel or a teacher spreads the best one. -/
structure Fashion where
  key : String
  every : Float
  worth : World → Id → String → Float
  looks : Float := 0.5
  error : Float := 0.1
  loyal : Float := 0
  near : Float := 0
  axis : String := "liking"

/-- Everybody with the fact `key` takes part. The event `copied` names the new choice and from whom it comes. -/
def fashions (f : Fashion) : Rule Unit := .of s!"fashions {f.key}" fun w => if !due w f.every then #[] else Id.run do
  let mut out := #[]
  let mut dice := w.dice s!"fashions {f.key}"
  let choice (i : Id) : Option String := ((w.thing? i).bind (·.fact? f.key)).filter (· != "")
  let follows := w.things.zipIdx.foldl (init := ([] : List (Id × Id))) fun l (t,i) => if t.gone then l else t.ties.foldl (fun l (j,a,x) => if a == "guide" && 0 < x then (i,j) :: l else l) l
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    let some own := choice i | continue
    let (yes,d) := odds dice f.looks
    dice := d
    if !yes then continue
    let seen := t.ties.filterMap (fun (j,a,x) => if (a == f.axis || a == "guide") && 0 < x then some j else none) ++ follows.filterMap (fun (a,b) => if b == i then some a else none) ++
      if 0 < f.near && !t.parts.isEmpty then (around w t.at_ f.near fun j _ => j != i).toList else []
    let all := seen.foldl (init := [(own,i)]) fun l j => match choice j with | some c => if l.any (·.1 == c) then l else (c,j) :: l | none => l
    if all.length < 2 then continue
    let mut best : Option (Float × String × Id) := none
    for (c,j) in all do
      let (r,d) := luck dice
      dice := d
      let v := f.worth w i c*(1 + f.error*(2*r - 1)) + if c == own then f.loyal else 0
      if best.all (·.1 < v) then best := some (v,c,j)
    if let some (_,c,j) := best then if c != own then out := out ++ #[.learn i f.key c,.event {kind := "copied",who := some i,whom := some j,what := c}]
  return out

/-! ## The wish for a group -/

/-- The group of a kind to which somebody belongs. -/
def groupOf? (w : World) (i : Id) (kind : String := "group") : Option Id := (w.thing? i).bind fun t =>
  (t.ties.find? fun (j,a,x) => a == "member" && 0 < x && (w.thing? j).any (·.kind == kind)).map (·.1)
/-- What a group gives to each member: `each` for each member, and at most `top`. Add it to the goal of a mood, or use it as the worth of a group. -/
def perk (each top : Float) (kind : String := "group") (w : World) (i : Id) : Float := match groupOf? w i kind with | some g => min top (each*(members w g).size.real) | none => 0

/-- A computer player who looks for a group: everybody with the stat `joiner`, each `every` seconds. It knows the groups of its friends, by the tie `axis` above zero, and those that invite it, and all
groups with the stat `free` above zero. It changes only if the other one is worth `step` more than the own one. A leader of rank 3 never goes. -/
structure Joiner where
  kind : String := "group"
  every : Float
  worth : World → Id → Id → Float
  step : Float := 0
  axis : String := "liking"

/-- The orders are `resign`, and `enlist` in the next tick. The memory holds invitations, and where somebody is going. -/
def joiners (c : Joiner) : Rule (List (Id × Id) × List (Id × Id)) := .keep s!"joiners {c.kind}" (fun _ => ([],[])) fun w (asked,going) => Id.run do
  let mut out := #[]
  let mut asked := asked
  for e in w.events do if e.kind == "invited" then if let (some i,some g) := (e.whom,w.find? e.what) then asked := (i,g) :: asked.filter (· != (i,g))
  for (i,g) in going do out := out.push (.order {who := i,verb := "enlist",target := some g})
  let mut next := []
  if !due w c.every then return (out,(asked,next))
  let groups := w.heads.filter fun g => (w.thing? g).any (·.kind == c.kind)
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.base "joiner" ≤ 0 || going.any (·.1 == i) then continue
    let own := groupOf? w i c.kind
    if own.any fun g => 3 ≤ rank w i g then continue
    let room (g : Id) : Bool := let n := w.stat g "places"; n ≤ 0 || (members w g).size.real < n
    let mut best : Option (Float × Id) := own.map fun g => (c.worth w i g + c.step,g)
    for g in groups do
      if some g == own || !room g || w.stat i "level" < w.stat g "least" then continue
      let open_ := 0 < w.stat g "free"
      if !open_ && !asked.contains (i,g) then continue
      let v := c.worth w i g
      if best.all (·.1 < v) then best := some (v,g)
    if let some (_,g) := best then if some g != own then
      if own.isSome then out := out.push (.order {who := i,verb := "resign",target := own})
      next := (i,g) :: next
  return (out,([],next))

/-! ## Steps of a relation -/

/-- The value of the tie `axis` reaches level 1 at the first entry of `steps`, level 2 at the second one, and so on. A level once reached ends only when the value is `keep` below its step. The tie
`level:AXIS` holds the level, and the event `level` tells about a change, with the new level as the amount. -/
def levels (axis : String) (steps : List Float) (keep : Float := 0) (every : Float := 1) : Rule Unit := .of s!"levels {axis}" fun w => if !due w every then #[] else Id.run do
  let mut out := #[]
  let key := s!"level:{axis}"
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    for (j,x) in (t.ties.filterMap fun (j,a,_) => if a == axis || a == key then some j else none).eraseDups.map fun j => (j,t.tie j axis) do
      let old := (t.tie j key).round.toUInt64.toNat
      let up := steps.countP (· ≤ x)
      let down := steps.countP (· - keep ≤ x)
      let now := if old < up then up else min old down
      if now != old then out := out ++ #[setTie w i j key now.real,.event {kind := "level",who := some i,whom := some j,what := axis,amount := now.real}]
  return out

end Gamelib.World.Rules.People
