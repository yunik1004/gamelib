import Gamelib.World.Rules.MatterGoods

/-! The places of the stacks in a bag: a screen shows them, somebody moves stacks between them, and recipes with a pattern read them. The goods stay in the table of goods,
and this rule writes only facts. So no order of the stacks can make or lose a good.

Limits: the limit of the bag is still its stat `slots`, so give it the same number as `places`. If two half stacks of a good take the room of another one, the rule packs the bag again. -/

namespace Gamelib.World.Matter

private def put_ (l : Array (String × Nat)) (k : Nat) (g : String) (n : Nat) : Array (String × Nat) := l.setIfInBounds k (if n = 0 then ("",0) else (g,n))

/-- Spread goods over places. What lies somewhere stays there. New units go to a stack with room, and then to the first free place that `allows` them. Units that are gone come from the highest stack.
The second result is false if something has found no place. -/
def settle (goods : List Good) (allows : Nat → String → Bool) (old : Array (String × Nat)) (have_ : List (String × Nat)) : Array (String × Nat) × Bool := Id.run do
  let mut l := old.mapIdx fun k (g,n) => if n = 0 || !have_.any (·.1 == g) || !allows k g then ("",0) else (g,min n (max 1 (goodOf goods g).stack))
  let mut whole := true
  for (g,n) in have_ do
    let stack := max 1 (goodOf goods g).stack
    let lies := l.foldl (fun s (x,m) => if x == g then s + m else s) 0
    for _ in [0:lies-n] do
      let high := l.zipIdx.foldl (init := (0,0)) fun (b,m) ((x,c),k) => if x == g && m ≤ c then (k,c) else (b,m)
      l := put_ l high.1 g (high.2-1)
    let mut rest := n - lies
    for free in [false,true] do
      for k in [0:l.size] do
        let (x,c) := l.getD k ("",0)
        if 0 < rest && (if free then c = 0 && allows k g else x == g && c < stack) then
          let add := min rest (stack-c)
          l := put_ l k g (c+add)
          rest := rest-add
    if 0 < rest then whole := false
  return (l,whole)

/-- Things with the stat `places` keep so many places. The fact `place:3` tells what lies at the third one, for example `12 ore`, and is empty for a free place.
A fact `keeps:3` with names such as `ore, coal` lets only these goods into it.
The order `arrange` with two places in `what`, for example `3 5`, moves `amount` units, or the whole stack for zero, to the second place of the own bag or of `target`.
Only a free place or the same good takes a part of a stack. Two whole stacks change their places. -/
def places (goods : List Good := []) (reach : Float := 0.8) : Rule Unit := .of "places" fun w => w.things.zipIdx.flatMap fun (t,i) => Id.run do
  let n := whole (t.base "places")
  if t.gone || n = 0 then return #[]
  let now := (Array.range n).map fun k => (placeOf t (k+1)).getD ("",0)
  let allows (k : Nat) (g : String) : Bool := (t.fact? s!"keeps:{k+1}").all fun l => ((l.splitOn ",").map (·.trimAscii.toString)).contains g
  let (next,whole_) := settle goods allows now t.goods
  let mut l := if whole_ then next else (settle goods allows (.replicate n ("",0)) t.goods).1
  for o in acts w do
    if o.verb != "arrange" || o.target.getD o.who != i || !reaches w o.who i reach then continue
    let (some a,some b) := (match o.what.splitOn " " with | [a,b] => (a.toNat?,b.toNat?) | _ => (none,none)) | continue
    if a = 0 || b = 0 || n < a || n < b || a = b then continue
    let (a,b) := (a-1,b-1)
    let ((g,x),(h,y)) := (l.getD a ("",0),l.getD b ("",0))
    let part := if o.amount ≤ 0 then x else min x (whole o.amount)
    if x = 0 || !allows b g then continue
    if y = 0 || g == h then
      let part := min part (max 1 (goodOf goods g).stack - y)
      l := put_ (put_ l a g (x-part)) b g (y+part)
    else if part = x && allows a h then l := put_ (put_ l a h y) b g x
  return (Array.range n).filterMap fun k =>
    let (g,c) := l.getD k ("",0)
    let text := if c = 0 then "" else s!"{c} {g}"
    if (t.fact? s!"place:{k+1}").getD "" == text then none else some (.learn i s!"place:{k+1}" text)

end Gamelib.World.Matter
