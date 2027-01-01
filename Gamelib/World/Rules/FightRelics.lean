import Gamelib.World.Rules.FightTool

/-! Items with random parts. Such an item is an ordinary good whose name holds the seed of its parts, for example `sword#1234`. So other rules can trade it, steal it, store it and drop it, and it
stays the same item. The list of the game says what the seed means.

Limits: two items with the same name are equal. The seed has one million values. A change of the lists changes the items that people hold. -/

namespace Gamelib.World.Rules.Fight

/-- One random part: a change of a stat. The factor and the number to add lie between two limits. It fits into items for these slots, or into all with an empty list. -/
structure Affix where
  name : String
  stat : String
  times : Float × Float := (1,1)
  plus : Float × Float := (0,0)
  slots : List String := []
  weight : Nat := 1
  deriving Repr, BEq, Inhabited

/-- A kind of item. It has between `parts.1` and `parts.2` different affixes. With a `slot` it works only while somebody wears it, and otherwise as long as somebody holds it. `gives` lists what
every item of this kind does. -/
structure Relic where
  good : String
  slot : String := ""
  parts : Nat × Nat := (1,2)
  gives : List (String × Float × Float) := []
  deriving Repr, BEq, Inhabited

/-- The kind and the seed of a good. -/
def relic? (list : List Relic) (good : String) : Option (Relic × Nat) := match good.splitOn "#" with
  | [n,s] => do return (← list.find? (·.good == n),← s.toNat?)
  | _ => none

private def pick (l : List Affix) (d : Lab.Dice) : Option Affix × Lab.Dice :=
  let (k,d) := d.roll (max 1 (l.map (·.weight)).sum)
  ((l.foldl (init := (k,(none : Option Affix))) fun (k,x) a => if x.isSome then (k,x) else if k < a.weight then (0,some a) else (k-a.weight,none)).2,d)

/-- The parts of an item: the name of the affix, the stat, the factor and the number to add. Equal seeds give equal parts. -/
def Relic.rolled (r : Relic) (affixes : List Affix) (seed : Nat) : List (String × String × Float × Float) := Id.run do
  let mut d : Lab.Dice := .ofSeed seed
  let (n,e) := d.roll (r.parts.2 - r.parts.1 + 1)
  d := e
  let mut left := affixes.filter fun a => a.slots.isEmpty || a.slots.contains r.slot
  let mut out := []
  for _ in [0:r.parts.1 + n] do
    let (a,e) := pick left d
    let some a := a | break
    let (u,e) := e.roll 1001
    d := e
    left := left.filter (·.name != a.name)
    let between (x : Float × Float) : Float := x.1 + (x.2 - x.1)*u.real/1000
    out := (a.name,a.stat,between a.times,between a.plus) :: out
  return out.reverse

/-- Goods with the plain name of a relic get their parts as soon as somebody has them, so a chest, a shop or a beaten enemy gives the plain good. The orders `wear` and `doff` put it on and off, and
the fact `worn:SLOT` names it. Event: `found`. -/
def relics (list : List Relic) (affixes : List Affix) : Rule Unit := .of "relics" fun w => Id.run do
  let mut out := #[]
  let mut d := w.dice "relics"
  for o in w.orders do
    if o.verb != "wear" && o.verb != "doff" then continue
    let (some t,some (r,_)) := (w.thing? o.who,relic? list o.what) | continue
    if r.slot == "" || !able w o.who then continue
    let key := s!"worn:{r.slot}"
    if o.verb == "wear" && 0 < t.count o.what then out := out.push (.learn o.who key o.what)
    if o.verb == "doff" && t.fact? key == some o.what then out := out.push (.learn o.who key "")
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.goods.isEmpty then continue
    for (g,n) in t.goods do
      if n == 0 then continue
      if list.any (·.good == g) then
        let (k,e) := d.roll 1000000
        d := e
        let name := s!"{g}#{k}"
        out := out ++ #[.deal [⟨some i,none,g,1⟩,⟨none,some i,name,1⟩],.event {kind := "found",who := some i,at_ := t.at_,what := name}]
      else if let some (r,seed) := relic? list g then
        if r.slot != "" && t.fact? s!"worn:{r.slot}" != some g then continue
        for (stat,times,plus) in r.gives ++ (r.rolled affixes seed).map (·.2) do out := out.push (.mark {who := i,stat,times,plus})
  return out

end Gamelib.World.Rules.Fight
