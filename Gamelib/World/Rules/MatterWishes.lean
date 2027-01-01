import Gamelib.World.Rules.MatterGoods

/-! Customers and contracts: wishes that come one after the other, wait for a time, and pay when somebody brings the good. It serves a kitchen with plates, a shop, a harbor and a factory with orders.

Each open wish is a thing without a body, with the fact `wish`, the meter `waits` and a tie `place` to the hatch. So a screen and every computer player can read it. -/

namespace Gamelib.World.Matter

/-- One thing on the menu. The hatch gets `price` of the coin of the stream, and up to `tip` more for the part of the `patience` in seconds that is left.
`weight` is its part in the choice. `back` gives a good that comes back after some seconds, for example a dirty plate. -/
structure Dish where
  good : String
  count : Nat := 1
  price : Nat := 0
  tip : Nat := 0
  patience : Float := 60
  weight : Nat := 1
  back : Option (String × Float) := none
  deriving Repr, Inhabited

/-- A row of wishes for the hatch whose name is `hatch`. A new one comes each `every` seconds if fewer than `most` wait, and at once if fewer than `least` do. Zero in `total` means without an end.
With `bag` the kinds come like cards: each one as often as its weight before the cards are mixed again. A wish that nobody serves costs `fine` coins, as far as the hatch has them.
`busy` changes the time between two wishes with the hour of the thing with the stat `day`: a factor for each first hour. -/
structure Stream where
  name : String := "wishes"
  hatch : String
  dishes : List Dish
  every : Float := 20
  least : Nat := 1
  most : Nat := 4
  total : Nat := 0
  bag : Bool := false
  fine : Nat := 0
  coin : String := "coin"
  busy : List (Float × Float) := []
  deriving Repr, Inhabited

/-- The memory: how many wishes have come, the time of the last one, and the cards that are left. -/
structure Flowing where
  count : Nat := 0
  last : Float := -1e9
  cards : List Nat := []
  deriving Repr, Inhabited

/-- Wishes for one hatch. Goods reach the hatch by the order `give`, by a belt or from a helper, because the fact `wants` of the hatch always lists what is open.
The wish with the least time left takes the good first. The events are `wished`, `served` with the coins in `amount`, and `missed`. -/
def wishes (s : Stream) : Rule Flowing := .keep s!"wishes {s.name}" (fun _ => {}) fun w m => Id.run do
  let some i := w.find? s.hatch | return (#[],m)
  let some t := w.thing? i | return (#[],m)
  let mut out : Array Change := #[]
  let mut m := m
  let list := (w.things.zipIdx.filterMap fun (u,j) => if u.gone || u.kind != "wish" || u.tie i "place" ≤ 0 || u.fact? "stream" != some s.name then none else
    (s.dishes.find? fun d => u.fact? "wish" == some d.good).map fun d => (j,d,u.level "waits")).qsort fun (a,_,x) (b,_,y) => x < y || x == y && a < b
  let mut goods := t.goods
  let mut open_ : List String := []
  let mut waiting := 0
  for (j,d,left) in list do
    let n := ((goods.find? (·.1 == d.good)).map (·.2)).getD 0
    if d.count ≤ n then
      goods := goods.map fun (g,k) => if g == d.good then (g,k - d.count) else (g,k)
      let coins := d.price + whole (d.tip.real*left/max 1e-6 d.patience + 1e-6)
      out := out.push (.pay [⟨some i,none,d.good,d.count⟩,⟨none,some i,s.coin,coins⟩] #[.remove j,.event {kind := "served",who := some i,at_ := t.at_,what := d.good,amount := coins.real}])
      if let some (g,after) := d.back then out := out.push (.later after (.deal [⟨none,some i,g,d.count⟩]))
    else if left ≤ w.tick then
      let fine := min s.fine (t.count s.coin)
      out := out ++ #[.remove j,.event {kind := "missed",who := some i,at_ := t.at_,what := d.good}]
      if 0 < fine then out := out.push (.deal [⟨some i,none,s.coin,fine⟩])
    else
      out := out.push (.fill j "waits" (-w.tick))
      waiting := waiting+1
      open_ := if open_.contains d.good then open_ else open_ ++ [d.good]
  -- A new wish.
  let pace := match w.things.findSome? fun t => if !t.gone && 0 < t.base "day" then (t.meter? "hour").map (·.value) else none with
    | some hour => s.busy.foldl (fun x (from_,y) => if from_ ≤ hour then y else x) 1
    | none => 1
  if (s.total = 0 || m.count < s.total) && waiting < s.most && (waiting < s.least || s.every*pace ≤ w.time - m.last + 1e-6) then
    let fresh := s.dishes.zipIdx.flatMap fun (d,k) => List.replicate d.weight k
    let cards := if s.bag && !m.cards.isEmpty then m.cards else fresh
    let (k,_) := (w.dice s!"wishes {s.name}").roll (max 1 cards.length)
    if let some d := (cards[k]?).bind (s.dishes[·]?) then
      m := {count := m.count+1,last := w.time,cards := cards.eraseIdx k}
      let wish : Thing := {name := s!"{s.name} {m.count}",kind := "wish",side := t.side,facts := [("wish",d.good),("stream",s.name)],ties := [(i,"place",1)]}
      out := out ++ #[.spawn {wish with meters := [("waits",⟨d.patience,d.patience,0⟩)]},.event {kind := "wished",who := some i,at_ := t.at_,what := d.good,amount := d.patience}]
      open_ := if open_.contains d.good then open_ else open_ ++ [d.good]
  let wants := ", ".intercalate open_
  if (t.fact? "wants").getD "-" != wants then out := out.push (.learn i "wants" wants)
  return (out,m)

end Gamelib.World.Matter
