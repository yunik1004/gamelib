import Gamelib.World.Rule

/-! What goods are: stacks, weight, room, food and clothes. This file has no rule. It holds the table of goods and answers how many more units fit into a bag.

A bag is any thing. Its limits are stats: `slots` counts stacks, `room` counts liters, `cargo` counts kilograms, and `most:GOOD` counts units of one good. Without a stat there is no such limit.
The laws themselves know no limit. The rule `piles` lets the rest fall out. The places of the stacks inside a bag have no meaning for these limits.
The rule `places` of `MatterPlaces` keeps them for a screen and for recipes with a pattern. -/

namespace Gamelib.World.Matter
open Blockout (Vec Frame Shape)

/-- One kind of good. `mass` is in kilograms and `volume` in liters for one unit.
* `food` lists what a meal adds to the meters of the eater.
* `slot` is the place on the body, for example `hand` or `head`, if somebody can wear the good. `gives` lists its effect on stats while it is worn: the stat, the factor and the number to add.
* `uses` is the number of times until a worn unit breaks. Each event in `tires` with the wearer as `who` is one use. -/
structure Good where
  name : String
  stack : Nat := 1000000
  mass : Float := 0
  volume : Float := 0
  food : List (String × Float) := []
  slot : String := ""
  gives : List (String × Float × Float) := []
  uses : Nat := 0
  tires : List String := []
  deriving Repr, BEq, Inhabited

/-- The facts about a good. An unknown name is a good without weight. -/
def goodOf (l : List Good) (name : String) : Good := (l.find? (·.name == name)).getD {name}

/-- The whole number below a number, at most one billion. -/
def whole (x : Float) : Nat := if x < 1 then 0 else (min x 1e9).floor.toUInt64.toNat

/-- The limits of one bag. -/
structure Bag where
  slots : Option Float := none
  room : Option Float := none
  load : Option Float := none
  most : List (String × Float) := []
  deriving Repr, Inhabited

/-- The limits that the stats of a thing give, with the marks of the last tick. -/
def bagOf (w : World) (i : Id) (t : Thing) : Bag := t.stats.foldl (init := {}) fun b (k,_) =>
  if k == "slots" then {b with slots := some (w.stat i k)} else if k == "room" then {b with room := some (w.stat i k)} else if k == "cargo" then {b with load := some (w.stat i k)}
  else if k.startsWith "most:" then {b with most := ((k.drop 5).toString,w.stat i k) :: b.most} else b

def Bag.free (b : Bag) : Bool := b.slots.isNone && b.room.isNone && b.load.isNone && b.most.isEmpty

/-- The slots that some units of a good fill. -/
def stacks (stack n : Nat) : Nat := (n + (stack-1))/max 1 stack

/-- How many more units of a good fit beside the goods in `held`. -/
def Bag.fits (b : Bag) (l : List Good) (held : List (String × Nat)) (good : String) : Nat :=
  let g := goodOf l good
  let have_ := ((held.find? (·.1 == good)).map (·.2)).getD 0
  let sum (f : Good → Float) : Float := held.foldl (fun s (k,n) => s + n.real*f (goodOf l k)) 0
  let weigh (most : Option Float) (f : Good → Float) : Nat := match most with
    | some m => if f g ≤ 0 then 1000000000 else whole ((m - sum f)/f g + 1e-6)
    | none => 1000000000
  let slots := match b.slots with
    | some m => let used := held.foldl (fun s (k,n) => s + stacks (goodOf l k).stack n) 0
      let s := max 1 g.stack
      (whole m - used)*s + (stacks s have_*s - have_)
    | none => 1000000000
  let most := match b.most.find? (·.1 == good) with | some (_,m) => whole m - have_ | none => 1000000000
  min (min slots most) (min (weigh b.room (·.volume)) (weigh b.load (·.mass)))

/-- How many more units of a good fit into the bag of a thing. -/
def fits (l : List Good) (w : World) (i : Id) (good : String) : Nat := match w.thing? i with
  | some t => (bagOf w i t).fits l t.goods good
  | none => 0

/-- The stacks never hold more units than their slots can. -/
theorem stacks_hold (stack n : Nat) (h : 0 < stack) : n ≤ stacks stack n*stack := by
  unfold stacks
  rw [Nat.max_eq_right (by omega : 1 ≤ stack)]
  have whole := Nat.div_add_mod (n + (stack-1)) stack
  have rest := Nat.mod_lt (n + (stack-1)) h
  rw [Nat.mul_comm] at whole
  omega

/-- What lies at a place of a bag, counted from one, if the rule `places` keeps its order: the good and the number. -/
def placeOf (t : Thing) (k : Nat) : Option (String × Nat) := (t.fact? s!"place:{k}").bind fun s => match s.splitOn " " with
  | n :: g :: rest => n.toNat?.map (" ".intercalate (g :: rest),·)
  | _ => none

/-- The places of a thing in rows of its stat `grid` show this pattern of goods somewhere, and the other places are empty. An empty text in the pattern stands for an empty place. -/
def shows (t : Thing) (pattern : List (List String)) : Bool :=
  let wide := whole (t.base "grid")
  let shift (l : List (Nat × Nat × String)) : List (Nat × Nat × String) :=
    let (a,b) := l.foldl (fun (a,b) (r,c,_) => (min a r,min b c)) (1000000,1000000)
    l.map fun (r,c,g) => (r-a,c-b,g)
  let now := (List.range (whole (t.base "places"))).filterMap fun k => (placeOf t (k+1)).map fun (g,_) => (k/max 1 wide,k%max 1 wide,g)
  let goal := (pattern.zipIdx.flatMap fun (row,r) => row.zipIdx.filterMap fun (g,c) => if g == "" then none else some (r,c,g))
  0 < wide && shift now == shift goal

/-! ## Sizes of bodies -/

/-- The orders of all who can act. The stat `act` at zero means that somebody sleeps, is stunned or is in the arms of another one. -/
def acts (w : World) : Array Order := w.orders.filter fun o => 0 < w.stat o.who "act" 1

/-- The way from the center of mass to the last point of the body in a direction of the world. -/
def edge (t : Thing) (dir : Vec) : Float := t.parts.foldl (init := 0) fun m p =>
  let f := p.place t
  let own := match p.shape with
    | .box s => (f.ex.dot dir).abs*s.x/2 + (f.ey.dot dir).abs*s.y/2 + (f.ez.dot dir).abs*s.z/2
    | .cylinder r h => let k := f.ez.dot dir; r*(max 0 (1 - k*k)).sqrt + h/2*k.abs
    | .capsule r h => r + max 0 (h/2 - r)*(f.ez.dot dir).abs
    | .ball r => r
    | .hills .. => 0
  max m ((f.at_ - t.at_).dot dir + own)

/-- The way from a place to the surface of a body. It is below zero inside. -/
def away (t : Thing) (p : Vec) : Float := t.parts.foldl (fun m q => min m (q.shape.gap ((q.place t).toLocal p)).1) 1e9

/-- Somebody can reach a thing: its surface is at most `reach` meters from the body, and nothing stands between that is fixed or heavier than the body. Things without a body are always in reach. -/
def reaches (w : World) (i j : Id) (reach : Float) : Bool := match w.thing? i,w.thing? j with
  | some a,some b =>
    let d := b.at_ - a.at_
    let skip (k : Id) : Bool := k == i || (w.things[k]?).any fun u => k != j && 0 < u.mass && u.mass < a.mass
    let free (_ : Unit) : Bool := (w.ray a.at_ d.unit d.length skip true).all fun s => s.id == j || root w.things s.id == root w.things j
    i == j || a.parts.isEmpty || b.parts.isEmpty || away b a.at_ ≤ a.reach + reach && (b.on.any (·.1 == i) || a.on.any (·.1 == j) || if b.solid then free () else w.sees i j)
  | _,_ => false

/-- What the hands of somebody hold, the oldest first. Riders do not count. -/
def held (w : World) (i : Id) : Array Id := w.things.zipIdx.filterMap fun (u,j) =>
  if !u.gone && u.on.any (·.1 == i) && !(0 < u.legs && (w.things[i]?).any (0 < ·.base "seats")) then some j else none

/-- Loose goods. Anybody can take them. -/
def pileOf (goods : List (String × Nat)) (at_ : Vec) (velocity : Vec := {}) : Thing where
  name := "pile"
  kind := "pile"
  goods
  velocity
  mass := 2
  frame := {at_}
  parts := #[{shape := .box ⟨0.3,0.3,0.2⟩}]
  stats := [("pile",1)]

end Gamelib.World.Matter
