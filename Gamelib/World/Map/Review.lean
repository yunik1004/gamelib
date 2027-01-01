import Gamelib.Verification.Balance.Lab
import Gamelib.World.Check.Habits
import Gamelib.World.Rules.FightPaths

/-! Questions of a designer about the fights on a map: who leaves when and waits how long, which weapon pays, where the defenders should stand, and which towers to build for a budget.

`exits` and `yields` read the events of played runs. `posts` and `settle` play whole games, so their answer holds for the computer players of these games. `TowerMap.plans` only calculates, so it
is fast. Give its best plans to `settle`, which plays them. Long rows of knockouts are `Check.Chains`, and seats with nothing to do are `Check.Seats`. -/

namespace Gamelib.World.Map
open Blockout (Vec)
open Gamelib.World.Check

/-! ## Runs -/

/-- Somebody left a run: the time, the seconds that it had to wait until the end, and who beat it. Without `by_` it was a fall, a fire or another danger of the map. -/
structure Exit where
  who : Id
  seconds : Float
  waits : Float
  by_ : Option Id
  deriving Repr, BEq, Inhabited

/-- The first exit of each of the `names`. `kinds` are the events of an exit. Use `["downed"]` if nobody leaves for good. -/
def exits (t : Tape) (names : List String) (kinds : List String := ["gone"]) : List Exit := Id.run do
  let mut out := #[]
  let mut slain : List (Id × Id) := []
  for (at_,e) in t.events do
    if e.kind == "slain" then if let (some k,some i) := (e.who,e.whom) then slain := (i,k) :: slain
    if !kinds.contains e.kind then continue
    let some i := e.who | continue
    if out.any (fun (x : Exit) => x.who == i) || !(t.result.last.things[i]?).any (names.contains ·.name) then continue
    out := out.push ⟨i,at_,t.result.seconds - at_,(slain.lookup i).orElse fun _ => if e.kind == "downed" then e.whom else none⟩
  return out.toList

/-- What one weapon did in all runs: the number of owners who used it, its uses, its hits and the kills. A kill belongs to the last hit of the killer on this victim. -/
structure Yield where
  weapon : String
  owners : Nat := 0
  uses : Nat := 0
  hits : Nat := 0
  kills : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The yield of each weapon, by the events `swing` and `fire` for uses, `landed` for hits and `slain` for kills. A weapon that nobody used has a row if it stands in `names`. -/
def yields (x : Seen) (names : List String := []) : List Yield := Id.run do
  let mut rows : Array Yield := (names.map fun n => {weapon := n}).toArray
  for t in x.tapes do
    let mut owners : List (String × Id) := []
    let mut last : Std.HashMap (Id × Id) String := {}
    for (_,e) in t.events do
      let some i := e.who | continue
      let uses := e.kind == "swing" || e.kind == "fire"
      let weapon := if e.kind == "slain" then (e.whom.bind fun j => last[(i,j)]?).getD "" else e.what
      if weapon == "" || !(uses || e.kind == "landed" || e.kind == "slain") then continue
      if e.kind == "landed" then if let some j := e.whom then last := last.insert (i,j) weapon
      let new := uses && !owners.contains (weapon,i)
      if new then owners := (weapon,i) :: owners
      if !rows.any (·.weapon == weapon) then rows := rows.push {weapon}
      rows := rows.map fun r => if r.weapon != weapon then r else
        let one (b : Bool) : Nat := if b then 1 else 0
        {r with owners := r.owners + one new,uses := r.uses + one uses,hits := r.hits + one (e.kind == "landed"),kills := r.kills + one (e.kind == "slain")}
  return rows.toList

/-- Kills for each owner. -/
def Yield.worth (y : Yield) : Rat := if y.owners = 0 then 0 else (y.kills : Rat)/y.owners

/-! ## Places for the defenders -/

private def wins {σ : Type} (g : Game σ) (side : String) (runs : Nat) : Lab.Wins := winsOf side (g.results runs)
private def more (a b : Lab.Wins) : Bool := b.won*a.games < a.won*b.games

/-- Good places for a side on a map, with the games that it won there. `game` puts the side on the places. Starting from `first`, the search moves one post after the other to each place of `spots` and
keeps a move that wins more of the same `runs` seeds. `tries` limits the places that it plays. Give few and different spots, for example the best ones of `Rules.Fight.spots`. -/
def posts {σ : Type} (game : List Vec → Game σ) (side : String) (first spots : List Vec) (runs : Nat := 12) (tries : Nat := 40) : List Vec × Lab.Wins := Id.run do
  let mut best := first
  let mut value := wins (game first) side runs
  let mut left := tries
  for _ in [0:4] do
    let mut better := false
    for i in [0:first.length] do
      for p in spots do
        if left == 0 || value.won == value.games then return (best,value)
        if best.any fun q => (q - p).length < 0.5 then continue
        left := left - 1
        let new := best.set i p
        let v := wins (game new) side runs
        if more v value then best := new; value := v; better := true
    if !better then break
  return (best,value)

/-! ## Towers -/

/-- A tower that somebody can buy. `harm` is the harm in one second while it has a target. `limit` is the greatest number of them. -/
structure Tower where
  name : String
  cost : Nat
  range : Float
  harm : Float
  limit : Nat := 100
  deriving Repr, BEq, Inhabited

/-- A group that walks on a way: `count` walkers with `gap` seconds between them. Each has `health` points and goes `speed` meters in a second. -/
structure Walkers where
  name : String
  way : List Vec
  health : Float
  speed : Float
  count : Nat := 1
  gap : Float := 1
  deriving Repr, BEq, Inhabited

/-- Everything for a plan of towers: what somebody can buy, the free places, the groups and the money. -/
structure TowerMap where
  towers : List Tower
  sites : List Vec
  groups : List Walkers
  budget : Nat
  deriving Repr, Inhabited

/-- A tower and its place. -/
abbrev TowerPlan := List (Tower × Vec)
def TowerPlan.cost (p : TowerPlan) : Nat := (p.map (·.1.cost)).sum

namespace TowerMap
variable (d : TowerMap)

/-- The harm that each tower at each place does to each group, as a part of all its health: one row for each pair of a tower and a place. Walls of the world count. -/
private def parts (w : World) : Array (Nat × Nat × Array Float) := Id.run do
  let mut out := #[]
  for (t,i) in d.towers.zipIdx do
    for (p,j) in d.sites.zipIdx do
      let row := d.groups.map fun g =>
        let m := Rules.Fight.covered w p t.range g.way
        if m ≤ 0 then 0 else t.harm*(m/g.speed + (g.count.real - 1)*g.gap)/(g.count.real*g.health)
      if row.any (0 < ·) then out := out.push (i,j,row.toArray)
  return out

/-- The value of some rows: each group counts up to its whole health, and a little more for a reserve. -/
private def value (rows : List (Nat × Nat × Array Float)) : Float := (d.groups.zipIdx).foldl (init := 0) fun s (_,k) =>
  let x := rows.foldl (fun x (_,_,r) => x + r.getD k 0) 0
  s + min 1 x + 0.01*min 3 x

private def allowed (rows : List (Nat × Nat × Array Float)) : Bool :=
  let cost (i : Nat) : Nat := ((d.towers[i]?).map (·.cost)).getD 0
  (rows.map fun (i,_,_) => cost i).sum ≤ d.budget && (d.towers.zipIdx.all fun (t,i) => rows.countP (·.1 == i) ≤ t.limit) && (rows.map fun (_,j,_) => j).eraseDups.length == rows.length

/-- Plans for the whole budget, the best first, with the part of each group that they stop, from 0 to 1. The search fills the budget step by step from different first towers and then exchanges
one tower at a time while this helps. It takes the harm of a tower as even over the way and ignores harm to several walkers at once, so play the best plans. -/
def plans (w : World) (n : Nat := 4) : List (TowerPlan × List Float) := Id.run do
  let all := d.parts w
  let price (r : Nat × Nat × Array Float) : Float := ((d.towers[r.1]?).map (·.cost.real)).getD 1
  let fill (rows : List (Nat × Nat × Array Float)) : List (Nat × Nat × Array Float) := Id.run do
    let mut rows := rows
    for _ in [0:200] do
      let now := d.value rows
      let best := all.foldl (init := (none : Option (Float × (Nat × Nat × Array Float)))) fun b r =>
        if !d.allowed (r :: rows) then b else
        let gain := (d.value (r :: rows) - now)/max 1 (price r)
        if 1e-9 < gain && b.all (·.1 < gain) then some (gain,r) else b
      match best with
      | some (_,r) => rows := r :: rows
      | none => break
    return rows
  let firsts := (all.filter fun r => d.allowed [r]).qsort fun a b => d.value [b]/price b < d.value [a]/price a
  let mut out : Array (Float × List (Nat × Nat × Array Float)) := #[]
  for first in firsts.toList.take (2*n) do
    let mut rows := fill [first]
    for _ in [0:20] do
      let mut better := false
      for k in [0:rows.length] do
        let rest := rows.eraseIdx k
        for r in all do
          if !d.allowed (r :: rest) then continue
          let new := fill (r :: rest)
          if d.value rows + 1e-6 < d.value new then rows := new; better := true; break
        if better then break
      if !better then break
    let key := (rows.map fun (i,j,_) => (i,j)).mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2
    if !out.any fun (_,l) => ((l.map fun (i,j,_) => (i,j)).mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2) == key then out := out.push (d.value rows,rows)
  return ((out.qsort fun a b => b.1 < a.1).toList.take n).map fun (_,rows) =>
    (rows.reverse.filterMap fun (i,j,_) => do some (← d.towers[i]?,← d.sites[j]?),d.groups.zipIdx.map fun (_,k) => min 1 (rows.foldl (fun x (_,_,r) => x + r.getD k 0) 0))

end TowerMap

/-- Play each plan with the same seeds and take the one with the most won games. `game` builds the towers. The list must not be empty for an answer. -/
def settle {σ P : Type} (game : P → Game σ) (side : String) (plans : List P) (runs : Nat := 12) : Option (P × Lab.Wins) := plans.foldl (init := none) fun b p =>
  let v := wins (game p) side runs
  if b.all fun (_,u) => more v u then some (p,v) else b

end Gamelib.World.Map
