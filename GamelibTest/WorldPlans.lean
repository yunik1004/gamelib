import Gamelib.World.Rules.PeoplePlans
import Gamelib.World.Rules.PeopleArmies
import Gamelib.World.Rules.PeopleGroups
import Gamelib.World.Rules.Strike
import Gamelib.World.Rules.Walk

/-! Computer generals and rulers who weigh gain against cost play a fixed number of games against the simple ones. The seeds are not the ones that the rules were tuned with. The limits are 2.5
standard errors above an even result. This is a sample and no proof. -/

open Gamelib Gamelib.World Gamelib.World.Rules Gamelib.World.Rules.People
open Blockout (Vec)

private def floor : Thing := {name := "floor",frame := {at_ := ⟨0,0,-0.5⟩},parts := #[{shape := .box ⟨400,400,1⟩}]}
private def troop (name side : String) (at_ : Vec) (plans : Bool) : Thing where
  name
  side
  kind := "troop"
  mass := 70
  upright := true
  legs := 0.4
  parts := #[{shape := .capsule 0.5 1.4,grip := 0}]
  frame := {at_ := at_ + ⟨0,0,1.2⟩}
  stats := [("walk",4),("troop",1),("general",1),("plans",if plans then 1 else 0)]
  meters := [("health",⟨100,100,0⟩)]
private def town (name side : String) (at_ : Vec) : Thing := {name,side,parts := #[{shape := .box ⟨1,1,1⟩}],solid := false,frame := {at_ := at_ + ⟨0,0,0.5⟩},stats := [("land",1)]}
/-- A land with troops of only one other side within six meters goes to this side. -/
private def takes : Rule Unit := .of "takes" fun w => if !People.due w 1 then #[] else w.things.zipIdx.flatMap fun (t,i) => if t.base "land" ≤ 0 then #[] else
  let near := (w.things.filter fun u => !u.gone && 0 < u.base "troop" && (u.at_ - t.at_).length < 6).toList.map (·.side)
  match near.eraseDups with | [s] => if s == t.side then #[] else #[.side i s] | _ => #[]
/-- The orders of a rule for the troops that plan, or for the others. -/
private def only (plans : Bool) (r : Rule α) : Rule α := .keep (if plans then "plans" else "simple") r.start fun w s => let (l,s) := r.act w s
  (l.toArray.flatMap (·.2) |>.filter fun c => match c with | .order o => (0 < w.stat o.who "plans") == plans | _ => true,s)
private def arena (seed : Nat) : World := Id.run do
  let mut dice := Lab.Dice.ofSeed seed
  let mut things := #[floor]
  for (s,k) in [("red",-1),("blue",1)].toArray.zipIdx do
    for n in [0:5] do
      let (a,d) := dice.roll 40
      let (b,d) := d.roll 30
      dice := d
      things := things.push (troop s!"{s.1} {n}" s.1 ⟨s.2*(15 + b.real),a.real - 20,0⟩ ((seed + k) % 2 == 0))
    for n in [0:3] do things := things.push (town s!"{s.1} town {n}" s.1 ⟨s.2*35,25*n.real - 25,0⟩)
  return {things,seed,tick := 0.1}
/-- Two points for a land and a fiftieth for each point of health, for the side that plans. The result is 1, 0.5 or 0. -/
private def play (smart : Rule α) (seed : Nat) : Float :=
  let w := World.run (only true smart ++ only false generals ++ marches ++ battles ++ walk ++ takes ++ mortal) (arena seed) 1200
  let score (side : String) : Float := w.things.foldl (fun s t => if t.gone || t.side != side then s else s + 2*t.base "land" + t.level "health"/50) 0
  let (plan,other) := if seed % 2 == 0 then ("red","blue") else ("blue","red")
  let d := score plan - score other
  if d > 1 then 1 else if d < -1 then 0 else 0.5
/-- The mean of some games and the standard error of an even player. -/
private def mean (f : Nat → Float) (first n : Nat) : Float := ((List.range n).foldl (fun s k => s + f (first + k)) 0)/n.real
/-- 2.5 standard errors above an even result of `n` games. -/
private def above (n : Nat) : Float := 0.5 + 2.5*0.5/n.real.sqrt
#guard above 24 ≤ mean (play (marshals {})) 1000 24

/-! ## Rulers -/

/-- Four nations in the corners of a square with one to four troops and two lands each. Two of them weigh their wars. All have the same simple generals, and the feelings come by chance. -/
private def realm (seed : Nat) (first : Bool) : World := Id.run do
  let mut dice := Lab.Dice.ofSeed seed
  let mut heads := #[]
  let mut rest := #[]
  for k in [0:4] do
    let name := s!"n{k}"
    let at_ : Vec := ⟨if k % 2 == 0 then -30 else 30,if k < 2 then -30 else 30,0⟩
    let mut ties := []
    for j in [0:4] do if j != k then
      let (x,d) := dice.roll 100
      dice := d
      ties := (1+j,"liking",x.real - 70) :: (1+j,"peace",1) :: ties
    let (n,d) := dice.roll 4
    dice := d
    let wise := (k % 2 == 0) == first
    heads := heads.push {name,kind := "state",stats := [("statesman",1),("plans",if wise then 1 else 0)],goods := [("coin",50)],ties,meters := [("weary",⟨0,100,0⟩)]}
    for m in [0:n+1] do rest := rest.push {troop s!"{name} {m}" name (at_ + ⟨3*m.real - 5,4,0⟩) false with goods := ([] : List (String × Nat))}
    for m in [0:2] do rest := rest.push (town s!"{name} town {m}" name (at_ + ⟨10*m.real - 5,0,0⟩))
  let mighty := rest.map fun t => if 0 < t.base "troop" then {t with stats := ("might",100) :: t.stats} else t
  return {things := #[floor] ++ heads ++ mighty,seed,tick := 0.2}
private def pacts_ : List Pact := [{axis := "peace",there := 1,state := true,truce := 20},{axis := "peace",name := "war",there := -1,state := true,alone := true},
  {axis := "league",state := true,broken := 40}]
/-- The part of the lands and of the troops that the two nations with the better rulers hold at the end. Each seed plays twice with changed seats, so the start gives nobody an advantage. -/
private def reign (wise : Ruler) (seed : Nat) : Float :=
  let game (first : Bool) : Float :=
   let w := World.run (only true (rulers wise) ++ only false (rulers {every := 5}) ++ pacts pacts_ ++ wars 20 1 ++ deeds ++ generals ++ marches ++ battles ++ walk ++ takes ++
     mortal) (realm seed first) 1000
   let sum (p : Bool) : Float := w.things.foldl (fun s t => if t.gone || t.side == "" || p && !((w.head? t.side).any fun h => 0 < w.stat h "plans") then s else s + t.base "land" + t.base "troop"/2) 0
   sum true/max 1 (sum false)
  (game true + game false)/2
private def wise : Ruler := {every := 5,wishes := [("league",-1000)],aims := some {}}
-- The same rulers on both sides are even, and the ones who weigh their wars hold more at the end.
#guard (reign {every := 5} 7 - 0.5).abs < 1e-6
#guard
  let l := (List.range 120).map fun k => reign wise (9000 + k)
  let m := l.foldl (·+·) 0/120
  0.5 + 2.5*(l.foldl (fun s x => s + (x - m)*(x - m)) 0/119/120).sqrt < m
