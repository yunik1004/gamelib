import Gamelib.Simulation.Perk

/-! Test weighted picks, offers, prerequisites, slots and upgrades that nobody can get. -/

namespace GamelibTest.Perk
open Gamelib Lab

/-! ## Dice -/

private def picks (l : List (String × Nat)) : List (Option String) := (List.range 400).map fun k => ((Dice.ofSeed k).pick l).1
-- An entry with a weight of three comes about three times as often. An entry without a weight never comes.
#guard let l := picks [("a",3),("b",1),("c",0)]; let a := l.count (some "a"); 270 < a && a < 330 && a + l.count (some "b") == 400
#guard (picks []).all (· == none) && (picks [("a",0)]).all (· == none)
#guard (List.range 200).all fun k => let l := ((Dice.ofSeed k).several [("a",1),("b",5),("c",1)] 2).1; l.length == 2 && l.eraseDups.length == 2
#guard ((Dice.ofSeed 1).several [("a",1),("b",0)] 2).1 == ["a"] && ((Dice.ofSeed 1).several [("a",1)] 0).1 == []
-- Two entries with the same value are two different positions.
#guard ((Dice.ofSeed 1).several [("a",1),("a",1)] 3).1 == ["a","a"]
example (d : Dice) : (d.several [("a",1),("b",1)] 1).1.length ≤ 1 := d.several_length ..

/-! ## Upgrades. The state is a number, so the order of the upgrades shows. -/

private abbrev Card := Perk String Bool Nat Nat
private def card (key : String) (slot : Option Nat := none) (needs : List (List String) := []) (apply : Nat → Nat → Nat := fun _ => id) : Card :=
  {key,family := true,slot,needs,apply}
private def pool : List Card := [
  card "fire" (some 0) [] fun t n => n + 10*(t+1),card "ice" (some 0),card "wind" (some 1),card "stone" (some 1),
  card "ember" none [["fire"]] fun _ n => 2*n,card "steam" none [["fire","ice"],["wind"]],card "storm" none [["steam"],["ember"]]]
private def opens (owned : List String) : List String := (Perk.choices pool owned fun _ => 1).map (·.1.key)

#guard opens [] == ["fire","ice","wind","stone"]
#guard opens ["ice"] == ["wind","stone"] && opens ["fire","wind"] == ["ember","steam"]
#guard Perk.legal pool [] ["fire","wind","steam","ember","storm"] && !Perk.legal pool [] ["ember","fire"] && !Perk.legal pool [] ["fire","ice"]
#guard !Perk.legal pool [] ["fire","fire"] && !Perk.legal pool [] ["unknown"]
#guard Perk.build pool [("fire",0),("ember",0)] 1 == 22 && Perk.build pool [("ember",0),("fire",1),("unknown",0)] 1 == 22
#guard (List.range 100).all fun k => (Perk.offer pool ["fire"] 3 (fun p => if p.key == "stone" then 0 else 1) (.ofSeed k)).1.all fun p =>
  ["wind","ember"].contains p.key

#guard Perk.issues pool == []
#guard (Perk.reach? pool "storm").any fun order => order.getLast? == some "storm" && order.length == 5
#guard Perk.reach? pool "unknown" == none
-- Both needs share a slot, so the upgrade never appears.
#guard Perk.issues (card "clash" none [["fire"],["ice"]] :: pool) == [.unreachable "clash"]
-- Another entry of a need can solve the clash.
#guard Perk.issues (card "clash" none [["fire"],["ice","wind"]] :: pool) == []
-- Two upgrades that wait for each other, an empty need, an unknown need and a repeated name.
#guard Perk.issues [card "a" none [["b"]],card "b" none [["a"]]] == [.unreachable "a",.unreachable "b"]
#guard Perk.issues [card "a" none [[]]] == [.unreachable "a"]
#guard Perk.issues [card "a" none [["x"]]] == [.unknown "a" "x",.unreachable "a"]
#guard Perk.issues [card "a",card "a"] == [.repeated "a"]

/-- An offer never holds an upgrade whose slot is taken. -/
example {d : Dice} {p : Card} (h : p ∈ (Perk.offer pool ["fire"] 3 (fun _ => 1) d).1) : Perk.open_ pool ["fire"] p = true :=
  (Perk.offer_open h).2

end GamelibTest.Perk
