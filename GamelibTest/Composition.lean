import Gamelib

namespace GamelibTest.Composition
open Gamelib

private structure Route where
  id : Nat
  cost : Nat
  arrival : Nat
  stops : Nat

private def choose (deadline : Nat) (routes : List Route) :=
  let feasible := routes.filter (·.arrival ≤ deadline)
  let keys := [ascending Route.cost, ascending Route.arrival,
    ascending Route.stops, ascending Route.id]
  (feasible.mergeSort (preferBy keys)).head?.map Route.id

private def options : List Route :=
  [⟨0,1,11,0⟩,⟨1,9,5,0⟩,⟨2,3,10,0⟩,⟨3,3,9,2⟩,⟨5,3,9,1⟩,⟨4,3,9,1⟩]
#guard choose 10 options == some 4
#guard choose 10 options.reverse == some 4
#guard choose 11 options == some 0
#guard choose 4 options == none

-- The one-step route costs nine. Two steps cost three.
private def roads : Gamelib.System Nat Nat Nat := ⟨0,fun s a =>
  match s,a with
  | 0,2 => some ⟨2,[9]⟩
  | 0,1 => some ⟨1,[1]⟩
  | 1,2 => some ⟨2,[2]⟩
  | _,_ => none⟩
#guard roads.plan [1,2] 2 2 == some [2]
#guard (roads.replay [1,2]).map (·.signals.sum) == some 3

private def frames : Grid := { first := ⟨0,0,96,64⟩, columns := 4 }
private def sheet := Zones.grid [0,1,2,3,6] frames id (18,44)
#guard sheet.valid ⟨0,0,384,128⟩
#guard sheet.anchor 6 == (210,108)
#guard !sheet.valid ⟨0,0,384,64⟩
#guard !(Zones.grid [0] frames id (96,44)).valid ⟨0,0,384,128⟩

-- A rule is a list of facts. Two rules with a shared part give a choice of ways.
private def changeForm : List (Unlock Nat) := [⟨[0,1,2,3],5⟩,⟨[0,1,2,4],5⟩]
#guard (Unlock.closure changeForm [0,1,2,4]).contains 5
#guard !(Unlock.closure changeForm [0,1,2]).contains 5
#guard !(Unlock.closure changeForm [0,2,3,4]).contains 5

private def transfer : Exchange Bool := ⟨[(true,100)],[]⟩
#guard (transfer.settle (fun _ => 180)).map (· true) == some 80
#guard (transfer.settle (fun personal => if personal then 99 else 500)).isNone

private def enter (position speed : Nat) :=
  (Window.mk 1620 1650 (by decide)).active position && speed < 80
#guard enter 1620 79 && !enter 1650 79 && !enter 1630 80

private def halls : Network Nat := ⟨fun s => if s == 0 then [1] else []⟩
/-- The sound that a listener hears: the nearest one in reach along the halls, then the first name. -/
private def heard (reach listener : Nat) (sounds : List (String × Nat)) : Option String :=
  let near := sounds.filterMap fun (id,at_) => (halls.distance at_ listener reach).map fun d => (id,d)
  (near.mergeSort (preferBy [ascending Prod.snd,ascending Prod.fst])).head?.map Prod.fst
#guard heard 1 1 [("b",0),("a",0)] == some "a"
#guard heard 1 1 [("b",1),("a",0)] == some "b"
-- The hall leads one way only.
#guard heard 1 0 [("a",1)] == none
#guard heard 0 1 [("a",0)] == none

-- Shared evidence suffices for independent deadlines.
private def answer : Response Bool :=
  ⟨(· == false),fun _ e => e,⟨0,2,by decide⟩⟩
private def events : Timeline Nat Bool := [⟨0,false⟩,⟨1,false⟩,⟨2,true⟩]
#guard answer.answered 2 events ⟨0,false⟩ && answer.answered 2 events ⟨1,false⟩
#guard !answer.answered 1 events ⟨0,false⟩

private def left : Box3 := ⟨⟨0,0,0⟩,⟨1,1,1⟩⟩
private def right := left.shift ⟨1,0,0⟩
#guard left.touches right && !left.penetrates right

-- Distinct origins do not guarantee that two pieces occupy disjoint cells.
private def placements := allocations (fun i : Nat => [i]) [0,1]
private def occupied (xs : List (Nat × Nat)) := xs.flatMap fun (_,x) => [x,x+1]
#guard placements.length == 1
#guard placements.any fun xs => !(occupied xs).Nodup

end GamelibTest.Composition
