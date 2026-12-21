import Gamelib.Simulation.TeamRoster

namespace GamelibTest.TeamRoster
open Gamelib

#guard TeamRoster.partyFits 1 1 ["host"]
#guard !TeamRoster.partyFits 0 4 ["host"]
#guard !TeamRoster.partyFits 1 4 ([] : List Nat)
#guard !TeamRoster.partyFits 2 4 [1]
#guard TeamRoster.partyFits 2 4 [2,1]
#guard TeamRoster.partyFits 2 4 [4,3,1,2]
#guard !TeamRoster.partyFits 2 4 [4,3,1,2,5]
#guard !TeamRoster.partyFits 2 4 [4,3,1,4]
#guard !TeamRoster.partyFits 4 2 [4,3,1]
#guard TeamRoster.partyFits 1 100000 (List.range 100000)
#guard !TeamRoster.partyFits 1 100001 (99999 :: List.range 100000)

#guard TeamRoster.substitute? [7,4,9] 4 8 == some [7,8,9]
#guard TeamRoster.substitute? ["host"] "host" "guest" == some ["guest"]
#guard TeamRoster.substitute? [] 1 2 == none
#guard TeamRoster.substitute? [7,4,9] 3 8 == none
#guard TeamRoster.substitute? [7,4,9] 4 4 == none
#guard TeamRoster.substitute? [7,4,9] 4 9 == none
#guard TeamRoster.substitute? [7,4,7] 4 8 == none
#guard TeamRoster.substitute? [7,4,4] 4 8 == none
#guard TeamRoster.substitute? (List.range 100000) 99999 100000 ==
  some (List.range 99999 ++ [100000])

-- Compare every three-seat party over four IDs with explicit seat edits.
#guard (List.range 4).all fun a => (List.range 4).all fun b => (List.range 4).all fun c =>
  (List.range 4).all fun old => (List.range 4).all fun next =>
    let expected :=
      if a == b || a == c || b == c || next == a || next == b || next == c then none
      else if old == a then some [next,b,c]
      else if old == b then some [a,next,c]
      else if old == c then some [a,b,next]
      else none
    TeamRoster.substitute? [a,b,c] old next == expected

example {ids result : List Nat} {outgoing incoming : Nat}
    (changed : TeamRoster.substitute? ids outgoing incoming = some result)
    (full : TeamRoster.partyFits 4 4 ids) : TeamRoster.partyFits 4 4 result :=
  (TeamRoster.partyFits_substitute changed 4 4).mpr full

example (ids : List Nat) (accepted : TeamRoster.partyFits 2 4 ids) :
    ids.Nodup ∧ (TeamRoster.mk [((),ids)]).fitsWithin [((),4)] ids :=
  ⟨((TeamRoster.partyFits_iff _ _ _).mp accepted).2.2.2,
   ((TeamRoster.partyFits_iff_fitsWithin _ _ _).mp accepted).2.2⟩

private def matchDay : TeamRoster String Nat := ⟨[("West",[3,1]),("East",[2])]⟩
private def sizes := [("East",1),("West",2)]
private def roster := [1,2,3]

#guard matchDay.fits sizes roster
#guard matchDay.players == [3,1,2]
#guard matchDay.totals (fun p => p * 2) == [("West",8),("East",4)]
#guard matchDay.totals (fun p => (p : Int) - 3) == [("West",-2),("East",-1)]
#guard !matchDay.fits sizes [1,1,3]
#guard !matchDay.fits sizes [1,2,4]
#guard !matchDay.fits sizes [1,2,3,4]
#guard !matchDay.fits [("East",2),("West",1)] roster
#guard !matchDay.fits [("East",1),("North",2)] roster
#guard !(TeamRoster.mk [("West",[1,2]),("East",[2])]).fits sizes roster
#guard !(TeamRoster.mk [("West",[1,1]),("East",[2])]).fits sizes [1,1,2]
#guard !(TeamRoster.mk [("West",[1,2]),("West",[3])]).fits [("West",2),("West",1)] roster
#guard !(TeamRoster.mk [(0,[]),(1,[1])]).fits [(0,0),(1,1)] [1]
#guard !(TeamRoster.mk (Team := Nat) (Player := Nat) []).fits [] []
#guard (TeamRoster.mk [(0,[1])]).fits [(0,1)] [1]

example (score : Nat → Int) :
    ((matchDay.totals score).map Prod.snd).sum = (roster.map score).sum :=
  matchDay.sum_totals (sizes := sizes) (expected := roster) (by decide) score

-- Compare all seat assignments with an independent test for three different players.
#guard (List.range 4).all fun a => (List.range 4).all fun b => (List.range 4).all fun c =>
  let r := TeamRoster.mk [("East",[a]),("West",[b,c])]
  r.fits sizes roster == (a != 0 && b != 0 && c != 0 && a != b && a != c && b != c)

private def cost (id : Nat) := if id == 1 then 2 else 1
private def limits := [("East",1),("West",3)]

#guard matchDay.fitsWithin limits [2,1,3] cost
#guard matchDay.fitsWithin sizes roster
#guard !matchDay.fitsWithin sizes roster cost
#guard !matchDay.fitsWithin [("West",1),("East",3)] roster
#guard !matchDay.fitsWithin limits roster (fun id => if id == 2 then 0 else 1)
#guard !matchDay.fitsWithin limits roster (fun id => if id == 2 then 2 else 1)
#guard !matchDay.fitsWithin limits [1,2]
#guard !matchDay.fitsWithin limits [1,2,3,4]
#guard !matchDay.fitsWithin limits [1,2,4]
#guard !matchDay.fitsWithin [("West",3)] roster
#guard !matchDay.fitsWithin (limits ++ [("North",1)]) roster
#guard !matchDay.fitsWithin [("West",3),("West",3)] roster
#guard !matchDay.fitsWithin [("West",3),("North",1)] roster
#guard !(TeamRoster.mk [("West",[1,2]),("West",[3])]).fitsWithin limits roster
#guard !(TeamRoster.mk [("West",[1,2]),("East",[2])]).fitsWithin limits [1,2,2]
#guard !(TeamRoster.mk (Team := Nat) (Player := Nat) []).fitsWithin [] []

private def reserve : TeamRoster String Nat := ⟨[("West",[1,2]),("East",[])]⟩
#guard reserve.fitsWithin limits [1,2] cost
#guard !reserve.fitsWithin [("West",3),("East",0)] [1,2] cost

example (score : Nat → Int) :
    ((reserve.totals score).map Prod.snd).sum = ([1,2].map score).sum :=
  reserve.sum_totals_of_fitsWithin (limits := limits) (expected := [1,2]) (cost := cost)
    (by decide) score

-- Enumerate both groups of length zero to two and limits from zero to four.
-- The two players cost two slots and one slot. List the valid placements directly.
private def groups : List (List Nat) := [[],[1],[2],[1,1],[1,2],[2,1],[2,2]]

-- Compare each pair of bounds with the valid parties for two player IDs.
#guard groups.all fun ids =>
  (List.range 4).all fun lo => (List.range 4).all fun hi =>
    let solo := (ids == [1] || ids == [2]) && lo == 1 && hi ≥ 1
    let pair := (ids == [1,2] || ids == [2,1]) && (lo == 1 || lo == 2) && hi ≥ 2
    TeamRoster.partyFits lo hi ids == (solo || pair)

#guard groups.all fun a => groups.all fun b =>
  (List.range 5).all fun x => (List.range 5).all fun y =>
    let r := TeamRoster.mk [(0,a),(1,b)]
    let valid :=
      (a == [1] && b == [2] && x ≥ 2 && y ≥ 1) ||
      (a == [2] && b == [1] && x ≥ 1 && y ≥ 2) ||
      ((a == [1,2] || a == [2,1]) && b.isEmpty && x ≥ 3 && y ≥ 1) ||
      ((b == [1,2] || b == [2,1]) && a.isEmpty && x ≥ 1 && y ≥ 3)
    r.fitsWithin [(1,y),(0,x)] [1,2] cost == valid

end GamelibTest.TeamRoster
