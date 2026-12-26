import Gamelib.Space.Deposits

namespace GamelibTest.Deposits
open Gamelib Gamelib.Deposit

/-! A desert with wells for travelers, and an island with trees. -/

def desert : Land String where
  width := 60
  height := 60
  home := (30,30)
  gap := 2
  clear := 4
  rules := [⟨"well",1,4,10,1,1,fun _ => 50⟩,⟨"well",3,20,50,1,1,fun d => 50+d⟩,⟨"ruin",4,12,40,6,4,fun _ => 1⟩]
#guard desert.failing 0 200 == []
#guard (desert.make? 7).any fun l => l.length == 8 && desert.issues l == [] && l.all fun d => d.kind != "well" || d.amount == 50 || 70 ≤ d.amount
#guard desert.make? 7 != desert.make? 8 && desert.make? 7 == desert.make? 7
-- Forty large ruins do not fit, so no seed gives a map.
#guard ({desert with rules := [⟨"ruin",40,0,40,12,12,fun _ => 1⟩]} : Land String).first? 0 5 == none
#guard (desert.first? 3).any (·.1 == 3)
-- A home in the corner still gets its finds, and none lies outside.
#guard ({desert with home := (0,0)} : Land String).failing 0 50 == []

def well (x y : Nat) (amount : Nat := 1) : Deposit String := ⟨"well",⟨x,y,1,1⟩,amount⟩
def small : Land String := {width := 20,height := 20,home := (10,10),gap := 1,clear := 2,rules := [⟨"well",2,0,5,1,1,fun _ => 1⟩]}
#guard small.issues [well 10 13,well 13 10] == []
#guard small.issues [well 10 13,well 11 13] == [.close 0 1] && small.issues [well 10 13,well 12 13] == []
#guard small.issues [well 10 13,well 19 19] == [.short 0 1] && small.issues [well 10 13,well 13 10,well 20 0] == [.outside 2]
#guard small.issues [well 10 13,well 10 10] == [.bad 1] && small.issues [well 10 13,well 13 10 0] == [.bad 1]
example {seed : Nat} {l : List (Deposit String)} (h : desert.make? seed = some l) : 1 ≤ l.countP (desert.inBand ⟨"well",1,4,10,1,1,fun _ => 50⟩) :=
  desert.issues_enough (desert.make?_sound h) (r := ⟨"well",1,4,10,1,1,fun _ => 50⟩) (by simp [desert])
end GamelibTest.Deposits
