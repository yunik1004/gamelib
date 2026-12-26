import Gamelib.Verification.Balance.Timed

namespace GamelibTest.BalanceTimed
open Gamelib Lab

def v : Visitor := {name := "short",days := 3,minutes := 20,income := 100,start := 10}
#guard v.owns 60 == 110 && v.need? 10 == some 0 && v.need? 110 == some 60 && v.need? 111 == some 61
#guard v.reaches 110 && !v.reaches 111 && v.day? 10 == some 0 && v.day? 43 == some 1 && v.day? 44 == some 2 && v.day? 111 == none
#guard {v with income := 0}.need? 11 == none && {v with income := 0}.need? 10 == some 0
-- The answer is the least one for all prices and incomes in a small range.
#guard (List.range 12).all fun income => (List.range 40).all fun price => let w := {v with income := income*7}
  match w.need? price with | some n => price ≤ w.owns n && (n = 0 || w.owns (n-1) < price) | none => income = 0 && 10 < price
#guard paywalled [v,{v with minutes := 60}] [⟨"near",100⟩,⟨"far",300⟩,⟨"money",400⟩] == ["money"] && paywalled [] [⟨"free",0⟩] == ["free"]

def b : Banner := ⟨1,10,4,5⟩
#guard b.chance 0 == 0 && b.chance 4 == 0 && b.chance 5 == 1/10 && b.chance 10 == 19/100 && b.chance 24 == 1-(9/10)^4 && b.chance 25 == 1
#guard b.worst == 25 && b.worst 4 == 5 && b.worst 9 == 5 && b.chance 5 1 4 == 1 && b.chance 25 2 < 1 && b.chance 50 2 == 1
#guard b.mean == 1 + 9/10 + 81/100 + 729/1000 + 6561/10000
#guard ({b with wins := 0} : Banner).broken && ({b with tickets := 1} : Banner).broken && !b.broken
end GamelibTest.BalanceTimed
