import Gamelib.Space.Network.Cost

/-! Compare submitted routes with independent edge and cost checks. -/

namespace GamelibTest.NetworkCost
open Gamelib

private def net : Network Nat := ⟨fun i =>
  match i with
  | 0 => [1,2,3]
  | 1 => [0,3]
  | 2 => [3]
  | _ => []⟩

private def fee (a b : Nat) :=
  match a,b with
  | 0,3 => 9
  | 0,2 => 0
  | 1,0 => 5
  | 2,3 => 2
  | _,_ => 1

#guard net.routeCost? 0 [] fee == some 0
#guard net.routeCost? 0 [2] fee == some 0
#guard net.routeCost? 0 [1,0,1,0] fee == some 12
#guard net.routeCost? 0 [2,1,3] fee == none
#guard net.routeCost? 3 [0] (fun _ _ => 0) == none

private def reach (xs : List (List Nat)) := net.cheapestRoute? 0 (· == 3) xs fee
#guard reach [] == none
#guard reach [[],[2],[1,2,3]] == none
#guard reach [[3],[2,1,3],[2,3],[1,3]] == some ([2,3],2)
#guard reach [[1,3],[2,3]] == some ([1,3],2)
#guard reach [[3]] == some ([3],9)
#guard net.cheapestRoute? 0 (· == 0) [[1,0],[]] fee == some ([],0)
#guard net.cheapestRoute? 0 (· == 0) [[1,0],[]] (fun _ _ => 0) == some ([1,0],0)
#guard net.cheapestRoute? 0 (· ≥ 2) [[3],[1,3],[2]] fee == some ([2],0)

example {xs : List (List Nat)} {path : List Nat} {total : Nat}
    (h : reach xs = some (path,total)) :
    path ∈ xs ∧ net.follow 0 path = some 3 ∧ net.routeCost? 0 path fee = some total := by
  obtain ⟨hp,hc,⟨t,ht,ok⟩,_⟩ := net.cheapestRoute?_spec h
  exact ⟨hp,by simpa using ht.trans (congrArg some (eq_of_beq ok)),hc⟩

example {xs : List (List Nat)} (h : reach xs = none) {path : List Nat} (member : path ∈ xs) :
    net.follow 0 path ≠ some 3 := by
  intro valid
  have miss := (net.cheapestRoute?_eq_none_iff ..).mp h path member 3 valid
  contradiction

private def paths := [[],[0],[1],[2],[3],[1,0],[1,3],[2,3],[2,1,3],[1,0,2,3]]

-- A vehicle collects a load at node one and unloads at node zero.
private def truck (state : Bool × Nat) (a b : Nat) : Bool × Nat :=
  let price := fee a b * (if state.1 then 2 else 1)
  (if b == 1 then true else if b == 0 then false else state.1, state.2 + price)

#guard net.foldRoute? 2 [] (true,7) truck == some (2,true,7)
#guard net.foldRoute? 0 [1,0,1,0] (false,0) truck == some (0,false,22)
#guard net.foldRoute? 0 [1,3] (false,5) truck == some (3,true,8)
#guard net.foldRoute? 0 [2,0] (true,1) truck == none
#guard net.foldRoute? 3 [0,1] (false,0) truck == none

example (start : Nat) (steps : List Nat) :
    (net.foldRoute? start steps (true,4) truck).map Prod.fst = net.follow start steps :=
  net.foldRoute?_fst ..

example (xs ys : List Nat) (h : net.foldRoute? 0 xs (false,0) truck = some (1,true,1)) :
    net.foldRoute? 0 (xs ++ ys) (false,0) truck = net.foldRoute? 1 ys (true,1) truck := by
  rw [net.foldRoute?_append,h]
  rfl

#guard (List.range 4).all fun start =>
  paths.all fun a =>
    paths.all fun b =>
      let steps := a ++ b
      let edges := (start :: steps).zip steps
      let state := edges.foldl (fun s edge => truck s edge.1 edge.2) (false,7)
      net.foldRoute? start steps (false,7) truck ==
        (net.follow start steps).map (fun finish => (finish,state))

#guard net.foldRoute? 0 (List.replicate 25000 [1,0]).flatten (false,0) truck ==
  some (0,false,275000)

private def reference (start goal : Nat) (proposals : List (List Nat)) :=
  let valid := proposals.filter (fun p => net.follow start p == some goal)
  let price := fun (p : List Nat) => (((start :: p).zip p).map (Function.uncurry fee)).sum
  let low := (valid.map price).min?
  (valid.find? (fun p => some (price p) == low)).map (fun p => (p,price p))

#guard (List.range 4).all fun start =>
  (List.range 4).all fun goal =>
    paths.all fun a =>
      paths.all fun b =>
        let options := [a,b]
        net.cheapestRoute? start (· == goal) options fee == reference start goal options

#guard net.routeCost? 0 (List.replicate 25000 [1,0]).flatten fee == some 150000

end GamelibTest.NetworkCost
