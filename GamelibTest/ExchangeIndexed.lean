import Gamelib.Simulation.Exchange.Sequence

namespace GamelibTest.ExchangeIndexed
open Gamelib

private inductive Key where
  | ore | fuel | spare
  deriving DecidableEq

private instance : Hashable Key := ⟨fun _ => 0⟩

private def stock (ore fuel : Nat) : Stock Key
  | .ore => ore
  | .fuel => fuel
  | .spare => 17

private def snapshot (s : Stock Key) := (s .ore,s .fuel,s .spare)

private def refund : Exchange Key :=
  ⟨[(.ore,1),(.fuel,0),(.ore,2)],[(.ore,2),(.fuel,1),(.ore,3)]⟩

-- A cached zero overrides the opening stock. Unchanged keys keep their values.
private def saved : Exchange.Balances Key :=
  (({} : Exchange.Balances Key).insert .ore 3).insert .fuel 0

#guard snapshot (Exchange.readStock (stock 1 8) saved) == (3,0,17)
#guard (refund.settleInto (stock 1 8) saved).any fun next =>
  snapshot (Exchange.readStock (stock 1 8) next) == (5,1,17)
#guard (refund.settleInto (stock 1 8) (saved.insert .spare 42)).any fun next =>
  snapshot (Exchange.readStock (stock 1 8) next) == (5,1,42)
#guard (refund.settleInto (stock 9 8) (saved.insert .ore 2)).isNone
#guard (refund.settle (stock 2 8)).isNone
#guard (refund.settle (stock 3 8)).map snapshot == some (5,9,17)
#guard (Exchange.runChecked (stock 1 2) []).toOption.map snapshot == some (1,2,17)

example (s : Stock Key) (es : List (Exchange Key)) (i : Nat)
    (failed : Exchange.runChecked s es = .error i) :
    i < es.length ∧ (Exchange.run s (es.take i)).isSome ∧
      Exchange.run s (es.take (i+1)) = none := by
  exact Exchange.runChecked_error failed

-- Only failures in the second batch need an offset.
private def splitRun (s : Stock Key) (xs ys : List (Exchange Key)) :=
  (Exchange.runChecked s xs).bind fun next =>
    (Exchange.runChecked next ys).mapError (xs.length + ·)

example (s : Stock Key) (xs ys : List (Exchange Key)) :
    Exchange.runChecked s (xs ++ ys) = splitRun s xs ys :=
  Exchange.runChecked_append s xs ys

private def burn : Exchange Key := ⟨[(.fuel,1)],[]⟩

#guard splitRun (stock 3 1) [burn,burn] [refund] matches .error 1
#guard splitRun (stock 3 2) [burn,burn] [burn,refund] matches .error 2
#guard splitRun (stock 3 1) [] [burn,burn] matches .error 1
#guard (splitRun (stock 3 0) [refund] [burn]).toOption.map snapshot == some (5,0,17)

private def choices : List (Exchange Key) :=
  [⟨[],[]⟩,⟨[(.ore,0)],[(.fuel,0)]⟩,refund,⟨[],[(.ore,2),(.ore,1)]⟩,
   ⟨[(.fuel,1)],[]⟩,⟨[(.ore,1)],[(.fuel,1)]⟩,⟨[(.fuel,2)],[(.ore,1)]⟩,
   ⟨[(.ore,1),(.fuel,1),(.ore,1)],[(.fuel,1)]⟩]

-- Settle one exchange at a time and count the paid ones.
private def matchesRun (s : Stock Key) (es : List (Exchange Key)) : Bool :=
  match Exchange.runChecked s es, Exchange.run s es with
  | .error i, none => i < es.length && (Exchange.run s (es.take i)).isSome &&
      (Exchange.run s (es.take (i+1))).isNone
  | .ok a, some b => snapshot a == snapshot b
  | _, _ => false

private def viaTable (e : Exchange Key) (s : Stock Key) :=
  (e.settleInto s ∅).map (Exchange.readStock s)

-- All three keys collide. Compare every closing balance or the first unpaid index.
#guard (List.range 4).all fun ore => (List.range 3).all fun fuel =>
  let s := stock ore fuel
  choices.all fun a =>
    (viaTable a s).map snapshot == (a.settle s).map snapshot &&
      choices.all fun b => choices.all fun c => matchesRun s [a,b,c]

private def distinct (n : Nat) : Bool :=
  let keys := List.range n
  let trade : Exchange Nat :=
    ⟨keys.map (fun k => (k,k+1)), keys.reverse.map (fun k => (k,k+2))⟩
  let base := fun k => k+1
  ((trade.settleInto base ∅).map (Exchange.readStock base)).any fun s =>
    s n == n+1 && keys.all (fun k => s k == k+2)

#guard distinct 30000

#guard
  let bulk : Exchange Nat := ⟨List.replicate 50000 (0,2),List.replicate 50000 (0,1)⟩
  (bulk.settleInto (fun _ => 99999) ∅).isNone &&
    ((bulk.settleInto (fun _ => 100000) ∅).map (Exchange.readStock fun _ => 100000)).any fun s => s 0 == 50000 && s 1 == 100000

-- Spend each key once, then try to spend the first key again.
private def drain (n : Nat) : Bool :=
  let steps : List (Exchange Nat) := (List.range n).map fun k => ⟨[(k,1)],[]⟩
  let opening : Stock Nat := fun _ => 1
  match Exchange.runChecked opening steps,
      Exchange.runChecked opening (steps ++ [⟨[(0,1)],[]⟩]) with
  | .ok s, .error i => i == n && s n == 1 && (List.range n).all (fun k => s k == 0)
  | _, _ => false

#guard drain 30000

#guard
  let step : Exchange Key := ⟨[(.ore,2)],[(.ore,1)]⟩
  (Exchange.runChecked (stock 100001 2) (List.replicate 100000 step)).toOption.map snapshot ==
    some (1,2,17)

/-! Two owners who trade follow the same rules -/

private inductive Good where
  | gem | coin
  deriving DecidableEq,Hashable

/-- The stock of both owners after a trade: the one side gives gems and the other one coins. `one` names the side that gives the gems, and `early` settles its part first. -/
private def swap (one early : Bool) (gems coins : Nat) : Option (List Nat) :=
  let l := [Exchange.transfer one (!one) Good.gem gems,Exchange.transfer (!one) one Good.coin coins]
  let stock : Stock (Bool × Good) := fun (s,g) => match g with | .gem => if s = one then 3 else 0 | .coin => if s = one then 1 else 4
  (Exchange.runChecked stock (if early then l else l.reverse)).toOption.map fun s => [s (one,.gem),s (one,.coin),s (!one,.gem),s (!one,.coin)]
-- The result depends neither on the name of an owner nor on the order of the two parts, also if one of them cannot pay.
#guard (List.range 6).all fun gems => (List.range 6).all fun coins => let x := swap true true gems coins
  [swap true false gems coins,swap false true gems coins,swap false false gems coins].all (· == x) && x == if gems ≤ 3 && coins ≤ 4 then some [3-gems,1+coins,gems,4-coins] else none

end GamelibTest.ExchangeIndexed
