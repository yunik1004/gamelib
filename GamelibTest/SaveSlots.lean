import Gamelib.Verification.Save.Index

namespace GamelibTest.SaveSlots
open Gamelib

private def empty : SaveSlots String Nat := {}
private def alice := empty.write "alice" 1 .persisted
private def bob := alice.write "bob" 2 .sessionOnly
private def mixed := bob.writes [("alice",3,.sessionOnly),("bob",4,.failed),
  ("alice",5,.failed),("guest",6,.persisted)]

-- Consuming Alice's temporary record also removes the hidden durable record.
#guard (mixed.get "alice").consume == (some 3, {})
#guard (mixed.get "alice").consume.2.restart.read == none
#guard (mixed.restart.get "alice").consume == (some 1, {})
#guard (bob.get "bob").consume == (some 2, {})
#guard (bob.get "bob").restart.consume == (none, {})
#guard ((alice.get "alice").write 9 .failed).consume == (some 1, {})
#guard (empty.get "none").consume == (none, {})
#guard (mixed.get "guest").consume.2.consume.1 == none
#guard ((mixed.get "guest").consume.2.write 7 .persisted).restart.consume == (some 7, {})

#guard mixed.latest? [] id == none
#guard mixed.latest? ["missing"] id == none
#guard mixed.latest? ["missing", "bob", "alice"] id == some ("alice", 3)
#guard mixed.restart.latest? ["bob", "alice"] id == some ("alice", 1)
#guard mixed.latest? ["bob", "alice"] (fun n => n / 2) == some ("bob", 2)
#guard mixed.latest? ["alice", "bob"] (fun n => n / 2) == some ("alice", 3)
private def older := mixed.write "guest" 1 .sessionOnly
#guard older.latest? ["guest", "bob"] id == some ("bob", 2)
#guard older.restart.latest? ["guest", "bob"] id == some ("guest", 6)
#guard (older.write "bob" 9 .failed).latest? ["guest", "bob"] id == some ("bob", 2)

-- Alice's temporary record hides a valid durable copy until restart.
private def usable (n : Nat) := n < 3 && n > 0

#guard mixed.latestValid? [] usable id == none
#guard mixed.latestValid? ["alice", "missing", "guest"] usable id == none
#guard mixed.latestValid? ["guest", "bob", "alice"] usable id == some ("bob", 2)
#guard mixed.restart.latestValid? ["guest", "bob", "alice"] usable id == some ("alice", 1)
#guard mixed.latestValid? ["guest", "bob", "alice"] (· < 5) (· / 2) == some ("bob", 2)
#guard mixed.latestValid? ["guest", "alice", "bob"] (· < 5) (· / 2) == some ("alice", 3)
#guard mixed.latestValid? ["alice", "alice"] (· == 3) (fun _ => 0) == some ("alice", 3)
#guard (older.write "guest" 9 .failed).latestValid? ["guest"] usable id == some ("guest", 1)

example : ∀ k ∈ ["guest", "bob", "alice"], ∀ n, (mixed.get k).read = some n →
    usable n → n ≤ 2 :=
  (mixed.latestValid?_spec (keys := ["guest", "bob", "alice"])
    (valid := usable) (timestamp := id) (key := "bob") (data := 2) (by decide)).2.2.2

example : ∀ n, (mixed.get "alice").read = some n → usable n = false :=
  (mixed.latestValid?_eq_none_iff ["alice"] usable id).mp (by decide) "alice" (by simp)

-- Compare the scan with a stable sort for every three-slot assignment.
private def checkRecovery (a b c : Option Nat) : Bool :=
  let slots : SaveSlots Nat Nat := ⟨fun k => { durable := [a,b,c][k]?.join }⟩
  let keys := [2,1,0]
  let expected := ([c,b,a].zip keys).filterMap fun (record,key) =>
    record.bind fun n => if n < 3 then some (key,n) else none
  slots.latestValid? keys (· < 3) (· / 2) ==
    (expected.mergeSort fun x y => decide (x.2 / 2 ≥ y.2 / 2)).head?

#guard let choices := [none,some 0,some 1,some 2,some 3]
       choices.all fun a => choices.all fun b => choices.all (checkRecovery a b)

#guard (empty.get "alice").read == none
#guard (bob.get "alice") == (alice.get "alice")
#guard (mixed.get "alice").read == some 3
#guard (mixed.get "bob").read == some 2
#guard (mixed.get "guest").read == some 6
#guard (mixed.get "other").read == none
#guard (mixed.restart.get "alice").read == some 1
#guard (mixed.restart.get "bob").read == none
#guard (mixed.restart.get "guest").read == some 6
#guard ((mixed.write "alice" 7 .persisted).get "bob") == mixed.get "bob"
#guard ((mixed.restart.write "bob" 8 .sessionOnly).restart.get "bob").read == none

private abbrev Entry := Nat × Nat × SaveSlot.Outcome

private def histories : Nat → List (List Entry)
  | 0 => [[]]
  | n+1 =>
    let tails := histories n
    let outcomes : List SaveSlot.Outcome := [.persisted,.sessionOnly,.failed]
    [0,1].flatMap fun key => [7,8].flatMap fun data =>
      outcomes.flatMap fun result => tails.map ((key,data,result) :: ·)

-- Key 2 has existing data but receives no writes.
private def prior : SaveSlots Nat Nat :=
  ⟨fun key => ⟨some key,some (key+3)⟩⟩

-- Find the last successful write and the last durable write independently.
private def reference (xs : List Entry) (key : Nat) : SaveSlot Nat :=
  let rows := xs.reverse.filter fun (k,_,_) => k == key
  let durable := rows.findSome? fun
    | (_,data,.persisted) => some data
    | _ => none
  let temporary := match rows.find? (fun (_,_,result) => result != .failed) with
    | none => some (key+3)
    | some (_,data,.sessionOnly) => some data
    | _ => none
  ⟨durable.or (some key),temporary⟩

private def compare (xs : List Entry) :=
  let batch := prior.writes xs
  let single := xs.foldl (fun slots (k,d,r) => slots.write k d r) prior
  let indexed := prior.index.writes xs
  let live := xs.foldl (fun idx (k,d,r) => idx.write k d r) prior.index
  let restarted := indexed.restart
  [0,1,2].all fun key =>
    let want := reference xs key
    let saved : SaveSlot Nat := {durable := want.durable}
    batch.get key == want && single.get key == want &&
      indexed.get key == want && live.toSlots.get key == want &&
      batch.restart.get key == saved && restarted.get key == saved

#guard ((List.range 5).flatMap histories).all compare

#guard SaveSlots.forKey 1 ([(1,7,.persisted),(0,8,.sessionOnly),(1,7,.persisted),
  (1,8,.failed)] : List Entry) == [(7,.persisted),(7,.persisted),(8,.failed)]

private def large := prior.writes ((List.range 100000).map fun i =>
  (i % 2,i,if i < 50000 then .persisted else .sessionOnly))

#guard large.get 0 == ⟨some 49998,some 99998⟩
#guard large.restart.get 1 == ⟨some 49999,none⟩
#guard large.get 2 == prior.get 2

private structure Key where
  id : Nat
  deriving DecidableEq

private instance : Hashable Key := ⟨fun _ => 0⟩

private def collisions : Bool :=
  let base : SaveSlots Key Nat := ⟨fun key => prior.get key.id⟩
  let live := base.index.writes [(⟨0⟩,10,.persisted), (⟨1⟩,20,.sessionOnly),
    (⟨0⟩,11,.sessionOnly), (⟨1⟩,21,.failed)]
  let next := (live.restart.write ⟨1⟩ 22 .persisted).write ⟨0⟩ 12 .sessionOnly
  let final := next.restart.restart.toSlots
  live.get ⟨0⟩ == ⟨some 10,some 11⟩ && live.get ⟨1⟩ == ⟨some 1,some 20⟩ &&
    live.get ⟨2⟩ == prior.get 2 && next.get ⟨2⟩ == ⟨some 2,none⟩ &&
    next.get ⟨0⟩ == ⟨some 10,some 12⟩ &&
    final.get ⟨0⟩ == ⟨some 10,none⟩ && final.get ⟨1⟩ == ⟨some 22,none⟩ &&
    final.get ⟨2⟩ == ⟨some 2,none⟩

#guard collisions

private def stream : Bool :=
  let start := prior.index.write 1 42 .persisted
  let live := (List.range 100000).foldl (fun idx i =>
    idx.write 0 i (if i < 50000 then .persisted else .sessionOnly)) start
  let final := (live.write 0 100000 .failed).toSlots
  final.get 0 == ⟨some 49999,some 99999⟩ && final.get 1 == ⟨some 42,none⟩ &&
    final.get 2 == prior.get 2 && live.restart.get 0 == ⟨some 49999,none⟩

#guard stream

end GamelibTest.SaveSlots
