import Gamelib.Verification.DesignDiff

open Gamelib.DesignDoc
namespace GamelibTest.DesignDiff

private def node (k : Nat) (uses : List Nat) : Row Nat :=
  {key := k, label := "Entry", content := .asset "A", uses}
private def graph := [node 1 [2],node 2 [1],node 3 [1,2],node 4 [3],node 5 []]
#guard impact graph [2,2] == [(2,0),(1,1),(3,1),(4,2)]
#guard broken [node 1 [0],node 1 []] == [.missing 1 0,.duplicate 1]
#guard issues [checked 1 ⟨"cap",(· ≤ 1)⟩ "s" [0,5]] == [.failed 1 "s" [1]] && issues [checked 1 ⟨"cap",(· ≤ 5)⟩ "s" [0,5]] == []
#guard issues [node 2 [9],checked 1 ⟨"cap",(· ≤ 1)⟩ "s" [5]] == [.missing 2 9,.failed 1 "s" [0]]
#guard (diff graph graph.reverse).toOption == some ⟨[],[]⟩
#guard (diff graph [node 1 [7]]).toOption.isNone
#guard (diff graph [node 2 [],node 3 [2],node 4 [3],node 5 [],node 6 []]).toOption.any
  fun c => c.edits.map (·.key) == [1,2,3,6] && c.affected == [(1,0),(2,0),(3,0),(6,0),(4,1)]
#guard (diff [node 1 []] [{node 1 [] with revision := "new"}]).toOption.any
  fun c => c.affected == [(1,0)]
private def cost (x : Rat) (unit : String) : Row Nat :=
  {key := 1, label := "Cost", content := .parameter x unit}
#guard (Edit.mk 1 (some (cost 5 "gold")) (some (cost 3 "gold"))).delta == some (-2)
#guard (Edit.mk 1 (some (cost 5 "gold")) (some (cost 3 "gems"))).delta == none
#guard (impact ((List.range 10000).map fun k => node (k+1) [k]) [0]).getLast? ==
  some (10000,10000)
private def cap (n : Nat) : Gamelib.Check Nat := ⟨"cap",fun x => x ≤ n⟩
private def blankVersion (n : Nat) :=
  [versionedCheck 1 (cap n) "shop" " \t" toString [0],node 2 [1]]
#guard (diff (blankVersion 1) (blankVersion 2)).toOption.any (·.affected == [(1,0),(2,1)])
#guard {checked 1 (cap 1) "test" [0] with revision := String.singleton (Char.ofNat 0x200b)}.needsReview
private def untracked (n : Nat) := [checked 1 (cap n) "shop" [0,1],node 2 [1]]
#guard (diff (untracked 10) (untracked 5)).toOption.any fun d =>
  d.edits.isEmpty && d.affected == [(1,0),(2,1)]
private def tracked (n : Nat) (xs : List Nat) :=
  [versionedCheck 1 (cap n) "shop" (toString n) toString xs,node 2 [1]]
#guard (diff (tracked 10 [0,1]) (tracked 5 [0,1])).toOption.any fun d =>
  d.edits.map (·.key) == [1] && d.affected == [(1,0),(2,1)]
#guard (diff (tracked 10 [0,1]) (tracked 10 [1,0])).toOption.any fun d =>
  d.edits.map (·.key) == [1]
#guard (diff (tracked 10 [0,1]) (tracked 10 [0,1])).toOption.any (·.affected.isEmpty)
#guard revisionParts ["a:b","c"] != revisionParts ["a","b:c"]
#guard (impact ((List.range 50000).map fun i => node (i+1) [0]) [0]).getLast? ==
  some (50000,1)

#guard impactPaths graph [2,2] ==
  [⟨2,0,[]⟩,⟨1,1,[2]⟩,⟨3,1,[2]⟩,⟨4,2,[3,2]⟩]
#guard (impactPaths graph [2,1]).getLast? == some ⟨4,2,[3,2]⟩
#guard (impactPaths graph [1,2]).getLast? == some ⟨4,2,[3,1]⟩
#guard (diff (untracked 10) (untracked 5)).toOption.any fun d =>
  d.paths (untracked 10) (untracked 5) == [⟨1,0,[]⟩,⟨2,1,[1]⟩]
#guard (impactPaths ((List.range 10000).map fun k => node (k+1) [k]) [0]).getLast?.any
  fun p => p.via.length == 10000 && p.via.head? == some 9999 && p.via.getLast? == some 0

end GamelibTest.DesignDiff
