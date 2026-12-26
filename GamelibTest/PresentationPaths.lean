import Gamelib.Presentation.Assembly.Attachments
import Gamelib.Presentation.Assembly.AuditPlan
import Gamelib.Presentation.Assembly.Paths
import Gamelib.Presentation.Assembly.Quotas
import Gamelib.Presentation.Assembly.Variants

namespace GamelibTest.PresentationPaths
open Gamelib

def node (id : Nat) (children : List (Mount Nat Nat)) : Part Nat Nat Nat :=
  ⟨⟨id, "base", id⟩, children⟩

def dag : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩,⟨2,3⟩], node 2 [⟨1,3⟩], node 3 []]
#guard dag.issues.isEmpty
#guard dag.needs 1 [1,1] (· == 3)
#guard (dag.resolve 1 [3]).isNone

#guard ((dag.lineage 1 [1,1]).map (·.map Asset.id)) == some [1,2,3]
#guard ((dag.lineage 1 [2]).map (·.map Asset.id)) == some [1,3]
#guard ((dag.lineage 1 []).map (·.map Asset.id)) == some [1]
#guard (dag.lineage 1 [1,9]).isNone
#guard (dag.lineage 9 []).isNone
#guard (dag.inspectChain 1 [1,1]).toOption.map (·.map Asset.id) == some [1,2,3]
#guard (dag.index.inspectChain 1 []).toOption.map (·.map Asset.id) == some [1]
#guard dag.inspectChain 9 [] matches .error (.missingPart 9)
#guard dag.index.inspectChain 1 [1,9,8] matches .error (.missingSlot 2 9)
#guard (Assembly.inspectChain [node 1 [⟨2,4⟩]] 1 [2,7]) matches .error (.missingPart 4)
#guard dag.opacityAt (fun _ => 1/2) 1 [1,1] == some (1/8)
#guard dag.opacityAt (fun _ => 1/2) 1 [2] == some (1/4)
#guard dag.opacityAt (fun _ => 0) 1 [1,9] == none
#guard dag.opacityAt (fun part => if part.id == 1 then 0 else 2) 1 [2] == none

-- The shared leaf inherits a different opacity through each parent.
private def checkOpacity (root mid leaf : Rat) :=
  let level := fun p : Asset Nat Nat => if p.id == 1 then root else if p.id == 2 then mid else leaf
  let valid := fun x : Rat => 0 ≤ x && x ≤ 1
  dag.opacityAt level 1 [] == (if valid root then some root else none) &&
  dag.opacityAt level 1 [2] == (if valid root && valid leaf then some (root*leaf) else none) &&
  dag.opacityAt level 1 [1,1] ==
    (if valid root && valid mid && valid leaf then some (root*mid*leaf) else none)

#guard let values : List Rat := [-1/3,0,1/4,1/2,2/3,1,4/3]
  values.all fun x => values.all fun y => values.all (checkOpacity x y)

private def dim (x y z : Rat) (p : Asset Nat Nat) :=
  if p.id == 1 then x else if p.id == 2 then y else z

private def inspect (x y z limit : Rat) :=
  dag.checkOpacity (dim x y z) 1 [1,1] limit

#guard inspect 1 1 1 1 matches .ok 1
#guard inspect 1 1 0 0 matches .ok 0
#guard inspect 0 1 1 1 matches .error (.below 0 1 1 0)
#guard inspect 1 0 0 1 matches .error (.below 1 2 1 0)
#guard inspect 0 1 2 1 matches .error (.invalidFactor 3 2)
#guard inspect 2 3 4 1 matches .error (.invalidFactor 1 2)
#guard dag.checkOpacity (dim 2 0 1) 1 [1,4] 1 matches .error (.missingSlot 2 4)
#guard dag.checkOpacity (dim 1 1 1) 9 [] 0 matches .error (.missingPart 9)
#guard dag.checkOpacity (dim 1 1 1) 9 [] 2 matches .error (.invalidMinimum 2)
#guard (Assembly.checkOpacity [node 1 [⟨2,9⟩]] (dim 1 1 1) 1 [2] 1)
  matches .error (.missingPart 9)

-- Compare each crossing with all three prefix products.
private def crossing (x y z limit : Rat) :=
  let levels := [x,x*y,x*y*z]
  match inspect x y z limit, levels.findIdx? (· < limit) with
  | .ok value, none => value == x*y*z
  | .error (.below depth id prior after), some i =>
    depth == i && id == i+1 && [1,x,x*y][i]? == some prior && levels[i]? == some after
  | _, _ => false

#guard let values : List Rat := [0,1/4,1/3,1/2,2/3,3/4,1]
  values.all fun x => values.all fun y => values.all fun z => values.all (crossing x y z)

def loop : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩], node 2 [⟨1,3⟩], node 3 [⟨1,2⟩]]
#guard loop.issues == [.cycle [2,3,2]]
def invalid : Assembly Nat Nat Nat :=
  [node 1 [⟨0,2⟩,⟨0,3⟩], node 2 [], node 2 []]
#guard invalid.issues == [.duplicate 2, .occupied 1 0, .missing 1 0 3]

#guard dag.attachmentPathsFor [] == []
#guard dag.attachmentPathsFor [2,9,1,3,2] ==
  [(2,[⟨2,[1]⟩]), (9,[]), (1,[⟨1,[1]⟩,⟨1,[1,1]⟩,⟨1,[2]⟩]), (3,[]), (2,[⟨2,[1]⟩])]
#guard invalid.attachmentPathsFor [1,2,1] == [(1,[]),(2,[]),(1,[])]
#guard loop.attachmentPathsFor [1,3] == [(1,[]),(3,[])]

private def collectId (n : Nat) (asset : Asset Nat Nat) := 10*n + asset.id
#guard (dag.foldPath collectId 0 1 [1,1]).toOption == some (123,node 3 [])
#guard (dag.foldPath collectId 0 1 []).toOption == some (1,node 1 [⟨1,2⟩,⟨2,3⟩])
#guard dag.foldPath collectId 0 1 [1,9,8] matches .error (.missingSlot 2 9)
#guard dag.foldPath collectId 0 9 [1] matches .error (.missingPart 9)
#guard (Assembly.foldPath [node 1 [⟨2,4⟩]] collectId 0 1 [2,7])
  matches .error (.missingPart 4)
#guard invalid.foldPath collectId 0 1 [0] matches .ok (12,_)

-- A bounded path can revisit a part. The separate catalog audit rejects cycles.
#guard (loop.foldPath (fun n _ => n+1) 0 1 (List.replicate 100000 1)).toOption.map Prod.fst ==
  some 100001

private def compareWalk (parts : Assembly Nat Nat Nat) (root : Nat) (path : List Nat) :=
  let visits := (List.range (path.length+1)).mapM fun i => parts.resolve root (path.take i)
  let walk := (parts.foldPath collectId 0 root path).toOption
  parts.lineage root path == visits &&
    walk.map Prod.fst == visits.map (fun chain => chain.foldl collectId 0) &&
    walk.map (fun pair => pair.2.asset) == parts.resolve root path

#guard [dag,loop,invalid].all fun parts => (List.range 5).all fun root =>
  (List.range 5).all fun len => (List.range (3^len)).all fun code =>
    compareWalk parts root ((List.range len).map fun i => code / 3^i % 3)

private def shadow : Assembly Nat Nat Nat :=
  [node 1 [⟨2,3⟩,⟨2,4⟩],node 1 [⟨1,4⟩],node 3 [],node 4 []]
#guard shadow.index.child 1 1 == none
#guard shadow.index.child 1 2 == some 3
#guard shadow.index.foldPath collectId 0 1 [1] matches .error (.missingSlot 1 1)
#guard shadow.index.checkOpacity (dim 1 1 0) 1 [2] 1 matches .error (.below 1 3 1 0)

-- Later copies have their own slots. They must neither replace the first
-- child nor supply a missing slot on the first part.
#guard Id.run do
  let parts : Assembly Nat Nat Nat := (List.range 1024).map fun i =>
    node (i % 4) [⟨0,i⟩,⟨0,i+1⟩,⟨i+1,i⟩]
  let index := parts.index
  for i in [:4] do
    if index.child i 0 != some i || index.child i (i+1) != some i then return false
    if (index.child i (i+5)).isSome then return false
  return (index.findPart 4).isNone

private def sameResult {E V : Type} [DecidableEq E] [DecidableEq V] :
    Except E V → Except E V → Bool
  | .error e, .error f => e == f
  | .ok x, .ok y => x == y
  | _, _ => false

#guard [dag,loop,invalid,shadow].all fun parts =>
  let index := parts.index
  let level := dim 1 (1/2) (1/3)
  (List.range 5).all fun root =>
    (List.range 5).all fun len => (List.range (3^len)).all fun code =>
      let path := (List.range len).map fun i => code / 3^i % 3
      index.findPart root == parts.findPart root &&
        index.resolve root path == parts.resolve root path &&
        index.lineage root path == parts.lineage root path &&
        sameResult (index.inspectChain root path) (parts.inspectChain root path) &&
        (index.inspectChain root path).toOption == parts.lineage root path &&
        index.opacityAt level root path == parts.opacityAt level root path &&
        sameResult (index.foldPath collectId 0 root path) (parts.foldPath collectId 0 root path) &&
        sameResult (index.checkOpacity level root path (1/4))
          (parts.checkOpacity level root path (1/4))

private def wide (n : Nat) : Assembly Nat Nat Nat :=
  (List.range n).map (fun i => node i []) ++
    [node n ((List.range n).map fun i => ⟨i,i⟩)]

-- Four edges, each with three possible nodes and one missing target.
-- Vary root order, duplicate slots, repeated IDs and shadowed children.
private def issueSample (n : Nat) : Assembly Nat Nat Nat :=
  let child := fun k => n / 4^k % 4
  let root := node 0 [⟨0,child 0⟩,⟨if n.testBit 8 then 0 else 1,child 1⟩]
  let mid := node 1 [⟨0,child 2⟩]
  let last := node (if n.testBit 9 then 1 else 2) [⟨0,child 3⟩]
  let parts := [root,mid,last] ++ if n.testBit 10 then [node 0 [],node 1 []] else []
  if n.testBit 11 then parts.reverse else parts

#guard (List.range 4096).all fun n =>
  let parts := issueSample n
  parts.prepareAudit.errors == parts.issues

-- A long prefix must not appear in the reported cycle.
private def chainTo (n : Nat) (tail : List (Mount Nat Nat)) : Assembly Nat Nat Nat :=
  (List.range n).map (fun i => node i [⟨0,i+1⟩]) ++ [node n tail]

#guard (chainTo 10000 []).prepareAudit.errors.isEmpty
#guard (chainTo 10000 [⟨0,9998⟩]).prepareAudit.errors == [.cycle [9998,9999,10000,9998]]

-- Finish the deep branch before visiting the root's second slot.
#guard let root := node 10001 [⟨0,0⟩,⟨1,10001⟩]
  let parts : Assembly Nat Nat Nat := root :: chainTo 10000 []
  parts.prepareAudit.errors == [.cycle [10001,10001]]

-- The second branch reuses a completed descendant before closing a cycle at the root.
#guard let branch : Assembly Nat Nat Nat :=
    [node 0 [⟨0,1⟩,⟨1,2⟩],node 1 [⟨0,3⟩],node 2 [⟨0,3⟩,⟨1,0⟩],node 3 []]
  branch.prepareAudit.errors == [.cycle [0,2,0]]

#guard (wide 10000).prepareAudit.errors.isEmpty

#guard let index := (wide 10000).index
  (List.range 10000).all fun i =>
    let preview := index.mapContent fun key v => if key == i then v+1 else v
    (index.resolve 10000 [i]).map Asset.id == some i &&
      (preview.resolve 10000 [i]).map Asset.content == some (i+1)

end GamelibTest.PresentationPaths

namespace GamelibTest.PresentationRequirements
open GamelibTest.PresentationPaths (node dag loop invalid)
open Gamelib

private def same (n : Nat) (asset : Asset Nat Nat) := asset.content == n

private def uniform (variant slot : Nat) : MountSpec Nat Nat Nat :=
  if slot == 0 then ⟨1,[],[1],none⟩ else ⟨1,[slot],[variant],none⟩

#guard dag.matchVariants same [2,3] uniform [0,1,2] == .conflict [1,2]
#guard dag.matchVariants same [2,3,2] uniform [1] == .matches [2,2]
#guard dag.matchVariants same [3,2] uniform [] == .matches [3,2]
#guard dag.matchVariants same [] uniform [] == .noVariants
#guard dag.matchVariants same [2,3] uniform [9] == .conflict [9]
#guard invalid.matchVariants same [] uniform [] == .invalid invalid.issues

-- Each bit selects one allowed (variant, requirement) pair.
private def variantCheck (mask : Nat) :=
  let ids := [0,1,2]
  let allowed := fun v a => mask.testBit (3*v+a)
  let spec := fun v a => MountSpec.mk 1 ([] : List Nat) [if allowed v a then 1 else 0] none
  let viable := fun (items : List Nat) => ids.filter fun v => items.all (allowed v)
  match dag.matchVariants same ids spec ids with
  | .matches vs => !vs.isEmpty && vs == viable ids
  | .conflict core => (viable core).isEmpty && !core.isEmpty &&
      core.all fun a => !(viable (core.erase a)).isEmpty
  | _ => false

example : (List.range 512).all variantCheck = true := by native_decide

private def prefer := dag.preferVariants same [2,3] uniform
#guard prefer [0] [1,2] (fun _ a => a) ==
  .matches [⟨3,[(1,[.atPath 1 [1] (.rejected 2 3)])],1⟩]
#guard prefer [1,2] [] (fun _ _ => 0) == .conflict [1,2]
#guard prefer [1] [2,2] (fun _ _ => 3) ==
  .matches [⟨2,List.replicate 2 (2,[.atPath 1 [2] (.rejected 3 2)]),6⟩]
#guard invalid.preferVariants same [2] uniform [] [] (fun _ _ => 0) == .invalid invalid.issues
#guard dag.preferVariants same [] uniform [] [] (fun _ _ => 0) == .noVariants
#guard dag.preferVariants same [3] (fun v a => {uniform v a with rules := [4,5]})
    [] [1] (fun _ _ => 7) ==
  .matches [⟨3,[(1,[.atPath 1 [1] (.rejected 2 4),.atPath 1 [1] (.rejected 2 5)])],7⟩]

private def checkPrices (mask requiredMask : Nat) :=
  let ids := [0,1,2]
  let allowed := fun v a => mask.testBit (3*v+a)
  let spec := fun v a => MountSpec.mk 1 ([] : List Nat) [if allowed v a then 1 else 0] none
  let hard := ids.filter requiredMask.testBit
  let prefs := ids.filter fun a => !requiredMask.testBit a
  let eligible := ids.filter fun v => hard.all (allowed v)
  let price := fun v a : Nat => (v+2*a)%4
  let misses := fun v => prefs.filter fun a => !allowed v a
  let cost := fun v => ((misses v).map (price v)).sum
  let best := eligible.filter fun v => eligible.all fun u => cost v ≤ cost u
  match dag.preferVariants same ids spec hard prefs price with
  | .matches rows => rows.map Assembly.VariantReport.variant == best && rows.all fun r =>
      r.cost == cost r.variant && r.misses.map Prod.fst == misses r.variant
  | .conflict _ => eligible.isEmpty
  | _ => false

example : ((List.range 512).all fun mask => (List.range 8).all (checkPrices mask)) = true :=
  by native_decide

private def mounts : List (MountPath Nat Nat) :=
  [⟨1,[1,1]⟩,⟨1,[2]⟩,⟨1,[1,1]⟩,⟨1,[9]⟩]
private def single : MountQuota Nat Nat Nat :=
  { paths := mounts, rules := [3], count := ⟨1,1,by decide⟩ }

private def shared := {single with unit := MountUnit.asset}

#guard dag.mountCount same single == 2
#guard dag.mountCount same shared == 1
#guard dag.auditQuotas same [shared,single] ==
  [.count 1 2 [(⟨1,[1,1]⟩,3),(⟨1,[2]⟩,3)]]
#guard dag.auditQuotas same [{single with paths := [], count := ⟨0,0,by decide⟩}] == []
#guard dag.auditQuotas same [{single with paths := [⟨1,[9]⟩]}, {single with paths := []}] ==
  [.count 0 0 [],.count 1 0 []]
#guard dag.auditQuotas same [{single with paths := [⟨1,[]⟩], rules := []}] == []
#guard loop.auditQuotas same [single] == [.invalid (.cycle [2,3,2])]
#guard invalid.auditQuotas same [] ==
  [.invalid (.duplicate 2),.invalid (.occupied 1 0),.invalid (.missing 1 0 3)]

-- Each asset satisfies one rule. Neither satisfies both.
#guard dag.auditQuotas same [{single with paths := [⟨1,[1]⟩,⟨1,[2]⟩], rules := [2,3]}] ==
  [.count 0 0 []]

-- Count the shared ID once, retain both paths, and explain the missing slot.
#guard (dag.explainQuota same shared).toOption == some
  ⟨1,0,0,[(⟨1,[1,1]⟩,3),(⟨1,[2]⟩,3)],[.atPath 1 [9] (.missingSlot 1 9)]⟩
#guard (dag.explainQuota same single).toOption.any fun r =>
  r.actual == 2 && r.shortage == 0 && r.excess == 1
#guard (dag.explainQuota same {single with
    paths := [⟨1,[1]⟩,⟨1,[1]⟩,⟨1,[1,9]⟩,⟨8,[]⟩]
    rules := [1,3]
    count := ⟨2,3,by decide⟩}).toOption == some
  ⟨0,2,0,[],[.atPath 1 [1] (.rejected 2 1),.atPath 1 [1] (.rejected 2 3),
    .atPath 1 [1,9] (.missingSlot 2 9),.atPath 8 [] (.missingPart 8)]⟩
#guard match invalid.explainQuota same single with
  | .error errors => errors == invalid.issues
  | _ => false
#guard match loop.explainQuota same shared with
  | .error errors => errors == [.cycle [2,3,2]]
  | _ => false

#guard loop.auditQuotasBy same (fun _ => 0) [single] == [.invalid (.cycle [2,3,2])]
#guard match invalid.explainQuotaBy same (fun _ => 0) single with
  | .error errors => errors == invalid.issues
  | .ok _ => false

-- Each slot is empty or refers to one of three shared assets.
private def compareCounts (code mask : Nat) :=
  let slots := [0,1,2]
  let choice := fun (slot : Nat) => code / 4^slot % 4
  let children := (slots.filter (fun slot => choice slot != 0)).map fun slot =>
    Mount.mk slot (choice slot)
  let parts : Assembly Nat Nat Nat := [node 0 children,node 1 [],node 2 [],node 3 []]
  let matchesId := fun (id : Nat) => id != 0 && mask.testBit (id-1)
  let accept := fun (_ : Nat) (a : Asset Nat Nat) => matchesId a.id
  let paths := slots.map fun slot => MountPath.mk 0 [slot]
  let q := {single with paths := paths ++ paths}
  let positions := slots.countP fun slot => matchesId (choice slot)
  let ids := [1,2,3].countP fun id => matchesId id && slots.any (fun slot => choice slot == id)
  let reasons : List (MountIssue Nat Nat Nat) := slots.filterMap fun slot =>
    let id := choice slot
    if id == 0 then some (.atPath 0 [slot] (.missingSlot 0 slot))
    else if matchesId id then none else some (.atPath 0 [slot] (.rejected id 3))
  let correct := fun (unit : MountUnit) (n : Nat) =>
    (parts.explainQuota accept {q with unit}).toOption.any fun r =>
      r.actual == n && r.shortage == 1-n && r.excess == n-1 && r.misses == reasons &&
      r.hits.length == positions
  let family := fun (i : Nat) => i % 2
  let families := [0,1].countP fun k => slots.any fun slot =>
    matchesId (choice slot) && family (choice slot) == k
  let byFamily := fun (unit : MountUnit) (n : Nat) =>
    let spec := {q with unit}
    let hits := parts.matchingMounts accept spec
    parts.auditQuotasBy accept family [spec] == (if n == 1 then [] else [.count 0 n hits]) &&
    (parts.explainQuotaBy accept family spec).toOption.any fun r =>
      r.actual == n && r.shortage == 1-n && r.excess == n-1 &&
      r.hits == hits && r.misses == reasons
  byFamily .path positions && byFamily .asset families &&
    correct .path positions && correct .asset ids &&
    parts.mountCountBy accept (fun _ => 0) q == positions &&
    parts.mountCountBy accept (fun _ => 0) {q with unit := .asset} == min 1 positions &&
    parts.mountCountBy accept id {q with unit := .asset} == ids &&
    parts.mountCount accept q == positions &&
    parts.mountCount accept {q with unit := .asset} == ids &&
    (parts.auditQuotas accept [q]).isEmpty == (positions == 1)

#guard (List.range 64).all fun code => (List.range 8).all (compareCounts code)

private def group : MountGroup Nat Nat Nat :=
  ⟨{single with paths := [⟨1,[1]⟩,⟨1,[2]⟩],rules := [2]},
   [⟨[],[2],some [1]⟩,⟨[1],[3],some []⟩]⟩

#guard dag.auditGroups same [group] == []
#guard dag.auditGroups same [{group with each := []}] == []
#guard loop.auditGroups same [group] == [.invalid (.cycle [2,3,2])]
#guard invalid.auditGroups same [] == invalid.issues.map MountGroupIssue.invalid
#guard dag.auditGroups same [group,{group with quota := shared}] ==
  [.detail 1 ⟨1,[1,1]⟩ 3 [] (.rejected 3 2),.detail 1 ⟨1,[1,1]⟩ 3 [1] (.missingSlot 3 1),
   .detail 1 ⟨1,[2]⟩ 3 [] (.rejected 3 2),.detail 1 ⟨1,[2]⟩ 3 [1] (.missingSlot 3 1)]
#guard dag.auditGroups same [{group with quota := single,each := [⟨[1],[],none⟩]}] ==
  [.count 0 2 [(⟨1,[1,1]⟩,3),(⟨1,[2]⟩,3)],
   .detail 0 ⟨1,[1,1]⟩ 3 [1] (.missingSlot 3 1),.detail 0 ⟨1,[2]⟩ 3 [1] (.missingSlot 3 1)]
#guard dag.auditGroups same [{group with each := [⟨[],[],some []⟩]}] ==
  [.detail 0 ⟨1,[1]⟩ 2 [] (.unexpected 2 1 3)]
#guard dag.auditGroups same [{group with quota := {single with rules := [9]}}] == [.count 0 0 []]

-- Compare relative checks with full paths over every assignment to three slots.
private def compareDetails (code mask : Nat) :=
  let slots := [0,1,2]
  let choice := fun (s : Nat) => code / 4^s % 4
  let children := (slots.filter fun s => choice s != 0).map fun s => Mount.mk s (choice s)
  let parts : Assembly Nat Nat Nat :=
    [node 0 children,node 1 [⟨0,4⟩],node 2 [⟨0,5⟩],node 3 [],node 4 [],node 5 []]
  let accept := fun (rule : Nat) (a : Asset Nat Nat) =>
    if rule == 0 then mask.testBit (a.id-1) else a.id == rule
  let paths := slots.map fun s => MountPath.mk 0 [s]
  let quota := {single with paths := paths ++ paths, rules := [0], count := ⟨0,3,by decide⟩}
  let specs : List (MountSpec Nat Nat Nat) :=
    (slots.filter fun s => choice s != 0 && mask.testBit (choice s-1)).map
      fun s => ⟨0,[s,0],[4],some []⟩
  let errors := parts.auditGroups accept [⟨quota,[⟨[0],[4],some []⟩]⟩]
  (errors.map fun e => match e with
    | .detail _ a _ path failure => MountIssue.atPath a.root (a.path ++ path) failure
    | _ => .invalid (.duplicate 0)) == parts.audit accept specs

#guard (List.range 64).all fun code => (List.range 8).all (compareDetails code)

end GamelibTest.PresentationRequirements
