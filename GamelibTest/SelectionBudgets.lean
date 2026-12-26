import Gamelib.Presentation.Selection.Budgets
import Gamelib.Verification.Assignment.Shared

namespace SelectionBudgetsTest
open Gamelib

abbrev Piece := Visual Nat Unit Bool

def catalog : List (Asset Nat Piece) :=
  [⟨0,"",⟨0,(),false⟩⟩,⟨1,"",⟨0,(),true⟩⟩,⟨2,"",⟨1,(),true⟩⟩]

def root : Asset Nat Piece := ⟨3,"root",⟨5,(),false⟩⟩

def shared : AssetPlan Nat Nat Piece := ⟨catalog,fun _ _ => true,fun _ _ _ _ => true⟩

private def allSlots := [0,1,2]

def tinted (n : Nat) : Assignment.CountRule (Nat × Asset Nat Piece) :=
  ⟨fun b => b.2.content.color,⟨n,n,Nat.le_refl n⟩⟩

-- A cap may rule out a branch before any incumbent solution exists.
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) (List.replicate 64 [2,3]) []
  [⟨.additive id,127⟩] (.ofScore List.length)).isNone
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) [[2,3]] []
  [⟨.additive id,2⟩] (.ofScore List.length)) == some ([2],1)
#guard (Assignment.minimizeWithin (fun _ _ : Nat => true) [[2,3]] []
  [⟨.ofScore List.length,0⟩] (.additive id)).isNone
#guard (shared.minimizeWithin root [0,0] [] [] (.ofScore List.length)).isNone

private def cap (label : Nat) : Assignment.Limit (Nat × Asset Nat Piece) :=
  ⟨.additive (fun b => if b.2.id == label / 2 then 1 else 0),label % 2⟩

#guard shared.diagnoseLimits root [0,0] [] cap [] matches .duplicateSlots
#guard ({shared with catalog := catalog ++ catalog}).diagnoseLimits root [0,0] [] cap []
  matches .duplicateIds
#guard shared.diagnoseLimits root allSlots [tinted 4] cap [0] matches .impossible
#guard shared.diagnoseLimits root allSlots [] cap [0] (fun _ => false) matches .impossible
#guard shared.diagnoseLimits root allSlots [] cap [0,2,4,4] matches .conflict [0,2,4]
#guard shared.diagnoseLimits root [] [] cap [0,2,4] matches .assembled _

-- The six labels cap each ID at zero or one occurrence. Keep a fixed
-- count and final check while comparing every subset against all triples.
private def verifyLimits (mask n : Nat) :=
  let labels := (List.range 6).filter mask.testBit
  let triples := allSlots.flatMap fun a => allSlots.flatMap fun b =>
    allSlots.map fun c => [a,b,c]
  let valid := fun (ids rs : List Nat) =>
    ids.length == 3 && ids[0]? != some 2 && ids.countP (· != 0) == n &&
      rs.all fun r => ids.count (r/2) ≤ r%2
  let possible := fun rs => triples.any fun ids => valid ids rs
  match shared.diagnoseLimits root allSlots [tinted n] cap labels
      (fun parts => (parts.resolve root.id [0]).any (·.id != 2)) with
  | .assembled parts =>
    valid (allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id) labels
  | .impossible => !possible []
  | .conflict core =>
    !core.isEmpty && decide (core.Sublist labels) && !possible labels && !possible core &&
      (List.range core.length).all fun i => possible (core.eraseIdx i)
  | _ => false

example : ((List.range 64).all fun mask => (List.range 5).all (verifyLimits mask)) = true := by
  native_decide

#guard (shared.repairLimitsWith root [0,0] [] cap (.linear ·) [] []).isNone
#guard (shared.repairLimitsWith root allSlots [] cap (.linear ·) [0,2,4] []).isNone
#guard (shared.repairLimitsWith root allSlots [] cap (.linear ·) [] [] (fun _ => false)).isNone
#guard (shared.repairLimitsWith root allSlots [tinted 0] cap (.linear ·) [] [1,0,1]).any
  fun (_,changes,total) => changes == [(1,2),(0,3),(1,2)] && total == 4

-- Assign each of six limits to the fixed, flexible or omitted group.
private def verifyIncreases (code : Nat) :=
  let group := fun n => (List.range 6).filter fun r => code / 3^r % 3 == n
  let fixed := group 1
  let flexible := group 2
  let price := fun r : Nat => r % 4
  let triples := allSlots.flatMap fun a => allSlots.flatMap fun b =>
    allSlots.map fun c => [a,b,c]
  let valid := fun (ids : List Nat) =>
    ids.length == 3 && ids.count 0 == 1 && ids[0]? != some 2 &&
      fixed.all fun r => ids.count (r/2) ≤ r%2
  let changes := fun (ids : List Nat) =>
    (flexible.map fun r => (r,ids.count (r/2) - r%2)).filter fun x => x.2 > 0
  let score := fun ids => ((changes ids).map fun x => price x.1 * x.2).sum
  let options := triples.filter valid
  let charge := fun r : Nat =>
    if r % 2 == 0 then (Charge.fixed 1).add (.blocks 2 3)
    else Charge.tiered [(1,0)] 5
  let bill := fun ids => ((changes ids).map fun (r,n) =>
    if r % 2 == 0 then (if n ≤ 2 then 4 else 7) else (n-1)*5).sum
  let adjusted := match shared.repairLimitsWith root allSlots [tinted 2] cap charge fixed flexible
      (fun parts => (parts.resolve root.id [0]).any (·.id != 2)) with
    | none => options.isEmpty
    | some (parts,report,total) =>
      let ids := allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id
      valid ids && changes ids == report && bill ids == total &&
        options.all fun other => total ≤ bill other
  adjusted && match shared.repairLimitsWith root allSlots [tinted 2] cap (.linear <| price ·) fixed flexible
      (fun parts => (parts.resolve root.id [0]).any (·.id != 2)) with
  | none => options.isEmpty
  | some (parts,report,total) =>
    let ids := allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id
    valid ids && changes ids == report && score ids == total &&
      options.all fun other => total ≤ score other

example : (List.range 729).all verifyIncreases = true := by native_decide

end SelectionBudgetsTest

namespace SelectionOptimizationTest
open SelectionBudgetsTest (Piece catalog root shared tinted)
open Gamelib

private def allSlots := [0,1,2]

#guard (shared.minimizeWithin root [] [] [] (.counts [⟨tinted 5,7,1⟩])).map Prod.snd == some 35
#guard (shared.minimizeWithin root allSlots [tinted 3] [] (.counts [⟨tinted 1,7,2⟩])).map Prod.snd == some 4
#guard (shared.minimizeWithin root [0,0] [] [] (.counts [])).isNone
#guard ({shared with catalog := catalog ++ catalog}.minimizeWithin root [] [] [] (.counts [])).isNone
#guard (shared.minimizeWithin root [] [tinted 1] [] (.counts [])).isNone
#guard (shared.minimizeWithin root [] [] [] (.counts []) (fun _ => false)).isNone

-- Each row forces a hit. The first solution reaches the lower bound of 128.
#guard (Assignment.minimizeWith (fun _ _ : Nat => true) (List.replicate 64 [1,2]) []
  (.counts [⟨⟨(· > 0),⟨0,0,by decide⟩⟩,0,2⟩])).map Prod.snd == some 128

private def verifyBalance (mask n : Nat) :=
  let eligible := fun (slot i : Nat) => mask.testBit (3*slot+i)
  let p : AssetPlan Nat Nat Piece :=
    ⟨catalog,fun s a => eligible s a.id,
      fun s t a b => s != 2 || t != 0 || a.id ≥ b.id⟩
  let triples := allSlots.flatMap fun a => allSlots.flatMap fun b =>
    allSlots.map fun c => [a,b,c]
  let cost := fun (ids : List Nat) =>
    let k := ids.countP (· != 0)
    3 * (n - k) + 5 * (k - n) + 2 * (1 - ids.count 2) + 4 * (ids.count 2 - 2)
  let valid := triples.filter fun ids =>
    ids[2]! ≥ ids[0]! && ids[1]! != 2 && ids.count 1 ≤ 1 &&
      allSlots.all fun s => eligible s ids[s]!
  let expected := (valid.mergeSort (fun a b => cost a ≤ cost b)).head?.map fun ids =>
    (ids,cost ids)
  let chosen := p.minimizeWithin root allSlots
    [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] []
    (.counts [⟨tinted n,3,5⟩,⟨⟨fun b => b.2.id == 2,⟨1,2,by decide⟩⟩,2,4⟩])
    (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
  -- Resource 3 is shared by all candidates. Resource 0 also appears
  -- on candidate 2, and candidate 1 lists its own key twice.
  let load := fun (ids : List Nat) =>
    4 + (if ids.contains 0 || ids.contains 2 then 1 else 0) +
      (if ids.contains 1 then 2 else 0) + (if ids.contains 2 then 3 else 0)
  let mixed := fun (ids : List Nat) =>
    cost ids + (ids.zipIdx.map fun (i,s) => (s+1) * (2-i)).sum + load ids
  let target := (valid.mergeSort (fun a b => mixed a ≤ mixed b)).head?.map fun ids =>
    (ids,mixed ids)
  let price : Assignment.Objective (Nat × Asset Nat Piece) :=
    (.additive fun b => (b.1+1) * (2-b.2.id) : Assignment.Objective (Nat × Asset Nat Piece))
      |>.add (.shared (fun b => [3,b.2.id,b.2.id % 2]) (· + 1))
      |>.add (.counts [⟨tinted n,3,5⟩,⟨⟨fun b => b.2.id == 2,⟨1,2,by decide⟩⟩,2,4⟩])
  let actual := p.minimizeWithin root allSlots
    [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] [] price
    (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
  let read := fun pair : Assembly Nat Nat Piece × Nat =>
    let (parts,total) := pair
    (allSlots.filterMap (fun s => (parts.resolve root.id [s]).map Asset.id),total)
  let limits : List (Assignment.Limit (Nat × Asset Nat Piece)) :=
    [⟨.shared (fun b => [3,b.2.id,b.2.id % 2]) (· + 1),7+n⟩,
     ⟨.additive (fun b => b.2.id),5-n⟩]
  let capped := p.minimizeWithin root allSlots
    [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] limits price
    (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
  let inside := valid.filter fun ids => load ids ≤ 7+n && ids.sum ≤ 5-n
  let optimum := (inside.mergeSort (fun a b => mixed a ≤ mixed b)).head?.map fun ids =>
    (ids,mixed ids)
  let tied := inside.filter fun ids => some (mixed ids) == optimum.map Prod.snd
  let ids := fun bs : List (Nat × Asset Nat Piece) => bs.map fun b => b.2.id
  let classified := match p.classifyMinimum root allSlots
      [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] limits price
      (fun parts => (parts.resolve root.id [1]).any (·.id != 2)) with
    | none => false
    | some .impossible => inside.isEmpty
    | some (.unique xs) => tied == [ids xs]
    | some (.multiple xs ys) =>
      tied.head? == some (ids xs) && tied.contains (ids ys) && ids xs != ids ys
  let support := p.optimalIds root allSlots
    [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] limits price
    (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
  let expectedSupport := optimum.map fun (_,total) =>
    (total, allSlots.map fun slot =>
      (slot, allSlots.filter fun i => tied.any fun xs => xs[slot]! == i))
  let byId := allSlots.all fun slot =>
    let costs := allSlots.filterMap fun i =>
      let matching := inside.filter fun ids => ids[slot]! == i
      (matching.map mixed).min?.map fun total => (i,total)
    let tied := allSlots.filter fun i =>
      inside.any fun ids => ids[slot]! == i && some (mixed ids) == optimum.map Prod.snd
    let found := p.minimumById root allSlots slot
      [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] limits price
      (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
    let assemblies := p.assembliesById root allSlots slot
      [⟨fun b => b.2.id == 1,⟨0,1,by decide⟩⟩] limits price
      (fun parts => (parts.resolve root.id [1]).any (·.id != 2))
    let first := costs.filterMap fun (i,n) =>
      (inside.find? fun ids => ids[slot]! == i && mixed ids == n).map fun ids => (i,ids,n)
    found == some costs && found.map Assignment.cheapestKeys == some tied &&
      assemblies.map (List.map fun (i,parts,n) => (i,read (parts,n))) == some first
  chosen.map read == expected && actual.map read == target && capped.map read == optimum &&
    classified && support == expectedSupport && byId

#guard (Assignment.minimizeWith (fun _ _ : Nat => true) (List.replicate 64 [2,3]) []
  (.additive id)).map Prod.snd == some 128

example : ((List.range 512).all fun mask => (List.range 4).all (verifyBalance mask)) = true := by
  native_decide

-- There are two feasible keys but only one reaches the minimum.
private def classify (key : Nat → Nat) (rows : List (List Nat)) :=
  Assignment.classifyMinimumBy (fun _ _ => true) key rows [] [] (.additive (· / 10))

#guard classify id [] == .unique []
#guard classify id [[10],[]] == .impossible
#guard classify id [[20,10,10],[21]] == .unique [10,21]
#guard classify id [[20,10,11],[21]] == .multiple [10,21] [11,21]
#guard classify (· / 10) [[20,10,11],[21]] == .unique [10,21]
#guard classify id [[10,11],[21,22]] == .multiple [10,21] [11,21]
#guard classify id (List.replicate 30 [10,20]) == .unique (List.replicate 30 10)
#guard classify (· / 10) (List.replicate 30 [10,11]) == .unique (List.replicate 30 10)

#guard Assignment.optimalSupport (fun _ _ : Nat => true) id [] [] [] (.ofScore fun _ => 7) ==
  some (7,[])
#guard Assignment.optimalSupport (fun _ _ : Nat => true) id [[]] [] [] (.additive id) == none
#guard Assignment.optimalSupport (fun _ _ : Nat => true) (· % 3)
  [[5,1,2,4],[0,9]] [] [] (.additive fun x => x / 3) == some (0,[[2,1],[0]])
#guard Assignment.optimalSupport (fun _ _ : Nat => true) id
  (List.replicate 40 [2,1,1]) [] [] (.additive id) == some (40,List.replicate 40 [1])

private def prices := shared.minimumById root
private def free : Assignment.Objective (Nat × Asset Nat Piece) := .ofScore fun _ => 0

#guard shared.optimalIds root [1,0] [] [] free
  (fun parts => (parts.resolve root.id [0]).any (·.id == 1)) ==
    some (0,[(1,[0,1,2]),(0,[1])])
#guard shared.optimalIds root [0,0] [] [] free == none
#guard shared.optimalIds root [1] [] [] free (fun _ => false) == none
#guard ({shared with catalog := catalog ++ catalog}).optimalIds root [0] [] [] free == none
#guard (shared.classifyMinimum root [0,0] [] [] free).isNone
#guard (({shared with catalog := catalog ++ catalog}).classifyMinimum root [0] [] [] free).isNone
#guard shared.classifyMinimum root [] [] [] free matches some (.unique [])
#guard shared.classifyMinimum root [0] [] [] free (fun _ => false) matches some .impossible
#guard prices [0,1] 0 [] [] free == some [(0,0),(1,0),(2,0)]
#guard prices [0,1] 2 [] [] free == none
#guard prices [0,0] 0 [] [] free == none
#guard shared.minimumById root [0,1] 0 [] [] free (fun _ => false) == some []
#guard ({shared with catalog := catalog ++ catalog}).minimumById root [0] 0 [] [] free == none

#guard (shared.assembliesById root [0,1] 2 [] [] free).isNone
#guard (shared.assembliesById root [0,0] 0 [] [] free).isNone
#guard (shared.assembliesById root [0,1] 0 [] [] free (fun _ => false)).any List.isEmpty
#guard Assignment.solutionsByKey (fun _ _ => true)
  (fun n : Nat => n % 3) [[5,3,2,1,0,4],[1]] 0 [] [] (.additive id) ==
    [(2,[2,1],3),(0,[0,1],1),(1,[1,1],2)]
#guard Assignment.solutionsByKey (fun _ _ => true)
  (fun n : Nat => n % 2) [[3,1,2,0],[9,7]] 0 [] [] (.ofScore List.length) ==
    [(1,[3,9],2),(0,[2,9],2)]

private def grouped (i : Nat) := Assignment.minimumByKey (fun _ _ => true)
  (fun n : Nat => n % 3) [[5,3,2,1,0,4],[1]] i [] [] (.additive id)
#guard grouped 0 == [(2,3),(0,1),(1,2)]
#guard grouped 2 == []
#guard Assignment.cheapestKeys (grouped 0) == [0]
#guard Assignment.cheapestKeys [(3,4),(2,1),(1,1)] == [2,1]

end SelectionOptimizationTest
