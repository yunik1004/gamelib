import Gamelib.Presentation.Hierarchy.Diagnosis.Audit
import Gamelib.Presentation.Hierarchy.Diagnosis.Comparison
import Gamelib.Presentation.Hierarchy.Repair

namespace HierarchyRulesTest
open Gamelib

def catalog : List (Asset Nat Bool) :=
  [⟨0,"frame",false⟩,⟨1,"shade",false⟩,⟨2,"shade",true⟩]

-- Both hands reuse the frame. Their shades must differ.
def plan : AssetPlan Nat (List Nat) Bool where
  catalog := catalog
  eligible path a := if path.length < 2 then a.id == 0 else a.id != 0
  relates p q a b := p != [0,2] || q != [1,2] || a.content != b.content

def paths := [[1,2],[0],[1],[],[0,2]]
abbrev Binding := List Nat × Asset Nat Bool
def memory : Assignment.Objective Binding :=
  .shared (fun b => [b.2.id]) (· + 1)

def single := [[],[0],[0,2]]
def oneLight : Assignment.CountRule Binding :=
  ⟨fun b => b.2.content,⟨1,1,Nat.le_refl _⟩⟩

def sourceRule (id : Nat) (asset : Asset Nat Bool) := asset.id == id
def frames : MountGroup (List Nat) Nat Nat where
  quota := {
    paths := [⟨[],[0]⟩,⟨[],[1]⟩,⟨[],[0]⟩]
    rules := [0]
    count := ⟨1,1,by decide⟩
    unit := .asset }
  each := [⟨[2],[2],some []⟩]

def bright := AssetPlan.Hierarchy.acceptsGroups sourceRule [frames]
def flexible := {plan with relates := fun _ _ _ _ => true}

def aliases : MountGroup (List Nat) Nat Nat where
  quota := {
    paths := [⟨[],[0,2]⟩,⟨[0],[2]⟩,⟨[0],[2]⟩,⟨[],[9]⟩]
    rules := [2]
    unit := .asset
    count := ⟨1,1,by decide⟩ }
  each := []

def requests : Nat → AssetPlan.TreeRules Nat Nat Bool Nat
  | 0 => {groups := [aliases]}
  | 1 => {counts := [⟨fun b => b.2.id == 1,⟨1,2,by decide⟩⟩]}
  | 2 => {limits := [⟨memory,4⟩]}
  | 3 => {groups := [frames], limits := [⟨memory,6⟩]}
  | 4 => {counts := [oneLight]}
  | _ => {}

def permits (ls : List Nat) (left right : Bool) :=
  ls.all fun l => match l with
    | 0 => left
    | 1 => !left || !right
    | 2 => left == right
    | 3 => left && right
    | 4 => left != right
    | _ => true

#guard (flexible.findTree? sourceRule requests [] []).isNone
#guard (flexible.findTree? sourceRule requests [] [[[0]], [[],[]]]).isNone
#guard (flexible.findTree? sourceRule requests [] [[[0]],single,paths]).map (·.paths) == some single
#guard (flexible.findTree? sourceRule requests [] [paths,single]).map (·.paths) == some paths
#guard (flexible.findTree? sourceRule requests [] [single,paths]
  (fun h => (h.source [1,2]).isSome)).map (·.paths) == some paths
#guard (flexible.findTree? sourceRule requests [0,1,2] [paths]).isNone
#guard ({plan with catalog := catalog ++ catalog}.findTree? sourceRule requests [] [paths]).isNone
#guard (flexible.findTree? sourceRule requests [0,2] [paths]).any fun x =>
  AssetPlan.TreeRules.missed sourceRule requests [1,0,4,1,2] x.parts == [1,4,1]

private def treeVerdict (layouts : List (List (List Nat))) :=
  flexible.auditTreeRule sourceRule requests [] layouts
    (fun h => (h.source [1,2]).isSome)

#guard treeVerdict [] matches .infeasible
#guard treeVerdict [paths] matches .always _
#guard treeVerdict [single] matches .never _
#guard match treeVerdict [single,paths] with
  | .mixed pass fail => pass.paths == paths && fail.paths == single
  | _ => false
#guard match treeVerdict [paths,single,[[0]],[[],[]]] with
  | .invalidLayout ps => ps == [[0]]
  | _ => false
#guard treeVerdict [[[],[]]] matches .invalidLayout _
#guard treeVerdict [[[],[1,2]]] matches .invalidLayout _
#guard {plan with catalog := catalog ++ catalog}.auditTreeRule sourceRule requests [] [[]] bright
  matches .duplicateIds

def pairs := [(false,false),(false,true),(true,false),(true,true)]
def labelSets := (List.range 32).map fun code => (List.range 5).filter code.testBit

def pairIndex (left right : Bool) : Nat :=
  (if left then 2 else 0) + (if right then 1 else 0)

-- Each mask assigns a truth value to each of the four shade pairs.
private def inspect (h : AssetPlan.Hierarchy Nat Nat Bool) (f : Bool → Bool → Bool) :=
  match h.source [0,2], h.source [1,2] with
  | some l, some r => f l.content r.content
  | _, _ => false

private def shadeRule (mask : Nat) (h : AssetPlan.Hierarchy Nat Nat Bool) :=
  inspect h fun l r => mask.testBit (pairIndex l r)

private def seen (mask : Nat) (labels : List Nat) (value : Bool) :=
  pairs.any fun (l,r) => permits labels l r && mask.testBit (pairIndex l r) == value

private def checkTreeAudit (labels : List Nat) (mask : Nat) (reverse : Bool) :=
  let ps := if reverse then paths.reverse else paths
  let admitted := fun l r => permits labels l r && (l || !r)
  let expected := fun b => pairs.any fun (l,r) =>
    admitted l r && mask.testBit (pairIndex l r) == b
  let valid := fun (x : AssetPlan.TreeExample Nat Nat Bool) verdict =>
    x.paths == ps && (flexible.auditTree ps x.parts).isEmpty &&
    inspect x.parts admitted && shadeRule mask x.parts == verdict
  match flexible.auditTreeRule sourceRule requests labels [ps] (shadeRule mask)
      (fun h => inspect h fun l r => l || !r) with
  | .always pass => valid pass true && !expected false
  | .never fail => valid fail false && !expected true
  | .mixed pass fail => valid pass true && valid fail false
  | .infeasible => !expected true && !expected false
  | _ => false

example : (labelSets.all fun labels =>
    (List.range 16).all fun mask => [false,true].all (checkTreeAudit labels mask)) = true := by
  native_decide

-- Enumerate all four shade pairs independently of the assembly solver.
private def checkExplanation (labels : List Nat) (mask : Nat) :=
  match flexible.explainTreeRule sourceRule requests labels [paths] (shadeRule mask) with
  | none => seen mask labels true == seen mask labels false
  | some (v,core) =>
    core.isSublist labels && seen mask labels v && !seen mask core (!v) &&
      core.all fun l => seen mask (core.erase l) (!v)

example : (labelSets.all fun labels =>
    (List.range 16).all fun mask =>
      checkExplanation labels mask && checkExplanation labels.reverse mask) = true := by
  native_decide

def leftBright (p : AssetPlan.Hierarchy Nat Nat Bool) :=
  (p.source [0,2]).any (·.content)

#guard flexible.explainTreeRule sourceRule requests [0,0,5] [paths] leftBright == some (true,[0])
#guard flexible.explainTreeRule sourceRule requests [0] [paths] (fun p => !leftBright p) ==
  some (false,[0])
#guard flexible.explainTreeRule sourceRule requests [] [paths] leftBright leftBright ==
  some (true,[])
#guard flexible.explainTreeRule sourceRule requests [] [paths] bright (fun _ => false) == none
#guard flexible.explainTreeRule sourceRule requests [0] [paths,[[0]]] leftBright == none
#guard flexible.explainTreeRule sourceRule requests [] [single,paths] (fun p =>
  (p.source [1,2]).isSome) == none
#guard {plan with catalog := catalog ++ catalog}.explainTreeRule sourceRule requests [] [paths]
  (fun _ => true) == none

private def cheapest (price : Nat → Nat) :=
  flexible.minimumTreeExplanation sourceRule requests [3,0,2] [paths] bright price

#guard cheapest (fun _ => 0) == some (true,[3])
#guard cheapest (fun i => if i == 3 then 4 else 1) == some (true,[0,2])
#guard cheapest (fun i => if i == 3 then 2 else 1) == some (true,[3])
#guard flexible.minimumTreeExplanation sourceRule requests [0,3] [paths] leftBright ==
  some (true,[3])
#guard flexible.minimumTreeExplanation sourceRule requests [0,3] [paths] leftBright
  (fun _ => 0) leftBright == some (true,[])
#guard flexible.minimumTreeExplanation sourceRule requests [0,0,5] [paths]
  (fun h => !leftBright h) == some (false,[0])
#guard flexible.minimumTreeExplanation sourceRule requests [0] [paths,[[0]]] leftBright == none
#guard flexible.minimumTreeExplanation sourceRule requests [0] [paths] leftBright
  (fun _ => 0) (fun _ => false) == none

-- Compare with every subset of the supplied labels, including zero-price labels.
private def checkMinimum (labels : List Nat) (mask : Nat) (price : Nat → Nat) :=
  match flexible.minimumTreeExplanation sourceRule requests labels [paths] (shadeRule mask) price with
  | none => seen mask labels true == seen mask labels false
  | some (v,core) =>
    let score := (core.map price).sum
    core.isSublist labels && seen mask labels v && !seen mask core (!v) &&
      (List.range 32).all fun code =>
        let xs := labels.filter code.testBit
        let other := (xs.map price).sum
        seen mask xs (!v) || score < other || (score == other && core.length ≤ xs.length)

example : (labelSets.all fun labels =>
    (List.range 16).all fun mask =>
      checkMinimum labels mask (fun _ => 0) &&
      checkMinimum labels.reverse mask (fun i => if i == 3 then 5 else i%2)) = true := by
  native_decide

def rightBright (p : AssetPlan.Hierarchy Nat Nat Bool) :=
  (p.source [1,2]).any (·.content)

#guard flexible.enforceTreeRule sourceRule requests [0] [2,3] [paths] leftBright == some []
#guard flexible.enforceTreeRule sourceRule requests [0] [1,3] [paths] bright == some [3]
#guard flexible.enforceTreeRule sourceRule requests [0] [1,3] [paths] bright
  (keep := [fun p => !rightBright p]) == none
#guard flexible.enforceTreeRule sourceRule requests [0] [1,3] [paths] leftBright
  (keep := [rightBright,fun p => !rightBright p]) == some []
#guard flexible.enforceTreeRule sourceRule requests [] [3] [paths] leftBright
  (accept := fun _ => false) == none
#guard flexible.enforceTreeRule sourceRule requests [1,3] [] [paths] (fun _ => true) == none
#guard flexible.enforceTreeRule sourceRule requests [] [0,3] [paths,[[0]]] leftBright == none
#guard flexible.enforceTreeRule sourceRule requests [] [0] [] leftBright == none

-- Label 5 adds no constraint. The rule already holds without any labels.
#guard let labels := List.replicate 100000 5
  flexible.enforceTreeRule sourceRule requests [] labels [[[]]] (fun _ => true) id == some [] &&
    flexible.minimumTreeExplanation sourceRule requests labels [[[]]] (fun _ => true) id ==
      some (true, [])

-- Check every candidate subset against the four possible shade pairs.
private def checkEnforcement (required : List Nat) (mask protect : Nat) (price : Nat → Nat) :=
  let candidates := List.range 5
  let allowed := fun l r => mask.testBit (pairIndex l r)
  let works := fun ls =>
    let live := pairs.filter fun (l,r) => permits (required ++ ls) l r
    !live.isEmpty && live.all (fun (l,r) => allowed l r) &&
      (!protect.testBit 0 || live.any Prod.fst) && (!protect.testBit 1 || live.any Prod.snd)
  let target := fun p => allowed (leftBright p) (rightBright p)
  let keep := (if protect.testBit 0 then [leftBright] else []) ++
    (if protect.testBit 1 then [rightBright] else [])
  match flexible.enforceTreeRule sourceRule requests required candidates [paths] target price
      (keep := keep) with
  | none => !labelSets.any works
  | some ls =>
    let total := (ls.map price).sum
    ls.isSublist candidates && works ls && labelSets.all fun ys =>
      let other := (ys.map price).sum
      !works ys || total < other || (total == other && ls.length ≤ ys.length)

example : ([[],[0],[1],[4]].all fun required =>
    (List.range 16).all fun mask => (List.range 4).all fun protect =>
      checkEnforcement required mask protect (fun _ => 0) &&
      checkEnforcement required mask protect (fun i => if i == 3 then 5 else i%2)) = true := by
  native_decide

def protectShade (k : Nat) (h : AssetPlan.Hierarchy Nat Nat Bool) :=
  match k with
  | 0 => !leftBright h
  | 1 => leftBright h && rightBright h
  | _ => true

private def lit (h : AssetPlan.Hierarchy Nat Nat Bool) := leftBright h || rightBright h

#guard match flexible.diagnoseEnforcement sourceRule requests [] [0,4] [paths] lit
    protectShade [2,1,0,2] with
  | .conflict core => core == [1,0]
  | _ => false
#guard flexible.diagnoseEnforcement sourceRule requests [1,3] [] [paths] lit protectShade []
  matches .infeasible
#guard flexible.diagnoseEnforcement sourceRule requests [] [] [paths] lit protectShade []
  (accept := fun _ => false) matches .infeasible
#guard flexible.diagnoseEnforcement sourceRule requests [] [0] [paths,[[0]]] lit protectShade []
  matches .invalidLayout _
#guard {plan with catalog := catalog ++ catalog}.diagnoseEnforcement sourceRule requests []
  [0] [[[0]]] lit protectShade [] matches .duplicateIds

-- The two candidate restrictions allow different subsets of the four shade pairs.
private def compareEnforcementDiagnosis (mask : Nat) (ks : List Nat) :=
  let passes := fun (l,r) => mask.testBit (pairIndex l r)
  let keep := fun (k : Nat) (l,r) => if k == 0 then !l else if k == 1 then l && r else true
  let works := fun (ps : List Nat) ls =>
    let live := pairs.filter fun (l,r) => permits ls l r
    !live.isEmpty && live.all passes && ps.all fun k => live.any (keep k)
  let options := [[],[0],[4],[0,4]]
  let feasible := fun ps => options.any (works ps)
  let target := fun h => passes (leftBright h,rightBright h)
  match flexible.diagnoseEnforcement sourceRule requests [] [0,4] [paths] target protectShade ks with
  | .noPassing x => !pairs.any passes && !target x.parts
  | .insufficient x => target x.parts && !feasible []
  | .enforced ls => options.contains ls && works ks ls &&
      options.all fun other => !works ks other || ls.length ≤ other.length
  | .conflict core => !core.isEmpty && core.isSublist ks && !feasible core &&
      core.all fun k => feasible (core.erase k)
  | _ => false

example : ((List.range 16).all fun mask =>
    (List.range 8).all fun code =>
      let ks := (List.range 3).filter code.testBit
      compareEnforcementDiagnosis mask ks && compareEnforcementDiagnosis mask ks.reverse) = true := by
  native_decide

end HierarchyRulesTest

namespace HierarchyComparisonTest
open HierarchyRulesTest (catalog plan paths Binding memory oneLight sourceRule frames flexible aliases requests permits pairs labelSets pairIndex leftBright rightBright protectShade)
open Gamelib

-- Both hands reuse the frame. Their shades must differ.
-- Each case names one of the four possible pairs. The repeated case checks
-- that a preview stays in place even when a different case has no witness.
private def previewPairs (labels : List Nat) (mask : Nat) :=
  let index := fun h => pairIndex (leftBright h) (rightBright h)
  let keys := [2,0,3,2,1]
  let live := pairs.filter fun (l,r) => permits labels l r && mask.testBit (pairIndex l r)
  let preview := fun layouts => flexible.treeCaseExamples sourceRule requests labels layouts
    (fun k h => k == index h) keys (fun h => mask.testBit (index h))
  [paths,paths.reverse].all fun first =>
    (preview [first,paths]).any fun rows =>
      rows.map Prod.fst == keys && rows.all fun (k,x) =>
        let expected := live.any fun (l,r) => pairIndex l r == k
        match x with
        | none => !expected
        | some y => expected && y.paths == first && index y.parts == k

example : (labelSets.all fun labels =>
    (List.range 16).all (previewPairs labels)) = true := by
  native_decide

#guard (flexible.treeCaseExamples sourceRule requests [] [paths,[[0]]] protectShade []).isNone
#guard ({plan with catalog := catalog ++ catalog}.treeCaseExamples sourceRule requests []
  [paths] protectShade [1]).isNone
#guard flexible.treeCaseExamples sourceRule requests [] [] protectShade [] matches some []
#guard flexible.treeCaseExamples sourceRule requests [] [] protectShade [1] matches some [(1,none)]
#guard (flexible.treeCaseExamples sourceRule requests [] [[[]],paths] protectShade [1]).any
  fun rows => rows.any fun (_,x) => x.any fun y => y.paths == paths

-- Check both differences against the complete set of shade pairs, including
-- changes hidden by the admission predicate and equivalent infeasible rules.
private def compareRules (old new : List Nat) (mask : Nat) :=
  let admitted := fun l r => mask.testBit (pairIndex l r)
  let check := fun (xs ys : List Nat)
      (result : Option (AssetPlan.TreeExample Nat Nat Bool × List Nat)) =>
    let differs := fun l r => admitted l r && permits xs l r && !permits ys l r
    match result with
    | none => !pairs.any fun (l,r) => differs l r
    | some (x,failed) =>
      let l := leftBright x.parts
      let r := rightBright x.parts
      x.paths == paths && differs l r && failed == ys.filter (fun k => !permits [k] l r)
  (flexible.compareTreeRules sourceRule requests old new [paths]
    (fun h => admitted (leftBright h) (rightBright h))).any fun change =>
      check old new change.lost && check new old change.gained

example : (labelSets.all fun old => labelSets.all fun new =>
    compareRules old new 15 && compareRules old.reverse new.reverse 6) = true := by
  native_decide

#guard compareRules [3] [4,1,4,1] 15
#guard compareRules [0,1] [1,0,1] 15
#guard compareRules [0] [3] 0
#guard (flexible.compareTreeRules sourceRule requests [] [] [paths,[[0]]]).isNone
#guard ({plan with catalog := catalog ++ catalog}.compareTreeRules sourceRule requests []
  [1] [paths]).isNone
#guard (flexible.compareTreeRules sourceRule requests [0] [3] []).any fun change =>
  change.lost.isNone && change.gained.isNone
#guard (flexible.compareTreeRules sourceRule requests [] [2] [[[]],paths]).any fun change =>
  change.gained.isNone && change.lost.any fun (x,failed) => x.paths == paths && failed == [2]

-- The two predicates agree on the catalog. Enumerating every assignment
-- would visit more than 600 million assemblies in each direction.
private def wide : AssetPlan Nat (List Nat) Bool where
  catalog := [⟨1,"bright",true⟩,⟨2,"dark",false⟩]
  eligible _ _ := true

private def halfBright (byId : Bool) : AssetPlan.TreeRules Nat Nat Bool Unit :=
  { counts := [⟨fun b => if byId then b.2.id == 1 else b.2.content,⟨16,16,by decide⟩⟩] }

#guard (wide.compareTreeRules (fun _ _ => true) halfBright [true] [false]
  [[] :: (List.range 31).map (fun i => [i])]).any fun c => c.lost.isNone && c.gained.isNone

private def halfEach (shade : Bool) : AssetPlan.TreeRules Nat Nat Bool Unit :=
  { counts := [⟨fun b => b.2.content == shade,⟨16,16,by decide⟩⟩] }

#guard (wide.compareTreeRules (fun _ _ => true) halfEach [true] [false]
  [[] :: (List.range 31).map (fun i => [i])]).any fun c => c.lost.isNone && c.gained.isNone

-- An extra bright option breaks the implication in just one layout.
private def extra := { wide with
  catalog := wide.catalog ++ [(⟨3,"alternate",true⟩ : Asset Nat Bool)]
  eligible := fun p a => a.id != 3 || p == [30] }

private def anyBright (byId : Bool) : AssetPlan.TreeRules Nat Nat Bool Unit :=
  { counts := [⟨fun b => if byId then b.2.id == 1 else b.2.content,⟨1,2,by decide⟩⟩] }

#guard (extra.compareTreeRules (fun _ _ => true) anyBright [true] [false]
  [[[],[0]],[[],[30]]]).any fun c => c.lost.isNone && c.gained.any fun row =>
    row.1.paths == [[],[30]] && row.2 == [true] &&
      (row.1.parts.source [30]).map Asset.id == some 3

end HierarchyComparisonTest

namespace HierarchyRepairTest
open HierarchyRulesTest (catalog plan flexible paths Binding memory single oneLight sourceRule frames bright aliases requests permits)
open Gamelib

private def frame : Asset Nat Bool := ⟨0,"frame",false⟩
private def dark : Asset Nat Bool := ⟨1,"shade",false⟩
private def light : Asset Nat Bool := ⟨2,"shade",true⟩

private def instanceAt (path : List Nat) (a : Asset Nat Bool)
    (links : List (Mount Nat (List Nat)) := []) : Part (List Nat) Nat (Asset Nat Bool) :=
  ⟨⟨path,"",a⟩,links⟩

private def imported (left right : Asset Nat Bool) : AssetPlan.Hierarchy Nat Nat Bool :=
  [instanceAt [] frame [⟨0,[0]⟩,⟨1,[1]⟩],
   instanceAt [0] frame [⟨2,[0,2]⟩],instanceAt [1] frame [⟨2,[1,2]⟩],
   instanceAt [0,2] left,instanceAt [1,2] right]

private def expensive (p : List Nat) := if p == [1,2] then 8 else 2

private def otherSide := [[],[1],[1,2]]

-- Every pair is feasible. The three requests force a mixed pair over budget.
#guard match flexible.diagnoseTree sourceRule paths requests [5,0,1,0,2] with
  | .conflict core => core == [1,0,2]
  | _ => false
#guard match flexible.diagnoseTree sourceRule paths requests [3,2] with
  | .built parts => bright parts && (flexible.auditTree paths parts).isEmpty
  | _ => false
#guard match flexible.diagnoseTree sourceRule paths requests [0] (fun _ => false) with
  | .impossible => true
  | _ => false
#guard match {plan with catalog := []}.diagnoseTree sourceRule paths requests [3] with
  | .impossible => true
  | _ => false
#guard match {plan with catalog := catalog ++ catalog}.diagnoseTree sourceRule paths requests [] with
  | .duplicateIds => true
  | _ => false
#guard match plan.diagnoseTree sourceRule [[],[]] requests [] with
  | .duplicatePaths => true
  | _ => false
#guard match plan.diagnoseTree sourceRule [[],[0,2]] requests [] with
  | .missingPath p => p == [0]
  | _ => false

private def possiblePair (ls : List Nat) :=
  [false,true].any fun l => [false,true].any (permits ls l)

private def checkDiagnosis (ls : List Nat) :=
  match flexible.diagnoseTree sourceRule paths requests ls with
  | .built parts =>
    match parts.source [0,2], parts.source [1,2] with
    | some l, some r => permits ls l.content r.content && (flexible.auditTree paths parts).isEmpty
    | _, _ => false
  | .conflict core => !possiblePair ls && !possiblePair core && core.isSublist ls &&
      core.all fun l => possiblePair (core.erase l)
  | _ => false

example : ((List.range 32).all fun mask =>
    let ls := (List.range 5).filter (mask.testBit ·)
    checkDiagnosis ls && checkDiagnosis ls.reverse) = true := by native_decide

private def weight (l : Nat) := if l == 0 then 5 else 1

#guard (flexible.repairTree sourceRule paths requests weight [2] [0,1]).any
  fun (parts,unmet,total) => bright parts && unmet == [1] && total == 1
#guard (flexible.repairTree sourceRule paths requests weight [2] [0,1,1]).any
  fun (parts,unmet,total) => bright parts && unmet == [1,1] && total == 2
#guard (flexible.repairTree sourceRule paths requests weight [2] [0,1] (fun p => !bright p)).any
  fun (parts,unmet,total) => !bright parts && unmet == [0] && total == 5
#guard (flexible.repairTree sourceRule paths requests (fun _ => 0) [0,2] [1]).any
  fun (_,unmet,total) => unmet == [1] && total == 0
#guard (flexible.repairTree sourceRule paths requests weight [0,1,2] []).isNone
#guard (flexible.repairTree sourceRule [[],[0,2]] requests weight [] []).isNone
#guard (flexible.repairTree sourceRule [[],[]] requests weight [] []).isNone
#guard ({flexible with catalog := catalog ++ catalog}.repairTree sourceRule paths requests
  weight [] []).isNone
#guard (flexible.repairTree sourceRule paths requests weight [] [] (fun _ => false)).isNone
#guard (flexible.repairTree sourceRule paths requests weight [] []).any
  fun (parts,unmet,total) => parts.bindings.map Prod.fst == paths && unmet.isEmpty && total == 0

-- A ternary digit makes each label absent, required or preferred.
private def casesByPriority := (List.range 243).map fun code =>
  let select := fun digit => (List.range 5).filter fun i => code / 3^i % 3 == digit
  (select 1, select 2)

private def missed (prefs : List Nat) (a b : Bool) := prefs.filter fun i => !permits [i] a b

private def checkRepair (required prefs : List Nat) (cost : Nat → Nat) :=
  match flexible.repairTree sourceRule paths requests cost required prefs with
  | none => !possiblePair required
  | some (parts,unmet,total) =>
    match parts.source [0,2], parts.source [1,2] with
    | some l, some r =>
      (flexible.auditTree paths parts).isEmpty && permits required l.content r.content &&
      unmet == missed prefs l.content r.content && total == (unmet.map cost).sum &&
      unmet == AssetPlan.TreeRules.missed sourceRule requests prefs parts &&
      (AssetPlan.TreeRules.missed sourceRule requests required parts).isEmpty &&
      [false,true].all fun a => [false,true].all fun b =>
        !permits required a b || total ≤ ((missed prefs a b).map cost).sum
    | _, _ => false

example : (casesByPriority.all fun (required,prefs) =>
    [weight,id,fun _ => 1].all (checkRepair required prefs)) = true := by native_decide

-- Equal penalties can correspond to different missed labels.
#guard (flexible.repairRebuild sourceRule [paths] requests (fun _ => 1) [2] [0,1]
  (imported dark dark) expensive expensive).any fun (r,missed,penalty) =>
    missed == [0] && penalty == 1 && r.changed.isEmpty && r.total == 0
#guard (flexible.repairRebuild sourceRule [paths] requests weight [2] [0,1]
  (imported dark dark) expensive expensive).any fun (r,missed,penalty) =>
    missed == [1] && penalty == 1 && r.changed == [[1,2],[0,2]] && r.total == 10
#guard (flexible.repairRebuild sourceRule [single,paths] requests weight [] [3]
  (imported light dark) expensive (fun _ => 1)).any fun (r,missed,penalty) =>
    r.paths == single && missed.isEmpty && penalty == 0 && r.total == 2 &&
    r.changed.isEmpty && r.removed == [[1],[1,2]]
#guard (flexible.repairRebuild sourceRule [single,paths] requests weight [] [3]
  (imported light dark) expensive expensive).any fun (r,_,_) =>
    r.paths == paths && r.removed.isEmpty && r.total == 8 && r.changed == [[1,2]]
#guard (flexible.repairRebuild sourceRule [paths] requests weight [] []
  [instanceAt [] frame [⟨0,[0]⟩]] expensive expensive).isNone
#guard (flexible.repairLayouts sourceRule [] requests weight [] [] memory).isNone
#guard (flexible.repairLayouts sourceRule [paths,single] requests weight [] [] memory
  (fun _ => false)).isNone
#guard (flexible.repairLayouts sourceRule [[[],[1,2]],otherSide,single] requests weight [] []
  memory).any fun r => r.paths == otherSide && r.score == 3 && r.penalty == 0
#guard (flexible.repairLayouts sourceRule [otherSide,single] requests weight [0] [] memory).any
  fun r => r.paths == single && r.score == 4

private def checkRebuild (required prefs : List Nat) (left right : Bool) :=
  let edits := fun a b => (if left == a then 0 else 2) + (if right == b then 0 else 8)
  let old := imported (if left then light else dark) (if right then light else dark)
  match flexible.repairRebuild sourceRule [paths] requests weight required prefs old
      expensive expensive with
  | none => !possiblePair required
  | some (r,unmet,total) =>
    match r.parts.source [0,2], r.parts.source [1,2] with
    | some l, some h =>
      permits required l.content h.content && unmet == missed prefs l.content h.content &&
      total == (unmet.map weight).sum && r.total == edits l.content h.content &&
      [false,true].all fun a => [false,true].all fun b =>
        let price := ((missed prefs a b).map weight).sum
        !permits required a b || total < price || (total == price && r.total ≤ edits a b)
    | _, _ => false

example : (casesByPriority.all fun (required,prefs) =>
    [false,true].all fun l => [false,true].all (checkRebuild required prefs l)) = true := by native_decide

end HierarchyRepairTest
