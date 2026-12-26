import Gamelib.Presentation.Assembly.Pairs
import Gamelib.Presentation.Selection.Preferences
import Gamelib.Presentation.Assembly.Quotas
import Gamelib.Verification.Assignment.Impact

namespace SelectionTest
open Gamelib

abbrev Piece := Visual Nat Unit Bool
abbrev Rule := VisualRule Nat Nat Unit Bool
def catalog : List (Asset Nat Piece) :=
  [⟨0,"",⟨0,(),false⟩⟩,⟨1,"",⟨0,(),true⟩⟩,⟨2,"",⟨1,(),true⟩⟩]

def plan : AssetPlan Nat Nat Piece :=
  .ofRules catalog VisualRule.accepts VisualRelation.accepts
    (fun s => [.geometry s] : Nat → List Rule)
    (fun s t => if s == 1 && t == 0 then [.same .color] else [])

#guard (plan.candidates 0).map Asset.id == [0,1]
#guard plan.viableIds [0,1] 0 == some [1]
#guard plan.viableIds [1,0] 0 == some [1]
#guard plan.viableIds [0] 0 == some [0,1]
#guard plan.viableIds [0,2] 0 == some []
#guard plan.viableIds [0] 2 == none
#guard plan.viableIds [0,0] 0 == none
#guard match plan.select [0,1] with
  | .selected bs => bs.map (fun b => (b.1,b.2.id)) == [(0,1),(1,2)]
  | _ => false
#guard match plan.select [0,2,1] with
  | .conflict core => core == [2]
  | _ => false
#guard match plan.select [0,0] with
  | .duplicateSlots => true
  | _ => false
#guard match plan.select [] with
  | .selected [] => true
  | _ => false

def duplicate := {plan with catalog := catalog ++ [(⟨0,"",⟨1,(),true⟩⟩ : Asset Nat Piece)]}
#guard plan.canAssign []
#guard plan.canAssign [0,1]
#guard !(plan.canAssign [0,2])
#guard !(plan.canAssign [0,0])
#guard !(duplicate.canAssign [])
#guard duplicate.viableIds [0] 0 == none
#guard match duplicate.select [0,0] with
  | .duplicateIds => true
  | _ => false

-- Only the relation from slot 2 to slot 0 constrains this pair.
private def directed : AssetPlan Nat Nat Piece where
  catalog := catalog
  eligible _ _ := true
  relates s t a b := s != 2 || t != 0 || a.id > b.id

#guard directed.viableIds [0,2] 0 == some [0,1]
#guard directed.viableIds [2,0] 2 == some [1,2]
#guard directed.viableIds [2,0] 0 == some [0,1]

def root : Asset Nat Piece := ⟨3,"root",⟨5,(),false⟩⟩
def reserved := {root with id := 0}
def shared : AssetPlan Nat Nat Piece := ⟨catalog,fun _ _ => true,fun _ _ _ _ => true⟩
#guard (shared.assemble reserved [2,0,1]).any fun parts =>
  parts.map (·.asset.id) == [0,1] && parts.issues.isEmpty &&
  (parts.resolve 0 []).any (·.intent == "root") &&
  [2,0,1].all (fun s => parts.child 0 s == some 1) && (parts.child 0 4).isNone
#guard (shared.assemble root []).any fun parts => parts.map (·.asset.id) == [3]
#guard (shared.assemble root [0,0]).isNone
#guard (duplicate.assemble reserved []).isNone
#guard ({shared with catalog := [reserved]}.assemble reserved [1]).isNone
#guard (plan.assemble root [0,1]).any fun parts =>
  (parts.audit VisualRule.accepts [⟨3,[0],[.id 1,.color true],some []⟩]).isEmpty &&
  (parts.auditPairs VisualRelation.accepts
    [⟨⟨3,[0]⟩,⟨3,[1]⟩,[.same .color,.different .id]⟩]).isEmpty

-- Enumerate the six permutations independently of candidate selection.
private def allSlots := [0,1,2]
private def permutations := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

private def verify (mask : Nat) : Bool :=
  let eligible := fun (s i : Nat) => mask.testBit (3*s+i)
  let p : AssetPlan Nat Nat Piece :=
    ⟨catalog, fun s a => eligible s a.id, fun _ _ a b => a.id != b.id⟩
  let solutions := fun slots => permutations.filter fun ids =>
    (slots : List Nat).all fun s => eligible s ids[s]!
  let full := solutions allSlots
  let supported := allSlots.all fun s =>
    p.viableIds allSlots s == some (allSlots.filter fun i => full.any fun ids => ids[s]! == i)
  let mounted := match p.assemble root allSlots with
    | none => full.isEmpty
    | some parts =>
      parts.issues.isEmpty && parts.length == 4 && full.any fun ids =>
        allSlots.all fun s => (parts.resolve root.id [s]).map Asset.id == ids[s]?
  let weight := fun s : Nat => s + 1
  let price := fun (ids : List Nat) =>
    ((allSlots.filter fun s => ids[s]! != 0).map weight).sum
  let optimal := match p.prefer (fun _ a => a.id == 0) weight allSlots with
    | none => full.isEmpty
    | some (bs,ms,n) =>
      let ids := bs.map (fun b => b.2.id)
      full.contains ids && ms == allSlots.filter (fun s => ids[s]! != 0) &&
        n == price ids && full.all fun other => n ≤ price other
  optimal && mounted && supported && match p.select allSlots with
    | .selected bs =>
      bs.map Prod.fst == allSlots && full.contains (bs.map (fun b => b.2.id))
    | .conflict core =>
      full.isEmpty && !core.isEmpty && (solutions core).isEmpty &&
        core.all fun s => !(solutions (core.erase s)).isEmpty
    | _ => false

#guard (List.range 512).all verify

end SelectionTest

namespace SelectionQuotasTest
open SelectionTest (Piece Rule catalog plan duplicate root reserved shared)
open Gamelib

private def allSlots := [0,1,2]

private def quota (unit : MountUnit) (n : Nat) : MountQuota Nat Nat Rule where
  paths := allSlots.map fun s => ⟨root.id,[s]⟩
  rules := [.color true]
  count := ⟨n,n,Nat.le_refl n⟩
  unit := unit

private def meets (qs : List (MountQuota Nat Nat Rule)) (parts : Assembly Nat Nat Piece) :=
  (parts.auditQuotas VisualRule.accepts qs).isEmpty

-- Every first-row choice allows every suffix. Only later choices can meet
-- both the slot count and the distinct ID count.
#guard (shared.assembleCounted root allSlots [] (meets [quota .path 3,quota .asset 2])).any fun parts =>
  (allSlots.map fun s => (parts.resolve root.id [s]).map Asset.id) == [some 1,some 1,some 2]
#guard (shared.assembleCounted root allSlots [] (meets [quota .asset 3])).isNone
#guard (shared.assembleCounted root [1,1] [] (fun _ => true)).isNone
#guard ({shared with catalog := catalog ++ catalog}.assembleCounted root [] [] (fun _ => true)).isNone
#guard (shared.assembleCounted root [] [] (meets [quota .path 0])).isSome
#guard (shared.assembleCounted root [] [] (meets [quota .path 1])).isNone
#guard (shared.assembleCounted reserved [0] [] (fun parts =>
  (parts.resolve reserved.id [0]).any (·.id == reserved.id))).isNone

private def tinted (n : Nat) : Assignment.CountRule (Nat × Asset Nat Piece) :=
  ⟨fun b => b.2.content.color,⟨n,n,Nat.le_refl n⟩⟩

#guard (shared.assembleCounted root allSlots [tinted 3] (meets [quota .asset 2])).any fun parts =>
  (allSlots.map fun s => (parts.resolve root.id [s]).map Asset.id) == [some 1,some 1,some 2]
#guard (shared.assembleCounted root [] [tinted 0]).isSome
#guard (shared.assembleCounted root [] [tinted 1]).isNone
#guard (shared.assembleCounted root [0,0] [tinted 1]).isNone
#guard (shared.assembleCounted reserved [0] [tinted 0]).isNone
#guard ({shared with catalog := catalog ++ catalog}.assembleCounted root [] []).isNone
#guard (shared.assembleCounted root allSlots [tinted 1,tinted 2]).isNone

-- The first catalog entry cannot meet the lower bound at any position.
#guard (shared.assembleCounted root (List.range 64) [tinted 64]).any fun parts =>
  (List.range 64).all fun s => (parts.resolve root.id [s]).any (·.id == 1)

-- Forced matches in the last two rows already exceed the cap.
#guard (Assignment.solveCounted (fun _ _ => true)
  (List.replicate 64 [false,true] ++ [[true],[true]]) [⟨id,⟨0,1,by decide⟩⟩]).isNone

-- Compare all 27 ordered triples against a directed constraint and a quota.
private def verifyQuota (mask n : Nat) :=
  let eligible := fun (slot i : Nat) => mask.testBit (3*slot+i)
  let p : AssetPlan Nat Nat Piece :=
    ⟨catalog,fun s a => eligible s a.id,
      fun s t a b => s != 2 || t != 0 || a.id > b.id⟩
  let triples := allSlots.flatMap fun a => allSlots.flatMap fun b =>
    allSlots.map fun c => [a,b,c]
  let legal := triples.filter fun ids =>
    ids[2]! > ids[0]! && ids.countP (· != 0) == n &&
      allSlots.all fun s => eligible s ids[s]!
  let chosen := p.assembleCounted root allSlots [] (meets [quota .path n])
  let pruned := p.assembleCounted root allSlots [tinted n]
  let ids := fun (parts : Assembly Nat Nat Piece) =>
    allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id
  let admitted := legal.filter fun row => row[1]! != row[0]!
  let pass := admitted.find? fun row => row[1]! == 1
  let fail := admitted.find? fun row => row[1]! != 1
  let audit := p.auditRule root allSlots [tinted n]
    (fun parts => (parts.resolve root.id [1]).any (·.id == 1))
    (fun parts => (ids parts)[1]! != (ids parts)[0]!)
  chosen.map ids == legal.head? && pruned.map ids == legal.head? &&
    match audit with
    | .infeasible => admitted.isEmpty
    | .always a => pass == some (ids a) && fail.isNone
    | .never b => pass.isNone && fail == some (ids b)
    | .mixed a b => pass == some (ids a) && fail == some (ids b)
    | _ => false

#guard duplicate.auditRule root [0,0] [] (fun _ => true) matches .duplicateIds
#guard shared.auditRule root [0,0] [] (fun _ => true) matches .duplicateSlots
#guard shared.auditRule root [] [] (fun _ => false) matches .never _
#guard shared.auditRule root [] [] (fun _ => true) matches .always _
#guard shared.auditRule root [] [] (fun _ => true) (fun _ => false) matches .infeasible
#guard shared.auditRule reserved [0] [tinted 0] (fun _ => true) matches .infeasible
#guard match shared.auditRule root [0] [] (fun parts =>
    (parts.resolve root.id [0]).any (·.id == 2)) with
  | .mixed pass fail =>
    (pass.resolve root.id [0]).any (·.id == 2) && (fail.resolve root.id [0]).any (·.id == 0)
  | _ => false

example : ((List.range 512).all fun mask => (List.range 4).all (verifyQuota mask)) = true := by
  native_decide

#guard {shared with catalog := catalog ++ catalog}.diagnoseCounts root [0,0] tinted []
  matches .duplicateIds
#guard shared.diagnoseCounts root [0,0] tinted [] matches .duplicateSlots
#guard plan.diagnoseCounts root [2] tinted [1] matches .impossible
#guard shared.diagnoseCounts root [] tinted [1] (fun _ => false) matches .impossible
#guard shared.diagnoseCounts root [] tinted [] matches .assembled _
#guard shared.diagnoseCounts root allSlots tinted [1,1,2] matches .conflict [1,2]
#guard shared.diagnoseCounts root allSlots tinted [1,2] (meets [quota .asset 2])
  matches .conflict [1]

-- Each label requires either zero or one copy of a specific asset.
private def copies (label : Nat) : Assignment.CountRule (Nat × Asset Nat Piece) :=
  ⟨fun b => b.2.id == label / 2,⟨label % 2,label % 2,Nat.le_refl _⟩⟩

private def checkDiagnosis (mask : Nat) : Bool :=
  let labels := (List.range 6).filter mask.testBit
  let satisfies := fun (rs ids : List Nat) => rs.all fun r => ids.count (r / 2) == r % 2
  let possible := fun rs => allSlots.any fun a => allSlots.any fun b =>
    allSlots.any fun c => satisfies rs [a,b,c]
  match shared.diagnoseCounts root allSlots copies labels with
  | .assembled parts =>
    let ids := allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id
    ids.length == 3 && satisfies labels ids && possible labels
  | .conflict core =>
    !core.isEmpty && decide (core.Sublist labels) && !possible labels && !possible core &&
      (List.range core.length).all fun i => possible (core.eraseIdx i)
  | _ => false

example : (List.range 64).all checkDiagnosis = true := by native_decide

#guard (shared.repairCounts root [0,0] tinted id [] []).isNone
#guard ({shared with catalog := catalog ++ catalog}.repairCounts root [] tinted id [] []).isNone
#guard (shared.repairCounts root [] tinted id [1] []).isNone
#guard (shared.repairCounts root [] tinted id [] [] (fun _ => false)).isNone
#guard (shared.repairCounts root [] tinted id [] [2,1,2]).any fun (_,unmet,total) =>
  unmet == [2,1,2] && total == 5
#guard (shared.repairCounts root allSlots tinted id [] [0,1,3]
  (meets [quota .asset 2])).any fun (parts,unmet,total) =>
    meets [quota .path 3] parts && unmet == [0,1] && total == 1
#guard (shared.repairCounts root allSlots tinted id [1] [3]).any fun (parts,unmet,total) =>
  meets [quota .path 1] parts && unmet == [3] && total == 3

-- Assign each label one of three roles and compare against all 27 triples.
private def verifyCountRepair (code : Nat) : Bool :=
  let group := fun n => (List.range 6).filter fun r => code / 3^r % 3 == n
  let required := group 1
  let prefs := group 2
  let cost := fun r : Nat => r % 4
  let missed := fun (rs ids : List Nat) => rs.filter fun r => ids.count (r / 2) != r % 2
  let passes := fun (ids : List Nat) => ids[0]? != some 0 && (missed required ids).isEmpty
  let triples := allSlots.flatMap fun a => allSlots.flatMap fun b =>
    allSlots.map fun c => [a,b,c]
  let valid := triples.filter passes
  let finalCheck := fun (parts : Assembly Nat Nat Piece) =>
    (parts.resolve root.id [0]).any (·.id != 0)
  match shared.repairCounts root allSlots copies cost required prefs finalCheck with
  | none => valid.isEmpty
  | some (parts,unmet,total) =>
    let ids := allSlots.filterMap fun s => (parts.resolve root.id [s]).map Asset.id
    valid.contains ids && unmet == missed prefs ids && total == (unmet.map cost).sum &&
      valid.all fun other => total ≤ ((missed prefs other).map cost).sum

example : (List.range 729).all verifyCountRepair = true := by native_decide

end SelectionQuotasTest

namespace SelectionRequestsTest
open SelectionTest (Piece Rule catalog plan root shared)
open Gamelib

private def allSlots := [0,1,2]

private def req : Nat → AssetPlan.Requirement Nat Nat Piece
  | 0 => .atSlot 0 (VisualRule.accepts (.color false))
  | 1 => .atSlot 1 (VisualRule.accepts (.color true))
  | 2 => .between 1 0 (VisualRelation.accepts (.same .color))
  | 3 => .between 0 1 (fun a b => a.id < b.id)
  | 4 => .atSlot 0 (fun a => a.id == 2)
  | 5 => .between 1 0 (fun a b => a.id < b.id)
  | 6 => .between 1 1 (fun _ _ => true)
  | n => .atSlot n (fun _ => true)

#guard match shared.diagnose req [0,1] [0,1,2,2] with
  | .conflict core => core == [0,1,2]
  | _ => false
#guard match shared.diagnose req [0,1] [0,4] with
  | .conflict core => core == [0,4]
  | _ => false
#guard match shared.diagnose req [0,1] [6,7] with
  | .invalid 6 => true
  | _ => false
#guard match plan.diagnose req [0,2] [7] with
  | .invalid 7 => true
  | _ => false
#guard match plan.diagnose req [0,2] [0] with
  | .impossible => true
  | _ => false
#guard match shared.diagnose req [0,0] [7] with
  | .duplicateSlots => true
  | _ => false
#guard match {shared with catalog := catalog ++ catalog}.diagnose req [0,0] [7] with
  | .duplicateIds => true
  | _ => false

private def accepts (a b r : Nat) : Bool :=
  match r with
  | 0 => a == 0
  | 1 => b != 0
  | 2 => (a == 0) == (b == 0)
  | 3 => a < b
  | 4 => a == 2
  | _ => b < a

-- Check both slot orders against every pair of catalog IDs, including repeated IDs.
private def verifyRequests (mask : Nat) (slots : List Nat) : Bool :=
  let requests := (List.range 6).filter mask.testBit
  let possible := fun rs => (List.range 3).any fun a =>
    (List.range 3).any fun b => (rs : List Nat).all (accepts a b)
  match shared.diagnose req slots requests with
  | .selected bs =>
    let ids := fun s => (bs.find? (·.1 == s)).map (·.2.id) |>.getD 3
    bs.map Prod.fst == slots && ids 0 < 3 && ids 1 < 3 &&
      requests.all (accepts (ids 0) (ids 1))
  | .conflict core =>
    !possible requests && !possible core && core.all fun r =>
      requests.contains r && possible (core.erase r)
  | _ => false

#guard (List.range 64).all fun n => verifyRequests n [0,1] && verifyRequests n [1,0]

private def pricePair : Assignment.Objective (Nat × Asset Nat Piece) := .additive (fun b => b.2.id)

private def verifyImpact (mask budget : Nat) (slots : List Nat) : Bool :=
  let requests := (List.range 6).filter mask.testBit
  let costs := fun rs => allSlots.flatMap fun a => allSlots.filterMap fun b =>
    if a+b ≤ budget && (rs : List Nat).all (accepts a b) then some (a+b) else none
  let prices := shared.requestCost req root slots [] [⟨pricePair,budget⟩] pricePair requests
  let reference := Assignment.compareCosts (fun rs =>
    let p := (shared.forRoot root).constrain req rs
    Assignment.minimizeWithin p.compatible (slots.map p.choices) [] [⟨pricePair,budget⟩] pricePair)
    requests
  prices == some reference &&
  match prices with
  | some (.priced initial bs total core) =>
    let idAt := fun s => (bs.find? (·.1 == s)).map (·.2.id) |>.getD 3
    initial == 0 && (costs requests).min? == some total && (costs core).min? == some total &&
      (core.isEmpty == (total == 0)) && bs.map Prod.fst == slots &&
      idAt 0 + idAt 1 == total && requests.all (accepts (idAt 0) (idAt 1)) &&
      core.all fun r => requests.contains r && (costs (core.erase r)).any (· < total)
  | some (.conflict core) =>
    (costs requests).isEmpty && (costs core).isEmpty &&
      core.all fun r => requests.contains r && !(costs (core.erase r)).isEmpty
  | _ => false

example : ((List.range 64).all fun mask => (List.range 5).all fun cap =>
    verifyImpact mask cap [0,1] && verifyImpact mask cap [1,0]) = true := by native_decide

#guard (shared.requestCost req root [0,1] [] [] pricePair [6]).isNone
#guard (shared.requestCost req root [0,0] [] [] pricePair []).isNone
#guard shared.requestCost req root [0,1] [] [] pricePair [] (fun _ => false) matches some .impossible
#guard shared.requestCost req root [0,1] [] [] pricePair [4,4] matches some (.priced 0 _ 2 [4])

private def pin (p : Nat × Nat) := Assignment.Restriction.pin id p.1 p.2
private def pinned := Assignment.requestCost (fun _ _ => true) pin [] [] (.additive id) [[1,2],[1,3]]

#guard pinned [] == some (.priced 2 [1,1] 2 [])
#guard pinned [(0,2),(1,3),(0,2)] == some (.priced 2 [2,3] 5 [(1,3),(0,2)])
#guard pinned [(0,1),(0,2)] == some (.conflict [(0,1),(0,2)])
#guard pinned [(2,1)] == none

-- A conflict check must stop at the first feasible solution even if the
-- original objective is positive on every assignment in that branch.
#guard Assignment.requestCost (fun _ _ => true) pin [] [] (.ofScore fun xs => xs.count 1)
    (List.replicate 40 [0,1]) [(0,1),(0,0)] == some (.conflict [(0,1),(0,0)])

-- Both pins together force the suffix. Dropping either leaves 2^38 choices
-- with a positive score below the original total.
private def cheaperSuffix (a b : Nat) := !(a == 1 && b == 2 || a == 3 && b == 4)
#guard Assignment.requestCost cheaperSuffix pin [] []
    (.ofScore fun xs => xs.count 1 + xs.count 3)
    ([[0,1],[0,3]] ++ List.replicate 38 [0,2,4]) [(0,1),(1,3)] ==
  some (.priced 0 ([1,3] ++ List.replicate 38 0) 2 [(0,1),(1,3)])

private def weight (r : Nat) : Nat := (r+1) % 5

#guard (shared.repair req weight [0,1] [0,1,2] []).isNone
#guard (shared.repair req weight [0,1] [] [6]).isNone
#guard (shared.repair req weight [0,1] [7] []).isNone
#guard (shared.repair req weight [0,0] [] []).isNone
#guard ({shared with catalog := catalog ++ catalog}.repair req weight [0,1] [] []).isNone
#guard (shared.repair req weight [0,1] [0,1] [2,4,2]).map Prod.snd == some ([2,4,2],6)
#guard (shared.repair req (fun _ => 1) [0,1] [] [3,5]).map Prod.snd == some ([5],1)
#guard (shared.repair req (fun _ => 1) [0,1] [] [5,3]).map Prod.snd == some ([3],1)
#guard (shared.repair req weight [] [] []).map Prod.snd == some ([],0)

private def verifyRepair (hard soft : Nat) (slots : List Nat) : Bool :=
  let required := (List.range 6).filter hard.testBit
  let prefs := (List.range 6).filter soft.testBit
  let valid := fun a b => required.all (accepts a b)
  let missed := fun a b => prefs.filter fun r => !accepts a b r
  let penalty := fun a b => ((missed a b).map weight).sum
  let everyPair := fun (p : Nat → Nat → Bool) =>
    (List.range 3).all fun a => (List.range 3).all fun b => p a b
  match shared.repair req weight slots required prefs with
  | none => everyPair fun a b => !valid a b
  | some (bs,unmet,total) =>
    let ids := fun s => (bs.find? (·.1 == s)).map (·.2.id) |>.getD 3
    bs.map Prod.fst == slots && ids 0 < 3 && ids 1 < 3 &&
      valid (ids 0) (ids 1) && unmet == missed (ids 0) (ids 1) &&
      total == penalty (ids 0) (ids 1) &&
      everyPair fun a b => !valid a b || total ≤ penalty a b

example : ((List.range 64).all fun h => (List.range 64).all fun s =>
    verifyRepair h s [0,1] && verifyRepair h s [1,0]) = true := by native_decide

end SelectionRequestsTest
