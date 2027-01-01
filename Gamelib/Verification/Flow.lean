import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.Lookup
import Gamelib.Core.Grouping.Hashed
import Gamelib.Space.Reverse
import Gamelib.Verification.Model.Progress
import Gamelib.Verification.Flow.Basic
import Gamelib.Verification.Flow.Route.Indexed
import Gamelib.Verification.Flow.Route.Search
import Gamelib.Verification.Reachability.Result
import Std.Data.HashSet

/-! Audit a transition table and replay shortest paths into stranded regions. This module gives the compiler an
indexed version of `audit`, `reachableStates`, `findStranded` and `diagnoseStranded`. -/

namespace Gamelib.Transitions
variable {S A : Type} [DecidableEq S] [DecidableEq A] (edges : Transitions S A)
  [Hashable S] [Hashable A]

private theorem contains_ofList {K : Type} [DecidableEq K] [Hashable K] (xs : List K) :
    (Std.HashSet.ofList xs).contains = xs.contains := by
  funext x
  simp

private def nodesFor (states : List S) (start : S) (goals : List S) :=
  distinctFirst (start :: goals ++ edges.flatMap (fun e => [e.source,e.target]) ++ states)

private def missedFrom (net : Network S) (nodes : List S) (start : S) :=
  Std.HashSet.ofList (net.unreachable start nodes nodes.length)

private def trapsIn (net : Network S) (nodes goals : List S) (missed : Std.HashSet S) :=
  let stuck := Std.HashSet.ofList (net.cannotReach nodes goals)
  nodes.filter fun s => !missed.contains s && stuck.contains s

-- Count duplicate bindings and check escape routes without retaining successive layers.
private def auditIndexed (states : List S) (start : S) (goals : List S) : Audit S A :=
  let keys := edges.map fun e => (e.source,e.action)
  let counts := countByKey id keys
  let nodes := edges.nodesFor states start goals
  let net := edges.index.effective
  let declared := Std.HashSet.ofList states
  let missed := missedFrom net nodes start
  { collisions := (distinctFirst keys).filter fun k => counts[k]?.getD 0 > 1
    undeclared := nodes.filter (!declared.contains ·)
    unreachable := (distinctFirst states).filter missed.contains
    stranded := trapsIn net nodes goals missed }

private theorem auditIndexed_eq (states : List S) (start : S) (goals : List S) :
    edges.auditIndexed states start goals = edges.audit states start goals := by
  have counts (keys : List (S × A)) (k : S × A) :
      (countByKey id keys)[k]?.getD 0 = keys.count k := by
    simpa using countByKey_lookup id keys k
  simp only [auditIndexed,nodesFor,missedFrom,trapsIn,audit,auditNodes,repeatedValues,distinctFirst_eq,
    index_effective,contains_ofList,counts,Audit.mk.injEq,true_and]
  apply List.filter_congr
  intro s hs
  have closed := edges.closed_auditNodes states start goals
  have cannot := edges.effective.mem_cannotReach _ closed goals s
  have escape := mem_last_layersTo _ _ closed goals s hs
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  unfold auditNodes at cannot escape
  rw [cannot,escape]
  exact and_congr_right fun _ => and_iff_right hs

@[csimp] private theorem audit_eq_indexed : @audit = @auditIndexed := by
  funext S A _ _ edges _ _ states start goals
  exact (edges.auditIndexed_eq states start goals).symm

/-- Share the index with other operations on the same table. Pass `edges.index`
so the state list and transition lookups describe the same rows. -/
def Internal.regionFrom (idx : Index S A) (start : S) :=
  let nodes := edges.nodesFor [] start []
  let missed := missedFrom idx.effective nodes start
  nodes.filter fun s => !missed.contains s

theorem Internal.regionFrom_eq (start : S) :
    Internal.regionFrom edges edges.index start = edges.reachableStates start := by
  simp only [Internal.regionFrom,reachableStates,auditNodes,nodesFor,
    missedFrom,distinctFirst_eq,index_effective,contains_ofList]

private def regionIndexed (start : S) : List S := Internal.regionFrom edges edges.index start

@[csimp] private theorem reachableStates_eq_indexed : @reachableStates = @regionIndexed := by
  funext S A _ _ edges _ _ start
  exact (Internal.regionFrom_eq edges start).symm

-- Search only for reachable traps. If none exist, even a zero limit can rule
-- out every entry path. Collision and undeclared-state reports are unnecessary.
private def entryToTrap (idx : Index S A) (start : S) (goals : List S) (limit : Nat) :=
  let nodes := edges.nodesFor [] start goals
  let net := idx.effective
  let traps := trapsIn net nodes goals (missedFrom net nodes start)
  if traps.isEmpty then RouteResult.unreachable
  else idx.findRoute start limit (Std.HashSet.ofList traps).contains

private def findStrandedIndexed (start : S) (goals : List S) (limit : Nat) : RouteResult A :=
  edges.entryToTrap edges.index start goals limit

private theorem findStrandedIndexed_eq (start : S) (goals : List S) (limit : Nat) :
    edges.findStrandedIndexed start goals limit = edges.findStranded start goals limit := by
  let traps := (edges.auditIndexed [] start goals).stranded
  change (if traps.isEmpty then RouteResult.unreachable
    else edges.index.findRoute start limit (Std.HashSet.ofList traps).contains) = _
  simp only [traps,auditIndexed_eq,contains_ofList,index_findRoute,findStranded]

@[csimp] private theorem findStranded_eq_indexed : @findStranded = @findStrandedIndexed := by
  funext S A _ _ edges _ _ start goals limit
  exact (edges.findStrandedIndexed_eq start goals limit).symm

-- Reuse one index to find the entry path, replay it and list the reachable states.
private def diagnoseStrandedIndexed (start : S) (goals : List S) (limit : Nat) :
    RouteReport S A (List S) :=
  let idx := edges.index
  match edges.entryToTrap idx start goals limit with
  | .found path =>
    match idx.follow start path with
    | some s => .found path s (Internal.regionFrom edges idx s)
    | none => .invalidCertificate
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

@[csimp] private theorem diagnoseStranded_eq_indexed : @diagnoseStranded = @diagnoseStrandedIndexed := by
  funext S A _ _ edges _ _ start goals limit
  symm
  have entry := edges.findStrandedIndexed_eq start goals limit
  unfold findStrandedIndexed at entry
  have region : Internal.regionFrom edges edges.index = edges.reachableStates :=
    funext (Internal.regionFrom_eq edges)
  simp only [diagnoseStrandedIndexed,entry,index_follow,region,diagnoseStranded]
  cases edges.findStranded start goals limit with
  | found path => cases edges.follow start path <;> rfl
  | _ => rfl

end Gamelib.Transitions
