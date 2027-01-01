import Gamelib.Simulation.StrategyConvergence
import Gamelib.Verification.LoopRoute.Longest
import Gamelib.Verification.Modal
import Gamelib.Verification.Recovery.Analysis
import Gamelib.Verification.Assignment.Repair.Rows
import Gamelib.Verification.Save.Collision
import Gamelib.Physics.RotationSearch
import Gamelib.Verification.Branch.Decision
import Gamelib.Verification.Economy
import Gamelib.Verification.Model.LinearTime
import Gamelib.Verification.LoopRoute.Search
import Gamelib.Verification.Matching.Basic
import Gamelib.Verification.Orbit.Basic
import Gamelib.Verification.Production.Audit
import Gamelib.Verification.Reachability.Peak
import Gamelib.Verification.Reachability.Result

/-! Compare the status of heterogeneous verification runs. Keep the source
result for its witness, search bound, error detail or unresolved interval. -/

namespace Gamelib.Verification

/-- A witness answers the search question. It may demonstrate a design
failure. Exclusion rules out the requested witness in the model. A cutoff
covers only a bounded search. A budget or unresolved result leaves the
question open. Invalid input and a failed certificate are distinct errors. -/
inductive Outcome where
  | witness
  | excluded
  | cutoff
  | budget
  | unresolved
  | invalidInput
  | invalidCertificate
  deriving DecidableEq, Repr

namespace Outcome
variable {S A D V : Type}

/-- Does the result settle the query, independent of which answer is desirable? -/
def conclusive : Outcome → Bool
  | .witness | .excluded => true
  | _ => false

theorem conclusive_iff (o : Outcome) :
    o.conclusive ↔ o = .witness ∨ o = .excluded := by cases o <;> decide

def route : RouteResult A → Outcome
  | .found _ => .witness
  | .unreachable => .excluded
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

def report (r : RouteReport S A D) := route r.route

@[simp] theorem report_map {D' : Type} (f : D → D') (r : RouteReport S A D) :
    report (r.map f) = report r := by simp [report]

/-- For a certified route, a conclusive status decides existence at any depth. -/
theorem route_decides {valid : List A → Prop} {limit : Nat} {r : RouteResult A}
    (cert : RouteResult.Spec valid limit r) (done : (route r).conclusive) :
    route r = .witness ↔ ∃ path, valid path := by
  cases r with
  | found path => exact ⟨fun _ => ⟨path,cert.1⟩,fun _ => rfl⟩
  | unreachable => exact ⟨fun e => by contradiction,fun ⟨p,h⟩ => (cert p h).elim⟩
  | cutoff | invalidCertificate => contradiction

/-- A bounded trace search returns no proof of exclusion on a miss. -/
def search (candidate : Option A) : Outcome :=
  if candidate.isSome then .witness else .cutoff

@[simp] theorem search_conclusive (candidate : Option A) :
    (search candidate).conclusive = candidate.isSome := by cases candidate <;> rfl

def loop : LoopResult A → Outcome
  | .found _ _ => .witness
  | .unreachable => .excluded
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

/-- A peak through the limit may have a path but does not settle the global maximum. -/
def peak : PeakResult V A → Outcome
  | .exact _ _ => .witness
  | .throughLimit _ _ => .cutoff
  | .invalidCertificate => .invalidCertificate

/-- Ask whether the specified row can win. -/
def branch : BranchResult A → Outcome
  | .selected _ => .witness
  | .shadowed _ | .disabled => .excluded
  | .cutoff => .cutoff
  | .unknownRow => .invalidInput
  | .invalidCertificate => .invalidCertificate

/-- Detect a stop or a cycle. The stop reason stays in the orbit result. -/
def orbit : Orbit.Result S D → Outcome
  | .cycle _ _ _ | .stopped _ _ _ => .witness
  | .cutoff _ => .cutoff

/-- Ask whether an assignment exists. -/
def matching : MatchResult → Outcome
  | .assigned _ => .witness
  | .shortage _ | .overload _ => .excluded
  | .invalidInput => .invalidInput
  | .invalidCertificate => .invalidCertificate

/-- Ask whether the starting cash can grow without bound. -/
def cash : CashResult A → Outcome
  | .gain _ _ => .witness
  | .bounded _ _ => .excluded
  | .stateLimit => .budget
  | .negativeCash => .invalidInput
  | .invalidCertificate => .invalidCertificate

def production : ProductionResult A → Outcome
  | .growth _ _ _ => .witness
  | .bounded _ => .excluded
  | .stateLimit => .budget
  | .invalidCertificate => .invalidCertificate

/-- Classify a temporal countertrace query. A witness refutes the property. -/
def temporal : Except TemporalError (Option (Lasso S)) → Outcome
  | .ok (some _) => .witness
  | .ok none => .excluded
  | .error (.budget _) => .budget
  | .error .invalidModel | .error .unknownStart => .invalidInput
  | .error .invalidWitness => .invalidCertificate

theorem temporal_excluded_iff (q : Except TemporalError (Option (Lasso S))) :
    temporal q = .excluded ↔ q = .ok none := by
  cases q with
  | ok x => cases x <;> simp [temporal]
  | error e => cases e <;> simp [temporal]

/-- Preserve uncertainty in the rational rotating-sphere search. -/
def contact : Motion.RotationSearch.Result → Outcome
  | .hit _ => .witness
  | .clear => .excluded
  | .unresolved _ _ => .unresolved

theorem contact_conclusive_iff (r : Motion.RotationSearch.Result) :
    (contact r).conclusive ↔ r = .clear ∨ ∃ t, r = .hit t := by
  cases r <;> simp [contact,conclusive]

/-- Ask whether two reachable states collide under the save codec. -/
def collision : SaveCodec.CollisionResult A → Outcome
  | .found _ _ => .witness
  | .unreachable => .excluded
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

/-- Ask whether callers can stack without bound. -/
def nesting : NestingResult A → Outcome
  | .unbounded _ _ => .witness
  | .bounded _ _ => .excluded
  | .throughLimit _ _ => .cutoff
  | .invalidCertificate => .invalidCertificate

/-- Ask whether a qualifying run can continue without bound. -/
def unboundedRun : RunResult A → Outcome
  | .unbounded _ _ => .witness
  | .longest _ _ => .excluded
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

/-- Ask whether a repair exists, allowing unmet preferences. -/
def repair : Assignment.RepairResult A D → Outcome
  | .assigned _ _ _ => .witness
  | .impossible => .excluded
  | .invalidRow _ => .invalidInput

/-- Search for a reachable state with no recovery path. -/
def trap [BEq S] [Hashable S] : RecoveryResult S A → Outcome
  | .trapped _ => .witness
  | .safe _ => .excluded
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

/-- An inactive trigger excludes a triggered trap, but does not witness recovery. -/
def triggeredTrap [BEq S] [Hashable S] : ConditionalRecovery S A → Outcome
  | .trapped _ => .witness
  | .safe _ _ | .inactive => .excluded
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

theorem triggeredTrap_excluded_iff [BEq S] [Hashable S] (r : ConditionalRecovery S A) :
    triggeredTrap r = .excluded ↔ r = .inactive ∨ ∃ path distances, r = .safe path distances := by
  cases r <;> simp [triggeredTrap]

/-- Search for an opening that misses the settlement deadline. -/
def unsettled : Population.Settlement A → Outcome
  | .failed _ => .witness
  | .passed => .excluded
  | .cutoff => .cutoff
  | .invalidRoster => .invalidInput

end Outcome
end Gamelib.Verification
