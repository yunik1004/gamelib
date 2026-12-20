import Gamelib.Simulation.StepCheck
import Gamelib.Logic.RuleSuite
import Gamelib.Tactic.DesignTrace
import Gamelib.Tactic.Logic
import Lean.Elab.Command
import Lean.Elab.Tactic.Omega

/-! Prove combined game checks and report named counterexamples during elaboration. -/

attribute [game_simps]
  Gamelib.RuleSuite.valid_mk
  Gamelib.RuleSuite.on_iff
  Gamelib.RuleSuite.combine_iff
  Gamelib.RuleSuite.audit_empty_iff
  Gamelib.RuleSuite.mem_repairs
  Gamelib.DesignDoc.mem_repairs

/-- Reduce game rules and close finite or linear arithmetic goals. Supply local
definitions as in `game_verify [shop, price]`. -/
macro "game_verify" "[" defs:ident,* "]" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) [game_simps, $[$defs:ident],*] <;>
    first | assumption | decide | omega))

namespace Gamelib.RuleSuite
open Lean

/-- Use with `run_cmd` to reject the first counterexample. An empty sample
or suite is an error. A successful command checks only the listed cases. -/
def guardCases {K D A : Type} [ToString K] [ToString A] (suite : RuleSuite K D)
    (cases : List (A × D)) : Elab.Command.CommandElabM Unit := do
  if suite.rules.isEmpty then throwError "game check has no rules"
  if cases.isEmpty then throwError "game check has no cases"
  for (a,d) in cases do
    for (k,r) in suite.rules do
      unless r.test d do
        throwError "case '{toString a}' failed rule '{toString k}': {r.message}"

/-- Validate the original suite and cases even when the selection is empty.
Return the number of selected rules. Zero means that no rule key matched. -/
def guardAffected {K D A : Type} [DecidableEq K] [Hashable K] [ToString K] [ToString A]
    (suite : RuleSuite K D) (delta : DesignDoc.Comparison K)
    (cases : List (A × D)) : Elab.Command.CommandElabM Nat := do
  let selected := suite.affected delta
  if suite.rules.isEmpty || cases.isEmpty then suite.guardCases cases
  if !selected.rules.isEmpty then
    selected.guardCases cases
  return selected.rules.length

end Gamelib.RuleSuite

namespace Gamelib.DesignDoc.Review
open Lean

/-- Run all checks and return a source snapshot. To select affected rules,
supply the snapshot from a previous successful check. The first failure
shows the case, its index and a shortest path to a change.
Supply `render` to show the input. Run all checks after a change to the
namespaces, external inputs or toolchain. Fingerprints can collide. -/
def guardChanges {D : Type} (review : Review D) (scopes : List Name)
    (previous : List Source := []) (render : D → String := fun _ => "")
    (budget : Nat := 10000)
    (witness : Domain D := by run_tac Gamelib.DesignDoc.Review.Domain.resolve) :
    Elab.Command.CommandElabM (List Source) := do
  let current ← match review.snapshot (← getEnv) scopes budget witness with
    | .ok rows => pure rows
    | .error e => throwError "cannot trace game checks: {repr e}"
  let old := attach previous
  let new := attach current
  let delta ← match diff old new with
    | .ok delta => pure delta
    | .error e => throwError "invalid game check dependencies: {repr e}"
  let selected := review.suite.affected delta
  if selected.rules.isEmpty then return current
  for (label,d) in review.cases.value, i in [:review.cases.value.length] do
    for (key,rule) in selected.rules do
      unless rule.test d do
        let detail := render d
        let value := if detail.isEmpty then "" else s!"\ninput: {detail}"
        let path := (delta.paths old new).find? (·.key == key)
        let route := match path with
          | some p => String.intercalate " -> " (key :: p.via)
          | none => key
        throwError "case '{label}' at index {i} failed rule '{key}': {rule.message}{value}\nreview path: {route}"
  return current

end Gamelib.DesignDoc.Review

namespace Gamelib.System

/-- Run a nonempty scenario during elaboration. Report the source key,
zero-based row and observed input response at the first mismatch. -/
def guardSteps {S A E K V : Type} [DecidableEq V] [ToString K] [Repr V]
    (game : System S A E) (observe : Change S E → V) (rows : List (StepCheck K A V)) :
    Lean.Elab.Command.CommandElabM Unit := do
  if rows.isEmpty then throwError "scenario has no steps"
  match game.checkSteps observe rows with
  | .ok _ => pure ()
  | .error f =>
    let showResult := fun (v : Option V) => match v with
      | none => "rejection"
      | some x => "acceptance with " ++ reprStr x
    throwError "step {f.index} '{toString f.row.key}' expected {showResult f.row.expected}, got {showResult f.actual}"

end Gamelib.System
