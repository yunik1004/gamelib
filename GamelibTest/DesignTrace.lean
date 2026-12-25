import Lean.Elab.Command
import Gamelib.Tactic.DesignTrace

namespace TraceExample

def base : Nat := 4
def cost := base * 2
abbrev allowed (n : Nat) := n ≥ cost
theorem ready : allowed 9 := by unfold allowed; decide
inductive Stance where | attack | defend
def bound := 5
partial def fits (n : Nat) : Bool := if n = 1000 then fits 0 else n ≤ bound
def bonus := 2
def fast (n : Nat) : Nat := n+bonus-2
@[implemented_by fast] def slow (n : Nat) : Nat := n
def runs (n : Nat) : Bool := fits (slow n)

end TraceExample

open Lean Gamelib.DesignDoc

private def duplicateSources : List Source :=
  [⟨"cost","first",["removed"]⟩,⟨"cost","second",[]⟩]
private def evidence : Row String := {key := "cost", label := "Price", content := .declaration}
#guard broken (attach duplicateSources [evidence]) ==
  [.missing "cost" "removed",.duplicate "cost"]
#guard (diff [] (attach duplicateSources [evidence])).toOption.isNone

run_cmd do
  let .ok rows := capture (← getEnv) [`TraceExample] [``TraceExample.Stance]
    | throwError "missing stance"
  let rev (n : Name) := (rows.find? (·.key == n.toString)).map Source.revision
  let some first := rev ``TraceExample.Stance.attack | throwError "missing first constructor"
  let some second := rev ``TraceExample.Stance.defend | throwError "missing second constructor"
  if first == second then throwError "constructor positions must affect revisions"

-- The capture follows the code that runs: the body of a `partial` definition and the target of `implemented_by`.
run_cmd do
  let .ok rows := capture (← getEnv) [`TraceExample] [``TraceExample.runs] | throwError "capture"
  for n in [``TraceExample.bound,``TraceExample.fast,``TraceExample.bonus] do
    unless rows.any (·.key == n.toString) do throwError "missed {n}"

run_cmd do
  let env ← getEnv
  let trace n := capture env [`TraceExample] [``TraceExample.ready,``TraceExample.ready] n
  let .ok rows := trace 4 | throwError "expected four declarations"
  unless rows.length == 4 do throwError "missed or repeated declaration"
  let .error (.budget _) := trace 3 | throwError "expected a cutoff"
  let .error (.outside _) := capture env [`TraceExample] [``Nat] | throwError "outside"
  let .error (.unknown _) := capture env [`TraceExample] [`TraceExample.unknown]
    | throwError "missing"
  let .ok saved := fromJson? (α := List Source) (toJson rows) | throwError "decode"
  unless saved == rows do throwError "changed during JSON round trip"
  let previous := saved.map fun x =>
    if x.key == "TraceExample.base" then {x with revision := "old"} else x
  let .ok changes := diff (attach previous) (attach rows) | throwError "broken references"
  unless changes.affected.contains ("TraceExample.ready",2) do
    throwError "unexpected dependency path {repr changes.affected}"
  let checks : Gamelib.RuleSuite String Nat :=
    ⟨[("TraceExample.allowed",⟨"cost",fun n => decide (TraceExample.allowed n)⟩),
      ("unrelated",⟨"other",fun _ => false⟩)]⟩
  let selected := checks.affected changes
  unless selected.audit [("low",7),("exact",8)] == [("low","TraceExample.allowed","cost")] do
    throwError "incorrect selection"

  let some src := rows.find? (·.key == "TraceExample.allowed") | throwError "source"
  let make (xs : List Nat) :=
    attach rows [src.checkedRow ⟨"cost",fun x => decide (TraceExample.allowed x)⟩
      "shop" toString xs]
  let .ok same := diff (make [8,9]) (make [8,9]) | throwError "unchanged inputs"
  unless same.affected.isEmpty do throwError "unexpected changes"
  let .ok changed := diff (make [8,9]) (make [9,8]) | throwError "changed inputs"
  unless changed.affected.contains ("TraceExample.ready",1) do throwError "missing dependent"

run_cmd do
  let env ← getEnv
  let search names onlyLaws := findSignatures env [`Gamelib.RuleSuite] names onlyLaws
  let hits := search [``Gamelib.RuleSuite,``Gamelib.DesignDoc.Comparison] false
  unless hits.contains ``Gamelib.RuleSuite.affected do throwError "missing definition"
  let laws := search [``Gamelib.RuleSuite.affected] true
  unless laws.contains ``Gamelib.RuleSuite.mem_affected do throwError "missing theorem"
  unless (search [``Gamelib.RuleSuite] true).all fun n => n != ``Gamelib.RuleSuite.affected do
    throwError "unexpected definition"
  unless (findSignatures env [`TraceExample] [``TraceExample.base]).isEmpty do
    throwError "unexpected body match"
  unless (findSignatures env [] []).isEmpty do throwError "expected empty namespace selection"
