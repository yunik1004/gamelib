import Gamelib.Verification.Evaluation.Json
import Gamelib.Verification.Evaluation.Policy

/-! Prepare a task for an external evaluator and compute a report from
its observations. This module runs no external commands. -/

namespace Gamelib.Evaluation
open Lean

deriving instance ToJson for Verdict

instance : ToJson Result where
  toJson result :=
    let votes := result.votes.map fun (name,obs) =>
      Json.mkObj [("evaluator", toJson name), ("observation", toJson obs)]
    Json.mkObj [("key", toJson result.key), ("verdict", toJson result.verdict),
      ("votes", toJson votes)]

deriving instance ToJson for Report

/-- Export one task without the accepted choices, the other evaluator IDs
or the quorum. Use neutral names and questions to avoid revealing answers. -/
def Request.task (req : Request) (evaluator : String) : Except String Json := do
  req.validate
  unless req.policy.evaluators.contains evaluator do throw s!"unknown evaluator '{evaluator}'"
  let questions := req.criteria.map fun c =>
    Json.mkObj [("key", toJson c.key), ("question", toJson c.question),
      ("choices", toJson c.choices)]
  return Json.mkObj [("requestId", toJson req.requestId), ("revision", toJson req.revision),
    ("artifact", toJson req.artifact), ("evaluator", toJson evaluator),
    ("criteria", toJson questions)]

/-- Decode an array of responses, validate their identities and contents,
and apply the local policy. Never accept a verdict from a provider. -/
def Request.evaluateJson (req : Request) (batch : Json) : Except String Report := do
  req.evaluate (← fromJson? batch)

end Gamelib.Evaluation
