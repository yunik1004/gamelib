import Gamelib.Verification.Evaluation.Basic
import Lean.Data.Json

/-! Encode evaluation requests and evidence. Require all fields and reject
unknown fields at each level. After decoding, call `Request.validate` or
`Request.validateEvidence` to check the contents. -/

namespace Gamelib.Evaluation
open Lean

deriving instance ToJson for Status, Criterion, Policy, Request, Observation, Evidence

instance : FromJson Status where
  fromJson? j := do
    match ← j.getStr? with
    | "observed" => return .observed
    | "missing" => return .missing
    | "uncertain" => return .uncertain
    | _ => throw "expected observed, missing or uncertain"

private abbrev Fields := List (String × Json)

private def recordSchema (fields : Fields) : Json :=
  Json.mkObj [("type", "object"), ("properties", Json.mkObj fields),
    ("required", toJson (fields.map Prod.fst)), ("additionalProperties", false)]

private def textSchema := Json.mkObj [("type", "string")]

private def strings (values : List String) :=
  Json.mkObj [("type", "string"), ("enum", toJson values)]

private def arrayOf (item : Json) := Json.mkObj [("type", "array"), ("items", item)]

private def criterionFields : Fields :=
  [("key", textSchema), ("question", textSchema),
   ("choices", arrayOf textSchema), ("accepted", arrayOf textSchema)]

private def policyFields : Fields :=
  [("evaluators", arrayOf textSchema),
   ("minVotes", Json.mkObj [("type", "integer"), ("minimum", toJson 0)])]

private def requestFields : Fields :=
  [("requestId", textSchema), ("revision", textSchema), ("artifact", textSchema),
   ("criteria", arrayOf (recordSchema criterionFields)), ("policy", recordSchema policyFields)]

private def observationFields (key value : Json) : Fields :=
  [("key", key), ("status", strings ["observed", "missing", "uncertain"]),
   ("value", value), ("reason", textSchema), ("reference", textSchema)]

private def evidenceFields (id revision artifact evaluator key value : Json) : Fields :=
  [("requestId", id), ("revision", revision), ("artifact", artifact), ("evaluator", evaluator),
   ("observations", arrayOf (recordSchema (observationFields key value)))]

/-- JSON Schema for the request. Check the voting policy and criteria with
`Request.validate` after decoding. -/
def Request.schema := recordSchema requestFields

/-- Generate the response schema for one evaluator of a valid request.
Bind the four identity fields and limit keys to the requested criteria.
Include all choices and the empty string in one value list.
Keep accepted answers and voting rules private.
Call `Request.validateEvidence` to check key coverage, per-key choices,
status rules and evaluator membership. -/
def Request.responseSchema (req : Request) (evaluator : String) : Json :=
  let values := distinctFirst ("" :: req.criteria.flatMap Criterion.choices)
  recordSchema (evidenceFields (strings [req.requestId]) (strings [req.revision])
    (strings [req.artifact]) (strings [evaluator]) (strings (req.criteria.map Criterion.key))
    (strings values))

private def checkFields (j : Json) (fields : Fields) : Except String Unit := do
  let obj ← j.getObj?
  for key in obj.keys do
    unless fields.any (·.1 == key) do throw s!"unexpected field '{key}'"

private def field {α : Type} [FromJson α] (j : Json) (key : String) : Except String α := do
  let value ← j.getObjVal? key
  (fromJson? value).mapError fun msg => s!"{key}: {msg}"

instance : FromJson Criterion where
  fromJson? j := do
    checkFields j criterionFields
    return ⟨← field j "key", ← field j "question", ← field j "choices", ← field j "accepted"⟩

/-- Accept any nonnegative integer value, including `1.0` and `10e-1`.
Check the scale before computing a power of ten. For a positive integer,
the mantissa must be at least `10^e ≥ 2^(3*e)`. -/
private def voteCount (num : JsonNumber) : Except String Nat := do
  let error := "minVotes: expected a nonnegative integer"
  if num.mantissa < 0 then throw error
  let n := num.mantissa.toNat
  if n == 0 || num.exponent == 0 then return n
  if num.exponent > n.log2 / 3 then throw error
  let scale := 10 ^ num.exponent
  if n % scale != 0 then throw error
  return n / scale

instance : FromJson Policy where
  fromJson? j := do
    checkFields j policyFields
    return ⟨← field j "evaluators", ← voteCount (← field j "minVotes")⟩

instance : FromJson Request where
  fromJson? j := do
    checkFields j requestFields
    return ⟨← field j "requestId", ← field j "revision", ← field j "artifact",
      ← field j "criteria", ← field j "policy"⟩

instance : FromJson Observation where
  fromJson? j := do
    checkFields j (observationFields textSchema textSchema)
    return ⟨← field j "key", ← field j "status", ← field j "value",
      ← field j "reason", ← field j "reference"⟩

instance : FromJson Evidence where
  fromJson? j := do
    checkFields j (evidenceFields textSchema textSchema textSchema textSchema textSchema textSchema)
    return ⟨← field j "requestId", ← field j "revision", ← field j "artifact",
      ← field j "evaluator", ← field j "observations"⟩

end Gamelib.Evaluation
