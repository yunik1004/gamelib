import Gamelib.Verification.Evaluation.Json

open Lean Gamelib.Evaluation
namespace EvaluationJsonTest

def sword : Criterion := ⟨"sword", "Which hand?", ["left", "right"], ["left"]⟩
def color : Criterion := ⟨"color", "What color?", ["red", "blue"], ["blue"]⟩
def req : Request := ⟨"pose", "v2", "frame-7", [sword, color], ⟨["amy", "kai"], 1⟩⟩
def seen : Observation := ⟨"sword", .observed, "right", "The left hand is empty.", "frame 7"⟩
def ev : Evidence := ⟨"pose", "v2", "frame-7", "amy",
  [seen, ⟨"color", .uncertain, "", "Light reflects off the blade.", "frame 7"⟩]⟩

def roundTrip {α : Type} [ToJson α] [FromJson α] [DecidableEq α] (x : α) :=
  ((Json.parse (toJson x).compress >>= fromJson?).toOption == some x)

def rejects (α : Type) [FromJson α] (j : Json) :=
  (fromJson? (α := α) j).toOption.isNone

def requiresAll {α : Type} [ToJson α] [FromJson α] (x : α) : Bool :=
  let j := toJson x
  j.getObj?.toOption.any fun obj =>
    !obj.isEmpty && obj.keys.all fun key =>
      rejects α (.obj (obj.erase key)) && rejects α (j.setObjVal! key .null)

#guard requiresAll req && requiresAll req.policy && requiresAll sword
#guard requiresAll ev && requiresAll seen
#guard (req.validateEvidence ev).toOption.isSome
#guard roundTrip req && roundTrip ev
#guard roundTrip {seen with status := .missing, value := "", reason := "No sword in frame."}
#guard roundTrip {req with policy := ⟨[], 0⟩}
#guard (Json.parse "{\"key\":1,\"key\":2}").toOption.isNone
#guard rejects Request .null && rejects Evidence (.arr #[])
#guard rejects Request ((toJson req).setObjVal! "extra" true)
#guard rejects Request ((toJson req).setObjVal! "criteria" (toJson [(toJson sword).setObjVal! "hint" "left"]))
#guard rejects Request ((toJson req).setObjVal! "policy" ((toJson req.policy).setObjVal! "votes" true))
#guard rejects Criterion (Json.mkObj [("key", "sword"), ("question", "Which hand?"),
  ("choices", toJson ["left"])])
#guard rejects Criterion ((toJson sword).setObjVal! "accepted" (toJson [true]))
#guard [toJson (-1 : Int), "1", .null, toJson (1.5 : Float), true].all fun n =>
  rejects Policy ((toJson req.policy).setObjVal! "minVotes" n)
def votes (number : String) : Option Nat := do
  let value ← (Json.parse number).toOption
  let policy := (toJson req.policy).setObjVal! "minVotes" value
  let parsed : Request ← (fromJson? ((toJson req).setObjVal! "policy" policy)).toOption
  return parsed.policy.minVotes

#guard ["1", "1.0", "10e-1", "0.01E+2"].all fun s => votes s == some 1
#guard votes "9007199254740993.000" == some 9007199254740993
#guard votes "0e-999999999999999999999" == some 0
#guard ["-1.0", "11e-1", "1.0000000000000000001", "1e-999999999999999999999"].all
  fun s => (votes s).isNone

#guard rejects Evidence ((toJson ev).setObjVal! "accepted" (toJson ["blue"]))
#guard rejects Evidence ((toJson ev).setObjVal! "observations" (toJson [toJson seen,
  (toJson seen).setObjVal! "weight" (toJson 1)]))
#guard rejects Observation (Json.mkObj [("key", "sword"), ("status", "observed"),
  ("value", "right"), ("reason", "The left hand is empty.")])
#guard [toJson "Observed", "unknown", .null, Json.mkObj [("observed", .null)]].all fun s =>
  rejects Observation ((toJson seen).setObjVal! "status" s)

def prop (obj : Json) (key : String) := (obj.getObjValD "properties").getObjValD key

def closed (schema : Json) (keys : List String) : Bool :=
  schema.getObjValD "type" == toJson "object" &&
  schema.getObjValD "required" == toJson keys &&
  schema.getObjValD "additionalProperties" == toJson false &&
  (schema.getObjValD "properties").getObj?.toOption.any fun fields =>
    fields.size == keys.length && keys.all fields.contains

def response := req.responseSchema "amy"
def row := (prop response "observations").getObjValD "items"
#guard closed Request.schema ["requestId", "revision", "artifact", "criteria", "policy"]
#guard closed (prop Request.schema "policy") ["evaluators", "minVotes"]
#guard closed ((prop Request.schema "criteria").getObjValD "items") ["key", "question", "choices", "accepted"]
#guard closed response ["requestId", "revision", "artifact", "evaluator", "observations"]
#guard closed row ["key", "status", "value", "reason", "reference"]
#guard [("requestId", "pose"), ("revision", "v2"), ("artifact", "frame-7"), ("evaluator", "amy")].all
  fun (field, value) => (prop response field).getObjValD "enum" == toJson [value]
#guard (prop row "key").getObjValD "enum" == toJson ["sword", "color"]
#guard (prop row "status").getObjValD "enum" == toJson ["observed", "missing", "uncertain"]
#guard (prop row "value").getObjValD "enum" == toJson ["", "left", "right", "red", "blue"]
def alternate : Request :=
  {req with
    criteria := [{sword with accepted := ["right"]}, color]
    policy := ⟨["amy"], 1⟩}
#guard response == alternate.responseSchema "amy"
def repeated : Request :=
  {req with criteria := [sword, {sword with key := "shield"}]}
#guard (prop ((prop (repeated.responseSchema "kai") "observations").getObjValD "items") "value").getObjValD
  "enum" == toJson ["", "left", "right"]

-- The types of all fields of the answer.
#guard ["requestId","revision","artifact","evaluator"].all fun k => (prop response k).getObjValD "type" == toJson "string"
#guard (prop response "observations").getObjValD "type" == toJson "array"
#guard ["key","status","value","reason","reference"].all fun k => (prop row k).getObjValD "type" == toJson "string"
#guard ["key","question"].all fun k => (prop ((prop Request.schema "criteria").getObjValD "items") k).getObjValD "type" == toJson "string"
#guard (prop (prop Request.schema "policy") "minVotes").getObjValD "minimum" == toJson 0
end EvaluationJsonTest
