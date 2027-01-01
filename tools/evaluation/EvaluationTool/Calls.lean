import EvaluationTool.Session

/-! Count, limit and show calls. A dry run shows every prompt and every answer schema, and it calls no provider. -/

namespace EvaluationTool
open Lean System Gamelib.Evaluation

/-- Stop before the first call above the cap. A failed call counts too, because the provider may have charged it. -/
def capped (most : Nat) (used : IO.Ref Nat) (ask : Ask) : Ask := fun engine prompt schema model timeout images => do
  let n ← used.get
  ensure (n < most) s!"The cap of {most} calls is reached"
  used.set (n+1)
  ask engine prompt schema model timeout images

/-- The bytes that the tool gives to a provider for one call. The provider adds its own instructions. -/
def callBytes (prompt : String) (schema : Json) : Nat := prompt.utf8ByteSize + schema.compress.utf8ByteSize

def endpointName (engine : String) (model : Option String) : String :=
  match model with
  | some m => s!"{engine}:{m}"
  | none => s!"{engine} with its default model"

/-- Show one call. -/
def showCall (say : String → IO Unit) (number : Nat) (who engine : String) (model : Option String) (prompt : String) (schema : Json) : IO Unit := do
  say s!"--- call {number}: {who}, {endpointName engine model}, {callBytes prompt schema} bytes ---"
  say prompt
  say s!"schema: {schema.compress}"

/-- The task and the passage in the last line of a prompt of `Session.collect`. -/
def promptPayload (prompt : String) : IO (Json × String) := do
  let payload ← parseJson ((prompt.splitOn "\n").getLast?.getD "")
  return (payload.getObjValD "task", (payload.getObjValAs? String "text").toOption.getD "")

/-- Evidence in which each criterion is missing, for a question without an answer. -/
def missingEvidence (prompt reason : String) : IO Evidence := do
  let (task,_) ← promptPayload prompt
  let keys ← (← IO.ofExcept (task.getObjValD "criteria").getArr?).toList.mapM fun c => IO.ofExcept (c.getObjValAs? String "key")
  let field := fun name => IO.ofExcept (task.getObjValAs? String name)
  return Evidence.mk (← field "requestId") (← field "revision") (← field "artifact") (← field "evaluator") (keys.map fun k => ⟨k,.missing,"",reason,""⟩)

/-- Show the call and answer that all evidence is missing. Count the calls and the bytes. -/
def dryAsk (say : String → IO Unit) (seen : IO.Ref (Nat × Nat)) : Ask := fun engine prompt schema model _ _ => do
  let answer ← missingEvidence prompt "Dry run."
  let (calls,bytes) ← seen.get
  showCall say (calls+1) s!"judge {answer.evaluator}" engine model prompt schema
  seen.set (calls+1,bytes+callBytes prompt schema)
  return toJson answer

/-- Ask one time, and a second time after an answer that nobody can read if `spare` allows it. The second prompt names the fault. The errors come with the answer, if there is one. An error without an
answer stops the run. -/
def askTwice (ask : Ask) (spare : IO.Ref Nat) (valid : Json → Except String Unit) (engine prompt : String) (schema : Json) (model : Option String) (timeout : Nat) (images : Array FilePath) :
    IO (Option Json × List String) := do
  let once (prompt : String) : IO (Except String Json) := do
    try
      let a ← ask engine prompt schema model timeout images
      return (valid a).map fun _ => a
    catch e => if isMalformed e then return .error e.toString else throw e
  match ← once prompt with
  | .ok a => return (some a,[])
  | .error first =>
    if (← spare.get) == 0 then return (none,[first])
    spare.modify (·-1)
    match ← once s!"Your last answer to this task did not have the shape of the schema ({(first.take 300).toString}). Return only the object of the schema.\n\n{prompt}" with
    | .ok a => return (some a,[first])
    | .error second => return (none,[first,second])

/-- Ask a question of `Session.collect` up to two times. Without a readable answer the evidence is missing, and the run goes on. -/
def patient (spare : IO.Ref Nat) (ask : Ask) : Ask := fun engine prompt schema model timeout images => do
  let blank ← missingEvidence prompt ""
  let valid (j : Json) : Except String Unit := do
    let e : Evidence ← fromJson? j
    unless e.requestId == blank.requestId && e.revision == blank.revision && e.artifact == blank.artifact && e.evaluator == blank.evaluator &&
        e.observations.map (·.key) == blank.observations.map (·.key) do
      throw "the answer names another task"
  match ← askTwice ask spare valid engine prompt schema model timeout images with
  | (some a,_) => return a
  | (none,l) => return toJson (← missingEvidence prompt s!"No readable answer: {((l.getLastD "").take 200).toString}")

/-- A quote that does not stand in the passage makes the answer uncertain and keeps the run alive. The reason holds the original answer. -/
def forgiving (ask : Ask) : Ask := fun engine prompt schema model timeout images => do
  let answer ← ask engine prompt schema model timeout images
  let (_,passage) ← promptPayload prompt
  let ev : Evidence ← IO.ofExcept (fromJson? answer)
  return toJson {ev with observations := ev.observations.map fun (o : Observation) =>
    if o.status == Status.observed && (isBlank o.reference || !passage.contains o.reference) then
      {o with status := Status.uncertain, value := "", reference := "", reason := s!"Wrong quote for the answer '{o.value}': '{o.reference}'. {o.reason}"}
    else o}

/-! ## Calls that a run keeps -/

/-- One question with the name of its file. -/
structure Call where
  id : String
  who : Endpoint
  prompt : String
  schema : Json
  /-- Why the answer cannot be read. -/
  valid : Json → Except String Unit := fun _ => .ok ()

private def callFile (out : FilePath) (c : Call) : FilePath := out / "calls" / s!"{c.id}.json"

/-- The saved answer of a call: `none` if it was never asked, and `some none` if no readable answer came. -/
def savedAnswer (out : FilePath) (c : Call) : IO (Option (Option Json)) := do
  let file := callFile out c
  unless ← file.pathExists do return none
  let j ← readJson file
  ensure (j.getObjValD "prompt" == Json.str c.prompt && j.getObjValD "schema" == c.schema) s!"The saved call {c.id} belongs to another run"
  match j.getObjVal? "answer" with
  | .ok a =>
    IO.ofExcept (c.valid a)
    return some (some a)
  | .error _ => return some none

/-- Use the saved answer, or ask up to two times and save the answer at once. A second failure is saved as no answer. Without any answer the run stops, and the same command goes on. -/
def askSaved (ask : Ask) (timeout : Nat) (spare : IO.Ref Nat) (out : FilePath) (c : Call) : IO (Option Json) := do
  if let some a ← savedAnswer out c then return a
  let (answer,errors) ← askTwice ask spare c.valid c.who.1 c.prompt c.schema c.who.2 timeout #[]
  let file := callFile out c
  let temporary := file.withExtension "tmp"
  writeJson temporary (Json.mkObj ([("provider",Json.str c.who.1),("model",toJson c.who.2),("prompt",Json.str c.prompt),("schema",c.schema),("errors",toJson errors)] ++
    answer.toList.map fun a => ("answer",a)))
  IO.FS.rename temporary file
  return answer

/-- The number of saved calls. -/
def savedCalls (out : FilePath) : IO Nat := do
  let dir := out / "calls"
  unless ← dir.pathExists do return 0
  return (← dir.readDir).countP fun f => f.path.extension == some "json"

end EvaluationTool
