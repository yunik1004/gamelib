import EvaluationTool.Runner

/-! Parse CLI arguments and prepare requests for callers that exchange JSON over stdin. -/

namespace EvaluationTool
open Lean System Gamelib.Evaluation

def bridge (args : List String) (input : Json) : IO Json := do
  match args with
  | ["schema"] => return Request.schema
  | ["prepare"] | ["isolate"] =>
    let req ← readRequest input
    let tasks ← req.policy.evaluators.mapM fun voter => do
      (questions req (args == ["isolate"])).mapM fun part => do
        let task ← IO.ofExcept (part.task voter)
        pure (Json.mkObj [("task", task), ("schema", part.responseSchema voter)])
    return toJson tasks.flatten
  | ["evaluate"] =>
    let req ← readRequest (← IO.ofExcept (input.getObjVal? "request"))
    let batch ← IO.ofExcept (input.getObjVal? "evidence")
    return toJson (← IO.ofExcept (req.evaluateJson batch))
  | _ => throw (IO.userError "Expected schema, prepare, isolate or evaluate")

def usage : String := "evaluate REQUEST ARTIFACT --judge ID=codex[:MODEL] --out DIRECTORY\n" ++
  "  [--judge ID=claude[:MODEL] ...] [--resume] [--strict [--quote-words MIN MAX]]\n" ++
  "  [--isolate] [--excerpts FILE] [--timeout SECONDS]\n" ++
  "evaluate --replay ROUND [--timeout SECONDS]\n" ++
  "evaluate compare [--expected FILE] ROUND...\n" ++
  "evaluate schema | prepare | isolate | evaluate"

structure Options where
  config : Config := {}
  out : Option FilePath := none
  replayDir : Option FilePath := none
  timeoutSet : Bool := false
  paths : List FilePath := []

private def natural (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "Expected a natural number")
  return n

private def assignment (s : String) : IO (String × Endpoint) := do
  let engine :: rest := (s.splitOn "=").reverse | throw (IO.userError "Invalid judge")
  let name := String.intercalate "=" rest.reverse
  ensure (!name.isEmpty) "Use --judge ID=provider[:model]"
  return (name, ← endpoint engine)

def options : List String → Options → IO Options
  | [], o => do
    ensure (o.config.timeout > 0) "Use a positive timeout"
    checkQuoteWords o.config.strict o.config.quoteWords
    if o.replayDir.isSome then
      let c := o.config
      ensure (o.paths.isEmpty && o.out.isNone && c.panel.isEmpty &&
        !c.resume && !c.strict && !c.isolate && c.excerpts.isNone) "Use --replay alone"
    else ensure (o.paths.length == 2 && o.out.isSome) usage
    return o
  | "--judge" :: arg :: rest, o => do
    let panel := o.config.panel ++ [← assignment arg]
    options rest {o with config.panel := panel}
  | "--out" :: dir :: rest, o => do
    ensure o.out.isNone "Supply --out only once"
    options rest {o with out := some dir}
  | "--replay" :: dir :: rest, o => do
    ensure o.replayDir.isNone "Supply --replay only once"
    options rest {o with replayDir := some dir}
  | "--timeout" :: n :: rest, o => do
    ensure (!o.timeoutSet) "Supply --timeout only once"
    options rest {o with config.timeout := ← natural n, timeoutSet := true}
  | "--excerpts" :: path :: rest, o => do
    ensure o.config.excerpts.isNone "Supply --excerpts only once"
    options rest {o with config.excerpts := some path}
  | "--resume" :: rest, o => options rest {o with config.resume := true}
  | "--strict" :: rest, o => options rest {o with config.strict := true}
  | "--quote-words" :: lo :: hi :: rest, o => do
    ensure o.config.quoteWords.isNone "Supply --quote-words only once"
    options rest {o with config.quoteWords := some (← natural lo, ← natural hi)}
  | "--isolate" :: rest, o => options rest {o with config.isolate := true}
  | arg :: rest, o => do
    ensure (!arg.startsWith "--") s!"Unknown or incomplete option: {arg}"
    options rest {o with paths := o.paths ++ [FilePath.mk arg]}

def run (ask : Ask) (args : List String)
    (version : Version := fun _ _ => pure "injected") : IO Report := do
  let o ← options args {}
  if let some dir := o.replayDir then return (← replay dir o.config.timeout).2
  let ([source, artifact], some out) := (o.paths, o.out) | throw (IO.userError usage)
  evaluate ask o.config source artifact out version

def comparisonArgs : List String → List FilePath → Option FilePath →
    IO (List FilePath × Option FilePath)
  | [], files, expected => pure (files.reverse, expected)
  | "--expected" :: path :: rest, files, none => comparisonArgs rest files (some path)
  | arg :: rest, files, expected => do
    ensure (!arg.startsWith "--") "Expected compare [--expected FILE] ROUND..."
    comparisonArgs rest (arg :: files) expected

end EvaluationTool
