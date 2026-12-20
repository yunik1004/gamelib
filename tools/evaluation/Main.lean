import EvaluationTool.Command
import EvaluationTool.Compare
import EvaluationTool.Providers

/-! Run the optional evaluation CLI. Only a live evaluation calls external providers. -/

open EvaluationTool Lean

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--help"] | ["-h"] =>
      IO.println usage
      return 0
    | "compare" :: tail =>
      let (files, expected) ← comparisonArgs tail [] none
      let (ok, summary) ← compareRounds (fun dir => replay dir) files expected
      IO.println summary.compress
      return if ok then 0 else 1
    | ["schema"] | ["prepare"] | ["isolate"] | ["evaluate"] =>
      let input ← if args == ["schema"] then pure Json.null
        else parseJson (← (← IO.getStdin).readToEnd)
      IO.println (← bridge args input).compress
      return 0
    | _ =>
      let report ← EvaluationTool.run Providers.ask args
      IO.println (toJson report).compress
      return if report.verdict == .passed then 0 else 1
  catch e =>
    if args.head? == some "compare" then
      IO.eprintln (Json.mkObj [("error", toJson e.toString)]).compress
    else IO.eprintln s!"Evaluation error: {e}"
    return 2
