import EvaluationTool.Gate
import EvaluationTool.CrossCheck
import EvaluationTool.Command
import EvaluationTool.Compare
import EvaluationTool.Providers
import EvaluationTool.Reading
import EvaluationTool.Review
import EvaluationTool.Table
import EvaluationTool.Talk

/-! Run the optional evaluation CLI. Only a live evaluation calls external providers. -/

open EvaluationTool Lean

/-- The day of the run, for stored opinions. -/
private def today : IO String := return (← IO.Process.run {cmd := "date", args := #["+%F"]}).trimAscii.toString

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--help"] | ["-h"] =>
      IO.println usage
      IO.println Review.usage
      IO.println "evaluate cross-check ROUND ORIGINAL_ID REVIEWER_ID=provider[:model] OUTPUT"
      IO.println "evaluate gate [--quote-words MIN MAX] FIRST SECOND REVIEW..."
      IO.println readingUsage
      IO.println Talk.usage
      IO.println Table.usage
      return 0
    | "review" :: tail => Review.main Providers.ask Providers.version IO.println tail today
    | "pairs" :: tail => readingMain Providers.ask Providers.version IO.println .pairs tail today
    | "read" :: tail => readingMain Providers.ask Providers.version IO.println .marks tail today
    | "roles" :: tail => Table.main Providers.ask Providers.version IO.println tail
    | "talk" :: tail => Talk.main Providers.ask Providers.version IO.println tail
    | ["cross-check", dir, original, reviewer, out] =>
      let report ← crossCheck Providers.ask dir original reviewer out Providers.version
      IO.println (toJson report).compress
      return if report.verdict == .passed then 0 else 1
    | "gate" :: tail =>
      let (limits, paths) ← match tail with
        | "--quote-words" :: lo :: hi :: dirs => do
          let (some low, some high) := (lo.toNat?, hi.toNat?) |
            throw (IO.userError "Expected integer word limits")
          pure (some (low, high), dirs)
        | _ => pure (none, tail)
      let first :: second :: reviews := paths | throw (IO.userError "Expected two round directories")
      let (ok, summary) ← gate first second (reviews.map System.FilePath.mk) limits
      IO.println summary.compress
      return if ok then 0 else 1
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
      let report ← EvaluationTool.run Providers.ask args Providers.version
      IO.println (toJson report).compress
      return if report.verdict == .passed then 0 else 1
  catch e =>
    if args.head? == some "compare" then
      IO.eprintln (Json.mkObj [("error", toJson e.toString)]).compress
    else IO.eprintln s!"Evaluation error: {e}"
    return 2
