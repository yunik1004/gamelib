import Tests.Support
import EvaluationTool.Command

/-! Check the CLI boundary and compatibility with saved revision identifiers. -/

namespace Tests.Command
open Lean System Gamelib.Evaluation EvaluationTool

private def beacon : Request :=
  ⟨"beacon", "v1", "beacon.txt", [⟨"hue","What color is the beacon?",["blue","red"],["red"]⟩],
    ⟨["observer","reader"],2⟩⟩

def run : IO Unit := do
  let runArgs := ["request","asset","--out","dir"]
  let replayArgs := ["--replay","x"]
  expectError (options [] {}) usage
  for (flag, value) in [("--repair","codex"), ("--max-repairs","1")] do
    expectError (options (runArgs ++ [flag,value]) {}) s!"Unknown or incomplete option: {flag}"
  expectError (options ["--bad"] {}) "Unknown or incomplete option: --bad"
  for flags in [["--isolate"], ["--resume"], ["--strict"], ["--out","y"]] do
    expectError (options (replayArgs ++ flags) {}) "Use --replay alone"
  for (flag, args) in [
      ("--replay", replayArgs ++ ["--replay","y"]),
      ("--timeout", replayArgs ++ ["--timeout","120","--timeout","10"]),
      ("--out", runArgs ++ ["--resume","--out","second"]),
      ("--excerpts", runArgs ++ ["--excerpts","first","--excerpts","second"]),
      ("--quote-words", runArgs ++ ["--strict","--quote-words","1","2","--quote-words","2","3"])] do
    expectError (options args {}) s!"Supply {flag} only once"
  expectError (options (replayArgs ++ ["--timeout","0"]) {}) "positive timeout"
  for (judge, reason) in [("id=codex:", "Invalid model"), ("id=claude:-f", "Invalid model"),
      ("=codex","Use --judge"), ("user=unknown","Expected codex or claude")] do
    expectError (options (runArgs ++ ["--judge",judge]) {}) reason
  expectError (options (runArgs ++ ["--quote-words","2","3"]) {}) "with --strict"
  for (bounds, reason) in [(["0","2"], "1 ≤ MIN"), (["3","2"], "1 ≤ MIN"),
      (["a","3"], "natural number"), (["1"], "incomplete option")] do
    expectError (options (runArgs ++ ["--strict","--quote-words"] ++ bounds) {}) reason
  let opts ← options ["request","asset","--judge","a=b=codex:model","--judge","c=claude",
    "--resume","--quote-words","2","2","--strict","--isolate","--timeout","30","--out","dir"] {}
  ensure (opts.config.panel == [("a=b","codex",some "model"),("c","claude",none)] &&
    opts.config.quoteWords == some (2,2) &&
    opts.config.resume && opts.config.strict && opts.config.timeout == 30 && opts.config.isolate) "Parsed CLI options differ"
  expectError (parseJson r#"{"nested":{"x":0,"\u0078":1}}"#) "duplicate object key"
  let args ← comparisonArgs ["one","--expected","answers","two"] [] none
  ensure (args == ([FilePath.mk "one", FilePath.mk "two"], some (FilePath.mk "answers")))
    "Unexpected comparison order"
  expectError (comparisonArgs ["--expected","a","--expected","b"] [] none) "Expected compare"
  let panel : Panel := [("observer","codex",none),("reader","claude",none)]
  let req ← EvaluationTool.bind beacon panel {data := "The beacon is blue.\n".toUTF8, suffix := ".txt"}
  ensure (req.revision == "v1@212d24f5cddf4098795b43eeba16cc254ce79c9db97f89292ea611d36040a0de")
    "Changed the saved round fingerprint"
  ensure ((← bridge ["schema"] .null) == Request.schema) "Unexpected schema"
  let req2 := {req with criteria := req.criteria ++ [Criterion.mk "side" "Which side?" ["left","right"] ["left"]]}
  for (cmd,n) in [("prepare",2), ("isolate",4)] do
    let tasks ← bridge [cmd] (toJson req2)
    ensure ((← IO.ofExcept tasks.getArr?).size == n &&
      !tasks.compress.contains "accepted" && !tasks.compress.contains "minVotes")
      "Invalid task schema or answer disclosure"
  let response ← bridge ["evaluate"] (Json.mkObj [("request",toJson req),("evidence",.arr #[])])
  ensure (response.getObjValD "verdict" == toJson Verdict.missingEvidence) "Missing votes passed"
  expectError (bridge ["prepare"] .null) "object expected"
  expectError (bridge ["evaluate"] (toJson req)) "property not found: request"

end Tests.Command
