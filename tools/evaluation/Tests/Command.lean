import EvaluationTool.Command

/-! Check the CLI boundary and compatibility with saved revision identifiers. -/

namespace Tests.Command
open Lean System Gamelib.Evaluation EvaluationTool

private def rejects {α : Type} (action : IO α) : IO Unit := do
  try
    discard action
  catch _ => return
  throw (IO.userError "Expected an input error")

private def beacon : Request :=
  ⟨"beacon", "v1", "beacon.txt", [⟨"hue","What color is the beacon?",["blue","red"],["red"]⟩],
    ⟨["observer","reader"],2⟩⟩

def run : IO Unit := do
  for args in [[], ["request","asset","--out","dir","--repair","codex"], ["--replay","x","--isolate"],
      ["--replay","x","--resume"], ["--replay","x","--strict"],
      ["--replay","x","--replay","y"], ["--replay","x","--timeout","120","--timeout","10"],
      ["request","asset","--out","first","--resume","--out","second"],
      ["request","asset","--out","dir","--excerpts","first","--excerpts","second"],
      ["--replay","x","--timeout","0"], ["--replay","x","--out","y"],
      ["--judge","id=codex:"], ["--judge","id=claude:-f"], ["--judge","=codex"],
      ["--judge","user=unknown"], ["request","asset","--out","dir","--max-repairs","1"], ["--bad"]] do
    rejects (options args {})
  for flags in [["--quote-words","2","3"], ["--strict","--quote-words","0","2"],
      ["--strict","--quote-words","3","2"], ["--strict","--quote-words","a","3"],
      ["--strict","--quote-words","1"], ["--strict","--quote-words","1","2","--quote-words","2","3"]] do
    rejects (options (["request","asset","--out","dir"] ++ flags) {})
  let opts ← options ["request","asset","--judge","a=b=codex:model","--judge","c=claude",
    "--resume","--quote-words","2","2","--strict","--isolate","--timeout","30","--out","dir"] {}
  ensure (opts.config.panel == [("a=b","codex",some "model"),("c","claude",none)] &&
    opts.config.quoteWords == some (2,2) &&
    opts.config.resume && opts.config.strict && opts.config.timeout == 30 && opts.config.isolate) "Parsed CLI options differ"
  rejects (parseJson r#"{"nested":{"x":0,"\u0078":1}}"#)
  let args ← comparisonArgs ["one","--expected","answers","two"] [] none
  ensure (args == ([FilePath.mk "one", FilePath.mk "two"], some (FilePath.mk "answers")))
    "Unexpected comparison order"
  rejects (comparisonArgs ["--expected","a","--expected","b"] [] none)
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
  rejects (bridge ["prepare"] .null)
  rejects (bridge ["evaluate"] (toJson req))

end Tests.Command
