import EvaluationTool.Gate

/-! Exercise the final decision on replayed text rounds with local substitutes. -/

namespace Tests.Gate
open EvaluationTool Gamelib.Evaluation Lean System

private def mock (word : String) (reference := "blue sword") (reason := "The sword is blue.") : Ask :=
    fun _ prompt _ _ _ _ => do
  let obj ← parseJson ((prompt.splitOn "\n").getLast?.getD "")
  let task := obj.getObjValD "task"
  let read := fun key => IO.ofExcept (task.getObjValAs? String key)
  let vote : Observation := if word.isEmpty then ⟨"blade", .missing, "", "No answer.", ""⟩
    else ⟨"blade",.observed,word,reason,reference⟩
  let ev : Evidence := ⟨← read "requestId", ← read "revision", ← read "artifact",
    ← read "evaluator", [vote]⟩
  return toJson ev

private def rejects (act : IO α) (msg : String) : IO Unit := do
  try discard act
  catch e =>
    ensure (e.toString.contains msg) e.toString
    return
  throw (IO.userError s!"Expected {msg}")

def run : IO Unit := IO.FS.withTempDir fun dir => do
  let req : Request := ⟨"kit","r1","blade.txt",
    [⟨"blade","Sword color?",["blue","azure","green"],["blue","azure"]⟩],⟨["a"],1⟩⟩
  let cfg : Config := {panel := [("a","codex",none)]}
  let src := dir / "src.json"
  let file := dir / "blade.txt"
  writeJson src (toJson req)
  IO.FS.writeFile file "A blue sword."
  let round := fun name => dir / (name : String) / "round-0"
  for (name,word,quote) in [("base","blue","blue sword"), ("repeat","blue","blue sword"),
      ("change","azure","blue sword"), ("weak","blue","."), ("fail","green","blue sword")] do
    discard <| evaluate (mock word quote) cfg src file (dir / name)
  for (name,word) in [("ok","supported"),("bad","contradicted"),("weakEvidence","insufficient")] do
    discard <| crossCheck (mock word) (round "base") "a" "b=claude" (dir / name).toString
  discard <| evaluate (mock "blue" "blue sword" "The blade is green.") cfg src file (dir / "opposite")
  discard <| evaluate (mock "blue" "A blue sword") cfg src file (dir / "longer")
  for second in ["repeat","change","weak","fail","opposite","longer"] do
    let response := if second == "opposite" then "contradicted" else "supported"
    discard <| crossCheck (mock response) (round second) "a" "b=claude" (dir / ("review-" ++ second)).toString
  let check := fun second review =>
    gate (round "base") (round second) [round review, round ("review-" ++ second)]
  ensure (← check "repeat" "ok").1 "Expected approval"
  ensure (← check "longer" "ok").1 "A different supported citation failed"
  let limited := fun n => gate (round "base") (round "repeat")
      [round "ok",round "review-repeat"] (some (n,n))
  ensure (← limited 2).1 "Inclusive limits"
  ensure ((← limited 3).2.compress.contains "length") "Short citation"
  ensure ((← limited 1).2.compress.contains "length") "Long citation"
  let longer ← gate (round "base") (round "longer") [round "ok",round "review-longer"] (some (2,2))
  ensure (!longer.1 && longer.2.compress.contains "length") "Ignored the second citation length"
  rejects (limited 0) "Expected 1"
  for (second,review,issue) in [("change","ok","changed"), ("weak","ok","citation"),
      ("opposite","ok","support"),
      ("fail","ok","policy"), ("repeat","bad","support"), ("repeat","weakEvidence","support")] do
    let (ok, summary) ← check second review
    let rows ← IO.ofExcept (summary.getObjValD "results").getArr?
    let reasons ← IO.ofExcept (rows[0]!.getObjValAs? (List String) "reasons")
    ensure (!ok && reasons.contains issue) s!"Missed {issue}"
    if second == "opposite" then
      ensure (reasons == ["support"]) "Only the second explanation lacks support"
  let checkPair := fun second (reviews : List String) =>
    gate (round "base") (round second) (reviews.map round)
  rejects (checkPair "base" ["ok","review-repeat"]) "distinct"
  rejects (checkPair "repeat" ["ok","ok"]) "distinct"
  rejects (checkPair "repeat" []) "one review"
  rejects (checkPair "repeat" ["ok"]) "one review"
  rejects (checkPair "opposite" ["ok"]) "one review"
  rejects (checkPair "opposite" ["review-opposite","ok"]) "does not match"
  rejects (checkPair "opposite" ["ok","review-repeat"]) "does not match"
  rejects (checkPair "longer" ["ok","review-repeat"]) "does not match"
  rejects (gate (round "change") (round "repeat") [round "ok",round "review-repeat"]) "does not match"
  -- An evaluator can abstain in just one round. Only the observed claim needs review.
  discard <| evaluate (mock "") cfg src file (dir / "missing")
  for (left,right,review) in [("missing","repeat","review-repeat"), ("base","missing","ok")] do
    let (ok, summary) ← gate (round left) (round right) [round review]
    let rows ← IO.ofExcept (summary.getObjValD "results").getArr?
    ensure (!ok && rows[0]!.getObjValD "reasons" == toJson ["policy","incomplete"])
      "An abstention changed the review requirements for the other round"
  let mixed : Config := {panel := [
    ("a","codex",none), ("b","claude",none), ("c","codex",some "other")]}
  writeJson src (toJson {req with policy := ⟨["a","b","c"],1⟩})
  let panel : Ask := fun engine prompt schema model timeout images =>
    mock (if model.isSome then "" else if engine == "codex" then "blue" else "azure")
      "blue sword" "The sword is blue." engine prompt schema model timeout images
  for name in ["before", "after"] do
    discard <| evaluate panel mixed src file (dir / name)
  for phase in ["before","after"] do
    for (name, reviewer) in [("a","r=claude"), ("b","r=codex")] do
      discard <| crossCheck (mock "supported") (round phase) name reviewer (dir / (phase ++ name)).toString
  let checkPanel := fun (paths : List String) => gate (round "before") (round "after") (paths.map round)
  rejects (checkPanel ["beforea","beforeb","afterb","aftera"]) "own claims"
  let (ok, summary) ← checkPanel ["beforea","beforeb","aftera","afterb"]
  let rows ← IO.ofExcept (summary.getObjValD "results").getArr?
  ensure (!ok && rows[0]!.getObjValD "reasons" == toJson ["incomplete","split"])
    "Separate abstentions from unsupported claims and retain disagreements"

end Tests.Gate
