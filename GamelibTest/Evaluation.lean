import Gamelib.Verification.Evaluation

namespace GamelibTest.Evaluation

open Lean Gamelib.Evaluation

private def icon : Criterion :=
  ⟨"icon","Which icon appears?",["heart","leaf","star"],["leaf"]⟩
private def count : Criterion :=
  ⟨"count","How many slots appear?",["one","two"],["two"]⟩
private def req : Request :=
  ⟨"hud","r1","frame 4",[icon,count],⟨["Mira","Sam"],1⟩⟩

private def invalid (r : Request) :=
  r.validate.toOption.isNone && (r.task "Mira").toOption.isNone

#guard req.validate.toOption.isSome
#guard [{req with requestId := ""}, {req with revision := " \t"}, {req with artifact := "\n"},
    {req with policy := ⟨["Mira","Mira"],1⟩}, {req with policy := ⟨["Mira"," "],1⟩},
    {req with policy := ⟨[],1⟩}, {req with criteria := [icon,{count with key := "icon"}]}].all invalid
#guard [{icon with key := " "}, {icon with question := "\t"}, {icon with choices := []},
    {icon with choices := ["leaf","leaf","star"]}, {icon with choices := ["leaf"," "]},
    {icon with accepted := []}, {icon with accepted := ["leaf","leaf"]},
    {icon with accepted := ["rose"]}, {icon with accepted := icon.choices.reverse}].all
    fun c => invalid {req with criteria := [count,c]}

private def spaces := ["\u00a0","\u2002","\u202f","\u3000"," \t\u3000\n",
  "\u200c", "\u200d", "\u2060", "\u202e", "\u061c", "\u200f", "\u3164",
  "\u2066 \u00ad\u2069", "\ufe0f", String.singleton (Char.ofNat 0xe0100),
  "\u115f", "\u1160", "\u1680", "\u180e", "\ufeff", "\uffa0"]
#guard ("" :: spaces).all isBlank && !isBlank "👩\u200d💻" && !isBlank "한글"
#guard spaces.all fun s =>
  invalid {req with requestId := s} &&
  invalid {req with criteria := [{icon with question := s}]} &&
  invalid {req with policy := ⟨["Mira",s],1⟩}

-- Keep the task identical when only the private answers and policy change.
private def alternate : Request :=
  {req with
    criteria := [{icon with accepted := ["star","heart"]},count],
    policy := ⟨["Mira","Jen","Ivo"],2⟩}

private def task := Json.parse r#"{
  "requestId":"hud","revision":"r1","artifact":"frame 4","evaluator":"Mira",
  "criteria":[
    {"key":"icon","question":"Which icon appears?","choices":["heart","leaf","star"]},
    {"key":"count","question":"How many slots appear?","choices":["one","two"]}
  ]}"#

#guard task.toOption.any fun j =>
  (req.task "Mira").toOption == some j && (alternate.task "Mira").toOption == some j &&
  (req.task "Sam").toOption == some (j.setObjVal! "evaluator" "Sam")
#guard (req.task "mira").toOption.isNone

-- The evaluator supplies observations in reverse order. The report uses request order.
private def badge := Json.mkObj [("key","icon"),("status","observed"),("value","heart"),
  ("reason","Two lobes meet at a point."),("reference","top left")]
private def slots := Json.mkObj [("key","count"),("status","observed"),("value","two"),
  ("reason","A gap separates the slots."),("reference","bottom")]
private def reply := Json.mkObj [("requestId","hud"),("revision","r1"),("artifact","frame 4"),
  ("evaluator","Mira"),("observations",toJson [slots,badge])]

private def expectedRow (key verdict : String) (observation : Json) :=
  Json.mkObj [("key",toJson key),("verdict",toJson verdict),("votes",toJson [
    Json.mkObj [("evaluator","Mira"),("observation",observation)]])]

private def expected := Json.mkObj [("requestId","hud"),("revision","r1"),("artifact","frame 4"),
  ("verdict","failed"),("absent",toJson ["Sam"]),("results",toJson [
    expectedRow "icon" "failed" badge, expectedRow "count" "passed" slots])]

#guard (req.evaluateJson (toJson [reply])).toOption.any fun report => toJson report == expected
#guard (alternate.evaluateJson (toJson [reply])).toOption.any fun report =>
  (toJson report).getObjValD "verdict" == toJson "inconclusive"
#guard (alternate.evaluateJson (toJson [reply.setObjVal! "evaluator" "Jen",reply])).toOption.any
  fun report => (toJson report).getObjValD "verdict" == toJson "passed"
#guard (req.evaluateJson (.arr #[])).toOption.any fun report =>
  (toJson report).getObjValD "verdict" == toJson "missingEvidence" &&
  report.results.all fun row => row.votes.isEmpty

private def replaceBadge (key : String) (value : Json) :=
  toJson [reply.setObjVal! "observations" (toJson [slots,badge.setObjVal! key value])]

-- A choice for a different question can satisfy the response schema but must fail validation.
#guard [reply, toJson [reply.setObjVal! "verdict" "passed"], replaceBadge "verdict" "passed",
    replaceBadge "value" "two", replaceBadge "value" "Heart", replaceBadge "status" "uncertain",
    replaceBadge "reason" " ", replaceBadge "key" " "].all fun batch =>
    (req.evaluateJson batch).toOption.isNone

#guard spaces.all fun s => ["reason","reference"].all fun key =>
  (req.evaluateJson (replaceBadge key (toJson s))).toOption.isNone

-- Keep a legitimate joined sequence unchanged in a quote.
#guard (req.evaluateJson (replaceBadge "reference" "👩\u200d💻")).toOption.any fun report =>
  report.results.any fun row => row.votes.any fun (_, obs) => obs.reference == "👩\u200d💻"

private def review := Criterion.designReview "retry" "How clear is the retry prompt?"
private def design : Request := ⟨"menu", "v1", "design", [review], ⟨["Mira","Sam"],2⟩⟩

#guard ("" :: spaces).all fun s =>
  let c := Criterion.designReview "retry" s
  c.question == s && invalid {design with criteria := [c]}
#guard review.question.endsWith "How clear is the retry prompt?" &&
  review.choices == ["favorable", "mixed", "unfavorable"] && review.accepted == ["favorable"]

private def rating (name value : String) : Evidence :=
  ⟨design.requestId, design.revision, design.artifact, name,
    [⟨"retry", .observed, value, "The prompt names the retry key.", "Press R to retry."⟩]⟩

private def favorable := rating "Mira" "favorable"
#guard (design.evaluate [favorable, rating "Sam" "favorable"]).toOption.any (·.verdict == .passed)
#guard (design.evaluate [favorable, rating "Sam" "mixed"]).toOption.any (·.verdict == .inconclusive)
#guard (design.evaluate [favorable]).toOption.any fun report =>
  report.verdict == .inconclusive && report.absent == ["Sam"]
#guard (design.evaluate []).toOption.any fun report =>
  report.verdict == .missingEvidence && report.absent == ["Mira","Sam"]

end GamelibTest.Evaluation
