import Gamelib.Verification.Evaluation.Brief

namespace GamelibTest.EvaluationBrief
open Gamelib.DesignDoc Gamelib.Evaluation

private def pause : Brief String :=
  ⟨"menu", "Pause", [``Nat.add], [.sample "Open" true, .review "Find Resume.",
    .conflict "Two layouts", .sample "Focus" false, .review "Find Resume.",
    .option "Use an icon", .review "Find Quit."]⟩

private def score : Brief String :=
  ⟨"end", "Result", [``Nat.add], [.option "Show the record", .review "Read the score."]⟩

private def other : Brief String :=
  ⟨"play", "Input", [``Nat.add], [.sample "Hit" false, .option "Hold", .conflict "Tap or hold"]⟩

private def key (row : String) (index : Nat) := s!"{row}/{index}"
private def valid (criteria : List Criterion) :=
  (Request.validate ⟨"brief", "v1", "design", criteria, ⟨["reader"], 1⟩⟩).isOk

private def questions := Brief.designReviews [pause, other, score] key

#guard Brief.designReviews [] key == []
#guard Brief.designReviews [other] key == []
#guard questions.map Criterion.key == ["menu/0", "menu/1", "menu/2", "end/0"]
#guard valid questions
#guard questions[0]? == some (Criterion.designReview "menu/0"
  "Rate the likely outcome for row Pause. Predict the following scenario from the rules: Find Resume.")
#guard questions[1]?.map Criterion.question == questions[0]?.map Criterion.question
#guard questions[2]?.any (·.question.endsWith "Find Quit.")
#guard questions[3]?.any (·.question.endsWith "row Result. Predict the following scenario from the rules: Read the score.")

private def collisions := Brief.designReviews [pause, score] fun row _ => row
#guard collisions.map Criterion.key == ["menu", "menu", "menu", "end"]
#guard !valid collisions
#guard !valid (Brief.designReviews [score, score] key)
#guard !valid (Brief.designReviews [score] fun _ _ => "")
#guard ["", " \t", "\u3000", "\u200d"].all fun blank =>
  let rows := [{pause with findings := [.review blank, .review "Find Quit."]}]
  let items := Brief.designReviews rows key
  items.map Criterion.key == ["menu/0", "menu/1"] &&
    items[0]?.map Criterion.question == some blank && !valid items

private def chase : MusicDirection :=
  ⟨"chase","tension","When the guard spots the runner",.score "drum loop"⟩
#guard chase.missingFields == []
#guard {chase with choice := .silence "Let the player hear footsteps."}.missingFields == []
#guard {chase with choice := .silence "\u200d"}.missingFields == ["silence reason"]
#guard {chase with choice := .score " "}.missingFields == ["cue"]
#guard (MusicDirection.mk "" " " "\t" .unspecified).missingFields ==
  ["scene","mood","transition","score or intentional silence"]

private def mood : Review := ⟨"mood","Does the chase build tension?",.prediction⟩
private def cue : Review :=
  ⟨"cue","Which sound starts the chase?",.fact ["drums","flute"] ["drums"]⟩
private def delay : Review := ⟨"delay","Check the 100 ms limit.",.executable (80 ≤ 100)⟩
private def fields : Review :=
  ⟨"fields","Check the chase music direction.",.structural chase.missingFields⟩
private def reviews := [cue,delay,mood,fields]
private def saved := reviews.map Review.key
private def plan : ReviewPlan :=
  ⟨[⟨cue.key,cue.instruction,["drums","flute"],["drums"]⟩,
    .designReview mood.key mood.instruction],[("delay",true)],[("fields",[])]⟩

#guard (Review.route reviews).toOption == some plan
#guard plan.localPassed && valid plan.criteria
#guard (Review.route reviews.reverse saved).toOption ==
  some {plan with criteria := plan.criteria.reverse}
#guard (Review.route [cue,delay,mood] saved).toOption.isNone
#guard (Review.route reviews ("cue" :: saved)).toOption.isNone
#guard (Review.route [{cue with key := "instrument"},delay,mood,fields] saved).toOption.isNone
#guard reviews.all fun a => reviews.all fun b =>
  (Review.route [a,{b with key := a.key}]).toOption.isNone
#guard reviews.all fun r =>
  (Review.route [{r with key := "\u3000"}]).toOption.isNone &&
  (Review.route [{r with instruction := "\u200d"}]).toOption.isNone
#guard (Review.route [{cue with kind := .fact ["bell","drums"] ["flute"]}]).toOption.isNone
#guard (Review.route [{fields with kind := .structural [" "]}]).toOption.isNone
#guard (Review.route [{fields with kind := .structural ["transition"]},delay]).toOption.any
  fun p => p.criteria.isEmpty && !p.localPassed && p.structural == [("fields",["transition"])]
#guard (Review.route [{delay with kind := .executable false},fields]).toOption.any
  fun p => p.criteria.isEmpty && !p.localPassed && p.executable == [("delay",false)]

/-! Weak limits -/
private def limits : List (Brief Nat) := [
  ⟨1,"Jump",[``Nat.add],[.sample "Far" true,.sample "High" true]⟩,⟨2,"Fall",[``Nat.add],[.sample "Deep" true]⟩]
private def reasons : List (Brief.Aim Nat) := [
  ⟨1,"Trusts the jump.",[.limit "Far" (.assumed "a guess"),.limit "High" (.derived [``Nat.add] "sum")],[]⟩,⟨2,"Fears the pit.",[.limit "Deep" (.fitted "the result")],[]⟩]
private def far : Brief.LimitCase Nat := {key := 1,sample := "Far",context := "A race.",limit := "The jump covers 4 m.",decoys := ["The jump covers 1 cm."]}
private def deep : Brief.LimitCase Nat := {key := 2,sample := "Deep",context := "A race."}
private def error? {A : Type} : Except String A → Option String | .error e => some e | .ok _ => none
#guard Brief.weakLimits limits reasons == [(1,"Far"),(2,"Deep")]
-- A sample without a basis needs a basis before a question.
#guard Brief.weakLimits limits [⟨1,"Trusts the jump.",[],[]⟩] == []
#guard match Brief.limitQuestions limits reasons [far,deep] with
  | .ok l => l.length == 3 && l.map (·.criterion.key) == ["q1","q2","q3"] && valid (l.map (·.criterion)) &&
      (l.filter (·.decoy)).map (·.passage) == ["Game: A race.\nAim for the player: Trusts the jump.\nLimit: The jump covers 1 cm."] &&
      -- The order of the cases does not matter, and the criterion does not show a decoy.
      ((Brief.limitQuestions limits reasons [deep,far]).toOption == some l) &&
      (l.map (·.criterion.question)).eraseDups.length == 1 &&
      -- An evaluator who accepts everything or answers nothing misses the decoy.
      (Brief.missedDecoys l (l.map fun q => (q.criterion.key,"fits"))).length == 1 && (Brief.missedDecoys l []).length == 1 &&
      Brief.missedDecoys l (l.map fun q => (q.criterion.key,"too strict")) == []
  | .error _ => false
-- Related limits stand before the limit in question.
#guard (Brief.limitQuestions limits reasons [{far with decoys := [],related := ["No gap is wider than 3 m."]},deep]).toOption.any fun l =>
  l.any (·.passage == "Game: A race.\nAim for the player: Trusts the jump.\nOther limits that the design meets: No gap is wider than 3 m.\nLimit: The jump covers 4 m.")
#guard error? (Brief.limitQuestions limits reasons [{far with related := [""]},deep]) == some "blank text for 'Far'"
#guard error? (Brief.limitQuestions limits reasons [far]) == some "weak limit 'Deep' of row '2' has no case"
#guard (Brief.limitQuestions limits reasons [far] [(2,"Deep","The physics engine sets it.")]).isOk
#guard error? (Brief.limitQuestions limits reasons [far] [(2,"Deep"," ")]) == some "skipped limit 'Deep' needs a reason"
#guard error? (Brief.limitQuestions limits reasons [far,deep,{far with sample := "High"}]) == some "'High' is no weak limit of row '1'"
#guard error? (Brief.limitQuestions limits reasons [far,far,deep]) == some "repeated limit"
#guard error? (Brief.limitQuestions limits reasons [far,{deep with context := ""}]) == some "blank text for 'Deep'"
#guard error? (Brief.limitQuestions limits reasons [far,{deep with decoys := ["Deep"]}]) == some "a decoy of 'Deep' equals the limit"
#guard error? (Brief.limitQuestions limits [] []) == some "rows and aims differ"
#guard error? (Brief.limitQuestions (limits.take 1 ++ limits.take 1) (reasons.take 1 ++ reasons.take 1) [far]) == some "repeated row key"
#guard (Brief.limitQuestions limits reasons [far,deep]).toOption.any (·.any (·.passage == "Game: A race.\nAim for the player: Fears the pit.\nLimit: Deep"))
-- A decoy must not repeat another question.
private def bothWeak : List (Brief.Aim Nat) := [⟨1,"Trusts the jump.",[.limit "Far" (.assumed "a guess"),.limit "High" (.assumed "a guess")],[]⟩] ++ reasons.drop 1
#guard (Brief.limitQuestions limits bothWeak [far,{far with sample := "High",limit := "The jump rises 1 m.",decoys := []},deep]).isOk
#guard ["The jump covers 1 cm.","The jump covers 1 cm. "].all fun limit =>
  (error? (Brief.limitQuestions limits bothWeak [far,{far with sample := "High",limit,decoys := []},deep])).any (·.startsWith "two questions have the same passage")
#guard (error? (Brief.limitQuestions limits reasons [{far with decoys := ["x","x"]},deep])).any (·.startsWith "two questions")

/-! Stored opinions -/
private def asked (context : String := "A race.") : List (Brief.LimitQuestion Nat) :=
  (Brief.limitQuestions limits reasons [{far with context},deep]).toOption.getD []
private def replies (decoy : String) : List (String × String × String) :=
  asked.map fun q => (q.criterion.key,if q.decoy then decoy else "fits","It is clear.")
private def kept : List (Nat × String × Brief.Opinion) := (Brief.opinions asked "judge 1" "2026-12-24" (replies "too loose")).toOption.getD []
#guard kept.map (fun o => (o.1,o.2.1)) |>.isPerm [(1,"Far"),(2,"Deep")]
#guard error? (Brief.opinions (asked.filter (!·.decoy)) "judge 1" "2026-12-24" []) == some "no decoy tests the evaluator"
#guard (error? (Brief.opinions asked "judge 1" "2026-12-24" (replies "fits"))).any (·.startsWith "'judge 1' accepted the decoys")
-- An evaluator who gives no judgment or another word has not caught the decoy.
#guard ["","missing","Fits"].all fun value => (Brief.missedDecoys asked ((replies value).map fun a => (a.1,a.2.1))).length == 1
#guard (error? (Brief.opinions asked "judge 1" "2026-12-24" (replies ""))).any (·.startsWith "'judge 1' accepted the decoys")
#guard (error? (Brief.opinions asked "judge 1" "2026-12-24" (replies "Fits"))).any (·.startsWith "unknown value 'Fits'")
#guard error? (Brief.opinions asked "judge 1" "2026-12-24" (("q9","fits","") :: replies "too loose")) == some "answer for unknown question 'q9'"
#guard error? (Brief.opinions asked "judge 1" "2026-12-24" (replies "too loose" ++ replies "too loose")) == some "repeated answer"
-- A question without a judgment gives no opinion.
#guard (Brief.opinions asked "judge 1" "2026-12-24" ((replies "too loose").map fun (k,v,r) => (k,if v == "fits" then "" else v,r))).toOption == some []
-- The question belongs to the asked text too.
#guard asked.all fun q => q.asked != {q with criterion := {q.criterion with question := "Another question"}}.asked
-- A second round joins the entries of the first one, and the same opinion does not repeat.
#guard ((Brief.hear reasons kept).bind fun l => Brief.hear l (kept ++ kept.map fun (k,s,o) => (k,s,{o with evaluator := "judge 2"}))).toOption ==
  (Brief.hear reasons (kept ++ kept.map fun (k,s,o) => (k,s,{o with evaluator := "judge 2"}))).toOption
#guard error? (Brief.hear reasons [(3,"Far",⟨"a","b","c","d","e"⟩)]) == some "opinion on 'Far' names unknown row '3'"
-- Two evaluators share one entry, and the weak limits stay weak.
#guard (Brief.hear reasons (kept ++ kept.map fun (k,s,o) => (k,s,{o with evaluator := "judge 2"}))).toOption.any fun l =>
  l.map (·.evidence.length) == [3,2] && Brief.weakLimits limits l == Brief.weakLimits limits reasons
-- A change of the text makes the old answers outdated.
run_cmd do
  let env ← Lean.getEnv
  let .ok now := Brief.hear reasons kept | throwError "unknown row"
  let count (q : List (Brief.LimitQuestion Nat)) := (Brief.standing env limits now "v" (Brief.askedNow q)).map fun s => (s.opinions.length,s.outdated.length)
  unless count asked == [(1,0),(1,0)] && count (asked "A longer race.") == [(0,1),(1,0)] do throwError "{count asked}"

end GamelibTest.EvaluationBrief
