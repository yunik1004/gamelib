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

end GamelibTest.EvaluationBrief
