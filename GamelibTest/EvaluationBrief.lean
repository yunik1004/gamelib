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

end GamelibTest.EvaluationBrief
