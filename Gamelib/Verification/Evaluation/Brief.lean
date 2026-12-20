import Gamelib.Tactic.Brief
import Gamelib.Verification.Evaluation.Basic

/-! Convert manual checks in a design brief to questions about the written design.
The ratings predict an outcome. A manual check still needs its own evidence. -/

namespace Gamelib.DesignDoc
open Gamelib.Evaluation

/-- Keep each review in row and finding order. Pass the row key and the zero-based
review index within that row to `key`. Other findings do not affect the index.
Keep blank instructions and repeated keys so `Request.validate` can reject them. -/
def Brief.designReviews {K : Type} (rows : List (Brief K)) (key : K → Nat → String) :
    List Criterion :=
  rows.flatMap fun row =>
    let instructions := row.findings.filterMap fun
      | .review instruction => some instruction
      | _ => none
    instructions.mapIdx fun index instruction =>
      let question := if isBlank instruction then instruction else
        s!"Rate the likely outcome for row {row.title}. Predict the following scenario from the rules: {instruction}"
      Criterion.designReview (key row.key index) question

end Gamelib.DesignDoc
