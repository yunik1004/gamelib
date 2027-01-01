import Gamelib.Tactic.Brief.Probe.Edit
import Gamelib.Verification.Evaluation.Reading.Result

/-! A check that keeps opinions of readers apart from samples. The topics for free talk are in `Gamelib.Tactic.Brief.World.Topics`.

A sample is a calculation, and the same design always gives the same answer. An opinion is what some readers or language models said about one exact text. The brief passes without any opinion, and
no opinion can make a sample pass. -/

namespace Gamelib.DesignDoc
open Lean Gamelib.Evaluation

/-- Whether the definition `root` of the design uses the definition `target`. The search follows only definitions of the design. -/
def Brief.uses (env : Environment) (root target : Name) : Bool := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if c == target then return true
    if seen.contains c then continue
    seen := seen.insert c
    if Brief.Probe.owned env c then
      if let some v := (env.find? c).bind (·.value? (allowOpaque := true)) then todo := v.getUsedConstants.toList ++ todo
  return false

/-- The problems that `guardBriefReadings` reports, without the search for definitions. -/
def Brief.readingIssues {K : Type} [DecidableEq K] [ToString K] (rows : List (Brief K)) (set : Reading.Set) (opinions : List Reading.Opinion)
    (places : List (String × K)) (plants : Nat) (expired : List String) : List String :=
  let now := set.standing opinions
  let old := (now.expired.map (·.item)).eraseDups
  (set.issues plants).map (s!"the set of scenes: {reprStr ·}") ++
  (set.items.flatMap fun x => match places.filter (·.1 == x.key) with
    | [] => [s!"scene '{x.key}' belongs to no row"]
    | [(_,k)] => match rows.find? (·.key == k) with
      | none => [s!"scene '{x.key}' names the missing row '{k}'"]
      | some r => if r.findings.any (· matches .review _) then [] else [s!"row '{k}' has the scene '{x.key}' and no review by a person"]
    | _ => [s!"scene '{x.key}' has more than one row"]) ++
  (places.filter fun p => !set.items.any (·.key == p.1)).map (s!"unknown scene '{·.1}'") ++
  (opinions.filter fun o => o.judges.isEmpty && !(o.outcome matches .undecided _) || isBlank o.date || isBlank o.mark).map (s!"the opinion on '{·.item}' is incomplete") ++
  (old.filter (!expired.contains ·)).map (s!"the opinion on '{·}' is about an older text. Remove it, or list the scene in `expired`") ++
  (expired.filter (!old.contains ·)).map (s!"scene '{·}' is listed as expired, but it has no old opinion")

/-- Check the scenes that a brief gives to readers, and the stored opinions. No opinion is needed, and an opinion never changes a sample or an aim.

* `places` gives the row of each scene. The row needs a review, because an opinion does not replace a person who plays.
* Each theme needs `plants` planted worse versions.
* An opinion about an older text must go, or its scene must stand in `expired`.
* `brief` and `stored` are the names of the definitions with the rows and with the opinions. The rows must not use the opinions. -/
def guardBriefReadings {K : Type} [DecidableEq K] [ToString K] (rows : List (Brief K)) (set : Reading.Set) (opinions : List Reading.Opinion) (places : List (String × K)) (brief stored : Name)
    (plants : Nat := 2) (expired : List String := []) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  throwIssues <| (([brief,stored].filter (!env.contains ·)).map (s!"unknown definition '{·}'")) ++
    (if Brief.uses env brief stored then [s!"'{brief}' uses the opinions in '{stored}'. A sample must be a calculation"] else []) ++
    Brief.readingIssues rows set opinions places plants expired

end Gamelib.DesignDoc
