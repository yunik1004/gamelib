import VersoManual
import Gamelib.Simulation.CaseFile
import Gamelib.Simulation.Dialogue
import Gamelib.Verification.DialogueKnowledge
import Gamelib.Verification.DialogueStory
import Gamelib.Verification.Disclosure
import Gamelib.Verification.Disclosure.Alternatives
import Gamelib.Verification.Disclosure.Output
import Gamelib.Verification.Disclosure.Proofs
import Gamelib.Verification.Inquiry.Audit
import Gamelib.Verification.Inquiry.Search

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Stories, clues and mysteries" =>
%%%
tag := "stories"
%%%

* Dialogue: {ref "verification-contextual-dialogue"}[an ending for each state] and {ref "verification-dialogue-knowledge"}[a character who says too much]. For branches and translations, see {ref "text"}[text and captions].
* Clues: {ref "verification-detect-an-early-reveal"}[an early reveal], {ref "verification-check-whether-clues-identify-a-guest"}[clues that identify a guest] and {ref "verification-find-the-fewest-questions-needed-to-solve-a-mystery"}[the fewest questions].
* A whole story: {ref "verification-case-file"}[the case of a detective story] and {ref "verification-story-measure"}[the choices of a story].

# Detect an early reveal
%%%
tag := "verification-detect-an-early-reveal"
%%%

A calendar announces a meeting in advance. The player learns the guest's identity in week four. A guest-specific sound in week three would give away the answer even if the calendar still hides the name.

Import `Gamelib.Verification.Disclosure.Output`.

```lean
namespace VerificationExamples.DetectAnEarlyReveal
open Gamelib.Disclosure

def guests := ["Ada","Sam"]
def weeks := [1,2,3,4,5]

def permit (week : Nat) (guest : String) :=
  if week == 4 then some guest else none

def preview (week : Nat) (guest : String) :=
  let label := if week < 4 then "Meeting" else guest
  let cue := if week == 3 then "arrival-" ++ guest else "bell"
  (label,cue)

def corrected (week : Nat) (guest : String) :=
  (if week < 4 then "Meeting" else guest, "bell")

#guard firstLeak? permit preview guests weeks == some ⟨[1,2],3,"Ada","Sam"⟩
#guard firstLeak? permit corrected guests weeks == none
#guard firstLeak? permit corrected guests [1,2,3,5] == some ⟨[1,2,3],5,"Ada","Sam"⟩
end VerificationExamples.DetectAnEarlyReveal
```

`permit` describes what the player may learn at each checkpoint. The check remembers earlier disclosures. A player who saw the introduction in week four may see the guest's name again in week five. A player who missed it still needs an introduction. Checkpoints run in list order, including repeats.

`firstLeak_some` proves that every earlier checkpoint passed and that the two reported scenarios share the entire permitted history through the failing step. Their outputs differ at that step. `firstLeak_none_iff` proves that a clean result is equivalent to `Safe` for the supplied scenarios and steps. A renderer that reads only the current permitted value can use `safe_render` for a proof over arbitrary scenario lists.

Include every channel the player can distinguish in the output, such as text, portraits, sounds and timing. To check a generated schedule, use valid tickets as scenarios and project each draw to the public fields for that checkpoint. The check cannot detect differences in omitted channels or scenarios. It also cannot detect a secret already implied by the permitted data.

# Check whether clues identify a guest
%%%
tag := "verification-check-whether-clues-identify-a-guest"
%%%

Four guests are possible. Ada and Bo meet in the garden. Ada and Cy meet in the morning. Either clue leaves two candidates. Together they identify Ada.

Import `Gamelib.Verification.Disclosure.Alternatives`.

```lean
namespace VerificationExamples.CheckWhetherCluesIdentifyAGuest
open Gamelib.Disclosure

def guests := ["Ada","Bo","Cy","Di"]
inductive Clue where
  | garden | morning
open Clue

def answer : Clue → String → Bool
  | garden, name => name == "Ada" || name == "Bo"
  | morning, name => name == "Ada" || name == "Cy"

#guard possible answer id guests [garden] "Ada" == ["Ada","Bo"]
#guard possible answer id guests [morning] "Ada" == ["Ada","Cy"]
#guard possible answer id guests [garden,morning] "Ada" == ["Ada"]
#guard firstBelow? answer id guests [garden,morning] 2 == some (2,"Ada")
#guard firstBelow? answer id guests [garden] 2 == none
end VerificationExamples.CheckWhetherCluesIdentifyAGuest
```

Pass the observation function, the secret to protect, the possible scenarios, the ordered checkpoints and the minimum number of distinct secrets. Here each scenario is a guest, so `id` selects the secret. If scenarios are shuffled schedules, select the guest from each schedule. Multiple schedules naming the same guest count as one possibility.

`firstBelow?` returns the shortest failing prefix length and a scenario that witnesses the failure. A length of zero means too few alternatives existed before the first clue. An empty scenario list returns `none` because there is no witness. The count says nothing about how likely each alternative is.

Adding clues can only remove possibilities, so the search groups scenarios by observation history and uses binary search over prefix lengths. `firstBelow_spec` proves minimality. `Safe.firstBelow_none` proves that when the permitted clues preserve the minimum and the output passes the disclosure check, the output preserves the minimum too.

# Check whether one guess becomes too likely
%%%
tag := "verification-check-whether-one-guess-becomes-too-likely"
%%%

Two guests remain possible throughout a clue sequence. Their odds can still change sharply. In the table below, routes 0 and 2 lead to Ada and routes 1 and 3 lead to Bo. The first clue rules out route 3. The second also rules out route 2.

Import `Gamelib.Verification.Disclosure`.

```lean
namespace VerificationExamples.CheckWhetherOneGuessBecomesTooLikely
open Gamelib Disclosure

def routes : Distribution Nat := ⟨[(0,1),(1,1),(2,7),(3,7)],by decide⟩
def guest (route : Nat) := if route % 2 == 0 then "Ada" else "Bo"
def clue (step route : Nat) : Bool := route + step ≤ 3

def adaOdds (seen : List Nat) :=
  posteriorProbability? clue guest routes seen 0 (· == "Ada")

#guard adaOdds [] == some (1/2)
#guard adaOdds [1] == some (8/9)
#guard adaOdds [1,2] == some (1/2)
#guard firstRisk? clue guest routes [1,2] 0 (3/4) == some (1,.above "Ada" (8/9))
#guard firstRisk? clue guest routes [1,2] 0 (8/9) == none
#guard firstRisk? clue guest routes [0] 4 1 == some (1,.impossible)
#guard firstExposure? clue guest routes [1,2] (8/9) == some (1,⟨3,"Bo",1⟩)
end VerificationExamples.CheckWhetherOneGuessBecomesTooLikely
```

Pass an actual scenario to specify the observations. Here route 0 gives the observations in the first two checks of `firstRisk?`. The last check supplies a hypothetical route 4 whose observation no route in the table can produce.

Use `posteriorProbability?` to check one guess. Each scenario stops at the first conflicting clue. `posteriorProbability_eq` proves agreement with querying the full posterior when secrets support equality. The direct query also works for secrets without an equality test.

`posterior` keeps scenarios that match the observed history and combines the weights for each secret. It returns `none` for a history of zero probability. `posterior_probability` proves the conditional probability formula for any event on secrets.

`firstRisk?` checks the prior at prefix length zero and then each prefix in order. It stops at an impossible history or the first supported secret whose probability strictly exceeds the limit. If several exceed it, the report uses the first in the conditioned table. `firstRisk_spec` proves the report and the inclusive bound at every earlier prefix. This check covers the supplied observation path.

Use `firstExposure?` to check all positive-weight routes together. Route 0 stays within the inclusive limit of `8/9`. On route 3 the first clue identifies Bo with certainty. The result records the number of clues, a route producing those observations, the guess and its exact probability. The guess can differ from the true answer on that route.

At each prefix, the audit computes one conditional distribution per distinct observation history. It checks the prior before the first clue. When several routes cross the limit together, it returns the first positive-weight route in table order. `firstExposure_spec` proves that every earlier prefix respects the limit on every supported route. A result of `none` extends that guarantee through the final clue.

# Find the fewest questions needed to solve a mystery
%%%
tag := "verification-find-the-fewest-questions-needed-to-solve-a-mystery"
%%%

Four guests can answer three yes-or-no questions. Ada and Bo work in the garden. Only Bo sings. Only Di paints. No fixed pair of questions identifies every guest. A player can ask about the garden first, then ask gardeners about singing and everyone else about painting.

Import `Gamelib.Verification.Inquiry.Search`.

```lean
namespace VerificationExamples.FindTheFewestQuestionsNeededToSolveAMystery
open Gamelib.Inquiry

inductive Question where
  | garden | sings | paints
  deriving DecidableEq
open Question

def reply : Question → String → Bool
  | garden, guest => guest == "Ada" || guest == "Bo"
  | sings, guest => guest == "Bo"
  | paints, guest => guest == "Di"

def guests := ["Ada","Bo","Cy","Di"]
def menu := [garden,sings,paints]
def plan := minimum? reply id menu guests

#guard plan.map Prod.fst == some 2
private def checkResult1 : Bool :=
  guests.all fun guest =>
    (plan.bind fun (n,tree) => run reply menu guest n tree) == some guest
#guard checkResult1
#guard (solve reply id menu 1 guests).isNone
#guard (minimum? reply id [garden,sings] guests).isNone
#guard ambiguity? reply id [garden,sings] guests == some ("Cy","Di")
#guard ambiguity? reply id menu guests == none
end VerificationExamples.FindTheFewestQuestionsNeededToSolveAMystery
```

`minimum?` returns the smallest worst-case question count and a decision tree that meets it. The second argument extracts the secret from a scenario. Use `id` when the player must identify the whole scenario. Multiple scenarios with the same secret can share a guess.

Each `Tree.ask` node maps possible replies to subtrees. A `Tree.guess` ends the inquiry for free. Replies can have more than two values. Questions stay available throughout the inquiry and each reply depends only on the question and scenario. `run` rejects unknown questions, missing replies and exhausted question budgets.

To diagnose an unsolvable menu, use `ambiguity?`. Cy and Di give the same replies about gardening and singing. No follow-up using those questions can separate them. Asking about painting distinguishes them. `ambiguity_some` proves that the reported scenarios have different secrets and agree on every available reply.

For a nonempty scenario list, `ambiguity_none_iff` proves that a clear report guarantees a strategy with unrestricted depth and spending. An empty list has no conflicting pair and no playable strategy. `solve` checks a supplied question budget, which can still be too small for a solvable menu.

`minimum_spec` proves optimality across all trees, including those that repeat questions. A useful question removes at least one scenario on every branch, so a solvable set of `n` scenarios needs at most `n-1` questions. A result of `none` from `minimum?` means the scenario list is empty or no tree can solve every case. The search can grow exponentially. Use small finite scenario sets and put promising questions early in the menu.

# Find the first broken branch in a mystery
%%%
tag := "verification-audit-an-inquiry"
%%%

A player asks whether a guest works in the garden. If the answer is yes, a second question distinguishes Ada from Bo. The draft omits the branch for Bo's reply.

Import `Gamelib.Verification.Inquiry.Audit`.

```lean
namespace VerificationExamples.AuditInquiry
open Gamelib.Inquiry

inductive Question where
  | garden | sings
  deriving DecidableEq, Repr
open Question

def reply : Question → String → Bool
  | garden, guest => guest != "Cy"
  | sings, guest => guest == "Bo"

def cost : Question → Nat
  | garden => 1
  | sings => 2

def menu := [garden,sings]
def guests := ["Cy","Ada","Bo"]
def draft : Tree Question Bool String :=
  .ask garden [(false,.guess "Cy"),(true,.ask sings [(false,.guess "Ada")])]

#guard firstIssue reply id menu guests 2 draft ==
  some (.failed "Bo" "Bo" ⟨[(garden,true),(sings,true)],.missing sings true⟩)
#guard firstIssueWith reply id menu cost guests 2 2 draft ==
  some (.failed "Ada" "Ada" ⟨[(garden,true)],.unaffordable sings 2 1⟩)
#guard (traceWith reply menu cost "Bo" 2 3 draft).spent cost == 3

def fixed : Tree Question Bool String :=
  .ask garden [(false,.guess "Cy"),
    (true,.ask sings [(false,.guess "Ada"),(true,.guess "Bo")])]
#guard firstIssueWith reply id menu cost guests 2 3 fixed == none
#guard trace reply menu "Cy" 2 fixed == ⟨[(garden,false)],.guess "Cy"⟩
end VerificationExamples.AuditInquiry
```

With two energy, Ada fails before the singing question. With three, Bo reaches the missing branch. The player pays for each answer, including the answer with no matching branch. A guess costs nothing. At each question, the checker tests the depth limit, menu membership and price in that order. If several branches match a reply, it takes the first.

Use `trace` or `traceWith` for one scenario. The trace keeps a wrong guess so you can compare it with the expected secret. `firstIssueWith` checks scenarios in list order. It returns `some .empty` for an empty list. `firstIssueWith_eq_none` proves that a clear report means every supplied scenario reaches the correct guess within both limits and the list is nonempty. It says nothing about branches those scenarios never visit.

# Minimize the cost of clues
%%%
tag := "verification-minimize-the-cost-of-clues"
%%%

A player has to identify a room on a two-by-two map. A scan reveals the exact room for seven energy. Asking for the floor or the side costs two energy each.

Import `Gamelib.Verification.Inquiry.Search`.

```lean
namespace VerificationExamples.MinimizeTheCostOfClues
open Gamelib.Inquiry

inductive Hint where
  | scan | floor | side
  deriving DecidableEq
open Hint

def reply : Hint → Nat → Nat
  | scan, room => room
  | floor, room => room / 2
  | side, room => room % 2

def cost : Hint → Nat
  | scan => 7
  | _ => 2

def rooms := [0,1,2,3]
def menu := [scan,floor,side]
def plan := minimumCost? reply id menu cost rooms

#guard (minimum? reply id menu rooms).map Prod.fst == some 1
#guard plan.map Prod.fst == some 4
#guard (solveWith reply id menu cost 1 4 rooms).isNone
#guard (solveWith reply id menu cost 2 4 rooms).isSome
private def checkResult1 : Bool :=
  rooms.all fun room =>
    (plan.bind fun (energy,tree) => runWith reply menu cost room 2 energy tree) == some room
#guard checkResult1
end VerificationExamples.MinimizeTheCostOfClues
```

`solveWith` takes the question limit and then the spending limit. Both are inclusive. Before searching, `solveWith` checks for indistinguishable scenarios using only questions whose individual cost fits the budget. A clear result still leaves the total path cost to check. `runWith` charges the question before following its reply. Free questions still consume one question. Guesses consume neither resource. Use a common integer unit for the costs.

`minimumCost?` finds the smallest budget that guarantees a correct guess in every scenario. Only the questions on the chosen path cost energy. The returned tree can use more questions than a tree optimized for depth. `minimumCost_spec` proves the cost bound against every finite tree, including trees with more questions than the search uses. An empty scenario list or an unsolvable menu returns `none`.

# Rule out a short question budget
%%%
tag := "verification-rule-out-a-short-question-budget"
%%%

A player can ask whether a guest is a specific person. There are 32 guests and 31 names on the menu. Every guest has a distinct reply pattern. If all replies are negative, the player needs all 31 questions to identify the last guest.

Import `Gamelib.Verification.Inquiry.Search`.

```lean
namespace VerificationExamples.RuleOutAShortQuestionBudget
open Gamelib.Inquiry

def guests := List.range 32
def names := List.range 31
def reply (name guest : Nat) := name == guest

#guard ambiguity? reply id names guests == none
#guard depthBound reply id names guests == 31
#guard (solve reply id names 30 guests).isNone
#guard budgetBound reply id names (fun _ => 2) guests 61 == (31,62)
#guard (minimumCost? reply id names (fun _ => 2) guests).map Prod.fst == some 62
end VerificationExamples.RuleOutAShortQuestionBudget
```

For each question, count how many scenarios fall outside its largest reply group. Take the largest of those counts. Along a path that keeps the largest remaining group, each question can exclude at most that many scenarios. A correct guess can cover at most the number of scenarios sharing the most common secret. `depthBound` divides the number that must be excluded by the maximum exclusions per question and rounds up. If no question separates any scenarios it returns zero. Use `ambiguity?` to check whether the menu can solve the mystery.

`budgetBound` uses only questions whose individual prices fit the supplied budget. It returns a lower bound on question count and that bound times the cheapest eligible price. A free question can make the spending bound zero. `Solves.depthBound_le` and `SolvesWith.bounds` prove these necessary conditions. The solvers check them before searching. Passing the checks does not guarantee a solution.

# Select an ending from the current state
%%%
tag := "verification-contextual-dialogue"
%%%

Both replies lead to the gate. Only one reply gives the player a pass.
Use {name Gamelib.Dialogue.Script.contextual}`Script.contextual` to read the pass at the gate.
The script stores the node and the current state together.

Import `Gamelib.Simulation.Dialogue`.

```lean
namespace VerificationExamples.GatePass
open Gamelib Gamelib.Dialogue

def page (n : Nat) (pass : Bool) : Page Nat Bool Bool String String Bool String :=
  match n with
  | 0 => .menu "Clerk" "Pass?" [
      ⟨true,"Take",1,[Effect.update fun _ => true,Effect.emit "issued"]⟩,
      ⟨false,"Skip",1,[]⟩]
  | _ => .ending "Guard" (if pass then "Enter" else "Wait") pass

def gate := Script.contextual 0 false page
#guard (gate.system.replay [.choose true]).any fun c =>
  gate.ending? c.state.1 == some true && c.signals == ["issued"]
#guard (gate.system.replay [.choose false]).any fun c =>
  gate.line c.state.1 == ("Guard","Wait") && c.signals.isEmpty
end VerificationExamples.GatePass
```

{name Gamelib.Dialogue.Script.contextual_step}`Script.contextual_step` proves that each step uses the page for the current state.
A failed effect hides the reply. A repeated visible action blocks the selection.
To check facts in a line, see {ref "verification-dialogue-knowledge"}[the scout example].

# Catch a character revealing an unknown fact
%%%
tag := "verification-dialogue-knowledge"
%%%

Two routes reach the same line. Only the first teaches the scout a secret. Include memory in the script state so the search can distinguish the two visits.

Import `Gamelib.Verification.DialogueKnowledge`.

```lean
namespace VerificationExamples.Scout
open Gamelib Gamelib.Dialogue

def story : Script Nat Bool Bool String String Unit Unit where
  start := 0
  initial := false
  page
    | 0 => .menu "Scout" "route" [
        ⟨true,"inspect",1,[Effect.update fun _ => true]⟩,⟨false,"skip",1,[]⟩,
        ⟨false,"secret",1,[Effect.require fun _ => false]⟩]
    | 1 => .line "Scout" "secret" 0
    | _ => .ending "Scout" "unused" ()

def memory : Knowledge Bool String String Nat where
  knows s _ _ := s
  requires _ k := if k == "secret" then [(1,true)] else []

#guard story.conflict? memory (0,false) == none
#guard story.conflict? memory (1,true) == none
#guard story.conflict? memory (1,false) == some ⟨"Scout","secret",1,true⟩
#guard story.auditKnowledge memory 0 == .cutoff
#guard story.auditKnowledge memory 1 == .found [.choose false]
end VerificationExamples.Scout
```

{name Gamelib.Dialogue.Script.auditKnowledge}`Script.auditKnowledge` checks each line and its visible choices. {name Gamelib.Dialogue.Script.auditKnowledge_spec}`Script.auditKnowledge_spec` proves that a reported path is shortest. A cutoff only excludes conflicts through the given depth.

A script from {name Gamelib.Dialogue.Script.contextual}`Script.contextual` keeps its state in the node, and its own state is `Unit`. Use {name Gamelib.Dialogue.Script.auditKnowledgeAt}`Script.auditKnowledgeAt` for it, and read the state with `s.1.2`. A memory for {name Gamelib.Dialogue.Script.auditKnowledge}`Script.auditKnowledge` can only be constant there, so its answer says nothing.

The search groups visible replies by key, so the action key must be hashable. Two visible replies with the same key block that action.

# Check the case of a detective story
%%%
tag := "verification-case-file"
%%%

Write the truth as a timetable. Then compare each statement with it. {name Gamelib.CaseFile.pairFaults}`CaseFile.pairFaults` finds a contradiction that the game refuses, so a right thought of the player never counts as wrong. {name Gamelib.Needed.smallest}`Needed.smallest` lists the smallest sets of clues that prove the case.

Import `Gamelib.Simulation.CaseFile`, `Gamelib.Verification.Disclosure.Proofs`.

```lean
namespace VerificationExamples.Tower
open Gamelib

/-- Minutes in a tower with a bell. The stairs take four minutes. The yard sees the bell. -/
def night : CaseFile String String where
  night := [⟨"Ida","yard",0,30⟩,⟨"Ida","bell",34,40⟩,⟨"Max","yard",0,40⟩,⟨"Uma","cellar",0,40⟩]
  travel := fun a b => some (if a = b then 0 else 4)
  sees := fun a b => a = "yard" && b = "bell"

def statements : List (CaseFile.Statement String String String) := [
  {key := "Ida stayed", speaker := "Ida", claim := ⟨"Ida","yard",0,40⟩, kind := .lie "She rang the bell."},
  {key := "Max looked up", speaker := "Max", claim := ⟨"Ida","bell",34,40⟩, source := .saw}]
#guard night.issues == []
#guard night.statementFaults statements == []
-- The lie and the look contradict each other. The game must accept this pair.
#guard night.pairFaults statements [] [] == [.refused "Ida stayed" "Max looked up"]

/-- Three minutes at the bell. Uma was in the cellar until 36, so the time is too short with the stairs. -/
def deed : CaseFile.Deed String := ⟨"bell",30,40,3⟩
#guard night.present deed "Ida"
#guard !night.chance [⟨"Uma","cellar",0,36⟩] deed "Uma"

/-- Each clue leaves some people. -/
def fits (clue who : String) : Bool :=
  if clue = "small shoe" then who = "Ida" || who = "Uma" else if clue = "wet coat" then who != "Uma" else true
def solved := Disclosure.settles fits id ["Ida","Max","Uma"] "Ida"
#guard Needed.smallest solved ["small shoe","wet coat","feather"] == [["small shoe","wet coat"]]
#guard Needed.vital solved ["small shoe","wet coat","feather"] == ["small shoe","wet coat"]
#guard Needed.spare solved ["small shoe","wet coat","feather"] == ["feather"]
end VerificationExamples.Tower
```

{name Gamelib.Needed.smallest_complete}`Needed.smallest_complete` proves that no smallest set is missing if more things never hurt. {name Gamelib.Disclosure.settles_monotone}`Disclosure.settles_monotone` proves this condition for clues. {name Gamelib.CaseFile.onlookers}`CaseFile.onlookers` lists people who could watch the deed. See the [complete detective brief](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Maps/ColdKiln.lean).

# Measure the choices of a story
%%%
tag := "verification-story-measure"
%%%

Find out what the choices of a script change, how long a play takes and how often random replies win.

Import `Gamelib.Verification.DialogueStory`.

```lean
namespace VerificationExamples.Ferry
open Gamelib Gamelib.Dialogue

/-- A ferryman asks for a coin. Both polite replies lead to the same answer. -/
def ferry : Script Nat Unit Nat String String String Unit where
  start := 0
  initial := ()
  page
    | 0 => .menu "Ferryman" "A coin, please." [⟨0,"Here.",1,[]⟩,⟨1,"With pleasure.",1,[]⟩,⟨2,"Never.",2,[]⟩]
    | 1 => .ending "Ferryman" "Step in, and mind the wet plank." "across"
    | _ => .ending "Ferryman" "Then swim." "wet"

def ways := ferry.plays?.getD []
#guard ways.map (·.ending) == ["across","across","wet"]
#guard ferry.luck? (· == "across") == some (2/3)
-- The first two replies mean the same. Do not sell them as a choice that counts.
#guard (ferry.idleChoices? 0).map List.length == some 1
#guard ways.map (·.words wordCount) == [14,14,9]
-- A second play can bring two or seven new words.
#guard Play.secondPlay? wordCount ways == some (2/9,7/14)
end VerificationExamples.Ferry
```

{name Gamelib.Dialogue.Script.plays?}`Script.plays?` gives no list if the script has a loop or too many ways. {name Gamelib.Dialogue.Script.tally?}`Script.tally?` adds up the ways without a list. A low chance for random replies does not show that the choice is interesting. Ask players.
