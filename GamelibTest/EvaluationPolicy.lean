import Gamelib.Verification.Evaluation.Policy

namespace GamelibTest.EvaluationPolicy

open Gamelib.Evaluation

private def gate : Criterion :=
  ⟨"gate", "Can the player enter?", ["open","ajar","closed"], ["open","ajar"]⟩
private def sign : Criterion :=
  ⟨"sign", "Which arrow appears?", ["left","right"], ["left"]⟩
private def request : Request :=
  ⟨"entrance","v2","frame 8",[gate],⟨["Jo","Al","Bo"],2⟩⟩
private def response (name : String) (rows : List Observation) : Evidence :=
  ⟨request.requestId,request.revision,request.artifact,name,rows⟩

private def seen (value : String) : Observation :=
  ⟨"gate",.observed,value,"The latch is visible.","center"⟩
private def left : Observation := ⟨"sign",.observed,"left","The arrow points left.","top"⟩
private def missing : Observation := ⟨"gate",.missing,"","No image.",""⟩
private def unclear : Observation := ⟨"gate",.uncertain,"","Glare covers the latch.",""⟩
private def jo := response "Jo" [seen "open"]
private def al := response "Al" [seen "ajar"]
private def bo := response "Bo" [seen "closed"]
private def verdict (batch : List Evidence) := (request.evaluate batch).toOption.map Report.verdict

#guard verdict [] == some .missingEvidence
#guard verdict [response "Jo" [missing]] == some .missingEvidence
#guard verdict [response "Jo" [unclear]] == some .inconclusive
#guard verdict [jo] == some .inconclusive
#guard verdict [bo] == some .inconclusive
#guard verdict [jo,al] == some .passed
#guard verdict [jo,al,response "Bo" [unclear]] == some .passed
#guard verdict [jo,al,bo] == some .inconclusive
#guard verdict [jo,response "Al" [seen "closed"],bo] == some .inconclusive
#guard verdict [response "Al" [seen "closed"],bo] == some .failed
#guard verdict [response "Jo" [missing],response "Al" [seen "closed"],bo] == some .failed

-- Reorder both the responses and the observations within a response.
private def pair := {request with criteria := [gate,sign]}
private def first := response "Jo" [left,seen "open"]
private def second := response "Bo" [seen "ajar",left]
private def expected : Report :=
  ⟨"entrance","v2","frame 8",.passed,
    [⟨"gate",.passed,[("Jo",seen "open"),("Bo",seen "ajar")]⟩,
     ⟨"sign",.passed,[("Jo",left),("Bo",left)]⟩],["Al"]⟩
#guard (pair.evaluate [second,first]).toOption == some expected
#guard (pair.evaluate [first,second]).toOption == some expected
#guard (request.evaluate [al]).toOption.any (·.absent == ["Jo","Bo"])

-- A valid quorum cannot hide an invalid third response.
#guard [jo, response "Jo" [seen "closed"], response "Cy" [seen "open"],
    {bo with requestId := "exit"}, {bo with revision := "v1"}, {bo with artifact := "frame 9"},
    response "Bo" [], response "Bo" [left], response "Bo" [seen "locked"],
    response "Bo" [seen "open",seen "open"], response "Bo" [{missing with value := "open"}],
    response "Bo" [{seen "open" with reference := " "}], response "Bo" [{unclear with reason := ""}]].all
    fun bad => (verdict [jo,al,bad]).isNone
#guard (pair.evaluate [jo]).toOption.isNone
#guard (request.evaluate [jo,jo]).toOption.isNone
#guard [0,4].all fun n =>
  ({request with policy := {request.policy with minVotes := n}}.evaluate []).toOption.isNone
#guard ({request with criteria := []}.evaluate []).toOption.isNone

private def totals (xs : List Verdict) := Report.overall (xs.map fun v => ⟨"item",v,[]⟩)
#guard totals [] == .missingEvidence
#guard totals [.inconclusive,.missingEvidence,.failed] == .failed
#guard totals [.missingEvidence,.inconclusive] == .missingEvidence
#guard totals [.passed,.inconclusive] == .inconclusive

-- Compare all 375 combinations of three responses and a valid quorum.
private def options : List (Option Observation) :=
  [none,some missing,some unclear,some (seen "open"),some (seen "closed")]

private def checkPanel (a b c : Option Observation) (n : Nat) : Bool :=
  let panel := [a,b,c]
  let batch := (request.policy.evaluators.zip panel).filterMap fun (name,row) =>
    row.map fun o => response name [o]
  let actual := {request with policy := {request.policy with minVotes := n}}.evaluate batch.reverse
  let observed := (panel.filterMap id).filter (·.status == .observed)
  let expected :=
    if panel.all (fun row => row.all (·.status == .missing)) then Verdict.missingEvidence
    else if observed.length < n then .inconclusive
    else if observed.all (·.value == "open") then .passed
    else if observed.all (·.value == "closed") then .failed
    else .inconclusive
  actual.toOption.any (·.verdict == expected)

#guard options.all fun a => options.all fun b => options.all fun c =>
  [1,2,3].all (checkPanel a b c)

end GamelibTest.EvaluationPolicy
