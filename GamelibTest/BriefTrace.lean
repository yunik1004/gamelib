import Gamelib.Tactic.Brief.Trace

namespace BriefTraceTest
open Gamelib.DesignDoc

def display := "clock"
def delay := 80
def old : List (Brief Nat) :=
  [⟨1,"Cue",[``display,``Nat.succ],[.sample "timing" (delay ≤ 100)]⟩]
def loose : List (Brief Nat) :=
  [⟨1,"Cue",[``display,``Nat.succ],[.sample "timing" (delay ≤ 120)]⟩]
inductive Cue where | timer
def custom : List (Brief Cue) :=
  [⟨.timer,"Clock",[``display],[.review "Check the clock"]⟩]
def other : List (Brief Nat) := []
private def caption := "Clock"
private def hidden : List (Brief Nat) := [⟨1,"Clock",[``caption],[.review "Compare captions"]⟩]
abbrev Rows := List (Brief Nat)
def aliasRows : Rows := old
#guard old == loose
run_cmd guardBriefRevision (old.map Brief.baseline) loose

run_cmd do
  let env ← Lean.getEnv
  let scopes := [`BriefTraceTest]
  let .ok before := Brief.snapshot old env scopes ``old | throwError "snapshot failed"
  let .ok after := Brief.snapshot loose env scopes ``loose | throwError "snapshot failed"
  let .ok direct := Brief.snapshotOf env scopes ``old | throwError "root snapshot failed"
  unless direct == before do throwError "direct snapshot differs"
  let .ok specific := Brief.snapshotOf env scopes ``custom | throwError "custom key failed"
  unless specific.any (·.key == "BriefTraceTest.display") do throwError "missing local link"
  let .ok empty := Brief.snapshotOf env scopes ``other | throwError "empty snapshot failed"
  if empty.any (·.key == "BriefTraceTest.display") then throwError "unrelated link"
  let .error (.invalidRoot _) := Brief.snapshot old env scopes ``custom |
    throwError "accepted the wrong key type"
  let .error (.capture (.budget _)) := Brief.snapshotOf env scopes ``old 0 |
    throwError "ignored budget for direct snapshot"
  let .ok internal := Brief.snapshotOf env scopes ``hidden | throwError "private root failed"
  unless internal.any (·.key == (``caption).toString) do throwError "missing private link"
  let .error (.capture (.outside _)) := Brief.snapshotOf env [`Other] ``hidden |
    throwError "ignored scope for private root"
  let .error (.invalidRoot _) := Brief.snapshotOf env scopes ``aliasRows |
    throwError "accepted an alias for the list type"
  unless before.map (·.key) == ["BriefTraceTest.delay","BriefTraceTest.display","BriefTraceTest.old"] do
    throwError "unexpected scope: {repr before}"
  unless (before.find? (·.key == "BriefTraceTest.old")).map (·.revision) !=
      (after.find? (·.key == "BriefTraceTest.loose")).map (·.revision) do
    throwError "missed a changed limit"

  let .error (.invalidRoot _) := Brief.snapshot old env scopes ``delay | throwError "accepted a number"
  let .error (.capture (.unknown _)) := Brief.snapshot old env scopes `Ghost.noBrief |
    throwError "accepted a missing root"
  let .error (.capture (.outside _)) := Brief.snapshot old env [] ``old | throwError "ignored scope"
  let .error (.capture (.budget _)) := Brief.snapshot old env scopes ``old 0 | throwError "ignored budget"


def rows := old ++ [⟨2,"Audio",[``display],[.review "Listen for a click"]⟩]
def audit := Brief.auditCitations rows [4,1,9,2]
def issue {A E : Type} (r : Except E A) : Option E :=
  match r with
  | .ok _ => none
  | .error e => some e

private def byTopic := Brief.auditTopics rows ["mix","save","timing"]
#guard (byTopic [(1,["timing","mix"]),(2,["mix"])]).toOption == some
  [⟨"mix",[1,2],[2],[(2,.review "Listen for a click")]⟩,
   ⟨"save",[],[],[]⟩, ⟨"timing",[1],[],[]⟩]
#guard (Brief.auditTopics other [1] []).toOption == some [⟨1,[],[],[]⟩]
#guard issue (byTopic [(1,["mix","mix"])]) == some (.repeated 1 "mix")
#guard issue (byTopic [(1,["entry"])]) == some (.unknown 1 "entry")
#guard issue (byTopic [(1,["mix"])]) == some (.missingRow 2)
#guard issue (byTopic [(1,[])]) == some (.empty 1)
#guard issue (Brief.auditTopics rows [1,1] []) == some (.duplicateSource 1)
private def mixed : List (Brief Nat) :=
  [⟨3,"Mix",[``display],[.sample "left" true,.sample "right" false,.conflict "Gain"]⟩]
#guard (Brief.auditTopics mixed [0] [(3,[0])]).toOption ==
  some [⟨0,[3],[],[(3,.sample "right" false),(3,.conflict "Gain")]⟩]

run_cmd guardBriefTopics old ["cue","clock"] [(1,["clock","cue"])]
-- The topic check counts samples. The brief check tests their results.
run_cmd guardBriefTopics mixed [0] [(3,[0])]
/-- error: empty topic checklist -/
#guard_msgs in
run_cmd guardBriefTopics other ([] : List Nat) []
/-- error: topics without rows: 8, 1 -/
#guard_msgs in
run_cmd guardBriefTopics other [8,1] []
/-- error: row '1' has unknown topic 'cue' -/
#guard_msgs in
run_cmd guardBriefTopics old ["clock"] [(1,["cue"])]
/-- error: row '1' repeats topic 'clock' -/
#guard_msgs in
run_cmd guardBriefTopics old ["clock"] [(1,["clock","clock"])]
/-- error: missing topics for row '2' -/
#guard_msgs in
run_cmd guardBriefTopics rows [1,2] [(1,[1])]
/--
error: topics without rows: save, timing
rows without samples: 2
-/
#guard_msgs in
run_cmd guardBriefTopics rows ["mix","save","cue","timing"] [(1,["cue"]),(2,["mix","cue"])]

#guard (audit [(1,[1,2]),(2,[1])]).toOption == some [4,9]
#guard (audit [(1,[1,2]),(2,[9,4])]).toOption == some []
#guard issue (audit [(2,[1])]) == some (.wrongRow 1 2)
#guard issue (audit [(1,[1])]) == some (.missingRow 2)
#guard issue (audit [(1,[1]),(2,[4]),(3,[1])]) == some (.extraRow 3)
#guard issue (audit [(1,[])]) == some (.empty 1)
#guard issue (audit [(1,[1,1])]) == some (.repeated 1 1)
#guard issue (audit [(1,[1,8])]) == some (.unknown 1 8)
#guard issue (Brief.auditCitations rows [1,1] []) == some (.duplicateSource 1)
#guard issue (Brief.auditCitations (old ++ old) [1] [(1,[1])]) == some (.duplicateRow 1)
#guard (Brief.auditCitations ([] : List (Brief Nat)) [1,2] []).toOption == some [1,2]

private def catalog := [(10,"Cue sheet"),(20,"Mix notes"),(30,"Draft")]
private def cue : Brief.Note Nat := .reported 10 "Opening" "Ring at 80 ms"
private def mix : Brief.Note Nat := .reported 20 "Timing" "Ring at 90 ms"
private def locations : List (Nat × List (Brief.Note Nat)) :=
  [(8,[cue, mix, .reported 10 "Opening" "Start the fade", .assumed "Ending"]),
   (3,[.unknown "Opening", .dispute 10 20 "Timing" none, cue, mix])]

#guard Brief.rowsCitingOnly locations (fun _ _ => true) == [8,3]
private def bySource (id : Nat) (_ : String) := some id
#guard Brief.rowsByReportGroup locations bySource [[10,20],[20,10],[10,10],[10,20],[],[30]] ==
  [[8,3],[8,3],[8,3],[8,3],[],[]]
#guard Brief.rowsByReportGroup locations bySource [] == []
#guard Brief.rowsByReportGroup locations bySource [[],[]] == [[],[]]
#guard Brief.rowsByReportGroup [(8,[cue]),(3,[mix])] bySource [[10,20],[20],[10]] ==
  [[],[3],[8]]
#guard Brief.rowsByReportGroup locations (fun id _ => if id == 10 then some id else none)
  [[20],[10,20],[10]] == [[],[],[8,3]]
#guard Brief.rowsByReportGroup locations (fun _ loc => some loc)
  [["Opening","Timing"],["Opening","Ending"]] == [[8,3],[]]
#guard Brief.rowsCitingOnly locations (fun id _ => id == 10) == []
#guard Brief.rowsCitingOnly locations (fun id _ => id == 20) == []
#guard Brief.rowsCitingOnly (K := Nat) (S := Nat) [] (fun _ _ => true) == []
#guard Brief.rowsCitingOnly
  [(9,[cue,cue,.unknown "Other source?"]), (6,[]), (4,[.assumed "Opening"]),
   (7,[.disputeWithin 10 "Start" none]), (2,[cue,.reported 10 "Ending" "Fade"]),
   (3,[.assumed "Ending",cue]), (1,[.reported 20 "Opening" "Start"])]
  (fun id loc => id == 10 && loc == "Opening") == [9,3]

#guard Brief.rowsByLocation locations [(10,"Opening"), (20,"Opening"), (10,"Opening")] ==
  [((10,"Opening"),[8,3]), ((20,"Opening"),[]), ((10,"Opening"),[8,3])]
#guard Brief.rowsByLocation locations [(10,"Ending"), (20,"Timing"), (10,"Timing")] ==
  [((10,"Ending"),[]), ((20,"Timing"),[8,3]), ((10,"Timing"),[])]
#guard Brief.rowsByLocation locations [(10,"opening"), (10,"Opening ")] ==
  [((10,"opening"),[]), ((10,"Opening "),[])]
#guard (Brief.rowsByLocation locations []).isEmpty
#guard Brief.rowsByLocation (K := Nat) [] [(10,"Opening")] == [((10,"Opening"),[])]

#guard Brief.missingReports locations [] == []
#guard Brief.missingReports locations [(3,10,"Opening"), (8,20,"Timing"), (3,10,"Opening")] == []
#guard Brief.missingReports locations
    [(8,10,"Ending"), (3,20,"Opening"), (3,20,"Timing"), (8,10,"Ending")] ==
  [(8,10,"Ending"), (3,20,"Opening"), (8,10,"Ending")]
#guard Brief.missingReports [(8,[cue]), (3,[mix])] [(3,10,"Opening")] == [(3,10,"Opening")]
#guard Brief.missingReports [] [(8,10,"Opening")] == [(8,10,"Opening")]

#guard Brief.unexpectedReports locations 10 [] == [(8,"Opening"),(8,"Opening"),(3,"Opening")]
#guard Brief.unexpectedReports locations 10 [(8,"Opening"),(8,"Opening")] == [(3,"Opening")]
#guard Brief.unexpectedReports locations 10 [(8,"Opening"),(3,"Opening")] == []
#guard Brief.unexpectedReports locations 20 [(8,"timing"),(3,"Timing")] == [(8,"Timing")]
#guard Brief.unexpectedReports locations 30 [] == []
#guard Brief.unexpectedReports [] 10 [(8,"Opening")] == []
#guard Brief.unexpectedReports [(3,[cue,.reported 10 "End" "Stop",mix])] 10
  [(3,"Opening")] == [(3,"End")]

private def timingPair := ((10,"Opening"),(20,"Timing"))
#guard Brief.missingRelatedReports locations [] == []
#guard Brief.missingRelatedReports locations [timingPair, ((10,"Ending"),(30,"Mix"))] == []
#guard Brief.missingRelatedReports [(8,[cue,cue]), (3,[mix])] [timingPair] == [(8,20,"Timing")]
#guard Brief.missingRelatedReports [(8,[cue,.assumed "Timing"]), (3,[cue,mix])]
    [timingPair, ((10,"Opening"),(20,"timing")), timingPair] ==
  [(8,20,"Timing"), (8,20,"timing"), (3,20,"timing"), (8,20,"Timing")]
#guard Brief.missingRelatedReports [(3,[mix])] [((20,"Timing"),(10,"Opening"))] ==
  [(3,10,"Opening")]

private def endingPair := ((10,"Ending"),(20,"Timing"))
#guard Brief.missingCitationPairs locations [] == []
#guard Brief.missingCitationPairs (K := Nat) [] [timingPair] == [(none,timingPair)]
#guard Brief.missingCitationPairs locations [timingPair,endingPair] == [(none,endingPair)]
#guard Brief.missingCitationPairs [(8,[mix])] [timingPair] == [(none,timingPair)]
#guard Brief.missingCitationPairs [(8,[cue,cue]), (3,[mix]), (1,[cue,.assumed "Timing"])]
    [timingPair,endingPair,timingPair] ==
  [(some 8,timingPair),(some 1,timingPair),(none,endingPair),
   (some 8,timingPair),(some 1,timingPair)]
#guard Brief.missingCitationPairs [(8,[cue,mix]),(3,[mix])] [timingPair] == []
#guard Brief.missingCitationPairs [(8,[cue])] [((10,"Opening"),(10,"Opening"))] == []

private def checkNotes (xs : List (Brief.Note Nat)) :=
  Brief.auditNotes old catalog [(1,xs)]

#guard (checkNotes [cue,.reported 10 "End" "Mute",.unknown "Which bus?",.assumed "Stereo"]).toOption ==
  some [20,30]
#guard (checkNotes [.dispute 10 20 "Timing" none,mix,cue]).toOption == some [30]
#guard (checkNotes [cue,mix,.dispute 20 10 "Timing" (some "Use the cue sheet")]).toOption == some [30]
#guard issue (checkNotes [.assumed "Stereo",.unknown "When?"]) == some (.citation (.empty 1))
#guard issue (checkNotes [.reported 99 "Start" "Fade"]) == some (.citation (.unknown 1 99))
#guard issue (checkNotes [cue,.reported 10 " " "Fade"]) == some (.blankLocator 1 1)
#guard issue (checkNotes [.reported 10 "Start" ""]) == some (.blankText 1 0)
#guard issue (checkNotes [cue,.unknown "\u200b"]) == some (.blankText 1 1)
#guard issue (checkNotes [cue,.assumed " "]) == some (.blankText 1 1)
#guard issue (checkNotes [cue,.dispute 10 10 "Timing" none]) == some (.sameSource 1 1)
#guard issue (checkNotes [cue,.dispute 10 20 "Timing" (some " ")]) == some (.blankText 1 1)
#guard issue (checkNotes [cue,mix,.dispute 10 20 "" none]) == some (.blankText 1 2)
#guard issue (Brief.auditNotes rows catalog [(1,[cue,.dispute 10 20 "Timing" none]),(2,[mix])]) ==
  some (.missingStatement 1 1 20)
#guard issue (Brief.auditNotes old [(10," ")] [(1,[cue])]) == some (.blankSource 10)
#guard issue (Brief.auditNotes rows catalog [(2,[mix]),(1,[cue])]) == some (.citation (.wrongRow 1 2))
#guard issue (Brief.auditNotes old (catalog ++ catalog) [(1,[cue])]) ==
  some (.citation (.duplicateSource 10))
#guard Brief.openNotes [(1,[cue,.unknown "When?",mix,.dispute 10 20 "Start" none]),
    (2,[.dispute 10 20 "End" (some "Late"),.assumed "Dry",.unknown "Where?"])] ==
  [(1,.unknown "When?"),(1,.dispute 10 20 "Start" none),(2,.unknown "Where?")]

private def internal : Brief.Note Nat := .disputeWithin 10 "Opening time" none
private def alternate : Brief.Note Nat := .reported 10 "Opening" "Ring at 90 ms"
private def conflictRows : List (Brief Nat) :=
  [⟨8,"Start",[``display],[.conflict "Start times differ",.conflict "Units differ"]⟩,
   ⟨4,"End",[``display],[.sample "Observed" true,.review "Check the recording"]⟩,
   ⟨1,"Gain",[``display],[.option "Dry"]⟩]
private def conflictNotes : List (Nat × List (Brief.Note Nat)) :=
  [(8,[cue,alternate,internal]),(4,[cue,mix,.dispute 10 20 "End time" none]),
   (1,[cue,mix,.unknown "Where?",.dispute 10 20 "Gain" (some "Use dry")])]
#guard (Brief.auditNotes conflictRows catalog conflictNotes).toOption == some [30]
#guard Brief.conflictKeys conflictRows conflictNotes == [8,4]
#guard Brief.conflictKeys [] conflictNotes == []
#guard Brief.conflictKeys conflictRows [(8,[cue,alternate,internal]),
    (4,[cue,alternate,internal,internal]),(1,[cue])] == [8,4]
#guard Brief.conflictKeys conflictRows [(8,[cue,alternate,.disputeWithin 10 "Start" (some "Late")]),
    (4,[cue,.unknown "Where?"]),(1,[cue])] == [8]
#guard (checkNotes [internal,cue,alternate]).toOption == some [20,30]
#guard issue (checkNotes [cue,mix,internal]) == some (.missingAlternative 1 2 10)
#guard issue (checkNotes [mix,internal]) == some (.missingStatement 1 1 10)
#guard issue (checkNotes [cue,.reported 10 "Appendix" " Ring at 80 ms ",internal]) ==
  some (.missingAlternative 1 2 10)
#guard issue (checkNotes [cue,alternate,.disputeWithin 10 "" none]) == some (.blankText 1 2)
#guard issue (checkNotes [cue,alternate,.disputeWithin 10 "Start" (some " ")]) == some (.blankText 1 2)
#guard Brief.openNotes [(1,[cue,alternate,internal,.disputeWithin 10 "End" (some "Later")])] ==
  [(1,internal)]

run_cmd guardBriefNotes old (catalog.take 1) [(1,[cue,.unknown "Which bus?"])]
/-- error: uncited source IDs: 20, 30 -/
#guard_msgs in
run_cmd guardBriefNotes old catalog [(1,[cue])]
/-- error: row '1' cites unknown source '20' -/
#guard_msgs in
run_cmd guardBriefNotes old (catalog.take 1) [(1,[mix])]
/-- error: row '1' note 1 needs two distinct statements from source '10' -/
#guard_msgs in
run_cmd guardBriefNotes old catalog [(1,[cue,.disputeWithin 10 "Timing" none])]
/-- error: expected notes for row '1', got '2' -/
#guard_msgs in
run_cmd guardBriefNotes rows catalog [(2,[mix]),(1,[cue])]
end BriefTraceTest
