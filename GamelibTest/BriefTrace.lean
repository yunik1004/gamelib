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
end BriefTraceTest
