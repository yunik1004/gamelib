import Gamelib.Tactic.Brief.Aims

namespace GamelibTest.BriefAims
open Gamelib.DesignDoc

private def climb : Nat := 20
private def cliff : Nat := 24
private def rows : List (Brief Nat) := [
  ⟨1,"Cliff",[``cliff],[.sample "One climb is too short" (climb < cliff),.review "Watch a new player at the cliff."]⟩,
  ⟨2,"Climb",[``climb],[.sample "A climb covers twenty meters" (climb == 20)]⟩]
private def v : String := Brief.version (climb,cliff)
private def seen (version : String) (held : Bool := true) : Brief.Play := ⟨version,"2026-12-23","tester 1",held,"Rested on the ledge."⟩
private def aims (basis : Brief.Basis) (results : List Brief.Play) (gaps : List String := []) : List (Brief.Aim Nat) := [
  ⟨1,"Learns to rest on the way up.",[.limit "One climb is too short" basis,.play "Watch a new player at the cliff." results],gaps⟩,
  ⟨2,"Knows how far a climb goes.",[.limit "A climb covers twenty meters" (.reported "engine test 3" "20 m")],[]⟩]
private def good : Brief.Basis := .derived [``climb,``cliff] "The cliff is higher than one climb."

-- A person confirmed row 1. No person can confirm row 2.
run_cmd guardBriefAims rows (aims good [seen v]) v [2]
#guard Brief.unconfirmed rows (aims good [seen v]) v == [(2,[.noPlay])]
#guard (Brief.unconfirmed rows (aims (.assumed "a guess") [] ["No ledge yet"]) v).head? ==
  some (1,[.assumed "One climb is too short",.unplayed "Watch a new player at the cliff.",.gap "No ledge yet"])
#guard (Brief.unconfirmed rows (aims (.fitted "set to the result") [seen "old"]) v).head? ==
  some (1,[.fitted "One climb is too short",.outdated "Watch a new player at the cliff."])
-- A limit of unknown origin counts as fitted.
#guard (Brief.unconfirmed rows (aims .unrecorded [seen v]) v).head? == some (1,[.fitted "One climb is too short"])
-- A change of the design changes its version.
#guard Brief.version (climb,cliff) != Brief.version (climb,cliff+1)
-- The last test of the current version counts.
#guard ((aims good [seen v false,seen v,seen "old" false]).head?.bind fun a => rows.head?.map (a.doubts · v)) == some []

/-- error: row '1' is not confirmed -/
#guard_msgs in run_cmd guardBriefAims rows (aims good []) v [2]
/-- error: row '1' is listed as not confirmed, but it is confirmed or missing -/
#guard_msgs in run_cmd guardBriefAims rows (aims good [seen v]) v [1,2]
/--
error: row '1' failed the play test 'Watch a new player at the cliff.': Rested on the ledge.
row '1' is not confirmed
-/
#guard_msgs in run_cmd guardBriefAims rows (aims good [seen v false]) v [2]
/--
error: row '1' gives no reason for 'One climb is too short'
row '1' derives 'One climb is too short' from unknown 'nowhere'
row '1' has an incomplete play test for 'Watch a new player at the cliff.'
-/
#guard_msgs in run_cmd guardBriefAims rows (aims (.derived [`nowhere] " ") [{seen v with date := ""}]) v [2]
/-- error: the aims [1] do not match the rows [1, 2] -/
#guard_msgs in run_cmd guardBriefAims rows ((aims good []).take 1) v [1,2]
/--
error: row '1' has no aim for the player
row '1' has a limit for unknown 'Speed'
-/
#guard_msgs in run_cmd guardBriefAims (rows.take 1) [⟨1," ",[.limit "Speed" good],[]⟩] v [1]
#guard Brief.unconfirmed (rows.take 1) [⟨1,"Learns to rest.",[],[]⟩] v ==
  [(1,[.unstated "One climb is too short",.unplayed "Watch a new player at the cliff."])]

/-! AI opinions stay apart from all other evidence. -/
private def said : Brief.Opinion := ⟨"judge 1","2026-12-24","text 1","fits","The gap is clear."⟩
private def heard (basis : Brief.Basis) (l : List Brief.Opinion) : List (Brief.Aim Nat) :=
  (aims basis []).map fun a => if a.key == 1 then {a with evidence := a.evidence ++ [.opinion "One climb is too short" l]} else a
-- A good opinion removes no doubt, and a limit that follows an opinion still needs support.
#guard Brief.unconfirmed rows (heard (.assumed "a guess") [said]) v == Brief.unconfirmed rows (aims (.assumed "a guess") []) v
#guard (Brief.unconfirmed rows (heard (.advised "judge 1 asked for it") [said]) v).head? ==
  some (1,[.advised "One climb is too short",.unplayed "Watch a new player at the cliff."])
/-- error: row '1' is not confirmed -/
#guard_msgs in run_cmd guardBriefAims rows (heard good [said]) v [2]
/-- error: row '1' has an incomplete opinion on 'One climb is too short' -/
#guard_msgs in run_cmd guardBriefAims rows (heard good [{said with asked := ""}]) v [1,2]
/-- error: row '1' reports the AI evaluator 'judge 1' as a source for 'One climb is too short' -/
#guard_msgs in run_cmd guardBriefAims rows (heard (.reported "judge 1" "It fits.") [said]) v [1,2]

private theorem higher : climb < cliff := by decide
run_cmd do
  let linked := rows.map fun r => if r.key == 1 then {r with links := [``cliff,``higher]} else r
  let now := Brief.standing (← Lean.getEnv) linked (heard (.assumed "a guess") [said,{said with asked := "text 0",value := "too loose"}]) v
    [(1,"One climb is too short","text 1")]
  let expected : Brief.Standing Nat := {
    key := 1, proved := [``higher], calculated := ["One climb is too short"]
    opinions := [("One climb is too short","judge 1","fits")]
    outdated := [("One climb is too short","judge 1","too loose")]
    unsupported := ["One climb is too short","Watch a new player at the cliff."] }
  unless now.head? == some expected do throwError "{repr now}"
  let played := Brief.standing (← Lean.getEnv) rows (aims good [seen v]) v
  unless played.map (fun s => (s.played,s.unsupported)) == [(["Watch a new player at the cliff."],[]),([],[])] do throwError "{repr played}"

/-! A failed play test stays visible. It is no support, and an admitted row does not hide it. -/
#guard (Brief.unconfirmed rows (aims good [seen v false]) v).head? == some (1,[.failed "Watch a new player at the cliff."])
/-- error: row '1' failed the play test 'Watch a new player at the cliff.': Rested on the ledge. -/
#guard_msgs in run_cmd guardBriefAims rows (aims good [seen v false]) v [1,2]
run_cmd do
  let now := Brief.standing (← Lean.getEnv) rows (aims good [seen v false]) v
  unless now.map (fun s => (s.played,s.unsupported)) == [([],["Watch a new player at the cliff."]),([],[])] do throwError "{repr now}"
  -- An answer about another row or another sample is not current.
  for text in [(2,"One climb is too short","text 1"),(1,"A climb covers twenty meters","text 1")] do
    let now := Brief.standing (← Lean.getEnv) rows (heard good [said]) v [text]
    unless (now.map fun s => (s.opinions.length,s.outdated.length)) == [(0,1),(0,0)] do throwError "{repr now}"

/-- error: row '1' derives 'One climb is too short' from nothing -/
#guard_msgs in run_cmd guardBriefAims rows (aims (.derived [] "A reason.") [seen v]) v [2]
/-- error: row '1' has a blank gap -/
#guard_msgs in run_cmd guardBriefAims rows (aims good [seen v] [" "]) v [1,2]
/-- error: row '1' has an incomplete opinion on 'One climb is too short' -/
#guard_msgs in run_cmd guardBriefAims rows (heard good []) v [1,2]
/-- error: row '2' repeats the limit for 'A climb covers twenty meters' -/
#guard_msgs in run_cmd guardBriefAims rows ((aims good [seen v]).map fun a => if a.key == 2 then {a with evidence := a.evidence ++ a.evidence} else a) v [2]

-- A label can be short if it ends with the sign. A short label that fits two samples stays unknown.
#guard Brief.fullLabel ["One climb","One cliff","Two"] "Tw…" == "Two" && Brief.fullLabel ["One climb","One cliff"] "One…" == "One…" && Brief.fullLabel ["Two"] "Tw" == "Tw"
run_cmd guardBriefAims rows ((aims good [seen v]).map fun a => {a with evidence := a.evidence.map fun | .limit "One climb is too short" b => .limit "One climb…" b | e => e}) v [2]

-- Several checks give all their problems at once.
/--
error: the design version is blank
row '9' is missing
-/
#guard_msgs in run_cmd Brief.together [guardBriefAims rows (aims good []) "" [1,2],guardBrief [1,2] rows,guardBrief [1,2,9] rows]

/-- error: the design version is blank -/
#guard_msgs in run_cmd guardBriefAims rows (aims good []) "" [1,2]
end GamelibTest.BriefAims
