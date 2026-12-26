import Gamelib.Tactic.Brief.Flow

namespace GamelibTest.BriefFlow
open Gamelib.DesignDoc

private def look := ["cliff"]
private def good : Flow := {beats := [
  {name := "meadow",seconds := 20,role := .story,story := "The village is empty.",art := look},
  {name := "low cliff",seconds := 30,role := .teach,skill := "climb",strain := 2,reward := "a view",art := look},
  {name := "high cliff",seconds := 40,role := .test,skill := "climb",strain := 5,reward := "a chest",art := look}]}
private def after (b : Flow.Beat) : Flow := {good with beats := good.beats ++ [b]}
private def camp : Flow.Beat := {name := "camp",seconds := 30,role := .rest,art := look}
#guard good.issues == [] && good.complete && good.seconds == 90 && good.art == look
#guard ({beats := []} : Flow).issues == [.empty]
#guard (after {camp with role := .test,skill := "swim"}).issues == [.tiring "camp" 100,.untaught "camp" "swim"].reverse
#guard (after {camp with role := .teach,skill := "swim",seconds := 10}).issues == [.untested "swim"]
#guard (after {camp with strain := 8}).issues == [] && (after {camp with strain := 9}).issues == [.steep "camp" 5 9]
#guard (after {camp with seconds := 60}).issues == [] && (after {camp with seconds := 61}).issues == [.unrewarded "camp" 61]
#guard (after {camp with art := [" "]}).issues == [.noArt "camp"]
#guard ({good with beats := good.beats.drop 1}).issues == [.noStory]
#guard ([{camp with name := ""},{camp with seconds := 0},{camp with strain := 11},{camp with role := .twist}] : List Flow.Beat).all
  fun b => !(after b).complete
#guard !(after {camp with role := .teach}).complete
-- A lesson after the test comes too late and has no test of its own.
#guard ({good with rise := 5,beats := good.beats.take 1 ++ (good.beats.drop 1).reverse} : Flow).issues ==
  [.untaught "high cliff" "climb",.untested "climb"]
-- Two beats need two names.
#guard (after {camp with name := "meadow"}).issues == [.repeated "meadow"] && !(after {camp with name := "meadow"}).complete
-- A long stretch gives one problem.
#guard ((after {camp with seconds := 70}).beats ++ [{camp with name := "inn"}] |> fun beats => ({beats} : Flow).issues) == [.unrewarded "camp" 70]

/-! ## Comparison with a simulation -/
private def m (beat : String) (best trouble : Float) : Flow.Measure := {beat, best := some best, trouble := some trouble}
#guard good.clashes [m "low cliff" 10 1,m "high cliff" 20 3] == []
#guard good.clashes [m "low cliff" 10 1] == [.unmeasured "high cliff"]
#guard good.clashes [m "high cliff" 20 3] == [.unmeasured "low cliff"]
#guard good.clashes [m "low cliff" 10 1,m "high cliff" 20 3,m "high cliff" 50 3] == [.repeated "high cliff"]
-- A simulation must run for more than twice the time of the beat, unless every player finishes.
#guard [(60,[.cut "low cliff"]),(61,[])].all fun (limit,out) =>
  good.clashes [{m "low cliff" 10 1 with usual := some 40,limit := some limit},m "high cliff" 20 3] == out
#guard good.clashes [m "low cliff" 31 1,m "high cliff" 40 1] == [.short "low cliff"]
#guard good.clashes [m "low cliff" 6 1,m "high cliff" 7 1] == [.long "high cliff"]
-- The low cliff has 30 seconds, so a usual time of 60 seconds is the limit.
#guard good.clashes [{m "low cliff" 10 1 with usual := some 60},m "high cliff" 20 3] == []
#guard good.clashes [{m "low cliff" 10 1 with usual := some 61},m "high cliff" 20 3] == [.slow "low cliff"]
#guard ({good with slack := 6}).clashes [m "low cliff" 6 1,m "high cliff" 7 1] == []
-- The mean of no players is not a number, so it measures nothing.
#guard good.clashes [m "low cliff" (0/0) 1,m "high cliff" 20 3] == [.unmeasured "low cliff"]
#guard good.clashes [{m "low cliff" 10 1 with usual := some (0/0)},m "high cliff" 20 3] == []
-- The strain is 2 and 5. Twice the trouble plus one is still accepted.
#guard good.clashes [m "low cliff" 10 7,m "high cliff" 20 3] == []
#guard good.clashes [m "low cliff" 10 7.5,m "high cliff" 20 3] == [.swapped "low cliff" "high cliff"]
#guard good.clashes [m "low cliff" 10 1,m "high cliff" 20 3,m "cave" 1 0] == [.unknown "cave"]
#guard good.clashes [m "low cliff" 10 1,{m "high cliff" 2 3 with stuck := true}] == [.stuck "high cliff"]
#guard good.clashes [m "low cliff" 10 1,{beat := "high cliff",stuck := true,limit := some 90}] == [.stuck "high cliff"]

private def aim (gaps : List String) : List (Brief.Aim Nat) := [⟨1,"Feels the height.",[],gaps⟩]
private def dull := after {camp with seconds := 70}
run_cmd guardBriefFlow (aim dull.gaps) 1 dull
/-- error: row '1' hides a gap: The player gets no reward for 70 seconds up to 'camp'. -/
#guard_msgs in run_cmd guardBriefFlow (aim []) 1 dull
/-- error: The beat 'camp' is incomplete. -/
#guard_msgs in run_cmd guardBriefFlow (aim []) 1 (after {camp with seconds := 0})
/-- error: row '2' has no aim -/
#guard_msgs in run_cmd guardBriefFlow (aim []) 2 good
/-- error: row '1' hides a clash: Nobody can play 'low cliff' in the time of the flow. -/
#guard_msgs in run_cmd guardBriefFlow (aim good.gaps) 1 good [m "low cliff" 31 1,m "high cliff" 40 1]
run_cmd guardBriefFlow (aim ["Nobody can play 'low cliff' in the time of the flow."]) 1 good [m "low cliff" 31 1,m "high cliff" 40 1]
end GamelibTest.BriefFlow
