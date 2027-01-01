import Gamelib.Tactic.Brief.Hooks

/-! Reasons to go on playing: each one needs a sample against its mistake and a play test. -/
namespace GamelibTest.BriefHooks
open Gamelib.DesignDoc

def coins := 3
def rows : List (Brief Nat) := [
  ⟨1,"Two roads",[``coins],[.sample "New players gain more on the safe road" (coins == 3),.review "Ask why somebody took the short road."]⟩,
  ⟨2,"Prices",[``coins],[.sample "Three coins" (coins == 3)]⟩]
run_cmd guardBriefHooks rows [(.risk,["New players…"],[1])]
#guard Brief.hookIssues rows [] == ["the brief names no reason to go on playing"]
#guard Brief.hookIssues rows [(.risk,["Three coins"],[2,7])] == ["row '2' has no play test for hook 'Risk that pays'","hook 'Risk that pays' names missing row '7'"]
#guard Brief.hookIssues rows [(.risk,["Old players…"],[1]),(.risk,["Three coins"],[1])] ==
  ["hook 'Risk that pays' is repeated","hook 'Risk that pays' names the unknown sample 'Old players…'"]
#guard Brief.hookIssues rows [(⟨"Mood"," ","Is it dark?"⟩,[],[])] ==
  ["hook 'Mood' is incomplete","hook 'Mood' has no sample against its mistake. Is it dark?","hook 'Mood' names no row with a play test"]
/-- error: hook 'Next try at once' has no sample against its mistake. How much time goes into waiting and into parts that the player knows already? -/
#guard_msgs in run_cmd guardBriefHooks rows [(.again,[],[1])]
run_cmd guardBriefHooks rows [(.wish,["Three coins"],[1]),(.finish,["Three coins"],[1])]
/-- error: hook 'A next wish' has no sample against its mistake. Is a useful prize still open until shortly before the end? -/
#guard_msgs in run_cmd guardBriefHooks rows [(.wish,[],[1])]
/-- error: row '2' has no play test for hook 'The last steps count' -/
#guard_msgs in run_cmd guardBriefHooks rows [(.finish,["Three coins"],[2])]
#guard (Brief.Hook.known.map (·.title)).eraseDups.length == Brief.Hook.known.length
#guard Brief.Hook.known.all fun h => h.trap.endsWith "?"

def beat (role : Flow.Role) (strain : Nat) : Flow.Beat := {name := "a",seconds := 9,role,strain}
#guard ({beats := [beat .teach 2,beat .test 4,beat .rest 9,beat .test 3,beat .story 0,beat .rest 0,beat .twist 7]} : Flow).peaks == [4,3,7]
#guard ({beats := [beat .test 4,beat .rest 0,beat .test 7]} : Flow).climax
#guard !({beats := [beat .test 7,beat .rest 0,beat .test 7]} : Flow).climax && !({beats := [beat .test 7]} : Flow).climax && !({beats := []} : Flow).climax
#guard !({beats := [beat .test 8,beat .rest 0,beat .test 7,beat .rest 0]} : Flow).climax
end GamelibTest.BriefHooks
