import Gamelib.Tactic.Brief.Tables

/-! The flow of a game in turns against its trials. -/
namespace GamelibTest.BriefTables
open Gamelib Gamelib.DesignDoc

def flow : Flow := Flow.onTable [⟨"first cards",120,.teach,"warm",1,"a bed is safe","","" :: ["card"]⟩,⟨"pause",30,.story,"",0,"","The heating failed.",["picture"]⟩,⟨"cold wave",180,.test,"warm",4,"sunrise","",["card"]⟩]
#guard flow.issues == [] && flow.complete
/-- Two games with turns of one minute: a full one, and one that ends in its third turn. -/
def runs : List (Array Nat) := [#[0,1,0,2,0],#[1,0,3]]
#guard (flow.turnMeasures 60 runs).map (fun m => (m.beat,m.usual,m.trouble)) == [("first cards",some 120,some 1),("cold wave",some 120,some 2.5)]
#guard flow.clashes (flow.turnMeasures 60 runs) == []
-- No game reaches the last beat, so it has no measure.
#guard flow.clashes (flow.turnMeasures 60 [#[0,0]]) == [.unmeasured "cold wave"]
-- Without the limits of a table, the same flow has a problem.
#guard ({beats := flow.beats} : Flow).issues != []
#guard let l := Brief.TableTopic.tables ++ Brief.TableTopic.cooperative ++ Brief.TableTopic.rivals; (l.map (·.title)).eraseDups.length == l.length
end GamelibTest.BriefTables
