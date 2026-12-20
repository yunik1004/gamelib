import Gamelib.Tactic.Brief

open Gamelib.DesignDoc
namespace GamelibTest.Brief

def price := 4
def sale : Brief Nat := ⟨1,"Price",[``price],[.sample "cost" (price == 4)]⟩
def audio : Brief Nat := ⟨2,"Cue",[``price,``sale],
  [.review "Listen at checkout",.option "Use a chime",.conflict "The caption says free"]⟩

run_cmd guardBrief [1,2] [sale,audio]
run_cmd guardBrief [1] [sale] true
#guard Brief.outstanding [sale,audio] == audio.findings.map (2,·)
#guard Brief.outstanding [{sale with findings := [.sample "price" false,.review "cost"]}] ==
  [(1,.sample "price" false),(1,.review "cost")]

/-- error: empty source brief -/
#guard_msgs in
run_cmd guardBrief ([] : List Nat) []
/-- error: blank source key -/
#guard_msgs in
run_cmd guardBrief [" "] [⟨" ","Price",[``price],[.sample "cost" true]⟩]
/-- error: brief row '1' has duplicate sample labels -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with findings := sale.findings ++ sale.findings}] true
run_cmd guardBrief [1,2] [sale,{sale with key := 2}] true
/-- error: duplicate source key '1' -/
#guard_msgs in
run_cmd guardBrief [1,1] [sale,sale]
/-- error: expected brief row '2', got '1' -/
#guard_msgs in
run_cmd guardBrief [1,2] [sale,sale]
/-- error: missing brief row '2' -/
#guard_msgs in
run_cmd guardBrief [1,2] [sale]
/-- error: unexpected brief row '2' -/
#guard_msgs in
run_cmd guardBrief [1] [sale,audio]
/-- error: brief row '1' has no title -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with title := " "}]
/-- error: brief row '1' has no title -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with title := String.singleton (Char.ofNat 0x3000)}] true
/-- error: brief row '1' has a blank finding -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with findings := [.sample (String.singleton (Char.ofNat 0x200b)) true]}] true
/-- error: brief row '1' has no links -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with links := []}]
/-- error: brief row '1' refers to unknown declaration 'Ghost.sale' -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with links := [``price,`Ghost.sale]}]
/-- error: brief row '1' has no findings -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with findings := []}]
/-- error: brief row '1' has a blank finding -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with findings := [.option "  "]}]
/-- error: brief row '1' failed sample 'price' -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with findings := [.review "listen",.sample "price" false]}]
/-- error: brief row '2' needs review: Listen at checkout -/
#guard_msgs in
run_cmd guardBrief [1,2] [sale,audio] true


open Lean in
#guard toJson (Brief.outstanding [sale,audio]) ==
  toJson ([(2,Finding.review "Listen at checkout"),(2,.option "Use a chime"),
    (2,.conflict "The caption says free")] : List (Nat × Finding))

def saved := [sale.baseline, audio.baseline]
#guard Brief.unsampled [sale,audio] == [2]
#guard Brief.unsampled [{sale with findings := [.sample "cost" false]}] == []
#guard Brief.unsampled ([] : List (Brief Nat)) == []
#guard (Lean.fromJson? (Lean.toJson saved)).toOption == some saved
run_cmd guardBriefRevision saved [{sale with findings := [.sample "new" (price > 0), .sample "cost" (price == 4)]},audio]
/-- error: brief row '1' lost sample 'cost' -/
#guard_msgs in
run_cmd guardBriefRevision saved [{sale with findings := [.review "cost"]},audio]
/-- error: brief row '1' expected title 'Price', got 'Cue' -/
#guard_msgs in
run_cmd guardBriefRevision saved [{sale with title := "Cue"},audio]
/-- error: brief row '1' has duplicate sample labels -/
#guard_msgs in
run_cmd guardBriefRevision saved [{sale with findings := sale.findings ++ sale.findings},audio]
/-- error: baseline row '1' has duplicate sample labels -/
#guard_msgs in
run_cmd guardBriefRevision [⟨1,"Price",["cost","cost"]⟩] [sale]
/-- error: brief row '1' failed sample 'cost' -/
#guard_msgs in
run_cmd guardBriefRevision saved [{sale with findings := [.sample "cost" false]},audio]
end GamelibTest.Brief
