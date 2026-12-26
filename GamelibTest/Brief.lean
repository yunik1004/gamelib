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
def torn : Brief Nat := ⟨2,"Refund",[``price],[.sample "whole" false,.sample "price" true,.sample "half" false]⟩
/--
error: brief row '1' failed sample 'price'
brief row '2' failed sample 'whole'
brief row '2' failed sample 'half'
-/
#guard_msgs in
run_cmd guardBrief [1,2] [{sale with findings := [.sample "price" false,.sample "cost" true]},torn]
-- Another fault does not hide the failed samples, wherever its row is.
/--
error: brief row '2' failed sample 'whole'
brief row '2' failed sample 'half'
brief row '1' has no links
-/
#guard_msgs in
run_cmd guardBrief [1,2] [{sale with links := []},torn]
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

private def extra := {sale with key := 3, title := "Refund"}
run_cmd guardBriefExtension saved [1,2] [sale,audio]
run_cmd guardBriefExtension saved [3,1,2] [extra,sale,audio]
run_cmd guardBriefExtension saved [1,3,2] [sale,extra,audio]
run_cmd guardBriefExtension saved [1,2,3] [sale,audio,extra]
/-- error: unexpected brief row '3' -/
#guard_msgs in
run_cmd guardBriefRevision saved [sale,audio,extra]
/-- error: empty brief baseline -/
#guard_msgs in
run_cmd guardBriefExtension [] [1] [sale]
/-- error: baseline row '2' is missing or out of order -/
#guard_msgs in
run_cmd guardBriefExtension saved [1,3] [sale,extra]
/-- error: baseline row '2' is missing or out of order -/
#guard_msgs in
run_cmd guardBriefExtension saved [2,3,1] [audio,extra,sale]
/-- error: missing brief row '3' -/
#guard_msgs in
run_cmd guardBriefExtension saved [1,2,3] [sale,audio]
/-- error: brief row '1' lost sample 'cost' -/
#guard_msgs in
run_cmd guardBriefExtension saved [3,1,2] [extra,{sale with findings := [.review "cost"]},audio]
/-- error: brief row '3' failed sample 'refund' -/
#guard_msgs in
run_cmd guardBriefExtension saved [1,2,3] [sale,audio,{extra with findings := [.sample "refund" false]}]
/-- error: baseline row '1' is missing or out of order -/
#guard_msgs in
run_cmd guardBriefExtension [sale.baseline,sale.baseline] [1,2] [sale,audio]

private def renamed := {sale with findings := [.sample "unit cost" (price == 4)]}
private def change : Brief.Correction Nat := ⟨1,"cost","unit cost","Specify the unit."⟩
run_cmd guardBriefCorrections saved [] [1,2] [sale,audio]
run_cmd guardBriefCorrections saved [change] [3,1,2] [extra,renamed,audio]
/-- error: brief row '1' has a blank correction field -/
#guard_msgs in
run_cmd guardBriefCorrections saved [{change with reason := " "}] [1,2] [renamed,audio]
/-- error: unknown baseline row '3' -/
#guard_msgs in
run_cmd guardBriefCorrections saved [{change with key := 3}] [1,2] [renamed,audio]
/-- error: brief row '1' still has sample 'cost' -/
#guard_msgs in
run_cmd guardBriefCorrections saved [change] [1,2] [sale,audio]
/-- error: repeated correction in brief row '1' -/
#guard_msgs in
run_cmd guardBriefCorrections saved [change,change] [1,2] [renamed,audio]
/-- error: brief row '1' needs an old label and a new label -/
#guard_msgs in
run_cmd guardBriefCorrections saved [change,⟨1,"unit cost","price","Shorten."⟩] [1,2] [renamed,audio]
private def two : List (Brief.Baseline Nat) := [⟨1,"Price",["cost","fee"]⟩,audio.baseline]
/-- error: baseline row '1' has duplicate sample labels -/
#guard_msgs in
run_cmd guardBriefCorrections two [change,{change with before := "fee"}] [1,2] [renamed,audio]
/-- error: brief row '1' lost sample 'fee' -/
#guard_msgs in
run_cmd guardBriefCorrections two [change] [1,2] [renamed,audio]
/-- error: brief row '1' failed sample 'unit cost' -/
#guard_msgs in
run_cmd guardBriefCorrections saved [change] [1,2] [{renamed with findings := [.sample "unit cost" false]},audio]
end GamelibTest.Brief
