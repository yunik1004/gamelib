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

/-- error: the source has no keys -/
#guard_msgs in
run_cmd guardBrief ([] : List Nat) []
/-- error: a source key is blank -/
#guard_msgs in
run_cmd guardBrief [" "] [⟨" ","Price",[``price],[.sample "cost" true]⟩]
/-- error: row '1' repeats sample 'cost' -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with findings := sale.findings ++ sale.findings}] true
run_cmd guardBrief [1,2] [sale,{sale with key := 2}] true
/--
error: source key '1' is repeated
row '1' is repeated
-/
#guard_msgs in
run_cmd guardBrief [1,1] [sale,sale]
/--
error: row '2' is missing
row '1' is repeated
-/
#guard_msgs in
run_cmd guardBrief [1,2] [sale,sale]
/-- error: row '2' is missing -/
#guard_msgs in
run_cmd guardBrief [1,2] [sale]
/-- error: row '2' has no source key -/
#guard_msgs in
run_cmd guardBrief [1] [sale,audio]
/-- error: the rows do not follow the order of the source keys -/
#guard_msgs in
run_cmd guardBrief [2,1] [sale,audio]
/-- error: row '1' has no title -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with title := " "}]
/-- error: row '1' has no title -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with title := String.singleton (Char.ofNat 0x3000)}] true
/-- error: row '1' has a blank finding -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with findings := [.sample (String.singleton (Char.ofNat 0x200b)) true]}] true
/-- error: row '1' has no links -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with links := []}]
/-- error: row '1' refers to unknown declaration 'Ghost.sale' -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with links := [``price,`Ghost.sale]}]
/-- error: row '1' has no findings -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with findings := []}]
/-- error: row '1' has a blank finding -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with findings := [.option "  "]}]
/-- error: row '1' failed sample 'price' -/
#guard_msgs in
run_cmd guardBrief [1] [{sale with findings := [.review "listen",.sample "price" false]}]
def torn : Brief Nat := ⟨2,"Refund",[``price],[.sample "whole" false,.sample "price" true,.sample "half" false]⟩
/--
error: row '1' failed sample 'price'
row '2' failed sample 'whole'
row '2' failed sample 'half'
-/
#guard_msgs in
run_cmd guardBrief [1,2] [{sale with findings := [.sample "price" false,.sample "cost" true]},torn]
-- Another fault does not hide the failed samples, wherever its row is.
/--
error: row '1' has no links
row '2' failed sample 'whole'
row '2' failed sample 'half'
-/
#guard_msgs in
run_cmd guardBrief [1,2] [{sale with links := []},torn]
/--
error: row '2' needs review: Listen at checkout
row '2' needs review: Use a chime
row '2' needs review: The caption says free
-/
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
/-- error: row '1' lost sample 'cost' -/
#guard_msgs in
run_cmd guardBriefRevision saved [{sale with findings := [.review "cost"]},audio]
/-- error: row '1' expected title 'Price', got 'Cue' -/
#guard_msgs in
run_cmd guardBriefRevision saved [{sale with title := "Cue"},audio]
/-- error: row '1' repeats sample 'cost' -/
#guard_msgs in
run_cmd guardBriefRevision saved [{sale with findings := sale.findings ++ sale.findings},audio]
/-- error: the baseline of row '1' repeats sample 'cost' -/
#guard_msgs in
run_cmd guardBriefRevision [⟨1,"Price",["cost","cost"]⟩] [sale]
/-- error: row '1' failed sample 'cost' -/
#guard_msgs in
run_cmd guardBriefRevision saved [{sale with findings := [.sample "cost" false]},audio]

private def extra := {sale with key := 3, title := "Refund"}
run_cmd guardBriefRevision saved [sale,audio] [1,2]
run_cmd guardBriefRevision saved [extra,sale,audio] [3,1,2]
run_cmd guardBriefRevision saved [sale,extra,audio] [1,3,2]
run_cmd guardBriefRevision saved [sale,audio,extra] [1,2,3]
/-- error: row '3' has no source key -/
#guard_msgs in
run_cmd guardBriefRevision saved [sale,audio,extra]
/-- error: the baseline has no rows -/
#guard_msgs in
run_cmd guardBriefRevision [] [sale] [1]
/-- error: row '2' of the baseline is missing -/
#guard_msgs in
run_cmd guardBriefRevision saved [sale,extra] [1,3]
/-- error: the rows do not follow the order of the baseline -/
#guard_msgs in
run_cmd guardBriefRevision saved [audio,extra,sale] [2,3,1]
/-- error: row '3' is missing -/
#guard_msgs in
run_cmd guardBriefRevision saved [sale,audio] [1,2,3]
/-- error: row '1' lost sample 'cost' -/
#guard_msgs in
run_cmd guardBriefRevision saved [extra,{sale with findings := [.review "cost"]},audio] [3,1,2]
/-- error: row '3' failed sample 'refund' -/
#guard_msgs in
run_cmd guardBriefRevision saved [sale,audio,{extra with findings := [.sample "refund" false]}] [1,2,3]
/-- error: row '1' of the baseline is repeated -/
#guard_msgs in
run_cmd guardBriefRevision [sale.baseline,sale.baseline] [sale,audio] [1,2]

private def renamed := {sale with findings := [.sample "unit cost" (price == 4)]}
private def change : Brief.Correction Nat := ⟨1,"cost","unit cost","Specify the unit."⟩
run_cmd guardBriefRevision saved [sale,audio] [1,2] []
run_cmd guardBriefRevision saved [extra,renamed,audio] [3,1,2] [change]
/-- error: the correction of row '1' has a blank field -/
#guard_msgs in
run_cmd guardBriefRevision saved [renamed,audio] [1,2] [{change with reason := " "}]
/--
error: the correction of row '3' has no row in the baseline
row '1' lost sample 'cost'
-/
#guard_msgs in
run_cmd guardBriefRevision saved [renamed,audio] [1,2] [{change with key := 3}]
/--
error: row '1' lost sample 'unit cost'
row '1' still has sample 'cost'
-/
#guard_msgs in
run_cmd guardBriefRevision saved [sale,audio] [1,2] [change]
/-- error: row '1' has two corrections of sample 'cost' -/
#guard_msgs in
run_cmd guardBriefRevision saved [renamed,audio] [1,2] [change,change]
/-- error: the correction of row '1' needs an old label and a new label -/
#guard_msgs in
run_cmd guardBriefRevision saved [renamed,audio] [1,2] [change,⟨1,"unit cost","price","Shorten."⟩]
private def two : List (Brief.Baseline Nat) := [⟨1,"Price",["cost","fee"]⟩,audio.baseline]
/-- error: the baseline of row '1' repeats sample 'unit cost' -/
#guard_msgs in
run_cmd guardBriefRevision two [renamed,audio] [1,2] [change,{change with before := "fee"}]
/-- error: row '1' lost sample 'fee' -/
#guard_msgs in
run_cmd guardBriefRevision two [renamed,audio] [1,2] [change]
/-- error: row '1' failed sample 'unit cost' -/
#guard_msgs in
run_cmd guardBriefRevision saved [{renamed with findings := [.sample "unit cost" false]},audio] [1,2] [change]
end GamelibTest.Brief
