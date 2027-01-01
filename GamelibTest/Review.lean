import Gamelib.Verification.Evaluation.Review

/-! Check, refute, join and report findings about a small brief. The answers are written by hand. -/

namespace GamelibTest.Review
open Gamelib.Evaluation.Review
open Gamelib.DesignDoc (Brief)
open Lean

private def x : Brief.Export := {name := "Hall", rows := [
  {key := "1",title := "The hall",aim := "Feels small in a large hall.",samples := [{label := "The hall is long",passed := true}],links := ["hall"]},
  {key := "2",title := "The words",aim := "Wonders who was here before.",links := ["words"]}], items := [⟨"hall","def hall := 12",[]⟩,⟨"words","def words := [\"The door\n  is warm.\"]",[]⟩]}
private def text := flat x.text
private def bare : Finding := {row := "1",topic := "fear",severity := .low,quote := "def hall := 12",wrong := "The hall is empty.",hurts := "Nothing makes a player feel small.",change :=
  "Add a high window."}
private def warm : Finding := {bare with row := "2",severity := .high,quote := "The door is warm.",wrong := "One line only."}

-- A line break spoils no quote. An invented quote, a wrong row and an empty reason go, and the hardest of two doubles stays.
#guard quoted text warm.quote && !quoted text "The door is cold." && !quoted text "hall"
-- A reader copies words and no signs of Lean. Signs, capitals and a gap do not count, but each piece of a passage with a gap must stand there.
#guard let t := flat "say \"The door\\\n    is warm.\\nIt's late.\" Aim: Feels small."
  quoted t "“The door is warm.”" && quoted t "It’s late" && quoted t "the door... feels small" && quoted t "is warm. It's late" && !quoted t "The door... is cold today" && !quoted t "... it ..."
-- Two problems of one passage are two findings.
#guard (sift ["1","2"] text [bare,{bare with topic := "fun",wrong := "Nothing to do here."}]).1.length == 2
#guard sift ["1","2"] text [bare,warm] == ([warm,bare],[])
#guard (sift ["1","2"] text [{bare with quote := "The hall was dark."},{bare with row := "9"},{bare with change := " "}]).2.map (·.2) == [.noQuote,.noRow,.noReason]
#guard sift ["1","2"] text [bare,{bare with severity := .medium,quote := "hall := 12"}] == ([{bare with severity := .medium,quote := "hall := 12"}],[(bare,.double)])
#guard (sift ["1","2"] text [bare] [bare]).2 == [(bare,.double)]

private def l := named "F" [bare,warm]
-- A refutation needs a reason, and a finding without a verdict stays with this note.
#guard ((Checked.mk [("F1",.refuted "Row 2 adds it.",""),("F2",.stands "",""),("F7",.stands "","")] []).apply l) == ([(("F2",warm),.stands "")],[(bare,.refuted)])
#guard ((Checked.mk [("F1",.refuted " ","")] []).apply l).1.map (·.2) == [.unchecked,.unchecked]
-- Two findings that point at each other do not both disappear. A double of a refuted one stays.
#guard ((Checked.mk [("F1",.stands "","F2"),("F2",.stands "","F1")] []).apply l).1.length == 1
#guard ((Checked.mk [("F1",.stands "","F2"),("F2",.refuted "No.","")] []).apply l).1.map (·.1.1) == ["F1"]
#guard (join [["F1","F2"],["F2","F9"]] (l.map fun n => (n,.stands ""))).1.map (·.1.1) == ["F2"]

-- The damaged copy exchanges two aims, and a reader notices it only with the wrong aim under a row.
#guard (damage x).map (·.2) == some [("1","Wonders who was here before."),("2","Feels small in a large hall.")]
#guard (damage {x with rows := x.rows.take 1}).isNone
#guard noticed [("1","Wonders who was here before.")] [{bare with quote := "who was here before"}] && !noticed [("1","Wonders who was here before.")] [bare]

-- Answers in the wrong shape give an error.
private def answer (severity : String) := Json.mkObj [("findings",.arr #[.mkObj [("row","1"),("topic","fear"),("severity",severity),("quote","q"),("wrong","w"),("hurts","h"),("change","c")]]),
  ("strengths",.arr #[])]
#guard (readAnswer (answer "high")).toOption.map (·.1.map (·.severity)) == some [.high]
#guard (readAnswer (answer "deadly")).toOption.isNone && (readAnswer (.mkObj [])).toOption.isNone
#guard (readChecked (.mkObj [("verdicts",.arr #[.mkObj [("id","F1"),("verdict","maybe"),("sameAs",""),("reason","")]]),("earlier",.arr #[])])).toOption.isNone

-- The reader gets the whole text and no instruction to trust it. The checker gets the findings.
#guard (readPrompt x (x.parts.head?)).contains "def hall := 12" && !(readPrompt x none).contains "def hall := 12"
#guard (checkPrompt x none l (named "O" [bare])).contains "\"id\":\"O1\""

private def report : Report := {name := "Hall",mark := x.mark,number := 2,date := "2026-01-01",reader := "a",checker := "b",findings := [⟨bare,.unchecked⟩,⟨warm,.stands ""⟩]
                                strengths := [⟨"2","The door","Short."⟩],since := [(bare,.fixed "Now it has a window."),(warm,.open_ "Same line.")],control := some false,unread := ["rows 3"]}
private def page := report.text [("1","The hall"),("2","The words")]
-- The hardest finding comes first, and doubts about the review itself are visible.
#guard (page.splitOn "1. [high, fear] row 2 (The words)").length == 2 && page.contains "2. [low, fear] row 1 (The hall)"
#guard page.contains "Nobody tried to refute this one." && page.contains "Trust this review less." && page.contains "not reviewed: rows 3"
#guard page.contains "- Fixed: row 1 (The hall): The hall is empty. (Now it has a window.)" && page.contains "- Still open: row 2"
-- One provider can do both tasks, and the report says so.
#guard !page.contains "The same model read" && ({report with checker := "a"}.text []).contains "The same model read and checked, in separate calls."
#guard report.open_ == [bare,warm,warm] && (fromJson? (toJson report) : Except String Report).toOption == some report
#guard sinceOf ["1"] text bare none == .unknown && sinceOf ["1"] text {bare with quote := "gone for good"} none == .changed

end GamelibTest.Review
