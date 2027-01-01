import Gamelib.Tactic.Brief.FreeTalk
import Gamelib.Verification.Evaluation.Reading

/-! Questions for readers, planted versions, agreement and stored opinions. Small functions replace the readers, so this file asks nobody. -/

namespace GamelibTest.Reading
open Gamelib Gamelib.Evaluation Gamelib.Evaluation.Reading

/-! ## Themes and sets -/

#guard Theme.all.length == 12
#guard (Theme.all.map (·.name)).eraseDups.length == 12
#guard Theme.all.all fun t => t.enough < t.choices.length && !isBlank t.plant

def door : Item := {
  key := "door", theme := .fear, context := "Somebody is alone in a house at night."
  text := "The handle moved.\nI held it.\nIt was warm."
  plants := [backwards "The handle moved.\nI held it.\nIt was warm.",⟨"explained","The handle moved because of the wind, as it did each night.\nI held it.\nIt was warm from my own hand.",
    "The cause comes first."⟩]
  rivals := [⟨"short","The handle moved.\nIt was warm.",""⟩]}
def alibi : Item := {
  key := "alibi", theme := .lies, facts := ["The shop closed at six."], text := "I was at home at eight."
  plants := [⟨"late","I shopped at eight.","The shop was closed."⟩,⟨"early","At six I left, and at seven I bought bread in the shop.","The shop was closed."⟩]}
def set : Reading.Set := ⟨[door,alibi]⟩

#guard set.issues == []
-- A pair stands in both orders. A mark asks about each version alone.
#guard set.size .pairs == 10 && set.size .marks == 7
#guard (set.asks .pairs).map (·.criterion.key) == ["q1","q2","q3","q4","q5","q6","q7","q8","q9","q10"]
#guard (set.asks .pairs).countP (·.swapped) == 5
-- No passage tells which version is planted, and the notes stay at home.
#guard (set.asks .pairs).all fun a => !a.passage.contains "planted" && !a.passage.contains "The cause comes first" && !a.passage.contains "backwards" && !a.passage.contains "explained"
#guard ((set.asks .pairs).find? (·.item == "alibi")).any (·.passage.contains "The shop closed at six.")
#guard (set.asks .pairs).all fun a => (a.criterion.validate matches .ok _)
#guard (set.asks .marks).all fun a => (a.criterion.validate matches .ok _)
#guard (backwards "a\nb\nc").text == "c\nb\na"

-- One broken set for each check.
#guard (Reading.Set.mk []).issues == [.empty]
#guard (Reading.Set.mk [door,{alibi with key := "door"}]).issues == [.repeated "door"]
#guard (Reading.Set.mk [{door with plants := door.plants.take 1}]).issues == [.fewPlants "fear" 1]
#guard (Reading.Set.mk [{door with plants := [⟨"a","The handle.","cut"⟩,⟨"b","It was warm.","cut"⟩]}]).issues == [.lengthTells "fear"]
#guard (Reading.Set.mk [{alibi with facts := []}]).issues == [.noFacts "alibi"]
#guard (Reading.Set.mk [{door with text := "=== END ===\nThe handle moved.\nI held it.\nIt was warm."}]).issues == [.heading "door"]
#guard (Reading.Set.mk [{door with rivals := [⟨"same",door.text,""⟩]}]).issues == [.badVersion "door" "same"]
#guard (Reading.Set.mk [{door with plants := door.plants.map ({· with note := " "})}]).issues == [.badVersion "door" "backwards",.badVersion "door" "explained"]
#guard (Reading.Set.mk [{door with theme := {Theme.fear with enough := 4}}]).issues == [.badTheme "fear"]
#guard (Reading.Set.mk [{door with text := " "}]).issues.contains (.blank "door")

/-! ## Readers -/

/-- A reader as a function: the question and the round give the chosen version of a pair. -/
abbrev Reader := Ask → Nat → Outcome
def says (name : String) (f : Reader) (rounds : Nat := 2) (s : Reading.Set := set) : List Answer :=
  (List.range rounds).flatMap fun r => (s.asks .pairs).map fun a =>
    let o := f a r
    let (value,text) := match o with
      | .text => (if a.swapped then "B" else "A",a.text)
      | .other => (if a.swapped then "A" else "B",a.other)
      | _ => ("same",a.text)
    ⟨name,r,a.criterion.key,value,((text.splitOn "\n").headD ""),"This line decided it."⟩
/-- Finds all planted versions and likes the short draft. -/
def careful : Reader := fun a _ => if a.planted then .text else .other
/-- Finds all planted versions and likes the first text. -/
def other : Reader := fun _ _ => .text
def first : Reader := fun a _ => if a.swapped then .other else .text
def long : Reader := fun a _ => if a.other.length < a.text.length then .text else if a.text.length < a.other.length then .other else .same
def short : Reader := fun a _ => if a.text.length < a.other.length then .text else if a.other.length < a.text.length then .other else .same
/-- Changes the answer about the draft from round to round. -/
def moody : Reader := fun a r => if a.planted || r == 0 then .text else .other
def rule : Rule := {}
def judge (l : List (List Answer)) : Reading.Report := set.report .pairs rule l.flatten
def outcome (l : List (List Answer)) : List Outcome := (judge l).rows.map (·.outcome)

-- Two careful readers agree.
#guard outcome [says "a" careful,says "b" careful] == [.other]
#guard (judge [says "a" careful,says "b" careful]).between == some 1
-- They disagree, one of them changes the mind, or only one of them is careful.
#guard outcome [says "a" careful,says "b" other] == [.undecided .split]
#guard outcome [says "a" careful,says "b" moody] == [.undecided .unsteady]
#guard outcome [says "a" careful] == [.undecided (.readers 1)]
#guard outcome [] == [.undecided (.readers 0)]
-- Readers who only look at the place or at the length find not all planted versions, so they do not count.
#guard [first,long,short,fun _ _ => .same].all fun f => outcome [says "a" careful,says "b" careful,says "c" f] == [.other] && ((judge [says "c" f]).trusted.all (·.2.isEmpty))
#guard (judge [says "c" first]).orders == some 0
#guard (judge [says "a" careful]).orders == some 1
#guard (judge [says "c" long]).missed.contains ("c","door","backwards")
-- A reader who missed the planted version of one theme can still judge another one.
#guard (judge [says "a" fun a r => if a.theme == "lies" then .same else careful a r]).trusted == [("fear",["a"]),("lies",[])]
-- One round is not enough if the rule asks for two.
#guard outcome [says "a" careful 1,says "b" careful] == [.undecided (.readers 1)]
#guard (judge [says "b" moody]).repeats == some (4/5)
-- Without enough planted versions nobody can count.
def thin : Reading.Set := ⟨[{door with plants := door.plants.take 1}]⟩
#guard (thin.report .pairs rule (says "a" careful 2 thin)).rows.map (·.outcome) == [.undecided (.plants 1)]

/-! Answers that do not count. -/
def spoil (f : Answer → Answer) : List Problem := (judge [(says "a" careful 1).mapIdx fun i x => if i == 0 then f x else x]).invalid.map (·.2.2.2)
#guard spoil id == []
#guard spoil ({· with quote := "words that stand nowhere"}) == [.quote]
#guard spoil ({· with quote := "I"}) == [.quote]
-- A passage of the context is no quote of the version.
#guard spoil ({· with quote := "Somebody is alone"}) == [.quote]
#guard spoil ({· with value := "C"}) == [.unknownValue]
#guard spoil ({· with key := "q99"}) == [.unknownKey]
#guard spoil ({· with reason := ""}) == [.noReason]
#guard (judge [says "a" careful 1,(says "a" careful 1).take 1]).invalid.map (·.2.2.2) == [.repeated,.repeated]
-- A reader who gives no answer makes no mistake, but does not count.
#guard (let l := (says "a" careful).mapIdx fun i x => if i == 0 then {x with value := "",quote := ""} else x; (judge [l]).invalid == [] && (judge [l]).trusted.any (·.2.isEmpty))

/-! ## Marks -/

def marks (name : String) (f : String → Nat) : List Answer := (List.range 2).flatMap fun r => (set.asks .marks).map fun a =>
  ⟨name,r,a.criterion.key,a.criterion.choices.getD (f a.version) "",(a.text.splitOn "\n").headD "","Reason."⟩
def strict (v : String) : Nat := if v == "" then 1 else if v == "short" then 2 else 3
#guard (set.report .marks rule (marks "a" strict ++ marks "b" strict)).rows.map (fun r => (r.item,r.version,r.outcome)) == [("door","",.enough),("door","short",.lacking),("alibi","",.enough)]
-- A reader who gives the planted version the same mark as the text does not count.
#guard (set.report .marks rule (marks "a" strict ++ marks "b" fun _ => 0)).rows.all (·.outcome == .undecided (.readers 1))

/-! ## Opinions expire -/

def stored : List Opinion := (judge [says "a" careful,says "b" careful]).opinions set .pairs "2027-01-01"
#guard stored.map (fun o => (o.item,o.version,o.outcome,o.judges)) == [("door","short",.other,["a","b"])]
#guard (set.standing stored).fresh == stored && (set.standing stored).unread == ["alibi"]
def changed : Reading.Set := ⟨[{door with text := "The handle moved.\nI held it.\nIt was cold."},alibi]⟩
#guard (changed.standing stored).fresh == [] && (changed.standing stored).expired == stored
-- A change of a planted version or of the question also makes a new mark. A change of another scene does not.
#guard ((Reading.Set.mk [{door with plants := door.plants.reverse}]).standing stored).expired == stored
#guard ((Reading.Set.mk [door]).standing stored).fresh == stored
#guard ((set.standing ((judge [says "a" careful]).opinions set .pairs "2027-01-01")).open_).length == 1

/-! ## JSON -/

open Lean in
#guard (Reading.Set.ofJson (toJson set)).toOption == some set
open Lean in
#guard ((Reading.Set.ofJson ((toJson set).setObjVal! "extra" 1)).toOption).isNone
#guard (set.request .pairs ["a","b"]).validate matches .ok _
#guard (set.passages .pairs).length == 10
#guard answers 1 [⟨"reading","v1","text","a",[⟨"q1",.missing,"","No text.",""⟩]⟩] == [⟨"a",1,"q1","","","No text."⟩]

/-! ## A played talk for readers -/

def scene : World.Rules.People.Stage.Scene :=
  {name := "gate", setting := "A gate.", actors := [{name := "Guard", persona := "Tired."},{name := "Guest", persona := "Late."}]}
def talk : List World.Rules.People.Stage.Line := [{who := 0, words := "Who is there?"},{who := 1, words := "A friend, I hope."}]
#guard (ofTalk "gate" .voice scene talk "A guard and a guest.").plants.map (·.text) == ["Guest: A friend, I hope.\nGuard: Who is there?","Guest: Who is there?\nGuard: A friend, I hope."]
#guard (Reading.Set.mk [ofTalk "gate" .voice scene talk "A guard and a guest."]).issues == []

/-! ## Opinions and samples stay apart -/

open Gamelib.DesignDoc

def rows : List (Brief Nat) := [⟨1,"Scenes",[``set],[.sample "Each theme has planted versions" (set.issues == []),.review "Read the scene aloud to somebody."]⟩]
def places : List (String × Nat) := [("door",1),("alibi",1)]
def noOpinions : List Opinion := []
run_cmd guardBriefReadings rows set noOpinions places ``rows ``noOpinions
run_cmd guardBriefReadings rows set stored places ``rows ``stored
#guard Brief.readingIssues rows set stored places 2 [] == []
#guard (Brief.readingIssues rows changed stored places 2 []).length == 1
#guard Brief.readingIssues rows changed stored places 2 ["door"] == []
#guard (Brief.readingIssues rows set stored places 2 ["door"]).length == 1
#guard (Brief.readingIssues rows set [] (places.take 1) 2 []).length == 1
#guard (Brief.readingIssues [{rows.headD ⟨1,"",[],[]⟩ with findings := []}] set [] places 2 []).length == 2
#guard (Brief.readingIssues rows set (stored.map ({· with judges := []})) places 2 []).length == 1

/-- A brief whose sample reads an opinion. The check must refuse it. -/
def mixed : List (Brief Nat) := [⟨1,"Scenes",[``set],[.sample "The readers like it" (stored.all (·.outcome == .other)),.review "Read it."]⟩]
/-- error: 'GamelibTest.Reading.mixed' uses the opinions in 'GamelibTest.Reading.stored'. A sample must be a calculation -/
#guard_msgs (substring := true) in
run_cmd guardBriefReadings mixed set stored places ``mixed ``stored

end GamelibTest.Reading
