import Gamelib.Verification.DialogueStory

namespace GamelibTest.DialogueStory
open Gamelib Gamelib.Dialogue

/-- A guard asks two questions. `true` as the state means that the player told the truth at first. The second menu is open to everybody, but only the truth helps there. -/
def gate : Script Nat Bool Nat String String String Unit where
  start := 0
  initial := false
  page
    | 0 => .menu "guard" "Who goes there?" [⟨0,"A friend.",1,[.update fun _ => true]⟩,⟨1,"Nobody.",2,[]⟩]
    | 1 => .line "guard" "I know you." 3
    | 2 => .line "guard" "Nobody has a loud voice." 3
    | 3 => .menu "guard" "And now?" [⟨0,"Let me in.",4,[.require fun s => s]⟩,⟨1,"Good night.",5,[]⟩,⟨2,"Farewell.",5,[]⟩]
    | 4 => .ending "guard" "Come in." "in"
    | _ => .ending "guard" "Go home." "out"

def ways := gate.plays?.getD []
#guard ways.length == 5
#guard ways.map (·.ending) == ["in","out","out","out","out"]
#guard ways.head?.map (·.inputs) == some [.choose 0,.advance,.choose 0]
#guard ways.head?.map (·.keys) == some ["Who goes there?","A friend.","Nobody.","I know you.","And now?","Let me in.","Good night.","Farewell.","Come in."]
-- Three inputs are needed. Five ways fit exactly.
#guard gate.plays? 2 == none
#guard (gate.plays? 3 5).isSome && gate.plays? 3 4 == none

-- One half for the first menu and one third for the second one.
#guard gate.luck? (· == "in") == some (1/6)
#guard gate.luck? (· == "nothing") == some 0
#guard (gate.tally? (fun _ => 0)).map (·.chance) == some [("in",1/6),("out",5/6)]
-- The totals agree with the list of all ways.
#guard (gate.tally? wordCount).map (fun t => (t.ways,t.least,t.most)) ==
  some (5,((ways.map (·.words wordCount)).min?).getD 0,((ways.map (·.words wordCount)).max?).getD 0)

#guard wordCount "And  now?" == 2
#guard wordCount "" == 0
#guard readingTime 180 2 == 62
#guard readingTime 90 0 90 == 60

-- Good night and farewell are the same. The two first replies differ in the state, so the menu differs later.
def idle := ((gate.idleChoices?).getD []).map fun (s,a,b) => (s.1,s.2,a,b)
#guard idle.length == 2 && idle.contains (3,true,1,2) && idle.contains (3,false,1,2)
#guard gate.idleChoices? 1 1 == none

/-- The state is written and never read. Only one line of answer differs. -/
def vain (lines : Nat) : Script Nat Bool Bool Unit String Unit Unit where
  start := 0
  initial := false
  page n :=
    if n = 0 then .menu () "Tea?" [⟨true,"Yes.",1,[.update fun _ => true]⟩,⟨false,"No.",100,[]⟩]
    else if n < 100 then .line () s!"yes {n}" (if n < lines then n+1 else 200)
    else if n < 200 then .line () s!"no {n}" (if n-99 < lines then n+1 else 200)
    else .ending () "Well." ()
#guard ((vain 1).idleChoices? 0).map (·.length) == some 0
#guard ((vain 1).idleChoices? 1).map (·.length) == some 1
#guard ((vain 2).idleChoices? 1).map (·.length) == some 0
#guard ((vain 2).idleChoices? 2).map (·.length) == some 1

/-- A loop, and a menu without an open reply. -/
def loop : Script Nat Unit Bool Unit String Unit Unit := {start := 0, initial := (), page := fun _ => .menu () "Again?" [⟨true,"Yes.",0,[]⟩,⟨false,"No.",0,[]⟩]}
def stuck : Script Nat Unit Bool Unit String Unit Unit := {start := 0, initial := (), page := fun _ => .menu () "?" [⟨true,"Yes.",0,[.require fun _ => false]⟩]}
#guard loop.plays? 8 == none
#guard loop.tally? (fun _ => 0) 100 == none
#guard stuck.plays? == none
#guard (stuck.luck? fun _ => true) == none
#guard loop.randomPlays [1,2,3] 50 == []

/-- A hundred menus with two replies each. -/
def saga : Script Nat Nat Bool Unit String Nat Unit where
  start := 0
  initial := 0
  page n := if n = 100 then .ending () "End." 0 else .menu () s!"page {n}" [⟨true,"Left.",n+1,[]⟩,⟨false,"Right.",n+1,[]⟩]
-- There are 2^100 ways, too many for a list. The totals need no list.
#guard saga.plays? == none
#guard (saga.tally? wordCount).map (fun t => (t.ways,t.least,t.most)) == some (2^100,401,401)
#guard (saga.idleChoices? 0).map (·.length) == some 100

-- Random plays are real plays, and their share agrees with the exact chance within a tenth.
def luck := gate.randomPlays (List.range 600)
#guard luck.length == 600
#guard luck.all ways.contains
-- Each way appears. A lie skips the first reply of the second menu, so its two ways have the chance 1/4 and the others 1/6.
#guard ways.map (fun w => (luck.filter (· == w)).length) |>.all fun n => 60 < n && n < 200
#guard let k := (luck.filter (·.ending == "in")).length; 60 < k && k < 140

-- All pages have 26 different words. One way shows 18 or 19 of them.
#guard Play.shares? wordCount ways == some (18/26,19/26)
#guard Play.shares? wordCount ([] : List (Play Nat String String)) == none
#guard Play.shares? (fun _ => 0) ways == none
#guard (ways[0]?.bind fun p => ways[1]?.map fun q => Play.newWords wordCount p q) == some 2
#guard Play.newWords wordCount (ways[0]?.getD ⟨[],[],""⟩) (ways[0]?.getD ⟨[],[],""⟩) == 0
#guard Play.only (ways.filter (·.ending == "in")) (ways.filter (·.ending != "in")) == ["Come in."]
#guard Play.only ways ways == []
#guard Play.cover wordCount [⟨[],["a b"],0⟩,⟨[],["c","a b","d e"],0⟩,(⟨[],["f"],0⟩ : Play Nat String Nat)] == [1,2]
#guard Play.secondPlay? wordCount [⟨[],["a b"],0⟩,(⟨[],["a b","c d"],0⟩ : Play Nat String Nat)] == some (0,1/2)
end GamelibTest.DialogueStory
