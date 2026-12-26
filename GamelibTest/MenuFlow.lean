import Gamelib.Interaction.Menu.Flow
import Gamelib.Tactic.Brief.Interfaces

/-! Pages, cursors, ways back, losses by habit, shortest ways, remapped buttons, input in motion and answers. -/
namespace GamelibTest.MenuFlow
open Gamelib Menu

private def go (name page : String) : Entry := ⟨name,.go page,false,none⟩
private def act (name : String) (closes : Nat := 0) : Entry := ⟨name,.act name closes,false,none⟩
private def field : Page := {name := "field", entries := [], closes := false, keys := [(.key "menu",go "Menu" "pause")], empty := "Nothing to select."}
private def pause : Page := {name := "pause", entries := [go "Items" "items",{go "Party" "party" with locked := some "You travel alone."},go "Quit" "quit"]}
private def items : Page := {name := "items", entries := [act "tonic",act "lamp" 2,act "rope"], keys := [(.key "sort",act "sort")]}
private def quit : Page := {name := "quit", entries := [act "stay" 1,{act "leave" with harm := true}], asks := true, remembers := false}
private def party : Page := {name := "party", entries := [], empty := "Nobody is here."}
private def nav : Nav := {pages := [field,pause,items,quit,party], roots := ["field"]}
private def home : At := nav.start "field"
#guard nav.faults ["party"] == [] && nav.faults == [.unreachable "party"]

#guard nav.answers home [.key "menu",.ok,.down,.ok] == [.opened "pause",.opened "items",.moved,.did "lamp"]
#guard (nav.play home [.key "menu",.ok,.down,.ok]).stack == [("field",0)]
-- The list keeps its row for the next visit, and the question does not.
#guard (nav.play home [.key "menu",.ok,.down,.back,.ok]).stack == [("items",1),("pause",0),("field",0)]
#guard (nav.play home [.key "menu",.up,.ok,.down,.back,.ok]).stack.head? == some ("quit",0)
#guard (nav.press (nav.play home [.key "menu",.down]) .ok).1 == .refused "You travel alone." && (nav.press home .back).1 matches .refused _ && (nav.press home .ok).1 == .refused "Nothing to select."
#guard (nav.press (nav.play home [.key "menu"]) .up).2.stack.head? == some ("pause",2) && (nav.press home (.key "other")).1 matches .refused _
#guard (nav.press {stack := []} .ok).1 == .silent && (nav.start "nowhere").stack == []
example : (nav.play {stack := [("quit",1),("pause",2),("field",0)]} (List.replicate 2 .back)).stack = [("field",0)] :=
  nav.way_back [("quit",1),("pause",2)] ("field",0) _ rfl (by decide +kernel)

/-! A grid stops at its borders. -/
private def grid : Nav := {pages := [{name := "g", entries := (List.range 8).map fun i => act s!"{i}", columns := 3, jump := 4}], roots := ["g"]}
private def walk (l : List Cmd) : List (String × Nat) := (grid.play (grid.start "g") l).stack
#guard walk [.right,.down,.down] == [("g",7)] && walk [.right,.right,.right] == [("g",2)] && walk [.up] == [("g",0)] && walk [.down,.down,.right,.right] == [("g",7)]
#guard walk [.fastDown,.fastDown] == [("g",7)] && walk [.fastDown,.fastUp,.fastUp] == [("g",0)] && (grid.press (grid.start "g") .left).1 == .edge

/-! Faults -/
private def with_ (p : Page) : List Nav.Fault := Nav.faults {nav with pages := nav.pages.map fun q => if q.name == p.name then p else q} ["party"]
#guard with_ {quit with closes := false, entries := [act "stay"]} == [.trap "quit"] && with_ {party with empty := ""} == [.unexplained "party" ""]
#guard with_ {items with entries := {act "sell" with harm := true} :: items.entries} == [.habit "items" "sell",.sudden "items" "sell"]
#guard with_ {quit with entries := quit.entries.reverse} == [.habit "quit" "leave",.eager "quit"] && with_ {quit with remembers := true} == [.habit "quit" "leave",.eager "quit"]
#guard with_ {items with entries := [go "map" "map"], idle := ""} == [.missing "items" "map",.silent "items"]
#guard with_ {quit with keys := [(.key "sort",{act "leave" with harm := true})]} == [.twins (.key "sort") "quit" "items"]
#guard with_ {quit with keys := [(.back,act "leave")]} == [] && !nav.leaves "nowhere" && !{nav with pages := [{quit with keys := [(.back,act "x")]}]}.leaves "quit"

-- Two pages that only open and close each other hold the player, although each one has a way off its own page.
private def pair (extra : List Entry) : Nav := {roots := ["field"], pages := [{field with keys := [(.key "menu",go "Menu" "pause")]},
  {name := "pause", closes := false, entries := go "Options" "options" :: extra},{name := "options", entries := [act "shake"]}]}
#guard (pair []).faults == [.trap "pause"] && (pair [act "resume" 1]).faults == [] && (pair [go "Title" "field"]).faults == []
#guard ((pair []).quickest ((pair []).play ((pair []).start "field") [.key "menu"]) [] (some "field")).isNone

/-! The answer agrees with a search through the presses, for all pairs of small pages. -/
private def small : List Entry := [act "x",act "x" 1,act "x" 2,go "a" "a",go "b" "b",go "r" "r",⟨"a'",.turn "a",false,none⟩,⟨"b'",.turn "b",false,none⟩,⟨"r'",.turn "r",false,none⟩]
private def agrees : Nat × Nat := Id.run do
  let mut same := 0
  let mut held := 0
  let kinds : List (Bool × List Entry) := small.flatMap fun x => [(true,[x]),(false,[x]),(false,[x,act "y"]),(false,[x,go "b" "b"])]
  for (c,x) in kinds do
    for (d,y) in kinds do
      let n : Nav := {roots := ["r"], pages := [{name := "r", entries := [go "a" "a",go "b" "b"], closes := false},{name := "a", entries := x, closes := c},{name := "b", entries := y, closes := d}]}
      let out := (n.quickest {stack := [("a",0),("r",0)]} [] (some "r") [.down,.ok,.back] 200).isSome
      if out != n.faults.contains (.trap "a") then same := same+1
      if !out then held := held+1
  return (same,held)
#guard agrees.1 == 36*36 && 100 < agrees.2

/-! Shortest ways -/
#guard nav.quickest home ["tonic"] none [.key "menu",.up,.down,.ok,.back] == some [.key "menu",.ok,.ok]
-- Two ways have ten presses. The lamp closes both pages, so the search uses it again instead of the back button.
#guard nav.quickest home ["lamp","tonic"] (some "field") [.key "menu",.up,.down,.ok,.back] == some [.key "menu",.ok,.down,.ok,.key "menu",.ok,.up,.ok,.down,.ok]
#guard nav.quickest home ["gold"] none [.key "menu",.up,.down,.ok,.back] == none && nav.quickest home [] == some []

/-! Buttons -/
private def pad : Pad := [(.up,"↑"),(.down,"↓"),(.ok,"A"),(.back,"B"),(.key "sort","Y")]
#guard pad.broken items == [] && Pad.broken ((.key "sort","B") :: pad) items == [.back,.key "sort"] && Pad.broken [(.ok,"A")] quit == [.up,.down,.back]
private def hints (l : List String) : Screen := {name := "items", width := 1920, back := .flat "night", elements := l.map fun text => {name := text, labels := [{text, face := "body", ink := "paper", at_ := ⟨0,0⟩, width := 1}]}}
#guard pad.unhinted items (hints [pad.hint .back "Back",pad.hint (.key "sort") "Sort"]) == [] && pad.unhinted items (hints ["Back"]) == [.key "sort",.back]
-- After a new assignment, old prompts are wrong.
#guard Pad.unhinted ((.back,"X") :: pad) items (hints ["B Back","Y Sort"]) == [.back]

/-! Input in motion. Each press adds a digit and starts a change of 10 ticks. -/
private def digits (policy : Policy) (l : List (Nat × Nat)) : Desk Nat Nat := .run (fun s b => 10*s+b) (fun _ _ => 10) policy {state := 0} l
#guard (digits .cut [(0,1),(1,2),(2,3)]).state == 123 && (digits .drop [(0,1),(1,2),(10,3)]).state == 13 && (digits .drop [(0,1),(1,2)]).lost == 1
#guard (digits (.queue 1) [(0,1),(1,2)]).state == 1 && (digits (.queue 1) [(0,1),(1,2)]).settle (fun s b => 10*s+b) == 12
#guard (digits (.queue 1) [(0,1),(1,2),(2,3)]).lost == 1 && (digits (.queue 1) [(0,1),(1,2),(15,3),(40,4)]).state == 1234
example (l : List (Nat × Nat)) : (digits .cut l).settle (fun s b => 10*s+b) = (l.map (·.2)).foldl (fun s b => 10*s+b) 0 :=
  Desk.same_end _ _ _ l _ (Desk.cut_keeps _ _ l _)

/-! Time and answers -/
#guard ((Player.seconds {press := 0.5, think := 1} [.moved,.opened "x",.did "y"] true)-3.5).abs < 1e-9
#guard ((Player.seconds {press := 0.5, think := 1} [.moved] false fun _ => 0.25)-1.75).abs < 1e-9
private def style : Style := {colors := [], faces := [], sounds := [⟨"tick",4,"cursor"⟩,⟨"thud",9,"refused"⟩]}
private def replies : List Reply := [⟨"moved","tick","plate jumps",1⟩,⟨"did","tick","plate flashes",1⟩,⟨"refused","thud","plate shakes",1⟩]
#guard Reply.faults replies style 3 ["moved","did","refused"] == [] && Reply.faults replies style 0 ["moved"] == ["moved"] && Reply.faults replies style 3 ["edge"] == ["edge"]
#guard Reply.faults [⟨"did","tick","x",1⟩,⟨"refused","tick","y",1⟩] style 3 ["did","refused"] == ["refused"] && Reply.faults [⟨"moved","boom","x",1⟩] style 3 ["moved"] == ["moved"]
#guard piled 9 3 == 3 && piled 10 3 == 4 && piled 0 3 == 0
example : piled 12 6 ≤ 2 := (piled_le (by decide)).mpr (by decide)

/-! Topics -/
open Gamelib.DesignDoc.Brief in
#guard ((InterfaceTopic.menus ++ InterfaceTopic.battle ++ InterfaceTopic.talk).map (·.title)).eraseDups.length == 18
end GamelibTest.MenuFlow
