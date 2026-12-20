import Gamelib.Interaction.ScreenFlow

namespace GamelibTest.ScreenFlow
open Gamelib

def unlock : CompoundGesture String :=
  ⟨"down",[(⟨2,4,by decide⟩,"drag"),(⟨0,1,by decide⟩,"up")]⟩
def input (move stop : Nat) : Timeline Nat String := [⟨8,"down"⟩,⟨move,"drag"⟩,⟨stop,"up"⟩]
#guard unlock.accepts (input 10 10)
#guard unlock.accepts (input 12 13)
#guard !unlock.accepts (input 9 10)
#guard !unlock.accepts (input 12 11)
#guard !unlock.accepts (input 13 13)
#guard !unlock.accepts ((input 10 11).take 2)
#guard !unlock.accepts (input 10 11 ++ [⟨12,"up"⟩])
#guard !unlock.accepts []
#guard !unlock.accepts [⟨8,"down"⟩,⟨10,"up"⟩,⟨10,"drag"⟩]

def page (w : Nat) : Rect := ⟨0,0,w,200⟩
def menu : ScreenFlow Nat String String where
  initial := 0
  viewport := page 300
  routes screen r := if screen = 0 && r.width ≥ 250 then [(unlock,1),(unlock,2)] else []
  check screen r := if screen = 1 then ScreenFlow.missingFrame?
    [("hint",[{value := {}}]),("map",[{value := {horizontal := .fill},minWidth := 270}])] r
    else none
def swipe : ScreenFlow.Input String := .gesture (input 10 11)
#guard menu.firstIssue? [swipe,.resize (page 270)] == none
#guard menu.firstIssue? [swipe,.resize (page 269)] ==
  some (.after 1 (.resize (page 269)) (1,page 269) "map")
#guard menu.firstIssue? [.resize (page 260),swipe] == some (.after 1 swipe (1,page 260) "map")
#guard menu.firstIssue? [.resize (page 249),swipe] == some (.rejected 1 (0,page 249) swipe)
#guard menu.firstIssue? [swipe,swipe] == some (.rejected 1 (1,page 300) swipe)
#guard {menu with initial := 1, viewport := page 50}.firstIssue? [] ==
  some (.initial (1,page 50) "map")
#guard (menu.system.replay [swipe,.resize (page 270)]).map (·.signals) == some [1]

private def screens (device : String) : ScreenFlow Nat String String where
  initial := 0
  viewport := page 300
  routes screen _ := match device,screen with
    | "touch",0 => [(unlock,1)]
    | "pad",1 => [(⟨"south",[]⟩,2)]
    | "keys",2 => [(⟨"exit",[]⟩,0)]
    | _,_ => []
  check screen r :=
    if screen == 1 && device == "pad" && r.width < 270 then some "confirm" else none

private def enter : ScreenFlow.SessionInput String String := .gesture "touch" (input 10 11)
private def confirm := ScreenFlow.SessionInput.gesture "pad" [⟨12,"south"⟩]
private def play := ScreenFlow.session screens "touch"
private def audit := ScreenFlow.firstSessionIssue? screens "touch"
private def path := [enter,.resize 11 (page 270),.select 12 "pad",confirm,
  .select 13 "keys",.gesture "keys" [⟨14,"exit"⟩]]

#guard audit path == none
#guard (play.replay path).any fun c =>
  c.state == ⟨0,page 270,"keys",14⟩ && c.signals == [1,2,0]
#guard audit [enter,.resize 11 (page 269),.select 12 "pad"] ==
  some (.after 2 (.select 12 "pad") ⟨1,page 269,"pad",12⟩ "confirm")
#guard audit [enter,confirm] == some (.rejected 1 ⟨1,page 300,"touch",11⟩ confirm)
#guard (play.replay [enter,.select 13 "pad",confirm]).isNone
#guard (play.replay [enter,.resize 10 (page 270)]).isNone
#guard (play.replay [enter,.select 10 "pad"]).isNone
#guard (play.replay [.gesture "touch" []]).isNone

end GamelibTest.ScreenFlow
