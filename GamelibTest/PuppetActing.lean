import Gamelib.Presentation.Puppet.Acting

/-! Hanging parts, motions that act together, blinks, lips and the gaze. -/
namespace GamelibTest.PuppetActing
open Gamelib Puppet

private def near (a b : Float) (by_ : Float := 1e-6) : Bool := (a-b).abs < by_

/-! ## Hanging parts -/
private def lock (length drag : Float) : Hang := {name := "lock", pulls := [{channel := "head", shift := 40}], links := [{out := "lock", length, drag}]}
private def wish : Hang.Wish := {most := 60}
private def move := Hang.nudge "head" (-1) 1
#guard (lock 120 6).issues (.split (1/240)) move wish == []
-- One step for each picture explodes for a short link at a low frame rate.
#guard ((lock 12 6).issues (.split (1/240)) move {wish with most := 400, soonest := 0}).all fun | .explodes _ => false | _ => true
#guard ((lock 12 6).issues .frame move {wish with most := 400, soonest := 0}).any (· matches .explodes _)
#guard ((lock 120 0.5).issues (.split (1/240)) move wish).any (· matches .slow ..) && ((lock 120 200).issues (.split (1/240)) move wish).any (· matches .stiff ..)
#guard ((lock 120 6).issues (.split (1/240)) move {wish with most := 5}).any (· matches .wide ..)
-- A still root keeps the part still. A tip hangs back to the left while the root starts to the right.
#guard ((lock 120 6).run (.split (1/240)) (Hang.steady 60 1) (Hang.nudge "head" 1 1)).all fun (_,o) => o.all (·.2 == 0)
#guard (((lock 120 6).run (.split (1/240)) (Hang.steady 60 0.1) move).back?).any fun (_,o) => o.any (·.2 < -5)
-- A root that leans to the left lets the part hang to the right against it.
private def lean (against : Hang.Against) : Hang := {name := "l", pulls := [{channel := "head", lean := 10}], links := [⟨"a",50,9,1⟩,⟨"b",50,9,2⟩], against}
private def tilted (against : Hang.Against) : List Float := ((lean against).out ((lean against).still (fun _ => 1)) (fun _ => 1)).map (·.2)
#guard tilted .gravity == [0,0] && tilted .root == [-10,-20] && tilted .above == [-10,0]
#guard near ((Hang.uneven 2).foldl (·+·) 0) 2 0.13 && (Hang.steady 30 1).length == 30

/-! ## Acting -/
private def dot (n : String) : Layer := {name := n, tris := #[(0,1,2)], form := .along n [-1,1] fun x => #[⟨x*9,0⟩,⟨x*9+5,0⟩,⟨x*9,5⟩]}
private def model : Model := {params := [{name := "head"},{name := "mouth"},{name := "eye", low := 0, rest := 1}], layers := [dot "head",dot "mouth"]}
private def nod : Clip String := {name := "nod", length := 30, loops := true, tracks := [("head",[⟨0,0,.soft⟩,⟨15,0.5,.soft⟩,⟨30,0,.soft⟩])]}
private def smile := Actor.face "smile" [("mouth",0.8)] 0.5 2
#guard near (Actor.slope 1 3 0.5 1.25) 0.5 && Actor.slope 1 3 0.5 0.9 == 0 && Actor.slope 1 3 0.5 2 == 1 && Actor.slope 1 3 0 1 == 1
#guard model.actIssues [.clip nod 0 3,smile] 3 == []
#guard near (((model.act [smile] 1).getD 1 default).2) 0.8
-- Two parts set one value, or a later part erases an earlier change.
private def pout : Actor := {Actor.face "pout" [("mouth",-0.5)] 1 2 0.2 .set with group := "talk"}
#guard model.actIssues [smile,pout] 3 matches [.lost "smile" "pout" "mouth" _]
#guard model.actIssues [{smile with mode := .set},pout] 3 matches [.fight "smile" "pout" "mouth" _]
-- Parts of one group replace each other.
#guard model.actIssues [.clip nod 0 2,.clip {nod with name := "bow"} 1.75 3] 3 == []
#guard model.actIssues [smile,{smile with name := "grin", group := "x"}] 3 matches [.beyond "mouth" _ _]
#guard model.actIssues [{smile with weight := Actor.slope 0.5 2 0}] 3 matches [.snap "mouth" _ _]
#guard model.actIssues [.face "wag" [("tail",1)] 0 1] 1 == [.unknown "wag" "tail"]
-- The table reads values between its rows and holds the ends.
#guard near (((Actor.table "t" #[(0,[("a",0)]),(1,[("a",10)]),(3,[("a",20)])]).value 2).headD default).2 15 && (Actor.table "t" #[(0,[("a",3)])]).value 9 == [("a",3)]

/-! ## Blinks -/
private def blink : Blink := {}
#guard blink.issues (blink.starts 5 60) [] == [] && (blink.starts 5 60).length > 10
#guard {blink with soonest := 4, latest := 4}.issues ({blink with soonest := 4, latest := 4}.starts 5 60) [] matches [.regular _]
#guard near (blink.open_At [1] 1.1) 0 && blink.open_At [1] 1.3 == 1 && near (blink.open_At [1] 1.035) 0.5
private def wink : List (Float × Float) := [(10,14),(30,33)]
#guard (blink.issues (blink.starts 5 60) wink).any (· matches .during _) && !(blink.issues (blink.starts 5 60 wink) wink).any (· matches .during _)
#guard blink.issues [1,1.5,9,9.4] [] matches [.hasty ..,.rare ..,.hasty ..] && blink.issues [1] [] == [.few]
#guard ({blink with soonest := 0, latest := 0}.starts 1 10).length == 1
-- Characters with neighbouring seeds do not blink together: the first blinks fill the early and the late half of the range.
#guard (let all := (List.range 12).map fun s => (blink.starts s 60).headD 0
  all.countP (· < 4) ≥ 3 && all.countP (4 < ·) ≥ 3)

/-! ## Lips -/
private def line : List Phone := [⟨"m",0.5,0.62,0.8,none⟩,⟨"a",0.62,0.85,0.9,some (0.3,0.9)⟩,⟨"m",0.85,0.97,0.8,none⟩,⟨"i",0.97,1.2,0.8,some (1,0.4)⟩]
private def pictures := Hang.steady 60 2
private def check (l : Lips) : List Lips.Issue := Lips.issues (l.follow line pictures) line
#guard check {} == []
-- The loudness opens the lips during a hum.
#guard check {source := .level} matches .open_ "m" _ _ :: .open_ "m" _ _ :: _
#guard (check {delay := 0.2}).any (· matches .off _)
#guard (check {delay := -0.2}).any (fun | .off s => s < 0 | _ => false)
#guard (check {fall := 0.5}).any (· matches .silence ..)
#guard check {rise := 5} == [.still ((({rise := 5} : Lips).follow line pictures).foldl (fun m r => max m r.2.2) 0)]

/-! ## Gaze -/
private def gaze : Gaze := {}
#guard (gaze.arrival? 40 2).any (· < 1.5) && (gaze.arrival? 0 2) == some 0
-- Eyes and head together reach 55 degrees.
#guard (gaze.arrival? 60 2).isNone
-- The eyes start first and give a part back while the head follows.
#guard let l := gaze.follow (fun _ => 30) (Hang.steady 60 2); (l[6]!).2.1 > 0.7 && (l[6]!).2.2 < 0.4 && (l.back?).any fun (_,e,h) => near e 0.48 0.02 && near h 0.6 0.02
-- The path hardly depends on the frame rate.
#guard ((gaze.follow (fun _ => 30) (Hang.steady 60 1)).back?).any fun (_,_,h) => ((gaze.follow (fun _ => 30) (Hang.steady 15 1)).back?).any fun (_,_,k) => near h k 0.001

/-! ## Playback -/
private def hair : Model := {model with params := model.params ++ [{name := "lock", low := -30, high := 30}], hangs := [{lock 120 6 with pulls := [{channel := "head", shift := 60}]}]}
#guard (hair.play [.clip nod 0 3] (Hang.steady 30 3)).size == 91 && (hair.play [.clip nod 0 3] (Hang.steady 30 3)).any fun (_,v) => v.any fun (n,x) => n == "lock" && 1 < x.abs
#guard (hair.hangIssues (.split (1/240)) fun _ => {most := 90}).2 matches [.stopped "lock" "lock" _]
end GamelibTest.PuppetActing
