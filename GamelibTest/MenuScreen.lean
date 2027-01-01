import Gamelib.Interaction.Menu.Screen

/-! Style tokens, color vision, visual angle, line breaks and the issues of one screen. -/
namespace GamelibTest.MenuScreen
open Gamelib Menu

private def style : Style where
  colors := [⟨"night",⟨16,18,40⟩,"ground"⟩,⟨"paper",⟨250,246,230⟩,"text"⟩,⟨"sun",⟨255,196,0⟩,"selected"⟩,⟨"brick",⟨196,40,40⟩,"loss"⟩,⟨"moss",⟨40,130,60⟩,"gain"⟩]
  faces := [⟨"body",{size := 32},"sentences"⟩,⟨"shout",{size := 80, least := 3},"titles"⟩]
  turns := [⟨"level",0,"reading"⟩,⟨"kick",(-1/20),"titles"⟩]
  sounds := [⟨"tick",4,"cursor"⟩]
private def look : Look := style.look
#guard style.issues == []
#guard Style.issues {style with colors := style.colors ++ [⟨"ink",⟨16,18,40⟩,"ground"⟩]} == [.synonyms "night" "ink",.same "night" "ink"]
#guard Style.issues {style with turns := [⟨"level",(0 : Rat),"a"⟩,⟨"steep",(1/5),"b"⟩]} matches [.steep "steep" _]
#guard Style.issues {style with faces := style.faces ++ [⟨"note",{size := 28},"notes"⟩]} == [.near "body" "note"]
#guard {style with sounds := [⟨"",4,"x"⟩]}.issues == [.blank ""] && {style with sounds := [⟨"a",4,"x"⟩,⟨"a",4,"y"⟩]}.issues == [.twice "a"]
#guard style.issues {most := 4} == [.many "colors" 5]

/-! Color vision: red and green differ for most eyes, but not without the red or the green cone. -/
private def hues : Style := {style with colors := [⟨"brick",⟨180,60,40⟩,"loss"⟩,⟨"moss",⟨110,100,20⟩,"gain"⟩]}
#guard Vision.full.apart ⟨180,60,40⟩ ⟨110,100,20⟩ > 40 && Vision.red.apart ⟨180,60,40⟩ ⟨110,100,20⟩ < 20
#guard (hues.confused [("brick","moss")] 25).any (·.2.2.1 == .red) && (hues.confused [("brick","moss")] 25).all (·.2.2.1 != .full)
#guard Vision.full.apart ⟨9,9,9⟩ ⟨9,9,9⟩ == 0 && (Vision.gray.apart ⟨0,0,0⟩ ⟨255,255,255⟩-100).abs < 0.01
#guard (style.confused [("brick","nothing")] 1).length == 5

/-! Visual angle -/
private def tv : Device := {name := "tv", height := 68, distance := 270, arc := 16}
#guard (tv.arcOf 1080-861.27).abs < 1 && (tv.small style).isEmpty && (tv.small style (1/2)).map (·.1) == ["body"]
#guard tv.solid (1920*1080) > 0.1 && tv.solid 0 == 0

#guard look.clear "paper" "night" 7 && !look.clear "brick" "night" (9/2) && !look.clear "paper" "nothing" 1
#guard look.clearRamp "paper" "night" "brick" (9/2) && !look.clearRamp "paper" "night" "sun" (9/2)
-- White on black that turns into black on white has no contrast in the middle, although both ends have it.
example : let ink (t : Rat) := (1-t)*1+t*0; let ground (t : Rat) := (1-t)*0+t*1; ink (1/2) = ground (1/2) := by decide +kernel

-- Light text on a ground that goes from dark to less dark keeps its contrast during the whole change.
example {t : Rat} (lo : 0 ≤ t) (hi : t ≤ 1) : 4*((1-t)*(1/100)+t*(1/10)+1/20) ≤ (1-t)*(9/10)+t*1+1/20 :=
  blend_keeps (by decide +kernel) (by decide +kernel) lo hi

/-! Line breaks -/
private def body : Face := {size := 10, narrow := 1/2}
#guard body.width "ab가" == 20 && full '한' && full '、' && !full 'é' && full 'カ'
#guard Breaks.spaces.wrap body 40 "one two three" == some ["one two","three"] && Breaks.spaces.wrap body 20 "one three" == none
private def ja : Breaks := .letters
#guard ja.tokens "全120円。" == ["全","120","円","。"]
-- The full stop does not start a line, so the word before it moves with it. The number stays whole.
#guard ja.wrap body 40 "これは薬。" == some ["これは","薬。"] && ja.wrap body 40 "全部で1200円" == some ["全部で","1200円"]
#guard ja.wrap body 10 "薬。" == none && ja.wrap body 30 "「薬」です" == some ["「薬」","です"]
#guard ja.wrap body 100 "" == some [""]

/-! One screen -/
private def line (i : Nat) (text : String) (on : Bool) : Element where
  name := s!"row {i}"
  shape := .slant (200+if on then 40 else 0) (200+100*i) 600 80 20
  fill := .flat (if on then "sun" else "night")
  labels := [{text, face := "body", ink := if on then "night" else "paper", at_ := ⟨250+if on then 40 else 0,220+100*i⟩, width := 520}]
  opens := some text
  order := i+2
private def title : Element where
  name := "title"
  shape := .plate {at_ := ⟨200,90⟩, width := 420, height := 96, turn := -1/20} 12
  fill := .flat "brick"
  order := 1
  labels := [{text := "BAG", face := "shout", ink := "paper", at_ := ⟨210,90⟩, width := 400, turn := "kick"}]
private def list (at_ : Nat) (names : List String := ["Tonic","Lamp"]) : Screen where
  name := "bag"
  width := 1920
  back := .flat "moss"
  elements := title :: names.zipIdx.map fun (n,i) => line i n (i == at_)
#guard (list 0).issues look == []
private def edit (f : Element → Element) : Screen := {list 0 with elements := (list 0).elements.map fun e => if e.name == "row 0" then f e else e}
private def label (f : Label → Label) : Screen := edit fun e => {e with labels := e.labels.map f}
#guard (label fun l => {l with text := "A tonic with a very long name for one line"}).issues look matches [.cut "row 0" _]
#guard (label fun l => {l with at_ := l.at_+⟨-40,0⟩}).issues look == [.spills "row 0" "Tonic",.faint "row 0" "Tonic" "moss"]
#guard (label fun l => {l with ink := "paper"}).issues look == [.faint "row 0" "Tonic" "sun"]
#guard (label fun l => {l with face := "shoot"}).issues look == [.token "row 0" "shoot",.cut "row 0" "Tonic"]
#guard (edit fun e => {e with labels := e.labels ++ e.labels.map fun l => {l with text := "×99", at_ := l.at_+⟨60,0⟩}}).issues look == [.tangled "row 0" "Tonic" "×99"]
-- A pattern of two colors: each color must carry the text.
#guard (edit fun e => {e with fill := .mix ["sun","brick"]}).issues look == [.faint "row 0" "Tonic" "sun,brick"]
#guard (edit fun e => {e with order := 0}).issues look == [.silent "row 0"] && (edit fun e => {e with say := some " "}).issues look == [.mute "row 0"]
#guard (edit fun e => {e with order := 3}).issues look == [.order "row 0" "row 1"]
#guard (edit fun e => {e with shape := e.shape.map List.reverse}).issues look |>.contains (.shape "row 0")
#guard (list 0).issues look {target := 90} == [.small "row 0",.small "row 1"] && (list 0).issues look {scale := 3} != []
#guard {list 0 with safe := 1/8}.issues look |>.contains (.unsafe_ "title")
-- A sticker over a text, and a sticker beside it.
private def sticker (x : Rat) : Screen := {list 0 with elements := (list 0).elements ++ [{name := "star", shape := .box x 210 60 60, fill := .flat "brick", needed := false}]}
#guard (sticker 300).issues look == [.covered "row 0" "star"] && (sticker 700).issues look == []
-- Rows that overlap are ambiguous for a pointer. Their upright boxes may overlap.
#guard (edit fun e => {e with shape := e.shape.shift ⟨0,25⟩, labels := [], say := some "Tonic"}).issues look == [.clash "row 0" "row 1"]
#guard (list 0).hit ⟨300,240⟩ == some "Tonic" && (list 0).hit ⟨205,202⟩ == none && (sticker 300).hit ⟨310,240⟩ == none
#guard (list 0).spoken == ["BAG","Tonic","Lamp"]

#guard (list 0).misused [("brick",["title"]),("moss",["back"])] == [] && (list 0).misused [("moss",["title"]),("sun",["title"])] == [("back","moss"),("row 0","sun")]

/-! Selection and first glance -/
#guard (list 0).marks (list 1) "Tonic" == [.shape,.paint]
private def flat (i : Nat) : Screen := {list 0 with elements := [0,1].map fun k => {(line k s!"r{k}" false) with fill := .flat (if k == i then "brick" else "night")}}
#guard (flat 0).marks (flat 1) "r0" == [.paint]
private def arrow (i : Nat) : Screen := {flat i with elements := (flat i).elements ++ [{name := "arrow", shape := .box 170 (220+100*i) 20 20, fill := .flat "sun"}]}
#guard (arrow 0).marks (arrow 1) "r0" == [.extra "arrow",.paint] && (arrow 0).marks (arrow 1) "none" == []
#guard (list 0).differ (list 0) == 0 && 0 < (list 0).differ (list 1) && (list 0).differ {list 0 with back := .flat "sun"} > 1/2
#guard (Screen.alike [list 0,list 1,{list 0 with back := .flat "sun"}] (1/4)).map (fun x => (x.1,x.2.1)) == [("bag","bag")]
#guard (((list 0).pull style).head?.map (·.1)) == some "row 1" && (((list 0).pull style ["row 1"]).length) == 3
-- A free place for a notice: at the wish, beside a plate, or nowhere. Decoration does not count.
private def hall : Screen := {name := "hall",width := 1000,height := 1000,back := .flat "night",safe := 1/10,elements := [
  {name := "a",shape := .box 400 400 200 200},{name := "star",shape := .box 100 100 50 50,needed := false}]}
#guard hall.room 100 50 ⟨100,100⟩ == some ⟨100,100⟩ && hall.room 100 50 ⟨450,410⟩ 10 == some ⟨450,340⟩ && hall.room 100 50 ⟨0,2000⟩ == some ⟨100,850⟩
#guard hall.room 400 400 ⟨300,300⟩ == none && hall.room 900 10 ⟨0,0⟩ == none && hall.room 300 300 ⟨300,300⟩ == some ⟨300,100⟩

end GamelibTest.MenuScreen
