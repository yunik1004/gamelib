import Gamelib.Interaction.Menu.Flash
import Gamelib.Interaction.Menu.Motion

/-! Slides that stop in the middle, staggered plates, wipes, hidden news and flashes. -/
namespace GamelibTest.MenuMotion
open Gamelib Menu

#guard share .even 2 4 1 == 0 && share .even 2 4 4 == 1/2 && share .even 2 4 6 == 1 && share .out 0 4 2 == 3/4 && share .out 0 0 0 == 1

private def slide : Glide := {from_ := ⟨100,0⟩, to_ := ⟨0,0⟩, len := 4, pace := .even}
#guard slide.at_ 2 == ⟨50,0⟩ && (slide.play [(2,⟨100,0⟩)]).at_ 2 == ⟨50,0⟩ && (slide.play [(2,⟨100,0⟩),(3,⟨0,8⟩)]).at_ 7 == ⟨0,8⟩
example (l : List (Nat × P)) : (slide.play (l ++ [(9,⟨0,0⟩)])).at_ 13 = ⟨0,0⟩ := slide.settles l 9 _ (by decide)
-- A slide without length jumps, so the theorem about the tick of the interruption needs a length.
#guard ({slide with len := 0}.aim 2 ⟨7,7⟩).at_ 2 == ⟨7,7⟩

private def style : Style where
  colors := [⟨"night",⟨16,18,40⟩,"ground"⟩,⟨"paper",⟨250,246,230⟩,"text"⟩,⟨"sun",⟨255,196,0⟩,"selected"⟩]
  faces := [⟨"body",{size := 32},"sentences"⟩]
private def look : Look := style.look
private def plate (name text : String) (y : Rat) (fill ink : String) : Element :=
  {name, shape := .box 200 y 600 80, fill := .flat fill, order := y.floor.toNat, labels := [{text, face := "body", ink, at_ := ⟨220,y+20⟩, width := 500}]}
private def one : Screen := {name := "one", width := 1920, back := .flat "night", elements := [plate "a" "Alpha" 200 "paper" "night",plate "b" "Beta" 300 "paper" "night"]}
private def two : Screen := {one with name := "two", back := .flat "sun", elements := [plate "c" "Gamma" 200 "night" "paper",plate "d" "Delta" 300 "night" "paper"]}
private def tracks : List Track := Track.stagger ["c","d"] ⟨-1000,0⟩ 3 8
#guard Track.last tracks == 11 && two.move tracks 11 matches {elements := [_,_], ..}
#guard ((two.move tracks 0).elements.map (·.shape.bounds.1)) == [-800,-800] && ((two.move tracks 11).elements.map (·.shape.bounds.1)) == [200,200]
example : two.move tracks 12 = two := two.move_rests tracks (by decide)
#guard (two.move [{element := "c", delay := 3, pops := true}] 2).elements.length == 1 && (two.move [{element := "c", delay := 3, pops := true}] 3).elements.length == 2
#guard ((one.move [{element := "a", from_ := ⟨-1000,0⟩, len := 4}] 4 true).elements.map (·.shape.bounds.1)) == [-800,200]

private def wipe : Wipe := {shape := .slant (-400) 0 2720 1080 400, fill := .flat "paper", from_ := ⟨-2800,0⟩, to_ := ⟨2800,0⟩, len := 12}
private def change : Change := {old := one, new := two, enter := tracks, wipe := some wipe, swap := 6}
#guard change.len == 17 && change.issues look 17 == [] && change.issues look 16 == [.long 17]
#guard {change with swap := 4}.issues look 20 |>.contains .gap
#guard {change with wipe := some {wipe with to_ := ⟨0,0⟩}}.issues look 20 |>.contains .stays
#guard {change with leave := [{element := "a", len := 7}]}.issues look 20 == [.hurried] && {change with enter := [{element := "z"}]}.issues look 20 == [.lost "z"]
-- The wipe hides the news at first. Later the same news is visible.
private def news (t : Nat) : News := ⟨"health",(Shape.box 200 900 100 40).flatten,t,10⟩
#guard change.issues look 17 [news 6] == [.hidden "health" 6] && change.issues look 17 [news 12] == [] && change.issues look 17 [news 0] == [.hidden "health" 0]
-- A plate on its way into the screen hides the news until it has passed. A plate that rests on the place is the ground of the news.
private def passing : Change := {change with wipe := none, enter := [{element := "c", from_ := ⟨0,1400⟩, len := 10, pace := .even}]}
#guard passing.issues look 17 [news 6] == [.hidden "health" 11] && passing.issues look 17 [news 14] == []
#guard passing.issues look 17 [{news 6 with place := (Shape.box 220 220 40 20).flatten}] == []
-- A text without a plate slides over a ground of its own color.
private def bare : Screen := {two with elements := [{plate "c" "Gamma" 200 "night" "night" with shape := []},{plate "e" "" 200 "night" "paper" with shape := .box 900 200 600 80, labels := [], order := 0, needed := false}]}
private def loose : Change := {old := two, new := {bare with elements := bare.elements.reverse}, enter := [{element := "c", from_ := ⟨900,0⟩, len := 6}]}
#guard loose.new.issues look == [] && (loose.issues look 9).any (· matches .frame _ (.faint "c" ..))
#guard change.ready look == 15 && loose.ready look ≤ 6 && loose.ready look != 0

/-! Flashes -/
private def white : RGB := ⟨255,255,255⟩
private def black : RGB := ⟨0,0,0⟩
private def blink (a b : RGB) (n every : Nat) : List (Nat × RGB) := (List.range n).map fun i => (i*every,if i%2 == 0 then a else b)
#guard Flash.general [(0,black)] 60 == 0 && Flash.general (blink black white 2 10) 60 == 1 && Flash.general (blink black white 7 5) 60 == 3
#guard Flash.general (blink black white 9 5) 60 == 4 && Flash.general (blink black white 9 30) 60 == 1
-- Two light colors do not count, because the darker one is above 0.80. A small step does not count either.
#guard Flash.general (blink ⟨235,235,235⟩ white 9 5) 60 == 0 && Flash.general (blink ⟨90,90,90⟩ ⟨100,100,100⟩ 9 5) 60 == 0
-- A slow rise over many small steps is one swing.
#guard Flash.general ((List.range 26).map fun i => (i,⟨(10*i).toUInt8,(10*i).toUInt8,(10*i).toUInt8⟩)) 60 ≤ 5
#guard Flash.red (blink ⟨200,0,0⟩ ⟨40,40,40⟩ 9 5) 60 == 4 && Flash.red (blink ⟨200,150,140⟩ ⟨40,40,40⟩ 9 5) 60 == 0 && Flash.red (blink ⟨200,0,0⟩ ⟨205,0,0⟩ 9 5) 60 == 0
-- The newer note finds a dark red that the older one misses. Two reds of one hue and two colors without a saturated red are no red flash.
#guard Flash.red (blink ⟨60,0,0⟩ ⟨40,40,40⟩ 9 5) 60 == 4 && Flash.reddish (blink ⟨200,0,0⟩ ⟨60,0,0⟩ 9 5) == [] && Flash.reddish (blink ⟨0,0,200⟩ ⟨40,40,40⟩ 9 5) == []
#guard Flash.swings [(0,0),(1,0.05),(2,0.12),(3,0.3),(4,0.25),(5,0.15)] 0.1 == [2,5]
/-! Fast presses act at once, but their pictures keep a distance. -/
#guard Flash.paced 10 0 [0,4,8,12,16,40] == [0,10,20,40] && Flash.paced 10 0 [] == [] && Flash.paced 0 0 [3,3,5] == [3,5]
example (l : List Nat) : (Flash.paced 10 0 l).Pairwise fun a b => a+10 ≤ b := Flash.paced_apart 10 0 l
example : ∃ t ∈ Flash.paced 10 0 [0,4,8], 8 ≤ t := Flash.paced_shows 10 0 _ 8 (by decide)
private def tv : Device := {name := "tv", height := 68, distance := 270, arc := 16}
private def wall (k : Nat) : Flash.Report := Flash.report ((List.range 100).map fun i => if i < k then blink black white 9 5 else [(0,black)]) 60
#guard !(wall 100).safe tv (1920*1080) && (wall 1).safe tv (1920*1080) && (wall 0).safe tv (1920*1080) && (wall 1).flashes == 4
end GamelibTest.MenuMotion
