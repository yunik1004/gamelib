import Gamelib.Interaction.LaneChart.Chart

namespace GamelibTest.LaneChart.Chart
open Gamelib LaneChart

def tap (b : Rat) (l : Nat) : Note := {beat := b,lane := l}
def song : Song := {name := "test",bpm := 120,sections := [⟨"a",8,2,[0,2]⟩,⟨"b",8,5,[0,1,2,3]⟩],preview := (8,16)}
def chart (notes : List Note) : Chart := {song,name := "c",level := 1,notes}

/-! Kinds and places. -/
#guard (tap 0 1).kind == .tap && ({beat := 0,lane := 1,flick := true} : Note).kind == .flick
#guard ({beat := 0,lane := 1,path := [(1,1)]} : Note).kind == .hold && ({beat := 0,lane := 1,path := [(1,1),(2,3)]} : Note).kind == .slide
def bend : Note := {beat := 2,lane := 1,path := [(1,3),(2,3),(4,0)]}
#guard bend.stop == 6
#guard [0,2,5/2,3,4,5,6,9].map bend.laneAt == [1,1,2,3,3,3/2,0,0]
#guard (bend.mirror 7).mirror 7 == bend && (bend.mirror 7).lane == 5
-- A lane outside the screen does not come back.
#guard ((tap 0 8).mirror 7).mirror 7 != tap 0 8

/-! Time. -/
#guard song.clock.due 0 == 2000 && song.clock.due 1 == 2500 && song.length == 10000
#guard {song with changes := [(4,60)]}.clock.due 5 == 5000
#guard song.starts.map (·.2) == [0,8]
#guard (song.sectionAt? 8).any (·.1.name == "b") && (song.sectionAt? 16).isNone
#guard song.fill [[[tap 1 0],[tap 2 1]],[[tap 0 2]]] == [tap 1 0,tap 6 1,tap 8 2,tap 12 2]

/-! Issues. -/
#guard (chart []).issues 7 == [.empty]
#guard (chart [tap 0 0,tap 1 6]).issues 7 == []
#guard (chart [tap 0 7]).issues 7 == [.lane 0]
#guard (chart [tap (1/3) 0]).issues 7 == [.offGrid 0] && (chart [tap (1/3) 0]).issues 7 [4,3] == []
#guard (chart [tap 1 0,tap 0 3]).issues 7 == [.order 1]
#guard (chart [tap 17 0]).issues 7 == [.outside 0] && (chart [tap 16 0]).issues 7 == []
#guard (chart [{beat := 0,lane := 0,path := [(2,1),(2,3)]}]).issues 7 == [.path 0]
#guard ({chart [tap 0 0] with song := {song with bpm := 0}}).issues 7 == [.tempo]
#guard ({chart [tap 0 0] with song := {song with changes := [(4,100),(4,90)]}}).issues 7 == [.tempo]
-- The same lane at the same time, a tap on a held note, and two slides that cross.
#guard (chart [tap 0 3,tap 0 3]).issues 7 == [.crowded 0 1]
#guard (chart [{beat := 0,lane := 2,path := [(2,2)]},tap 1 2]).issues 7 == [.crowded 0 1]
#guard (chart [{beat := 0,lane := 2,path := [(2,2)]},tap 1 3]).issues 7 == []
#guard (chart [{beat := 0,lane := 0,path := [(2,6)]},{beat := 0,lane := 6,path := [(2,0)]}]).issues 7 == [.crowded 0 1]

/-! Music. -/
#guard (chart [tap 0 0,tap 1 0,tap 9 0,tap (19/2) 0]).onAccent == 1/2
#guard (chart [tap 0 0,tap 8 0,tap 9 0]).covered == [("a",1/4),("b",1/4)]
#guard (chart [tap 0 0,tap 1 0,tap 8 0]).against == [("a","b")] && (chart [tap 0 0,tap 1 0,tap 8 0]).against (1/2) == []
#guard (chart [tap 0 0,tap 4 0,tap 5 0]).pauses 1000 == [(2000,4000)] && (chart [tap 0 0,tap 4 0,tap 5 0]).pauses 2001 == []
-- A held note fills the time.
#guard (chart [{beat := 0,lane := 0,path := [(3,0)]},tap 4 0]).pauses 1000 == []
#guard (chart [tap 0 0,tap 4 0,tap 7 0]).push 1600 == 1500 && (chart [tap 0 0,tap 1 0]).push 5000 == 500

/-! The loop of the menu. -/
#guard song.previewIssues 2000 30000 == []
#guard song.previewIssues 5000 30000 == [.length 4000]
#guard {song with preview := (8,15)}.previewIssues 0 30000 == [.bars]
#guard {song with preview := (4,12)}.previewIssues 0 30000 == [.start]
#guard {song with preview := (8,20)}.previewIssues 0 30000 == [.outside]
#guard {song with bpm := 126}.previewIssues 0 30000 == [.samples]
#guard {song with changes := [(10,60)]}.previewIssues 0 30000 == [.tempo]

/-! One finger. -/
#guard ((chart [tap 0 0,tap 0 6,tap (1/2) 3,tap 1 6]).single 1 2).notes == [tap 0 0,tap 1 2]
#guard ((chart [{beat := 0,lane := 0,path := [(2,6)]},tap 2 6,tap 3 6]).single 1 3).notes == [{beat := 0,lane := 0,path := [(2,3)]},tap 3 6]
end GamelibTest.LaneChart.Chart
