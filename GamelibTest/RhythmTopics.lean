import Gamelib.Tactic.Brief.Rhythm

/-! The topic lists for a music game. -/
namespace GamelibTest.RhythmTopics
open Gamelib Gamelib.DesignDoc Gamelib.DesignDoc.Brief

private def all_ : List MapTopic := RhythmTopic.lanes ++ RhythmTopic.cards ++ RhythmTopic.groups ++ MapTopic.direction
#guard all_.length == (all_.map (·.title)).eraseDups.length

private def chart : LaneChart.Chart := {song := {name := "a",bpm := 100,sections := [],preview := (0,4)},name := "b",level := 1,notes := []}
private def first_ : Nat := 1
private def rows : List (Brief Nat) := [⟨1,"Chart",[``chart],[.sample "The check finds the empty chart" (chart.faults 7 == [.empty])]⟩,⟨2,"Size",[``first_],[.sample "One" (chart.level == 1)]⟩]
private def first : List MapTopic := RhythmTopic.lanes.take 1
run_cmd guardBriefMap rows first [("Charts",[1])]
/-- error: map topic 'Charts' links no Gamelib.LaneChart.Chart -/
#guard_msgs in run_cmd guardBriefMap rows first [("Charts",[2])]
end GamelibTest.RhythmTopics
