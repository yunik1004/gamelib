import Gamelib.Tactic.Brief.Rhythm

/-! The topic lists for a music game. -/
namespace GamelibTest.RhythmTopics
open Gamelib Gamelib.DesignDoc Gamelib.DesignDoc.Brief

private def all_ : List Topic := RhythmTopic.lanes ++ RhythmTopic.cards ++ RhythmTopic.groups ++ MapTopic.direction
#guard all_.length == (all_.map (·.title)).eraseDups.length

private def chart : LaneChart.Chart := {song := {name := "a",bpm := 100,sections := [],preview := (0,4)},name := "b",level := 1,notes := []}
private def first_ : Nat := 1
private def rows : List (Brief Nat) := [⟨1,"Chart",[``chart],[.sample "The check finds the empty chart" (chart.issues 7 == [.empty])]⟩,⟨2,"Size",[``first_],[.sample "One" (chart.level == 1)]⟩]
private def first : List Topic := RhythmTopic.lanes.take 1
run_cmd guardBriefTopics rows first [("Charts",[1])]
/-- error: topic 'Charts' links no definition with a value of the type Gamelib.LaneChart.Chart. A link to the type itself is not enough -/
#guard_msgs in run_cmd guardBriefTopics rows first [("Charts",[2])]
end GamelibTest.RhythmTopics
