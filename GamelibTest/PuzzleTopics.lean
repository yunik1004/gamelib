import Gamelib.Tactic.Brief.Puzzles

/-! The topic lists for a puzzle game with levels. -/
namespace GamelibTest.PuzzleTopics
open Gamelib Gamelib.DesignDoc Gamelib.DesignDoc.Brief

private def all_ : List Topic := PuzzleTopic.tiles ++ PuzzleTopic.levels ++ PuzzleTopic.growth ++ PuzzleTopic.lives ++ MapTopic.direction
#guard all_.length == (all_.map (·.title)).eraseDups.length

private def rules : TileMatch.Rules := {control := .tap 2}
private def first_ : Nat := 1
private def rows : List (Brief Nat) := [⟨1,"Rules",[``rules],[.sample "The player taps" (rules.control == .tap 2)]⟩,⟨2,"Size",[``first_],[.sample "One" (first_ == 1)]⟩]
private def first : List Topic := PuzzleTopic.tiles.take 1
run_cmd guardBriefTopics rows first [("Tiles and controls",[1])]
/-- error: topic 'Tiles and controls' links no definition with a value of the type Gamelib.TileMatch.Rules. A link to the type itself is not enough -/
#guard_msgs in run_cmd guardBriefTopics rows first [("Tiles and controls",[2])]
end GamelibTest.PuzzleTopics
