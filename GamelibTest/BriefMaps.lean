import Gamelib.Tactic.Brief.Maps

namespace GamelibTest.BriefMaps
open Gamelib Gamelib.DesignDoc

private def plan : Plan String String := {rooms := [⟨"hall",{},⟨8,6,3⟩⟩], doors := []}
private def size : Nat := 3
private def topics : List Brief.MapTopic := [⟨"Plan",[``Plan]⟩,⟨"Size",[]⟩]
private def rows : List (Brief Nat) := [
  ⟨1,"Plan",[``plan],[.sample "one room" (plan.issues == [])]⟩,
  ⟨2,"Size",[``size],[.sample "three doors" (size == 3)]⟩,
  ⟨3,"Mood",[``size],[.review "Walk through the room."]⟩]

run_cmd guardBriefMap rows topics [("Plan",[1]),("Size",[2,3])]

-- A brief with good samples still fails if no row contains a map.
/-- error: map topic 'Plan' links no Gamelib.Plan -/
#guard_msgs in run_cmd guardBriefMap rows topics [("Plan",[2]),("Size",[2])]

-- A library function and an argument of a function are no maps. An abbreviation and a function that gives a map are.
private abbrev House := Plan String String
private def home : House := plan
private def enlarge (n : Float) : House := {plan with rooms := [⟨"hall",{},⟨n,6,3⟩⟩]}
private def count (p : House) : Nat := p.rooms.length
#guard (enlarge 9).issues == [] && count home == 1
run_cmd guardBriefMap [⟨1,"Plan",[``home],[.sample "x" true]⟩] (topics.take 1) [("Plan",[1])]
run_cmd guardBriefMap [⟨1,"Plan",[``enlarge],[.sample "x" true]⟩] (topics.take 1) [("Plan",[1])]
/-- error: map topic 'Plan' links no Gamelib.Plan -/
#guard_msgs in
run_cmd guardBriefMap [⟨1,"Plan",[``count,``Plan.mk,``Plan.only],[.sample "x" true]⟩] (topics.take 1) [("Plan",[1])]

/--
error: unknown map topic 'Sound'
map topic 'Plan' names missing row '9'
map topic 'Plan' has no row
map topic 'Size' has no sample
-/
#guard_msgs in run_cmd guardBriefMap rows topics [("Plan",[9]),("Size",[3]),("Sound",[1])]

/-- error: empty map topic list -/
#guard_msgs in run_cmd guardBriefMap rows [] []

open Brief.MapTopic in
#guard [courses ++ blockout,rooms ++ danger,expedition ++ openWorld,arenas,scene,chambers,rivalry,delve,balance,deckRun].map (· ++ direction) |>.all fun list =>
  (list.map (·.title)).eraseDups.length == list.length

end GamelibTest.BriefMaps
