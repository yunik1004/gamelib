import Gamelib.Tactic.Brief.Factories
import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.CardBattles
import Gamelib.Tactic.Brief.Fighters
import Gamelib.Tactic.Brief.Village

namespace GamelibTest.BriefMaps
open Gamelib Gamelib.DesignDoc

private def plan : Plan String String := {rooms := [⟨"hall",{},⟨8,6,3⟩⟩], doors := []}
private def size : Nat := 3
private def topics : List Brief.Topic := [⟨"Plan",[``Plan]⟩,⟨"Size",[]⟩]
private def rows : List (Brief Nat) := [
  ⟨1,"Plan",[``plan],[.sample "one room" (plan.issues == [])]⟩,
  ⟨2,"Size",[``size],[.sample "three doors" (size == 3)]⟩,
  ⟨3,"Mood",[``size],[.review "Walk through the room."]⟩]

run_cmd guardBriefTopics rows topics [("Plan",[1]),("Size",[2,3])]

-- The topic check counts samples. The brief check tests their results.
run_cmd guardBriefTopics [⟨1,"Size",[``size],[.sample "wrong" false,.conflict "Doors"]⟩] (topics.drop 1) [("Size",[1])]

-- A brief with good samples still fails if no row contains a map.
/-- error: topic 'Plan' links no definition with a value of the type Gamelib.Plan. A link to the type itself is not enough -/
#guard_msgs in run_cmd guardBriefTopics rows topics [("Plan",[2]),("Size",[2])]

-- A library function and an argument of a function are no maps. An abbreviation and a function that gives a map are.
private abbrev House := Plan String String
private def home : House := plan
private def enlarge (n : Float) : House := {plan with rooms := [⟨"hall",{},⟨n,6,3⟩⟩]}
private def count (p : House) : Nat := p.rooms.length
#guard (enlarge 9).issues == [] && count home == 1
run_cmd guardBriefTopics [⟨1,"Plan",[``home],[.sample "x" true]⟩] (topics.take 1) [("Plan",[1])]
run_cmd guardBriefTopics [⟨1,"Plan",[``enlarge],[.sample "x" true]⟩] (topics.take 1) [("Plan",[1])]
/-- error: topic 'Plan' links no definition with a value of the type Gamelib.Plan. A link to the type itself is not enough -/
#guard_msgs in
run_cmd guardBriefTopics [⟨1,"Plan",[``count,``Plan.mk,``Plan.only],[.sample "x" true]⟩] (topics.take 1) [("Plan",[1])]

-- A list of records with a map in a field counts, up to three levels deep.
private structure Site where
  name : String
  plan : Plan String String
private structure Tour where stops : List Site
private structure Trip where tour : Option Tour
private structure Year where trips : Array Trip
private def sites : List Site := [⟨"home",plan⟩]
private def trip : Trip := ⟨some ⟨sites⟩⟩
private def year : Year := ⟨#[trip]⟩
#guard (sites.map (·.name)) == ["home"] && year.trips.size == 1
run_cmd guardBriefTopics [⟨1,"Plan",[``sites],[.sample "x" true]⟩] (topics.take 1) [("Plan",[1])]
run_cmd guardBriefTopics [⟨1,"Plan",[``trip],[.sample "x" true]⟩] (topics.take 1) [("Plan",[1])]
/-- error: topic 'Plan' links no definition with a value of the type Gamelib.Plan. A link to the type itself is not enough -/
#guard_msgs in run_cmd guardBriefTopics [⟨1,"Plan",[``year,``size],[.sample "x" true]⟩] (topics.take 1) [("Plan",[1])]

/--
error: unknown topic 'Sound'
topic 'Plan' names missing row '9'
topic 'Plan' has no row
topic 'Size' has no sample
-/
#guard_msgs in run_cmd guardBriefTopics rows topics [("Plan",[9]),("Size",[3]),("Sound",[1])]

/-- error: the topic list is empty -/
#guard_msgs in run_cmd guardBriefTopics rows [] []

open Brief.MapTopic in
#guard [courses ++ blockout,rooms ++ danger,expedition ++ openWorld,arenas,scene,chambers,rivalry,delve,balance,deckRun,brawlParty,ragdoll].map (· ++ direction) |>.all fun list =>
  (list.map (·.title)).eraseDups.length == list.length
#guard [Brief.MapTopic.diceBattle,Brief.MapTopic.clockBattle].all fun list =>
  ((list ++ Brief.MapTopic.direction).map (·.title)).eraseDups.length == (list ++ Brief.MapTopic.direction).length
#guard let list := Brief.VillageTopic.days ++ Brief.VillageTopic.people ++ Brief.VillageTopic.collection ++ Brief.VillageTopic.home ++ Brief.VillageTopic.fishing ++ Brief.MapTopic.direction
  (list.map (·.title)).eraseDups.length == list.length
#guard ((Brief.MapTopic.workshops ++ Brief.MapTopic.direction).map (·.title)).eraseDups.length == 14

open Brief.MapTopic in
#guard [together,together ++ powers].map (· ++ direction) |>.all fun list => (list.map (·.title)).eraseDups.length == list.length

open Brief.MapTopic in
#guard let list := factories ++ electricity ++ growing ++ randomLand ++ direction; (list.map (·.title)).eraseDups.length == list.length

open Brief.FighterTopic in
#guard let list := versus ++ guards ++ commands ++ ladder ++ Brief.MapTopic.direction; (list.map (·.title)).eraseDups.length == list.length

end GamelibTest.BriefMaps
