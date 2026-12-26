import Gamelib.Tactic.Brief.Puppets

/-! The topic lists for flat puppets. -/
namespace GamelibTest.PuppetTopics
open Gamelib Gamelib.DesignDoc Gamelib.DesignDoc.Brief

private def lists : List (List MapTopic) := [PuppetTopic.portrait,PuppetTopic.figure ++ PuppetTopic.fighter]
#guard lists.all fun l => !l.isEmpty && (l ++ MapTopic.direction).length == ((l ++ MapTopic.direction).map (·.title)).eraseDups.length

private def model : Puppet.Model := {params := [], layers := []}
private def rows : List (Brief Nat) := [⟨1,"Layers",[``model],[.sample "No fault" ((model.faults {step := 1}).isEmpty)]⟩,⟨2,"Size",[``lists],[.sample "Two lists" (lists.length == 2)]⟩]
private def first : List MapTopic := PuppetTopic.portrait.take 1
run_cmd guardBriefMap rows first [("Layers and parameters",[1])]
/-- error: map topic 'Layers and parameters' links no Gamelib.Puppet.Model -/
#guard_msgs in run_cmd guardBriefMap rows first [("Layers and parameters",[2])]
end GamelibTest.PuppetTopics
