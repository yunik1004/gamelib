import Gamelib.Presentation.Puppet
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a flat puppet. `guardBriefTopics` reads them. A puppet needs no map, so these lists have a file of their own. -/

namespace Gamelib.DesignDoc.Brief.PuppetTopic

/-- Topics for a portrait that moves by parameters and key forms, for example in a dialogue. -/
def portrait : List Topic := [
  ⟨"Layers and parameters",[``Puppet.Model]⟩, ⟨"Key forms",[``Puppet.Demands]⟩, ⟨"Sampled poses",[]⟩, ⟨"Covered places",[]⟩,
  ⟨"Hanging parts",[``Puppet.Hang.Wish]⟩, ⟨"Motions and expressions",[``Puppet.Actor]⟩, ⟨"Blinks",[``Puppet.Blink]⟩, ⟨"Lips",[``Puppet.Lips]⟩,
  ⟨"Gaze",[``Puppet.Gaze]⟩, ⟨"Budget",[``Puppet.Budget]⟩, ⟨"Work order",[``Puppet.Margin]⟩]

/-- Topics for a side-view figure with bones, skins and clips. Take `fighter` too if the figure hits others. -/
def figure : List Topic := [
  ⟨"Bones and slots",[``Puppet.Skeleton]⟩, ⟨"Clips",[``Puppet.Motion]⟩, ⟨"Feet and targets",[]⟩, ⟨"Mixes",[]⟩, ⟨"Events",[]⟩, ⟨"Sampled poses",[``Puppet.Demands]⟩,
  ⟨"Hanging parts",[``Puppet.Hang]⟩, ⟨"Skins",[``Puppet.Skin]⟩, ⟨"Budget",[``Puppet.Budget]⟩, ⟨"Work order",[``Puppet.Margin]⟩]

/-- Add this topic to `figure` if clips show attacks of the game rules. -/
def fighter : List Topic := [⟨"Hits and rules",[``Puppet.Attack]⟩]

end Gamelib.DesignDoc.Brief.PuppetTopic
