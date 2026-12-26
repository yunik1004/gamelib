import Gamelib.Interaction.Grasp
import Gamelib.Simulation.LagCompensation
import Gamelib.Simulation.PointMatch
import Gamelib.Simulation.Racing.Race
import Gamelib.Simulation.Racing.Sight
import Gamelib.Tactic.Brief.Maps
import Gamelib.Verification.Balance.Career

/-! Topics for the brief of a racing game. `guardBriefMap` reads them like the topics of a map. -/

namespace Gamelib.DesignDoc.Brief.RacingTopic

/-- Topics for each racing game: the courses, the vehicles, the drivers and the picture. -/
def circuits : List MapTopic := [
  ⟨"Courses",[``Racing.Course]⟩, ⟨"Course as solids",[``Blockout]⟩, ⟨"Rounds and checkpoints",[]⟩, ⟨"Sight of the corners",[``Viewpoint.Chase]⟩,
  ⟨"Vehicles",[``Vehicle]⟩, ⟨"Racing line",[]⟩, ⟨"Skill of the drivers",[``Vehicle.Driver]⟩, ⟨"Skill and luck",[]⟩, ⟨"Controls",[``Grasp]⟩, ⟨"Interface",[]⟩, ⟨"Sound",[]⟩, ⟨"Comfort",[]⟩, ⟨"First race",[]⟩, ⟨"Progress",[]⟩]

/-- Add these topics if the drivers slide for a boost, use items and get help at the back. -/
def karts : List MapTopic := [⟨"Slide and boost",[``Vehicle]⟩, ⟨"Shortcuts",[``Racing.Course]⟩, ⟨"Items",[``Racing.Item]⟩, ⟨"Chain of hits",[]⟩, ⟨"Catch-up",[``Racing.Rules]⟩, ⟨"Waiting at the back",[]⟩]

/-- Add these topics for a cup of several races, for one screen for several players and for a race over a network. -/
def cup : List MapTopic := [⟨"Points of a cup",[``PointMatch]⟩]
def splitScreen : List MapTopic := [⟨"Split screen",[]⟩]
def online : List MapTopic := [⟨"Delay and equal results",[``LagCompensation]⟩]

end Gamelib.DesignDoc.Brief.RacingTopic
