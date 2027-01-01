import Gamelib.Simulation.Contraption
import Gamelib.Tactic.Brief.Topic

/-! Topics for the brief of a game in which the player builds a machine from parts and starts it. `guardBriefTopics` reads them.
Use `machines` for all such games. Add `carts`, `wings`, `arms` and `rockets` for the kinds of machines that the game has, and `screens` for the workshop on the screen. -/

namespace Gamelib.DesignDoc.Brief.MachineTopic

/-- The parts, the rules of a start and the balance of the missions. -/
def machines : List Topic := [
  ⟨"Parts",[``Contraption.Shop]⟩, ⟨"Grid and attachment points",[``Contraption.Kind]⟩, ⟨"Rules for a build",[``Contraption.Fault]⟩, ⟨"Joints that break",[]⟩, ⟨"Fuel and work",
    [``Contraption.Fuel]⟩,
  ⟨"Ground, air and gravity",[``Contraption.World]⟩, ⟨"Commands during a start",[``Contraption.Plan]⟩, ⟨"Missions",[``Contraption.Mission]⟩, ⟨"First drafts",
    [``Contraption.Draft]⟩, ⟨"Every mission has a solution",[]⟩,
  ⟨"Builders of several skills",[``Contraption.Builder]⟩, ⟨"Worth of each part",[]⟩, ⟨"No machine for all missions",[]⟩, ⟨"Small changes of a build",[]⟩, ⟨"Length of a tick",
    []⟩, ⟨"Energy from nothing",[``Contraption.Report]⟩,
  ⟨"Why a start failed",[]⟩, ⟨"Order of the missions",[]⟩, ⟨"Difficulty",[]⟩, ⟨"Parameters",[]⟩]

/-- Add these topics if machines roll. -/
def carts : List Topic := [⟨"Wheels and motors",[``Contraption.Motor]⟩, ⟨"Springs and fragile cargo",[]⟩]
/-- Add this topic if machines glide or fly in the air. -/
def wings : List Topic := [⟨"Lift, drag and balance",[]⟩]
/-- Add this topic if machines have hinges, such as an arm that throws. -/
def arms : List Topic := [⟨"Hinges and throws",[``Contraption.Link]⟩]
/-- Add these topics if machines leave the air. -/
def rockets : List Topic := [⟨"Engines and tanks",[``Contraption.Engine]⟩, ⟨"Stages",[]⟩, ⟨"Orbit",[]⟩]
/-- The workshop on the screen. -/
def screens : List Topic := [⟨"Build screen",[]⟩, ⟨"Start, stop and repeat",[]⟩, ⟨"What the player reads after a start",[``Contraption.View]⟩]

end Gamelib.DesignDoc.Brief.MachineTopic
