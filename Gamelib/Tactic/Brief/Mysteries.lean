import Gamelib.Presentation.Staging
import Gamelib.Simulation.CaseFile
import Gamelib.Space.Blockout.Scout
import Gamelib.Tactic.Brief.Maps
import Gamelib.Verification.Save.Basic

/-! Topics for the brief of a detective story. `guardBriefMap` reads them like the topics of a map. Add `MapTopic.rooms` if the player walks through rooms. -/

namespace Gamelib.DesignDoc.Brief.MysteryTopic

/-- Topics for a case that the player solves with clues and statements. -/
def inquiry : List MapTopic := [
  ⟨"Timetable of the truth",[``CaseFile]⟩, ⟨"Opportunity",[``CaseFile.Deed]⟩, ⟨"Statements",[``CaseFile.Statement]⟩, ⟨"Accepted contradictions",[]⟩,
  ⟨"One solution",[]⟩, ⟨"Smallest proofs",[]⟩, ⟨"Hints",[]⟩, ⟨"Guessing",[]⟩]

/-- Topics for a story with branches. Use them without `inquiry` for a visual novel or for the talks of a quest. -/
def branches : List MapTopic := [
  ⟨"Every ending",[]⟩, ⟨"Choices that count",[``Dialogue.Script]⟩, ⟨"Knowledge of the speakers",[]⟩, ⟨"Reading time",[]⟩, ⟨"Second play",[]⟩, ⟨"Save in a talk",[``SaveCodec]⟩]

/-- Add these topics if the player finds things in rooms with real sizes and sees scenes through cameras. -/
def places : List MapTopic := [⟨"Clues in view",[``Blockout.Clue]⟩, ⟨"Views between rooms",[]⟩, ⟨"Shots",[``Viewpoint]⟩]

end Gamelib.DesignDoc.Brief.MysteryTopic
