import Gamelib.Simulation.BoardBattle.Classes
import Gamelib.Tactic.Brief.Maps
import Gamelib.Verification.Balance.Audit
import Gamelib.Verification.Balance.Levels
import Gamelib.Verification.Balance.Roster

/-! Topics for the brief of a turn-based tactics game. `guardBriefMap` reads them like the topics of a map. -/

namespace Gamelib.DesignDoc.Brief.MapTopic

/-- Topics for a squad on a board of cells. Add `direction`. -/
def squads : List MapTopic := [
  ⟨"Hit chance and damage",[``BoardBattle.Hit]⟩, ⟨"Shown chance and real result",[``Lab.Forecast]⟩, ⟨"Classes",[``BoardBattle.Class]⟩, ⟨"Boards",[``BoardBattle.Site]⟩, ⟨"Cover and sight",[]⟩,
  ⟨"Enemy rule that players can read",[]⟩, ⟨"Threatened cells",[]⟩, ⟨"Groups that wake",[]⟩, ⟨"Goals and turn limit",[``BoardBattle.Mission]⟩, ⟨"Reinforcements with a warning",[]⟩,
  ⟨"Win rate of each mission",[``Lab.Aimed]⟩, ⟨"Skill against luck",[``BoardBattle.Captain]⟩, ⟨"Waiting and running",[]⟩, ⟨"Different winning squads",[]⟩, ⟨"Undo and reload",[``Undo]⟩, ⟨"Mission length",[]⟩,
  ⟨"Parameters",[``Lab.Knob]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

/-- Add these topics to `squads` if people stay for a whole campaign. -/
def rosters : List MapTopic := [⟨"Lasting loss",[``Roster.State]⟩,⟨"Recruits, pay and upgrades",[``Roster.Rules]⟩,⟨"Growth",[]⟩]

end Gamelib.DesignDoc.Brief.MapTopic
