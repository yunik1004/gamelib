import Gamelib.Simulation.TileMatch
import Gamelib.Tactic.Brief.Maps
import Gamelib.Time.Recharge
import Gamelib.Verification.Balance.Campaign
import Gamelib.Verification.Balance.Timed

/-! Topics for the brief of a puzzle game with levels. `guardBriefMap` reads them like the topics of a map. `levels`, `growth` and `lives` name no tile game, so a game with other puzzles or battles can use them too. -/

namespace Gamelib.DesignDoc.Brief.PuzzleTopic

/-- Topics for a board of tiles that match and fall. -/
def tiles : List MapTopic := [
  ⟨"Tiles and controls",[``TileMatch.Rules]⟩, ⟨"Falling and cascades",[]⟩, ⟨"Powers and their pairs",[]⟩, ⟨"Start boards and shuffles",[]⟩, ⟨"Goals within reach",[``TileMatch.Level]⟩,
  ⟨"Time of a cascade",[]⟩, ⟨"Tiles without color",[]⟩, ⟨"Hint",[]⟩]

/-- Topics for a list of levels with win rates. -/
def levels : List MapTopic := [⟨"New parts in order",[]⟩, ⟨"Difficulty curve",[``Lab.Aimed]⟩, ⟨"Rest after a hard level",[]⟩, ⟨"Limit of moves",[``Lab.Knob]⟩, ⟨"Skill against luck",[]⟩, ⟨"Near losses",[]⟩,
  ⟨"Search for a win",[]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

/-- Add these topics to `levels` if the player goes through the levels over days. -/
def growth : List MapTopic := [⟨"Way through the levels",[``Campaign.Road]⟩, ⟨"Kinds of players",[``Campaign.Habit]⟩, ⟨"Gates and optional levels",[]⟩, ⟨"Players who stop",[]⟩, ⟨"Save in a level",[]⟩]

/-- Add these topics if the player has lives, coins or boosters. -/
def lives : List MapTopic := [⟨"Lives and waiting",[``Recharge]⟩, ⟨"Coins and prices",[]⟩, ⟨"Boosters",[]⟩, ⟨"No need to pay",[]⟩]

end Gamelib.DesignDoc.Brief.PuzzleTopic
