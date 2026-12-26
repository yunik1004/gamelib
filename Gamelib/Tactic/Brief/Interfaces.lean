import Gamelib.Interaction.Menu
import Gamelib.Tactic.Brief.Maps

/-! Topics for the brief of a game interface. `guardBriefMap` reads them like the topics of a map. An interface needs no map, so these lists have a file of their own. -/

namespace Gamelib.DesignDoc.Brief.InterfaceTopic

/-- Topics for a menu with a style of its own that players operate at great speed. -/
def menus : List MapTopic := [
  ⟨"Style system",[``Menu.Style]⟩, ⟨"Shapes and text",[``Menu.Screen]⟩, ⟨"Languages and longest texts",[]⟩, ⟨"Aspect ratios",[]⟩, ⟨"Reading distance",[``Menu.Device]⟩,
  ⟨"First glance",[]⟩, ⟨"Selected entry",[]⟩, ⟨"Ways through the pages",[``Menu.Nav]⟩, ⟨"Task times",[``Menu.Player]⟩, ⟨"Input in motion",[``Menu.Policy]⟩,
  ⟨"Motion between screens",[``Menu.Change]⟩, ⟨"Flashes",[]⟩, ⟨"Answers to input",[``Menu.Reply]⟩, ⟨"Buttons and prompts",[``Menu.Pad]⟩, ⟨"Screen reader",[]⟩, ⟨"Special states",[]⟩]

/-- Add this topic to `menus` if the player gives commands in a fight. -/
def battle : List MapTopic := [⟨"Battle commands",[``Menu.Page]⟩]

/-- Add these topics to `menus` if people talk in boxes. -/
def talk : List MapTopic := [⟨"Dialogue and text speed",[]⟩]

end Gamelib.DesignDoc.Brief.InterfaceTopic
