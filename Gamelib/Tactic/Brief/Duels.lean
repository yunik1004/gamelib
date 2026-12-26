import Gamelib.Simulation.CardDuel.Field
import Gamelib.Simulation.CardDuel.Text
import Gamelib.Tactic.Brief.Maps
import Gamelib.Verification.Balance.Dial

/-! Topics for the brief of a card duel between two players with own decks. `guardBriefMap` reads them like the topics of a map. -/

namespace Gamelib.DesignDoc.Brief.DuelTopic

/-- Topics for a duel with decks that players build. -/
def cards : List MapTopic := [
  ⟨"Rules and cards",[``CardDuel.Rules]⟩, ⟨"Texts of the cards",[``CardDuel.Words]⟩, ⟨"Order of effects",[``CardDuel]⟩, ⟨"Endless turns",[]⟩, ⟨"First player",[]⟩,
  ⟨"Field of decks",[``CardDuel.Entry]⟩, ⟨"Length and waiting",[]⟩, ⟨"Comebacks and lost starts",[]⟩, ⟨"First hands",[]⟩, ⟨"Wins in one turn",[]⟩, ⟨"Worth of cards",[]⟩, ⟨"Costs of cards",[]⟩,
  ⟨"Search for decks",[]⟩, ⟨"New release and limits",[]⟩, ⟨"Collection",[]⟩, ⟨"New players",[]⟩, ⟨"Saved results",[``Lab.Mark]⟩]

/-- Add these topics to `cards` if a player can answer in the turn of the other one. -/
def answers : List MapTopic := [⟨"Chain",[``CardDuel]⟩, ⟨"Held answers",[]⟩, ⟨"Number of answers",[]⟩]

/-- Add this topic if a player chooses an amount, such as the number of heavy cards or the cost up to which a first hand stays. -/
def amounts : List MapTopic := [⟨"Choices of an amount",[``Lab.Dial]⟩]

end Gamelib.DesignDoc.Brief.DuelTopic
