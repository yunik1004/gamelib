import Gamelib.Core.Decimal
import Gamelib.Tactic.Brief.Topic

/-! Topics and a flow for a game on a table with cards, dice or pieces. `guardBriefTopics` reads the topics. Such a game needs no engine: describe one step and what each seat sees as a `Lab.Party`. -/

namespace Gamelib.DesignDoc

namespace Brief.TableTopic

/-- Topics for each game on a table. -/
def tables : List Topic := [
  ⟨"Cards and pieces",[]⟩, ⟨"Board",[]⟩, ⟨"Parts to print and to buy",[]⟩, ⟨"Order of a turn",[]⟩, ⟨"Text of the rules",[]⟩, ⟨"Number of players",[]⟩, ⟨"Skill",[]⟩, ⟨"Difficulty",[]⟩,
  ⟨"No best trick",[]⟩, ⟨"Length",[]⟩, ⟨"Waiting",[]⟩]

/-- Add these topics if the players win or lose together. -/
def cooperative : List Topic := [⟨"Reason to work together",[]⟩, ⟨"No single leader",[]⟩]

/-- Add these topics if the players play against each other. -/
def rivals : List Topic := [⟨"Fair seats",[]⟩, ⟨"Comebacks",[]⟩, ⟨"Players who are out",[]⟩]

end Brief.TableTopic

/-- A flow with the slower limits of a table: up to 4 minutes without a reward and 20 minutes without a rest. Both are choices and no measurements. -/
def Flow.onTable (beats : List Flow.Beat) : Flow := {beats,quiet := 240,push := 1200}

/-- Measure the beats of a flow with games in turns. `pace` is the time of a turn in seconds. Each run holds the trouble of each turn that was played, such as lost beds or lost
lives, so its size is the number of turns. The beats with a skill take the turns in their order, each one `seconds/pace` of them, and beats of story and rest take none. A game that ends in a beat counts there with its own turns.
A beat that no game reaches has no measure. -/
def Flow.turnMeasures (f : Flow) (pace : Nat) (runs : List (Array Nat)) : List Flow.Measure := Id.run do
  let mut out := #[]
  let mut t := 0
  for b in f.beats do
    if Text.isBlank b.skill then continue
    let n := b.seconds/max 1 pace
    let here := runs.filter (t < ·.size)
    unless here.isEmpty do
      let parts := here.map (·.extract t (t+n))
      let mean (k : Nat) : Float := k.real/here.length.real
      out := out.push ({beat := b.name,usual := some (mean ((parts.map (·.size)).sum*pace)),trouble := some (mean ((parts.map (·.sum)).sum))} : Flow.Measure)
    t := t+n
  return out.toList

end Gamelib.DesignDoc
