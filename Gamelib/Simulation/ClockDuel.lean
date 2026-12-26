import Gamelib.Simulation.ClockDuel.Play

/-! Two decks fight, and damage comes from the top of the deck of the player who takes it. A climax card among the revealed cards cancels the whole attack. Damage that counts lies in the clock.
Seven cards there give a level, and the fourth level loses. The deck is also the source of the hand, so the climax cards that are left decide how safe a player is.
All cards are data of the design. The computer players receive a `View` without hidden cards. -/

namespace Gamelib.ClockDuel

/-! ## Questions about many battles. `Lab.plays count (play rules one two pilots) first` plays them. -/

/-- `Lab.rate`, `Lab.openers`, `Lab.Pairs` and `Lab.courses` read these records. The first side always has the first turn. -/
instance : Lab.Match Record := {won := (·.won),course := (·.course)}

/-- The exact chance that an attack counts, for the cards that lay in the deck before it. A steady attack always counts. -/
def Blow.chance (b : Blow) : Rat := if b.sure then 1 else if b.soul ≤ b.state.deck.size then Reveal.through b.state.deck b.soul else 1 - Reveal.cancelled b.state b.soul

/-- Compare each attack with its exact chance. An attack without a point and a steady attack are left out. -/
def forecasts (l : List Record) : List Lab.Forecast := (l.flatMap (·.blows)).filterMap fun b => if b.soul = 0 || b.sure then none else some (.event b.chance (0 < b.done))

/-- The share of attacks that a climax card stops. Steady attacks are left out. -/
def cancelRate (l : List Record) : Rat := Lab.share ((l.flatMap (·.blows)).filter fun b => 0 < b.soul && !b.sure) (·.done = 0)

/-- The share of turns in which the hand has units but no unit can enter an empty place, for a reason. -/
def blockRate (l : List Record) (why : Block) : Rat := ((l.map fun x => x.blocks.countP (·.2.2 = why)).sum : Nat)/((l.map (·.turns)).sum : Rat)
