import Gamelib.Simulation.RangeDuel.Play

/-! Two teams of characters fight with shared cards and dice. In each round both sides lay cards face down for the way to go, and then for one attack each way. The distance decides which
cards and which skills count. The computer players receive a `View`, which has no hidden card, so they cannot cheat. All tables are data of the design. -/

namespace Gamelib.RangeDuel

/-! ## Questions about many battles. `Lab.plays count (prep.play one two pilots) first` plays them. -/

/-- `Lab.rate`, `Lab.openers`, `Lab.Pairs` and `Lab.courses` read these records. -/
instance : Lab.Match Record := {won := (·.won),began := (·.opened),course := (·.course)}

/-- The share of rounds at each distance. -/
def spread (l : List Record) : List (Range × Rat) :=
  let all := l.flatMap (·.ranges)
  Range.all.map fun d => (d,Lab.share all (· == d))

/-- Compare the first hands of both sides with the exact chance `p` that a hand pays for the skill. -/
def opening (r : Rules) (k : Skill) (p : Rat) (l : List Record) : List Lab.Forecast :=
  l.flatMap fun x => [x.hands.1,x.hands.2].map fun h => .event p <|
    Deck.Mix.covers (fun c : Card => [k.needs.map fun (s,_) => c.value false s,k.needs.map fun (s,_) => c.value true s]) (h.map fun i => (r.cards.getD i default,1)) (k.needs.map (·.2))

end Gamelib.RangeDuel
