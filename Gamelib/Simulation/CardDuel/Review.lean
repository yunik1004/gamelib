import Gamelib.Simulation.CardDuel.Audit
import Gamelib.Simulation.CardDuel.Design

/-! Questions that each card duel has to answer: fair decks, a fair start, the length of a turn, cards against skill, and results that moved. Each one is a function of a `Design`, and its limits are
arguments. So the design and each faulty version of it go through the same check. `Design.fails` runs a list of faulty versions. All rates come from computer players. -/

namespace Gamelib.CardDuel.Design
open Lab

variable (g : Design)

/-! ## Tables and texts -/

/-- Each full deck and each starting deck keeps the rules for decks. -/
def legal (size : Nat) (vault : Nat := 0) : Bool := (g.decks ++ g.starters).all (·.deck.legal g.rules size vault)
/-- Cards with the same words do the same. -/
def clear : Bool := g.rules.unclear g.words == []
/-- `turnLimit?` proves a limit for the moves of a turn with any cards of the design. -/
def limited : Bool := (g.rules.turnLimit? (List.range g.rules.cards.size)).isSome
/-- No lesson brings more than `most` new ideas. -/
def gentle (lessons : List (List Nat)) (most : Nat := 2) : Bool := (newIdeas g.rules lessons).all (·.length ≤ most)

/-! ## Time -/

/-- The seconds of each duel. -/
def seconds (l : List Report := g.reports) : List Nat := l.map (·.seconds g.move g.think)
/-- For each duel, the seconds that a player waits for the longest turn of the other one. -/
def waits : List Nat := g.reports.map fun x => x.longest*g.move + g.think
/-- No turn is endless or has more than `most` moves. -/
def calm (most : Nat := 20) : Bool := g.reports.all fun x => !x.endless && x.longest ≤ most
/-- Duels between two careless players with starting decks. `r` can hold easier rules for the first evening. -/
def firstDuels (runs : Nat) (r : Rules := g.rules) : List Report := (table r (g.starters.map g.careless) (g.n runs) g.seed).reports

/-! ## Rates -/

/-- The share of duels that the player with the first turn wins lies inside the target. -/
def fairStart (b : Band) : Bool := b.judgeWins (opened g.reports) == .inside
/-- The measured rate of each pair of decks lies inside the target. -/
def fairPairs (b : Band) : Bool := lopsided g.who (look g.rates) b == []
/-- Each deck wins inside the target against the other decks together. -/
def fairDecks (b : Band) : Bool := g.who.all fun i => b.judgeWins ((g.duels.get.of_ i).map (·.won)) == .inside

/-- A faulty version for `orderless`: each unit that arrives costs the other player a quarter of the life if the first card in the list of the own deck has a larger number than the last one. -/
def listReader : Design := g.change fun x =>
  let k := x.rules.customs.size
  let read (l : Link) (d : CardDuel) : CardDuel :=
    let first := (d.seat l.owner).deck.headD 0
    let last := (d.seat l.owner).deck.getLastD 0
    if last < first then d.edit (d.foe l.owner) (fun p => {p with life := p.life-(x.rules.life/4+1)}) else d
  let part : Custom := {words := "Read the order of the deck",act := read}
  let mark (c : Card) : Card := {c with abilities := c.abilities ++ if c.kind == .unit then [{moment := .enter,does := [.rule k]}] else []}
  {x with rules := {x.rules with customs := x.rules.customs.push part,cards := x.rules.cards.map mark}}

/-- Decks whose result depends on the order of their list, with the order, its rate and the rate of the other orders, see `orderFaults`. The present order takes its result from the table `duels`, and
the reversed list and `more` orders by chance play `runs` duels against each other deck. Every balance claim needs this check first. -/
def ordered (more : Nat := 1) (runs : Nat := 60) (z : Rat := 7/2) : List (String × Nat × Rat × Rat) := g.who.flatMap fun i =>
  let now := g.duels.get.of_ i
  let rows := (0,(rate now)*(now.length : Nat),now.length) :: orderRates g.rules (g.deck i) (g.others i) ((List.range (more+1)).map (· + 1)) (g.n runs) (g.seed+95000000+1000000*i)
  (orderFaults rows z).map (((g.deck i).deck.name,·))
/-- No player chooses another move if the lists of cards are turned around, in one duel of each two decks, see `torn`. -/
def untorn : Bool := let n := g.decks.length
  (Lab.sweep (n*n) fun k => k/n = k%n || (torn g.rules (g.deck (k/n)) (g.deck (k%n)) (Dice.ofSeed (g.seed+96000000+k))).isEmpty).all id
/-- `untorn`, and no order of a deck list wins clearly more or less than another one, see `ordered`. -/
def orderless (more : Nat := 1) (runs : Nat := 60) (z : Rat := 7/2) : Bool := g.untorn && g.ordered more runs z == []

/-! ## Skill and cards -/

/-- A careful player with a starting deck wins at least this share against careless players with full decks. -/
def skillFirst (least : Rat := 1/2) : Bool := g.skilledIn ⟨least,1⟩
/-- In the same field, a careful player with any deck stands above a careless one with any deck. -/
def skillAbove : Bool := g.ladders.get.all fun x => x.complete && x.overtakes == []

/-! ## Saved results and faulty versions -/

/-- The share of the first player and the mean rate of each deck, for a comparison with saved marks. -/
def results : List (String × Rat) := ("first",openers g.reports) :: g.decks.zipIdx.map fun (e,i) => (e.deck.name,g.duels.get.mean i)

/-- A check, a faulty design that must fail it, and the number of duels for each pair of decks. With few duels some checks fail for the good design too, and then a found fault shows nothing. So give
each check so many duels that the good design passes on most seeds. -/
structure Fault where
  label : String
  check : Design → Bool
  design : Design
  runs : Nat := 1

/-- The answers of the checks for the faulty designs on these seeds. Each one should be `false`. -/
def fails (l : List Fault) (seed : Nat) : List (String × Bool) := l.map fun x => (x.label,x.check (x.design.again seed x.runs))

end Gamelib.CardDuel.Design
