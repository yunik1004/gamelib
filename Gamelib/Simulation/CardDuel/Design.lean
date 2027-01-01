import Gamelib.Simulation.CardDuel.Field
import Gamelib.Simulation.CardDuel.Text
import Gamelib.Verification.Balance.Dial
import Gamelib.Verification.Balance.Edge

/-! A whole duel game as one value: rules, full decks, starting decks and a new release, with the seeds and the number of duels for its checks. Write each check as a function of a `Design`. Then a
faulty design runs through the same check as the real one, and you can count on how many seeds the check finds the fault. All rates come from computer players. -/

namespace Gamelib.CardDuel
open Lab

/-- The tables `duels`, `starts` and `ladders` are played once, when a check first reads them. Build a design with `Design.of`, and change one with `Design.change`, so that the tables fit the other
fields. -/
structure Design where
  rules : Rules
  /-- Full decks, and one starting deck for each of them in the same order. -/
  decks : List Entry
  starters : List Entry := []
  /-- One new card for each deck, in the same order. The cards follow the cards of `rules`. -/
  release : Array Card := #[]
  words : Words := {}
  /-- Percent of random moves of a careless player. -/
  slip : Nat := 25
  /-- Seconds for a move and for the thoughts of a turn. -/
  move : Nat := 5
  think : Nat := 10
  seed : Nat := 0
  /-- Duels for each pair of decks. No check plays more duels for one pair. -/
  runs : Nat := 200
  duels : Thunk Table
  /-- The win rate of a careful player with each starting deck against the other full decks. -/
  starts : Thunk (List Rat) := .mk fun _ => []
  /-- For each deck: a careless and a careful player, each with the starting deck and with the full deck, against the other full decks of careful players. -/
  ladders : Thunk (List Ladder)

namespace Design

def n (g : Design) (most : Nat) : Nat := min most g.runs
def who (g : Design) : List Nat := List.range g.decks.length
def deck (g : Design) (i : Nat) : Entry := g.decks.getD i default
/-- `f` for each entry and its place, at the same time. -/
def each {A : Type} (l : List Entry) (f : Entry → Nat → A) : List A := Lab.sweep l.length fun i => f (l.getD i default) i
def others (g : Design) (i : Nat) : List Entry := g.decks.eraseIdx i
def careless (g : Design) (e : Entry) : Entry := {e with style := {e.style with slip := g.slip}}

def of (rules : Rules) (decks : List Entry) (starters : List Entry := []) (release : Array Card := #[]) (words : Words := {}) (slip : Nat := 25) (move : Nat := 5) (think : Nat := 10) (seed : Nat := 0)
    (runs : Nat := 200) : Design :=
  let g : Design := {rules,decks,starters,release,words,slip,move,think,seed,runs,duels := .mk fun _ => table rules decks runs seed,ladders := .mk fun _ => []}
  let duels := g.duels
  let rate (most i : Nat) (e : Entry) := against rules e (g.others i) (g.n most) seed
  let starts : Thunk (List Rat) := .mk fun _ => each starters fun e i => rate 300 i e
  let ladder (e : Entry) (i : Nat) : Ladder :=
    -- The careful player is in the other two tables.
    ⟨["careless","careful"],["start","full"],[[rate 300 i (g.careless e),rate 300 i (g.careless (g.deck i))],[starts.get.getD i 0,duels.get.mean i]]⟩
  {g with starts,ladders := .mk fun _ => each starters ladder}

/-- Change some fields and forget the old duels. -/
def change (g : Design) (f : Design → Design) : Design :=
  let x := f g
  of x.rules x.decks x.starters x.release x.words x.slip x.move x.think x.seed x.runs

/-- The same design with other seeds or another number of duels. -/
def again (g : Design) (seed runs : Nat) : Design := g.change ({· with seed,runs})

def reports (g : Design) : List Report := g.duels.get.reports
def rates (g : Design) : Array (Array Rat) := g.duels.get.rates

/-- The share of duels that the first player wins, for the same decks under these rules. -/
def opening (g : Design) (r : Rules) (most : Nat := 200) : Rat := openers (table r g.decks (g.n most) g.seed).reports

/-! ## Cards and searches -/

/-- `drawnWorth` for each card of one deck. -/
def worthOf (g : Design) (i : Nat) : List (Nat × Rat) := drawnWorth (g.duels.get.of_ i) (g.deck i).deck.cards
def strongest (g : Design) : List Rat := g.who.map fun i => ((g.worthOf i).map (·.2)).foldl max 0
/-- The cards of a deck with the least worth, as places for a new card. -/
def weakest (g : Design) (i most : Nat) : List Nat := ((g.worthOf i).mergeSort fun a b => a.2 < b.2 || (a.2 = b.2 && a.1 ≤ b.1)).take most |>.map (·.1)
def played (l : List Entry) (c : Nat) : Nat := l.countP fun e => (e.deck.cards ++ e.deck.vault).contains c
/-- Cards that can be in a deck and that no full deck plays. -/
def unused (g : Design) : List Nat := (List.range g.rules.cards.size).filter fun c => (g.rules.cards[c]?).any (0 < ·.copies) && played g.decks c = 0
def everywhere (g : Design) : List Nat := (List.range g.rules.cards.size).filter fun c => played g.decks c = g.decks.length
/-- Cards for a deck of this clan, without the vault. -/
def pool (r : Rules) (clan : Nat) : List Nat := (List.range r.cards.size).filter fun c => (r.cards[c]?).any fun x => !x.vault && 0 < x.copies && (x.clan = 0 || x.clan = clan)

/-- What entry `e` gains in place of deck `i`, in `check` duels against each other deck on seeds that no search sees. The table `duels` holds the results of the deck itself, so they cost nothing and
can be many. The rules `r` can hold more cards than the rules of the design, but the old decks must play as before. An unchanged list gains zero. -/
def gainOf (g : Design) (r : Rules) (i : Nat) (e : Entry) (check : Nat) : Rat :=
  if e == g.deck i then 0 else against r e (g.others i) (g.n check) (g.seed+90000000) - g.duels.get.mean i

/-- What a short search gains for the full deck `i`, with `check` duels in `gainOf`. The search first tries each card in place of the weakest ones and then changes cards by chance for the other rounds.
A rule for all decks can stop at the first deck that breaks it, for example `g.who.all fun i => g.gain i < 1/10`. -/
def gain (g : Design) (i : Nat) (rounds : Nat := 4) (brood : Nat := 12) (runs : Nat := 24) (check : Nat := 250) : Rat :=
  let e := g.deck i
  let cards := pool g.rules ((e.deck.clans g.rules).headD 0)
  let b := refit g.rules e (g.others i) cards (g.weakest i 8) (runs/2) (g.seed+70000000)
  let b := improve g.rules b (g.others i) cards (rounds-1) brood runs g.seed
  g.gainOf g.rules i b check

/-- `gain` for each full deck. -/
def gains (g : Design) (rounds : Nat := 4) (brood : Nat := 12) (runs : Nat := 24) (check : Nat := 250) : List Rat := g.who.map (g.gain · rounds brood runs check)

/-- The rules with all new cards, and deck `i` with `copies` of its new card in the places of weak cards. A short search picks them out of the `places` weakest ones. -/
def renewed (g : Design) (copies places i : Nat) : Rules × Entry :=
  let r := {g.rules with cards := g.rules.cards ++ g.release}
  (r,(slotIn r (g.deck i) (g.others i) (g.rules.cards.size+i) copies (g.weakest i places) (min 40 (max 1 (g.runs/4))) (g.seed+700000) 2).1)

/-- What the new card for deck `i` gains against the old field. `copies` new cards take the places of weak cards, and only one new card is in the game at a time. `check` duels against each deck
measure the gain. -/
def creepAt (g : Design) (copies places i : Nat) (check : Nat := 500) : Rat :=
  let (r,e) := g.renewed copies places i
  g.gainOf r i e check

/-- `creepAt` for each new card. -/
def creep (g : Design) (copies places : Nat) (check : Nat := 500) : List Rat := g.who.map (g.creepAt copies places · check)

/-! ## Choices of an amount -/

/-- One result for each seed: the mean of its two duels. A duel without a winner counts one half. `l` comes from `versus`, which plays each seed twice. -/
def points : List Report → List Rat
  | a :: b :: l => rate [a,b] :: points l
  | _ => []

/-- An amount in deck `i` against each other full deck, one dial for each of them. `make` gives the entry for an amount, for example with this number of answers or with this patience. All amounts
play the same seeds. `Dial.mix` gives the mean over the field, and `Dial.shift` tells if the best amount changes with the other deck. -/
def dials (g : Design) (i : Nat) (amounts : List Int) (make : Entry → Int → Entry) (most : Nat := 300) : List Dial :=
  (g.others i).zipIdx.map fun (f,j) => .paired (amounts.map fun a => (a,points (versus g.rules (make (g.deck i) a) f (g.n most) (g.seed+100000*j))))

/-- Won duels and all duels. Two duels without a winner count as one won duel. -/
def tally (l : List Report) : Nat × Nat := (l.countP (·.won == some true) + l.countP (·.won == none)/2,l.length)

/-- One dial for deck `i` against the whole field, for a deck that has the amount `now` already. The table `duels` holds its results, so only the other amounts are played. `most` gives the duels
against each other deck for an amount, so an amount that is far away can get fewer. All amounts have own seeds, and `Dial.counted` adds up their noise. Use `dials` to see each other deck alone. -/
def dialBeside (g : Design) (i : Nat) (now : Int) (amounts : List Int) (make : Entry → Int → Entry) (most : Int → Nat := fun _ => 300) : Dial :=
  .counted (amounts.zipIdx.map fun (a,k) => (a,if a = now then tally (g.duels.get.of_ i) else
    tally ((g.others i).zipIdx.flatMap fun (f,j) => versus g.rules (make (g.deck i) a) f (g.n (most a)) (g.seed+30000000+1000000*k+100000*j))))

/-- One dial for the mean of all decks, for a habit `now` that each player of the field has already. In the table `duels` one deck wins what another one loses, so this mean is exactly one half and
has no noise. For each other amount, one deck after the other gets it against the unchanged field. -/
def dialField (g : Design) (now : Int) (amounts : List Int) (make : Entry → Int → Entry) (most : Int → Nat := fun _ => 300) : Dial :=
  .apart (amounts.zipIdx.map fun (a,k) => if a = now then (a,1/2,0) else
    let (won,all) := tally (g.who.flatMap fun i => (g.others i).zipIdx.flatMap fun (f,j) => versus g.rules (make (g.deck i) a) f (g.n (most a)) (g.seed+40000000+1000000*k+100000*(i*g.decks.length+j)))
    let p : Rat := (won+1 : Nat)/((all+2 : Nat) : Rat)
    (a,(won : Rat)/(max all 1 : Nat),p*(1-p)/(max all 1 : Nat)))

/-! ## Skill and cards -/

/-- Starting decks of careful players against the other full decks of careful players. -/
def poor (g : Design) : List Rat := g.starts.get
/-- Starting decks of careful players against the other full decks of careless players. -/
def skilled (g : Design) : List Rat := each g.starters fun e i => against g.rules e ((g.others i).map g.careless) (g.n 300) g.seed
/-- The starting decks against each other. -/
def beginners (g : Design) : List Rat := let t := table g.rules g.starters (g.n 400) g.seed; t.all.map t.mean
/-- A careless player against a careful one with the same full deck. -/
def slips (g : Design) : List Rat := each g.decks fun e _ => rate (versus g.rules (g.careless e) e (g.n 600) g.seed)

/-! The same questions with a target. They stop as soon as the answer is clear, so they play far fewer duels than the lists of rates above. -/

/-- Each result of `poor` lies in the target. -/
def poorIn (g : Design) (b : Band) : Bool := (each g.starters fun e i => inBand b g.rules e (g.others i) (g.n 1000) g.seed).all id
/-- Each result of `skilled` lies in the target. -/
def skilledIn (g : Design) (b : Band) : Bool := (each g.starters fun e i => inBand b g.rules e ((g.others i).map g.careless) (g.n 300) g.seed).all id
/-- Each result of `beginners` lies in the target. -/
def beginnersIn (g : Design) (b : Band) : Bool := (each g.starters fun e i => inBand b g.rules e (g.starters.eraseIdx i) (g.n 400) g.seed).all id
/-- Each result of `slips` lies in the target. -/
def slipsIn (g : Design) (b : Band) : Bool := (each g.decks fun e _ => inBand b g.rules (g.careless e) [e] (g.n 600) g.seed).all id

end Design
end Gamelib.CardDuel
