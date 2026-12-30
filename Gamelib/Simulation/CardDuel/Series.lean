import Gamelib.Simulation.CardDuel.Field

/-! A match of more than one duel between the same two decks. Between the duels each player can change cards with a side deck, and the loser of a duel says who begins the next one. The rates come from
computer players, so compare versions of a deck with them. -/

namespace Gamelib.CardDuel
open Lab (Dice rate)

/-- Changes before a duel against the deck with this name. `begins` limits them to the duels that the player begins, or to the other ones. -/
structure Siding where
  versus : String
  out : List Nat
  into : List Nat
  begins : Option Bool := none
  deriving Repr, DecidableEq, Inhabited

/-- A deck for a match, with the cards beside it for the time between duels. `first`: after a lost duel the player wants to begin. -/
structure Kit where
  entry : Entry
  side : List Nat := []
  plans : List Siding := []
  first : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- The entry after a change. A card of the vault goes to the vault. -/
def Siding.use (x : Siding) (r : Rules) (e : Entry) : Entry :=
  let cards := x.out.foldl (·.erase ·) e.deck.cards
  let vault := x.out.foldl (fun l c => if e.deck.cards.contains c then l else l.erase c) e.deck.vault
  let (v,m) := x.into.partition fun c => (r.cards[c]?).any (·.vault)
  {e with deck := {e.deck with cards := m ++ cards,vault := v ++ vault}}

/-- The entry for a duel after the first one. The first plan that fits counts, and without a plan the deck stays. -/
def Kit.before (k : Kit) (r : Rules) (versus : String) (begins : Bool) : Entry :=
  ((k.plans.find? fun x => x.versus == versus && x.begins.all (· == begins)).map (·.use r k.entry)).getD k.entry

/-- Faults of a kit: a wrong side deck, too many copies in the deck and beside it together, and a plan that the cards do not allow. -/
def Kit.issues (k : Kit) (r : Rules) (size : Nat) (side : Nat := 15) (limits : List (Nat × Nat) := []) : List String :=
  let d := k.entry.deck
  let all := d.cards ++ d.vault ++ k.side
  d.issues r size limits ++ (if side < k.side.length then [s!"the side of '{d.name}' has {k.side.length} cards, and {side} are allowed"] else []) ++
  (k.side.eraseDups.filterMap fun c =>
    let most := (limits.lookup c).getD ((r.cards[c]?).elim 0 (·.copies))
    if most < all.count c then some s!"'{d.name}' has too many copies of '{r.nameOf c}' with its side" else none) ++
  k.plans.flatMap fun x =>
    let holds (l part : List Nat) : Bool := part.all fun c => part.count c ≤ l.count c
    let vaults (l : List Nat) : Nat := l.countP fun c => (r.cards[c]?).any (·.vault)
    (if holds (d.cards ++ d.vault) x.out then [] else [s!"a plan of '{d.name}' against '{x.versus}' takes out a card that the deck does not have"]) ++
    (if holds k.side x.into then [] else [s!"a plan of '{d.name}' against '{x.versus}' brings a card that the side does not have"]) ++
    if x.out.length = x.into.length && vaults x.out = vaults x.into then [] else [s!"a plan of '{d.name}' against '{x.versus}' changes the size of the deck"]

/-- One match, from the view of the first kit. `Lab.bestOf` says when it ends. The loser of a duel begins the next one, or the other player if the loser wants it. -/
def playSeries (r : Rules) (x y : Kit) (dice : Dice) (best : Nat := 3) (began : Bool := true) : Lab.Series Report :=
  Lab.bestOf best (dice := dice) (began := began) (next := fun won => if won then !y.first else x.first) fun k begins dice =>
    let (a,b) := if k = 0 then (x.entry,y.entry) else (x.before r y.entry.deck.name begins,y.before r x.entry.deck.name !begins)
    report (if begins then play r a b dice else play r b a dice) begins a.deck.cards b.deck.cards

/-- Many matches. Each seed serves for two matches, and each kit begins once. -/
def versusSeries (r : Rules) (x y : Kit) (runs : Nat) (best : Nat := 3) (first : Nat := 0) : List (Lab.Series Report) :=
  Lab.sweepWith runs (fun _ => anew (r,x,y)) fun (r,x,y) k => playSeries r x y (Dice.ofSeed (first+k/2)) best (k % 2 = 0)

/-- Search for a plan against another deck. Each card of the side, with all its copies there, tries the places of each card of `out` for `runs` duels, and stays if it beats the plan so far on the same
seeds. The answer holds the plan and what it gains in `check` duels on other seeds. -/
def Kit.plan (k : Kit) (r : Rules) (other : Entry) (out : List Nat) (runs : Nat) (first : Nat := 0) (check : Nat := 3*runs) : Siding × Rat := Id.run do
  let score (x : Siding) (runs first : Nat) : Rat := rate (versus r (x.use r k.entry) other runs first)
  let mut best : Siding := {versus := other.deck.name,out := [],into := []}
  let mut top := score best runs first
  let vault (c : Nat) : Bool := (r.cards[c]?).any (·.vault)
  for c in k.side.eraseDups do
    let n := k.side.count c
    let left := best.out.foldl (·.erase ·) (k.entry.deck.cards ++ k.entry.deck.vault)
    let mut now := (best,top)
    for o in out do
      if vault o != vault c then continue
      let n := min n (left.count o)
      if n = 0 then continue
      let x := {best with out := List.replicate n o ++ best.out,into := List.replicate n c ++ best.into}
      let s := score x runs first
      if now.2 < s then now := (x,s)
    (best,top) := now
  return (best,score best check (first+50000) - score {best with out := [],into := []} check (first+50000))

end Gamelib.CardDuel
