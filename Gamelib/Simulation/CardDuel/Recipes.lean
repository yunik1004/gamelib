import Gamelib.Simulation.CardDuel.Acts

/-! Bring a card into play with other cards. A `Recipe` names the parts, what they add up to, and where they go. The same few fields describe a fusion of named cards, levels that add up, equal levels
that lie below the new unit, a number of units that points to other places, and a rite from the hand. -/

namespace Gamelib.CardDuel

/-- The cards that can be this part. A unit on the field has its number on the field, and another card has the number of the card. -/
def Part.stock (x : Part) (r : Rules) (d : CardDuel) (s : Side) (zones : List Zone) (whose : Whose := .own) : List (Zone × Nat) :=
  let p := d.seat s
  (if x.zones.isEmpty then zones else x.zones).flatMap fun
    | .field => ((if x.whose == .own then whose else x.whose).sides d s).flatMap fun t => ((d.seat t).field.filter fun b => b.up && !b.words.whole && x.filter.body r b).map (Zone.field,·.id)
    | z => ((p.pile z).filter (x.filter.card r)).map (z,·)

/-- A fact of a part. -/
private def partFact (r : Rules) (d : CardDuel) (key : Nat) : Zone × Nat → Option Int
  | (.field,id) => (d.body? id).bind (·.2.fact? r key)
  | (_,n) => (r.cards[n]?).bind (·.fact? key)

/-- The sums that these parts can have. -/
def Tally.sums (t : Tally) (r : Rules) (d : CardDuel) (parts : List (Zone × Nat)) : List Int := match t with
  | .count => [parts.length]
  | .sum key => match parts.mapM (partFact r d key) with | some l => [l.sum] | none => []
  | .either key => parts.foldl (fun l x => (l.map (· + 1) ++ match partFact r d key x with | some n => l.map (· + n) | none => []).eraseDups) [0]

/-- All sets of cards that this recipe accepts now, each in one order. `card` is the card that it brings, and it cannot be a part of itself. -/
def Recipe.sets (x : Recipe) (r : Rules) (d : CardDuel) (s : Side) (card : Nat) (zones : List Zone := [.field]) (whose : Whose := .own) : List (List (Zone × Nat)) :=
  let rank (a b : Zone × Nat) : Bool := a.1.ctorIdx < b.1.ctorIdx || (a.1 == b.1 && a.2 ≤ b.2)
  let sets := x.parts.foldl (init := [[]]) fun (sets : List (List (Zone × Nat))) part =>
    let all := (part.stock r d s zones whose).erase (x.source,card)
    if all.length < part.least then [] else
    sets.flatMap fun used =>
      let left := used.foldl (·.erase ·) all
      (List.range (min part.most left.length + 1 - part.least)).flatMap fun k => (combos (part.least+k) left).map (used ++ ·)
  ((sets.map (·.mergeSort rank)).eraseDups).filter fun l =>
    (x.tally.sums r d l).any (fun n => x.least ≤ n && n ≤ x.most) &&
    (let cards := l.map fun (x : Zone × Nat) => let (z,n) := x; if z == Zone.field then (d.body? n).elim 0 (·.2.card) else n;
      (!x.apart || cards.eraseDups.length = cards.length) && cards.all fun n => (r.cards[n]?).all fun c => c.joins.all (·.card r card)) &&
    x.rule.all (fun k => (r.customs[k]?).any (·.fits d s l)) &&
    x.same.all fun key => match l.map (partFact r d key) with | [] => true | none :: _ => false | y :: l => l.all (· == y)

/-- The state without the parts on the field, to see which places they leave. -/
private def without (d : CardDuel) (s : Side) (parts : List (Zone × Nat)) : CardDuel :=
  d.edit s fun p => {p with field := p.field.filter fun b => !parts.contains (.field,b.id)}

/-- All ways of a player to build now with a recipe of this key. -/
def builds (r : Rules) (d : CardDuel) (s : Side) (key : Nat := 0) (zones : List Zone := [.field]) (whose : Whose := .own) : List Move :=
  let p := d.seat s
  let of_ (z : Zone) : List Move := ((p.pile z).filter fun n => (r.cards[n]?).any fun c => !c.recipes.isEmpty).eraseDups.flatMap fun n =>
    match r.cards[n]? with
    | none => []
    | some c => c.recipes.zipIdx.flatMap fun (x,k) =>
      if x.source != z || d.shut r s n false || x.key != key || (x.once && p.spent.contains (n,k)) || !x.needs.all (·.met r d s) then [] else
      ((x.sets r d s n zones whose).filter fun l => let d := without d s l; !(d.free r s (z == .vault) c.gated).isEmpty && !d.crowded r s n).map (Move.build n k ·)
  let all := [Zone.vault,.hand,.grave,.exile].flatMap of_
  if all.isEmpty || d.barred r s .arrive then [] else all

/-- Bring a card into play. The parts go to their place first. With `both` in the rules, other players can still stop the arrival. -/
def construct (r : Rules) (d : CardDuel) (s : Side) (card recipe : Nat) (parts : List (Zone × Nat)) : CardDuel :=
  let c := r.cards.getD card default
  match c.recipes[recipe]? with
  | none => d
  | some x =>
    let ids := parts.filterMap fun (z,n) => if z == .field then some n else none
    let own := ids.map fun id => match d.body? id with | some (t,b) => (d.owner t b,b.card) | none => (s,0)
    let rest := parts.filter (·.1 != .field)
    -- The arrival comes after the steps before it.
    let d := rest.foldl (fun d (z,n) => (d.pick? s z n).getD d) {d with tick := d.tick+1}
    let d := if rest.any (·.1 == .deck) then d.edit s Seat.stir else d
    let cards := rest.map (·.2)
    -- The cards below the parts go along, or go to the grave.
    let deep : List (Side × Nat) := if x.heap && x.fate == Fate.below then ids.flatMap fun id => (d.body? id).elim [] (·.2.below) else []
    let d := if deep.isEmpty then d else ids.foldl (fun d id => d.touch id ({· with below := []})) d
    let d := ids.foldl (fun d id => (d.body? id).elim d fun (t,b) => d.note r .melted t b.card id) d
    let lift (d : CardDuel) : CardDuel := ids.foldl (fun d id => (d.lift? r id).elim d (·.2.2)) d
    let each (d : CardDuel) (f : CardDuel → Side → Nat → CardDuel) : CardDuel := cards.foldl (fun d n => f d s n) (own.foldl (fun d (t,n) => f d t n) d)
    let d : CardDuel := match x.fate with
      | .grave => (d.remove r ids).inter r s cards
      | .below => lift d
      | .exile => each (lift d) fun d t n => d.expel r t [n]
      | .deck => each (lift d) fun d t n => if (r.cards[n]?).any (·.vault) then (d.edit t fun p => {p with vault := n :: p.vault}).note r .stored t n else d.edit t fun p => {p with deck := n :: p.deck}.stir
    match d.pick? s x.source card with
    | none => d
    | some d =>
      let vault := x.source == Zone.vault
      let d := d.edit s fun p => {p with spent := (card,recipe) :: p.spent}
      match d.free r s vault c.gated with
      | [] => d.inter r s [card]
      | place :: _ =>
        let below := if x.fate == Fate.below then own ++ cards.map (s,·) ++ deep else []
        {d with fresh := d.fresh+1,attempt := some {side := s,body := {c.body d.fresh card with place,below,parts := own.map (·.2) ++ cards},built := true,asked := !r.both}}

/-- The unit that was about to arrive takes its place, or goes to the grave if an answer stopped it. -/
def arrive (r : Rules) (d : CardDuel) (x : Attempt) : CardDuel :=
  let d := {d with attempt := none,tick := d.tick+1}
  match r.cards[x.body.card]? with
  | none => d
  | some c =>
    if x.denied then (d.inter r x.side [x.body.card] true).interBelow r x.body.below else
    let d := if x.built then {d with placing := if r.lays then d.placing ++ [({side := x.side,id := x.body.id,vault := c.vault} : Placing)] else d.placing}.edit x.side fun p => {p with proper := x.body.card :: p.proper,brought := x.body.card :: p.brought}
      else if r.spots.isEmpty then d else {d with placing := d.placing ++ [{side := x.side,id := x.body.id,poses := [x.body.pose]}]}
    let d := x.text.elim d fun l => (d.echo r x.side x.body.card .play).repeat (·.later l) d
    let d := d.enterBody r x.side c x.body
    if x.built then (d.note r .built x.side x.body.card x.body.id).note r .brought x.side x.body.card x.body.id else d

end Gamelib.CardDuel
