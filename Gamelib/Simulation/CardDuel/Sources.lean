import Gamelib.Simulation.CardDuel.Zones

/-! Mana from cards on the table, in rules with `sources`, and the cards below a unit that give colors to its strikes. Both use one search: find cards that give the colors, and then enough of any kind. -/

namespace Gamelib.CardDuel

/-- Something that gives `much` mana of one of the colors. The number 0 stands for mana that already flows. -/
structure Well where
  id : Nat
  hues : List Nat
  much : Nat := 1
  deriving Repr, DecidableEq, Inhabited

/-- What is left of a well after one mana of a color flows on. -/
private def Well.spill (x : Well) (hue : Nat) : List Well := List.replicate (x.much-1) {id := 0,hues := [hue]}

/-- Find a well for each color of the list. The answer holds the wells that are left. -/
private def colored : List Nat → List Well → Option (List Well)
  | [],l => some l
  | c :: rest,l =>
    -- Equal wells count as one. Those with few colors come first.
    let fit := (l.filter (·.hues.contains c)).foldl (fun (out : List Well) x => if out.any fun y => y.hues == x.hues && y.much = x.much && (y.id = 0) = (x.id = 0) then out else out ++ [x]) []
    (fit.mergeSort fun x y => if (x.id = 0) = (y.id = 0) then x.hues.length ≤ y.hues.length else x.id = 0).findSome? fun x => colored rest (x.spill c ++ l.erase x)

/-- Take `n` mana of any color. `need` says how much the player wants to keep a color. -/
private def plain (need : Nat → Nat) : Nat → List Well → Option (List Well)
  | 0,l => some l
  | n+1,l =>
    -- Mana that flows comes first, then wells with few colors, then colors of which much is left.
    let rate (x : Well) : Nat := if x.id = 0 then 0 else 1 + 100000*x.hues.length + (x.hues.map fun c => 1000*need c / max 1 (l.countP (·.hues.contains c))).sum
    match (l.map fun x => (rate x,x)).foldl (init := (none : Option (Nat × Well))) fun best x => if best.any (·.1 ≤ x.1) then best else some x with
    | none => none
    | some (_,x) => plain need n (x.spill (x.hues.headD 0) ++ l.erase x)

/-- Take `n` mana, and of these so many of each color. The answer holds the wells that are left. The color 0 stands for any. -/
def draw? (l : List Well) (n : Nat) (hues : List (Nat × Nat)) (need : Nat → Nat := fun _ => 0) : Option (List Well) :=
  let pips := hues.flatMap fun (c,k) => if c = 0 then [] else List.replicate k c
  if (l.map (·.much)).sum < max n pips.length then none else (colored pips l).bind (plain need (n-pips.length))

/-- The cards of a player that can give mana now, and the mana that flows. -/
def Seat.wells (p : Seat) (r : Rules) : List Well :=
  let of_ (id card : Nat) : Option Well := (r.cards[card]?).bind fun c => if c.yields.isEmpty then none else some ⟨id,c.yields,c.gush⟩
  p.pool.map (⟨0,[·],1⟩) ++ List.replicate p.mana ⟨0,[],1⟩ ++ (p.covers.filterMap fun c => if c.up && !c.rested then of_ c.id c.card else none) ++
    p.field.filterMap fun b => if b.speaks && !b.rested && (b.ready || b.words.swift) then of_ b.id b.face else none

/-- Pay mana of these colors with cards on the table, or answer `none`. Cards that pay rest, and mana that is left over flows until the turn ends. -/
def payHues? (r : Rules) (d : CardDuel) (s : Side) (n : Nat) (hues : List (Nat × Nat)) : Option CardDuel :=
  let p := d.seat s
  let need (c : Nat) : Nat := (p.hand.map fun k => (r.cards[k]?).elim 0 fun x => (x.hues.lookup c).getD 0).sum
  (draw? (p.wells r) n hues need).map fun left =>
    let ids := left.map (·.id)
    let used := ((p.wells r).map (·.id)).filter fun k => k != 0 && !ids.contains k
    let flow := left.filter (·.id = 0)
    d.edit s fun p => {p with pool := flow.flatMap fun x => x.hues.take 1,mana := flow.countP (·.hues.isEmpty)
                              covers := p.covers.map fun c => if used.contains c.id then {c with rested := true} else c,field := p.field.map fun b => if used.contains b.id then {b with rested := true} else b}

/-- The player can pay for this card of the hand. -/
def affords (r : Rules) (d : CardDuel) (s : Side) (card : Nat) : Bool :=
  if r.sources then (d.payHues? r s (d.price r s card) ((r.cards[card]?).elim [] (·.hues))).isSome else !(0 < r.mana && (d.seat s).mana < d.price r s card)

/-- The cards below a unit that give colors. The number is the place among the cards below it, counted from 1. -/
def Body.wells (b : Body) (r : Rules) : List Well := b.below.zipIdx.filterMap fun ((_,n),i) => (r.cards[n]?).bind fun c => if c.yields.isEmpty then none else some ⟨i+1,c.yields,c.gush⟩

/-- The cards below a unit give at least so many of each color. -/
def Body.fueled (b : Body) (r : Rules) (l : List (Nat × Nat)) : Bool := l.isEmpty || (draw? (b.wells r) (l.map (·.2)).sum l).isSome

/-- What a strike of this unit needs after lasting effects. They change only the cards of any color. -/
def Body.asks (b : Body) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  if b.lent.fuel = 0 then l else
  let any := (((l.filter (·.1 = 0)).map (·.2)).sum + b.lent.fuel).toNat
  l.filter (·.1 != 0) ++ if any = 0 then [] else [(0,any)]

/-- What this unit pays for a retreat. -/
def Body.toll (b : Body) (r : Rules) : Nat := (((r.cards[b.card]?).elim 0 (·.retreat) : Nat) + b.lent.retreat).toNat

/-- Places of cards below a unit that stand for `n` and for these colors. No card of the answer is superfluous for the number. -/
def Body.burns? (b : Body) (r : Rules) (n : Nat) (hues : List (Nat × Nat)) : Option (List Nat) :=
  (draw? (b.wells r) n hues).map fun left => let ids := left.map (·.id); ((b.wells r).map (·.id)).filter (!ids.contains ·)

/-- These cards below a unit go to the grave. The places count from 1. -/
def unload (r : Rules) (d : CardDuel) (id : Nat) (places : List Nat) : CardDuel := (d.body? id).elim d fun (_,b) =>
  let (out,rest) := b.below.zipIdx.partition fun (_,i) => places.contains (i+1)
  (d.touch id ({· with below := rest.map (·.1)})).interBelow r (out.map (·.1))

end Gamelib.CardDuel
