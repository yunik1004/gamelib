import Gamelib.Simulation.CardDuel.Play
import Gamelib.Verification.Balance.TurnFlow

/-! Check the tables of a duel before anybody plays: broken cards, a proved limit for the moves of one turn, and cards that can feed each other without an end. -/

namespace Gamelib.CardDuel

private def Effect.needsAim : Effect → Bool | .hurt _ | .destroy | .bounce | .call | .take | .bury | .deny => true | _ => false
private def Effect.usesAim : Effect → Bool | .grow .. => true | e => e.needsAim

/-- Faults of the tables: a missing card, an effect without a target, a target without an effect, a card that nobody can ever play, two texts for the play of one card and answers in rules without a
chain. -/
def Rules.issues (r : Rules) : List String := Id.run do
  let mut out := #[]
  let n := r.cards.size
  for c in r.cards do
    let say (t : String) : String := s!"'{c.name}' {t}"
    if c.kind == .unit && c.health = 0 then out := out.push (say "has no health")
    if 1 < (c.at .play).length then out := out.push (say "has two texts for its play")
    if !r.chain && c.abilities.any (·.moment matches .answer _) then out := out.push (say "answers, but the rules have no chain")
    if c.kind == .trap && !c.abilities.any (fun a => a.source == .set && a.moment matches .answer _) then out := out.push (say "is a trap without an answer")
    if c.kind == .spell && (c.at .play).isEmpty then out := out.push (say "is a spell without a text")
    if 0 < r.mana && r.mana < c.cost then out := out.push (say "costs more than the most mana")
    if (c.vault || !c.plain) && !c.abilities.any (·.does.contains .arrive) && 0 < c.copies then out := out.push (say "can never come into play")
    if c.abilities.any fun a => a.source == .vault && !c.vault then out := out.push (say "acts from the vault, but it belongs to the deck")
    for a in c.abilities do
      if a.does.isEmpty then out := out.push (say "has an ability without an effect")
      if a.does.any (·.needsAim) && a.aim == .none then out := out.push (say "has an effect without a target")
      if a.aim != .none && !a.does.any (·.usesAim) then out := out.push (say "asks for a target without an effect for it")
      if (a.does.any fun | .call | .take | .bury => true | _ => false) && !(a.aim matches .card ..) then out := out.push (say "moves a card but does not name its zone")
      if a.aim == .event && !(a.moment matches .answer _) then out := out.push (say "looks for an event without an answer")
      if a.moment == .play && a.source != .hand then out := out.push (say "has a text for its play outside the hand")
      if (a.moment matches .answer _) && a.source == .set && c.kind != .trap then out := out.push (say "answers from a cover but is no trap")
      if a.does.any fun | .make k _ => !(r.cards[k]?).any (·.kind == .unit) | .give k _ => n ≤ k | _ => false then out := out.push (say "makes an unknown card")
      if !(match a.moment,a.source with | .play,_ | .act,_ | .answer _,_ => true | _,z => z == .field) then out := out.push (say "listens outside the field")
      -- Costs outside the hand, the field and the grave have no rule.
      if (a.pays ++ c.pays).any fun | .use .set _ _ | .use .vault _ _ => true | _ => false then out := out.push (say "has a cost in a wrong zone")
  if r.gift.any (n ≤ ·) then out := out.push "the gift is an unknown card"
  if !r.chain && r.cards.any (·.kind == .trap) then out := out.push "the rules have traps but no chain"
  let names := r.cards.toList.map (·.name)
  for x in names.eraseDups do if 1 < names.count x then out := out.push s!"the name '{x}' is repeated"
  return out.toList.eraseDups

/-! ## Moves of one turn as flows of resources -/

namespace Resource
/-- Numbers of the common resources. Each ability that starts by itself has one more resource, which counts how often it waits. Each vault card has one too. -/
def iMana := 0
def iHand := 1
def iField := 2
def iGrave := 3
def iReady := 4
def iSummons := 5
def iBase := 6
end Resource

/-- Amounts of resources, as `TurnFlow` reads them. -/
private abbrev Amounts := List (Nat × Nat)

/-- The cards that count for the flows of one turn, with the resources that belong to them. -/
private structure Ledger where
  rules : Rules
  known : List (Nat × Card)
  /-- The card, the ability and the moment of each effect that starts by itself, with a position that gives its resource. -/
  waits : List ((Nat × Nat × Moment) × Nat)
  /-- The resource of each vault card. -/
  vault : List (Nat × Nat)

/-- The given cards and the cards that their effects make. -/
private def Ledger.of (r : Rules) (cards : List Nat) : Ledger :=
  let made (c : Nat) : List Nat := ((r.cards[c]?).elim [] (·.abilities)).flatMap fun a => a.does.filterMap fun | .make k _ | .give k _ => some k | _ => none
  let known := (cards ++ cards.flatMap made).eraseDups.filterMap fun n => (r.cards[n]?).map (n,·)
  let waits := (known.flatMap fun (n,c) => c.abilities.zipIdx.filterMap fun (a,k) => match a.moment with | .play | .act | .answer _ => none | m => some (n,k,m)).zipIdx
  {rules := r,known,waits,vault := (known.filter (·.2.vault)).zipIdx.map fun ((n,_),i) => (n,Resource.iBase+waits.length+i)}

namespace Ledger
open Resource
variable (l : Ledger)

private def size : Nat := iBase+l.waits.length+l.vault.length
/-- Each effect whose card and moment fit waits `count` times. -/
private def token (ok : Nat → Moment → Bool) (count : Nat) : Amounts := l.waits.filterMap fun ((n,_,m),i) => if ok n m then some (iBase+i,count) else none
/-- What the arrival of a card starts. -/
private def comes (n count : Nat) : Amounts := l.token (fun c m => m == .enter && c = n) count ++ l.token (fun _ m => m == .ally) (count*l.rules.slots)
/-- What the fall of units starts. Any unit that fits can fall. -/
private def falls (f : Filter) (count : Nat) : Amounts :=
  l.token (fun c m => m == .leave && ({f with weak := none} : Filter).card l.rules c) count ++ l.token (fun _ m => m == .fall) (count*l.rules.slots)
/-- Only a swift unit can attack in the turn in which it arrives. -/
private def quick (n : Nat) : Bool := (l.rules.cards[n]?).any (·.traits.swift)
private def lands (n : Nat) : Amounts := [(iField,1)] ++ (if l.quick n then [(iReady,1)] else []) ++ l.comes n 1

/-- What the costs of card `n` take and give. -/
private def pays (costs : List Pay) (from_ : Zone) (n : Nat) : Amounts × Amounts := costs.foldl (init := ([],[])) fun (t,g) p => match p with
  | .mana k => ((iMana,k) :: t,g) | .life _ => (t,g)
  | .use .field k f => ((iField,k) :: t,(iGrave,k) :: l.falls f k ++ g)
  | .use .hand k _ => ((iHand,k) :: t,(iGrave,k) :: g)
  | .use .grave k _ => ((iGrave,k) :: t,g)
  | .use _ k _ => (t,(iGrave,k) :: g)
  | .self => match from_ with
    | .field => ((iField,1) :: t,(iGrave,1) :: l.falls {only := some n} 1 ++ g)
    | .hand => ((iHand,1) :: t,(iGrave,1) :: g)
    | .grave => ((iGrave,1) :: t,g)
    | _ => (t,g)

/-- What the effects of an ability of the player take and give, without the card that `call`, `take` or `bury` moves. -/
private def effects (n : Nat) (a : Ability) : Amounts × Amounts := a.does.foldl (init := ([],[])) fun (t,g) e => match e with
  | .draw k | .give _ k => (t,(iHand,k) :: g)
  | .mana k => (t,(iMana,k) :: g)
  | .summons k => (t,(iSummons,k) :: g)
  | .make c k => (t,(iField,k) :: (if l.quick c then [(iReady,k)] else []) ++ l.comes c k ++ g)
  | .grow _ _ x => (t,if x.swift then (iReady,1) :: g else g)
  | .hurt _ | .destroy => (t,if (a.aim matches .unit .foe _) || (a.aim matches .any .foe) then g else (iGrave,1) :: l.falls {} 1 ++ g)
  | .hurtAll w _ | .destroyAll w => (t,if w == .foe then g else (iGrave,l.rules.slots) :: l.falls {} l.rules.slots ++ g)
  | .bounce => (t,(iHand,1) :: l.vault.map (fun x => (x.2,1)) ++ g)
  | .arrive => match a.source with
    | .hand => ((iHand,1) :: t,l.lands n ++ g) | .grave => ((iGrave,1) :: t,l.lands n ++ g)
    | .vault => ((l.vault.lookup n).elim t (fun i => (i,1) :: t),l.lands n ++ g) | _ => (t,g)
  | _ => (t,g)

/-- What an ability takes and gives, once for each card that it can move, with the name of this card. -/
private def texts (n : Nat) (a : Ability) : List (String × Amounts × Amounts) :=
  let common := l.effects n a
  let moves := a.does.filterMap fun | .call => some 0 | .take => some 1 | .bury => some 2 | _ => none
  match moves.head?,a.aim with
  | some m,.card z f => (l.known.filter fun (c,_) => f.card l.rules c).map fun (c,x) =>
      let from_ := match z with | .hand => [(iHand,1)] | .grave => [(iGrave,1)] | .vault => (l.vault.lookup c).elim [] fun i => [(i,1)] | _ => []
      let to_ := match m with | 0 => l.lands c | 1 => [(iHand,1)] | _ => [(iGrave,1)]
      (" with " ++ x.name,from_ ++ common.1,to_ ++ common.2)
  | _,_ => [("",common.1,common.2)]

/-- The plays of a card from the hand. -/
private def fromHand (n : Nat) (c : Card) : List TurnFlow :=
  if c.kind == .trap then [{name := c.name ++ " set",takes := [(iHand,1)]}] else
  if !c.plain || c.vault then [] else
  let r := l.rules
  let base_ := l.pays c.pays .hand n
  let summon := if c.kind == .unit && 0 < r.summons then [(iSummons,1)] else []
  let after := if c.kind == .unit then l.lands n else (iGrave,1) :: l.token (fun _ m => m == .cast) r.slots
  let takes := (iHand,1) :: (if 0 < r.mana then [(iMana,c.cost)] else []) ++ summon ++ base_.1
  (if c.kind == .unit then [{name := c.name,takes,gives := after ++ base_.2}] else []) ++
  (c.abilities.filter (·.moment == .play)).flatMap fun a =>
    let p := l.pays a.pays .hand n
    (l.texts n a).map fun (what,t,g) => {name := c.name ++ what,takes := takes ++ p.1 ++ t,gives := after ++ base_.2 ++ p.2 ++ g,limit := if a.once then some 1 else none}

/-- The other uses of a card: abilities that the player uses, that answer or that start by themselves. -/
private def abilities (n : Nat) (c : Card) : List TurnFlow :=
  c.abilities.zipIdx.flatMap fun (a,k) =>
    let p := l.pays a.pays a.source n
    let wait := match l.waits.find? (fun x => x.1.1 = n && x.1.2.1 = k) with | some (_,i) => [(iBase+i,1)] | none => []
    match a.moment with
    | .play => []
    -- An own answer needs an answer of the other player before it.
    | .answer _ => (l.texts n a).map fun (what,t,g) =>
        {name := c.name ++ " answers" ++ what,takes := p.1 ++ t,gives := (iGrave,1) :: p.2 ++ g,limit := some (if a.once then 1 else l.rules.covers+l.rules.full)}
    | _ => (l.texts n a).map fun (what,t,g) =>
        {name := c.name ++ (if a.moment == .act then " used" else " waits") ++ what,takes := wait ++ p.1 ++ t,gives := p.2 ++ g,limit := if a.once then some 1 else none}

/-- Attacks, and the answers of the other player. Each answer uses one cover or one card of the hand. The worst answer removes all units. -/
private def fights : List TurnFlow :=
  let r := l.rules
  [{name := "attack",takes := [(iReady,1)]},{name := "attack and fall",takes := [(iReady,1),(iField,1)],gives := (iGrave,1) :: l.falls {} 1}] ++
  if r.chain then [{name := "answer",gives := (iGrave,r.slots) :: (iHand,1) :: l.vault.map (fun x => (x.2,1)) ++ l.falls {} r.slots,limit := some (r.covers+r.full)}] else []
end Ledger

open Resource in
/-- The moves of the player whose turn it is, as flows between resources. The numbers of a flow err to the safe side: it takes at least and gives at most what the engine does. Moves that attack, moves
that let own units fall and the answers of the other player are in the list. `cards` are all cards that the player can meet in this turn. The answer holds the number of resources, the pool at the
start of a turn with full zones, and the flows. -/
def Rules.flows (r : Rules) (cards : List Nat) : Nat × List (Nat × Nat) × Array TurnFlow :=
  let l := Ledger.of r cards
  let start := [(iMana,r.mana+r.early),(iHand,r.full+1),(iField,r.slots),(iReady,r.slots),(iSummons,r.summons)] ++ l.token (fun _ m => m == .dawn || m == .dusk) r.slots ++
    l.vault.map fun (n,i) => (i,(r.cards[n]?).elim 0 (·.copies))
  (l.size,start,((l.known.flatMap fun (n,c) => l.fromHand n c ++ l.abilities n c) ++ l.fights).toArray)

/-- The most moves and waiting effects of one turn, for these cards and at most `grave` cards in the grave at its start. The proof of `TurnFlow.most_sound` covers each order of these flows. The
answer is `none` if the search finds no weights. -/
def Rules.turnLimit? (r : Rules) (cards : List Nat) (grave : Nat := 0) : Option Nat :=
  let (size,start,all) := r.flows cards
  TurnFlow.bound? size ((Resource.iGrave,grave) :: start) all

/-- A small set of moves that can feed each other. The list is empty if one turn has a limit. -/
def Rules.loops (r : Rules) (cards : List Nat) : List String := let (size,_,all) := r.flows cards; TurnFlow.suspects size all

end Gamelib.CardDuel
