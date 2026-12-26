import Gamelib.Simulation.CardDuel.Play
import Gamelib.Verification.Balance.TurnFlow

/-! Check the tables of a duel before anybody plays: broken cards, a proved limit for the moves of one turn, and cards that can feed each other without an end. -/

namespace Gamelib.CardDuel

private def Effect.needsAim : Effect → Bool | .hurt _ | .destroy | .bounce | .call | .take | .bury | .deny => true | _ => false
private def Effect.usesAim : Effect → Bool | .grow .. => true | e => e.needsAim

/-- Faults of the tables: a missing card, an effect without a target, a target without an effect, a card that nobody can ever play, two texts for the play of one card and answers in rules without a chain. -/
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

open Resource in
/-- The moves of the player whose turn it is, as flows between resources. The numbers of a flow err to the safe side: it takes at least and gives at most what the engine does. Moves that attack, moves
that let own units fall and the answers of the other player are in the list. `cards` are all cards that the player can meet in this turn. The answer holds the number of resources, the pool at the
start of a turn with full zones, and the flows. -/
def Rules.flows (r : Rules) (cards : List Nat) : Nat × List (Nat × Nat) × Array TurnFlow := Id.run do
  let cards := (cards ++ cards.flatMap fun c => ((r.cards[c]?).elim [] (·.abilities)).flatMap fun a => a.does.filterMap fun | .make k _ | .give k _ => some k | _ => none).eraseDups
  let known := cards.filterMap fun n => (r.cards[n]?).map (n,·)
  -- Tokens for effects that start by themselves, and for vault cards.
  let waits := (known.flatMap fun (n,c) => c.abilities.zipIdx.filterMap fun (a,k) => match a.moment with | .play | .act | .answer _ => none | m => some (n,k,m)).zipIdx
  let vault := (known.filter (·.2.vault)).zipIdx.map fun ((n,_),i) => (n,iBase+waits.length+i)
  let size := iBase+waits.length+vault.length
  let token (ok : Nat → Moment → Bool) (count : Nat) : List (Nat × Nat) := waits.filterMap fun ((n,_,m),i) => if ok n m then some (iBase+i,count) else none
  let comes (n count : Nat) : List (Nat × Nat) := token (fun c m => m == .enter && c = n) count ++ token (fun _ m => m == .ally) (count*r.slots)
  -- Any unit that fits can fall.
  let falls (f : Filter) (count : Nat) : List (Nat × Nat) := token (fun c m => m == .leave && ({f with weak := none} : Filter).card r c) count ++ token (fun _ m => m == .fall) (count*r.slots)
  -- Only a swift unit can attack in the turn in which it arrives.
  let quick (n : Nat) : Bool := (r.cards[n]?).any (·.traits.swift)
  let lands (n : Nat) : List (Nat × Nat) := [(iField,1)] ++ (if quick n then [(iReady,1)] else []) ++ comes n 1
  let pays (l : List Pay) (from_ : Zone) (n : Nat) : List (Nat × Nat) × List (Nat × Nat) := l.foldl (init := ([],[])) fun (t,g) p => match p with
    | .mana k => ((iMana,k) :: t,g) | .life _ => (t,g)
    | .use .field k f => ((iField,k) :: t,(iGrave,k) :: falls f k ++ g)
    | .use .hand k _ => ((iHand,k) :: t,(iGrave,k) :: g)
    | .use .grave k _ => ((iGrave,k) :: t,g)
    | .use _ k _ => (t,(iGrave,k) :: g)
    | .self => match from_ with
      | .field => ((iField,1) :: t,(iGrave,1) :: falls {only := some n} 1 ++ g)
      | .hand => ((iHand,1) :: t,(iGrave,1) :: g)
      | .grave => ((iGrave,1) :: t,g)
      | _ => (t,g)
  -- Cost and gain of a text for each card that it can move.
  let texts (n : Nat) (a : Ability) (own : Bool := true) : List (String × List (Nat × Nat) × List (Nat × Nat)) :=
    let common : List (Nat × Nat) × List (Nat × Nat) := a.does.foldl (init := ([],[])) fun (t,g) e => match e with
      | .draw k => (t,if own then (iHand,k) :: g else g)
      | .give _ k => (t,if own then (iHand,k) :: g else g)
      | .mana k => (t,if own then (iMana,k) :: g else g)
      | .summons k => (t,if own then (iSummons,k) :: g else g)
      | .make c k => (t,if own then (iField,k) :: (if quick c then [(iReady,k)] else []) ++ comes c k ++ g else g)
      | .grow _ _ x => (t,if x.swift then (iReady,1) :: g else g)
      | .hurt _ | .destroy => (t,if (a.aim matches .unit .foe _) == own || (a.aim matches .any .foe) == own then g else (iGrave,1) :: falls {} 1 ++ g)
      | .hurtAll w _ | .destroyAll w => (t,if w == .both || (w == .own) == own then (iGrave,r.slots) :: falls {} r.slots ++ g else g)
      | .bounce => (t,(iHand,1) :: vault.map (fun x => (x.2,1)) ++ g)
      | .arrive => if !own then (t,g) else match a.source with
        | .hand => ((iHand,1) :: t,lands n ++ g) | .grave => ((iGrave,1) :: t,lands n ++ g)
        | .vault => ((vault.lookup n).elim t (fun i => (i,1) :: t),lands n ++ g) | _ => (t,g)
      | _ => (t,g)
    let moves := if own then a.does.filterMap fun | .call => some 0 | .take => some 1 | .bury => some 2 | _ => none else []
    match moves.head?,a.aim with
    | some m,.card z f => (known.filter fun (c,_) => f.card r c).map fun (c,x) =>
        let from_ := match z with | .hand => [(iHand,1)] | .grave => [(iGrave,1)] | .vault => (vault.lookup c).elim [] fun i => [(i,1)] | _ => []
        let to_ := match m with | 0 => lands c | 1 => [(iHand,1)] | _ => [(iGrave,1)]
        (" with " ++ x.name,from_ ++ common.1,to_ ++ common.2)
    | _,_ => [("",common.1,common.2)]
  let mut out : Array TurnFlow := #[]
  for (n,c) in known do
    let cost := if 0 < r.mana then [(iMana,c.cost)] else []
    let base_ := pays c.pays .hand n
    if c.kind != .trap && c.plain && !c.vault then
      let summon := if c.kind == .unit && 0 < r.summons then [(iSummons,1)] else []
      let after := if c.kind == .unit then lands n else (iGrave,1) :: token (fun _ m => m == .cast) r.slots
      let takes := (iHand,1) :: cost ++ summon ++ base_.1
      let plays := c.abilities.filter (·.moment == .play)
      if c.kind == .unit then out := out.push {name := c.name,takes,gives := after ++ base_.2}
      for a in plays do
        let p := pays a.pays .hand n
        for (what,t,g) in texts n a do
          out := out.push {name := c.name ++ what,takes := takes ++ p.1 ++ t,gives := after ++ base_.2 ++ p.2 ++ g,limit := if a.once then some 1 else none}
    if c.kind == .trap then out := out.push {name := c.name ++ " set",takes := [(iHand,1)]}
    for (a,k) in c.abilities.zipIdx do
      let p := pays a.pays a.source n
      let wait := match waits.find? (fun x => x.1.1 = n && x.1.2.1 = k) with | some (_,i) => [(iBase+i,1)] | none => []
      match a.moment with
      | .play => pure ()
      -- An own answer needs an answer of the other player before it.
      | .answer _ => for (what,t,g) in texts n a do
          out := out.push {name := c.name ++ " answers" ++ what,takes := p.1 ++ t,gives := (iGrave,1) :: p.2 ++ g,limit := some (if a.once then 1 else r.covers+r.full)}
      | _ => for (what,t,g) in texts n a do
          out := out.push {name := c.name ++ (if a.moment == .act then " used" else " waits") ++ what,takes := wait ++ p.1 ++ t,gives := p.2 ++ g,limit := if a.once then some 1 else none}
  out := out.push {name := "attack",takes := [(iReady,1)]}
  out := out.push {name := "attack and fall",takes := [(iReady,1),(iField,1)],gives := (iGrave,1) :: falls {} 1}
  -- Each answer of the other player uses one cover or one card of the hand. The worst answer removes all units.
  if r.chain then out := out.push {name := "answer",gives := (iGrave,r.slots) :: (iHand,1) :: vault.map (fun x => (x.2,1)) ++ falls {} r.slots,limit := some (r.covers+r.full)}
  let start := [(iMana,r.mana+r.early),(iHand,r.full+1),(iField,r.slots),(iReady,r.slots),(iSummons,r.summons)] ++ token (fun _ m => m == .dawn || m == .dusk) r.slots ++
    vault.map fun (n,i) => (i,(r.cards[n]?).elim 0 (·.copies))
  return (size,start,out)

/-- The most moves and waiting effects of one turn, for these cards and at most `grave` cards in the grave at its start. The proof of `TurnFlow.most_sound` covers each order of these flows. The answer is `none`
if the search finds no weights. -/
def Rules.turnLimit? (r : Rules) (cards : List Nat) (grave : Nat := 0) : Option Nat :=
  let (size,start,all) := r.flows cards
  TurnFlow.bound? size ((Resource.iGrave,grave) :: start) all

/-- A small set of moves that can feed each other. The list is empty if one turn has a limit. -/
def Rules.loops (r : Rules) (cards : List Nat) : List String := let (size,_,all) := r.flows cards; TurnFlow.suspects size all

end Gamelib.CardDuel
