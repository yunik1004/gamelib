import Gamelib.Simulation.CardDuel.Sources

/-! Rules with `ranks`: a player attacks with several units at once, the attacked players block, and all units strike at the same time. This file finds the legal attackers and blocks and counts the damage. -/

namespace Gamelib.CardDuel

/-- Units that can join the attack, each with its possible targets: the opponent whom the player faces, and units of this opponent with `post`. A unit with `rush` cannot attack the player in the turn of its arrival. -/
def joiners (d : CardDuel) : List (Nat × Option Nat) :=
  let s := d.active
  let there := d.war.elim [] (·.attackers.map (·.1))
  let posts := ((d.seat (d.foe s)).field.filter fun b => b.words.post && !b.words.lurk && !b.words.shy).map fun b => some b.id
  (d.seat s).field.flatMap fun b =>
    let t := b.words
    if there.contains b.id || !(b.ready || t.swift || t.rush) || b.rested || t.still || t.post || b.force = 0 || b.pose != .attack then [] else
    ((if t.rush && !t.swift && b.since = d.turn then [] else [none]) ++ posts).map (b.id,·)

/-- This unit can block that one, whatever the other units do. -/
def fends (b a : Body) : Bool :=
  let t := b.words
  !b.rested && !t.meek && !t.post && !t.gear && b.up && 0 < b.health && !a.words.leap && (!a.words.high || t.high || t.tall)

/-- The opponent against whom an attacker goes. -/
def War.versus (w : War) (d : CardDuel) (id : Nat) : Side := (w.against.lookup id).getD (d.foe d.active)

/-- The next opponent who names blocks. Opponents of the active player follow in the order of turns. -/
def War.guard? (w : War) (d : CardDuel) : Option Side :=
  if d.more.isEmpty then some (d.foe d.active) else (d.foes d.active).find? fun t => !w.done.contains t && w.attackers.any fun x => w.versus d x.1 = t

/-- The attackers that go against a player. -/
private def War.rush (w : War) (d : CardDuel) (t : Side) : List Body :=
  w.attackers.filterMap fun (id,_) => (d.body? id).bind fun (s,b) => if d.acts s && w.versus d id = t then some b else none

/-- The next blocks that the attacked player can add, in a common turn also with units of a partner. If one unit alone blocks a unit with `dread`, a second one must follow. -/
def fences (d : CardDuel) (w : War) : List (Nat × Nat) := (w.guard? d).elim [] fun t =>
  let free := ((d.shields t).flatMap fun s => (d.seat s).field).filter fun b => !w.blocks.any (·.1 = b.id)
  let foes := w.rush d t
  let open_ := foes.filter fun a => a.words.dread && w.blocks.countP (·.2 = a.id) = 1
  (if open_.isEmpty then foes else open_).flatMap fun a =>
    let l := free.filter (fends · a)
    if a.words.dread && open_.isEmpty && !w.blocks.any (·.2 = a.id) && l.length < 2 then [] else l.map fun b => (b.id,a.id)

/-- Blocks without a unit that blocks a unit with `dread` alone. -/
def War.sound (w : War) (d : CardDuel) : List (Nat × Nat) := w.blocks.filter fun (_,a) => !(d.body? a).any (·.2.words.dread) || 1 < w.blocks.countP (·.2 = a)

/-- Simple blocks, which a computer player expects of the other one: win a fight, or trade a unit for one with at least as much force, or save the life of the player. -/
def simpleBlocks (d : CardDuel) (w : War) : List (Nat × Nat) := (w.guard? d).elim w.blocks fun t =>
  let own := (d.shields t).flatMap fun s => (d.seat s).field
  let foes := ((w.rush d t).filter (!·.words.dread)).mergeSort fun a b => b.force < a.force || (a.force == b.force && d.lot a.id ≤ d.lot b.id)
  let kills (x y : Body) : Bool := (0 < x.force && x.words.venom) || y.health ≤ x.force
  let good := foes.foldl (init := w.blocks) fun out a =>
    let l := (own.filter fun b => fends b a && !out.any (·.1 = b.id))
    let win := l.find? fun b => kills b a && !kills a b
    let trade := l.find? fun b => kills b a && b.force ≤ a.force
    let hold := l.find? fun b => !kills a b
    ((win.or trade).or hold).elim out fun b => out ++ [(b.id,a.id)]
  -- Units go to their end only if the attack takes the last life.
  foes.foldl (init := good) fun out a =>
    let through := ((foes.filter fun a => !out.any (·.2 = a.id)).map (·.force)).sum
    if through < (d.seat t).life || out.any (·.2 = a.id) then out else
    ((own.filter fun b => fends b a && !out.any (·.1 = b.id)).head?).elim out fun b => out ++ [(b.id,a.id)]

/-- Living blockers of an attacker in their order. -/
def War.wall (w : War) (d : CardDuel) (id : Nat) : List Body := (w.blocks.filter (·.2 = id)).filterMap fun (b,_) => (d.body? b).bind fun (s,b) => if !d.acts s then some b else none

/-- An attacker whose blockers still need an order. -/
def War.unsorted? (w : War) (d : CardDuel) : Option Nat := (w.attackers.map (·.1)).find? fun id => !w.sorted.contains id && 1 < (w.wall d id).length

/-- One blow: the unit that strikes, its player, the player and the unit that it hits, and the damage. -/
structure Blow where
  by_ : Body
  side : Side
  against : Side
  target : Option Nat
  size : Nat
  deriving Repr, DecidableEq, Inhabited

/-- All blows of one of the two times. An attacker gives each blocker what it needs, in their order, and the rest to the last one, or with `pierce` to its target. -/
def War.blows (w : War) (d : CardDuel) (keen : Bool) : List Blow :=
  let strikes (b : Body) : Bool := 0 < b.force && (b.words.double || b.words.keen == keen)
  w.attackers.flatMap fun (id,target) => match d.body? id with
    | none => []
    | some (s,a) =>
      if !d.acts s then [] else
      let far (n : Nat) : List Blow := if n = 0 || target.any (fun x => (d.body? x).isNone) then [] else [⟨a,s,w.versus d id,target,n⟩]
      let wall := w.wall d id
      let own := if !strikes a then [] else if !w.blocked.contains id then far a.force else
        let (out,left) := wall.foldl (init := (([] : List Blow),a.force)) fun (out,left) b =>
          let k := min left (if a.words.venom then 1 else b.health)
          (out ++ [⟨a,s,w.versus d id,some b.id,k⟩],left-k)
        if a.words.pierce then out ++ far left else
        match out.reverse with | [] => [] | x :: rest => (({x with size := x.size+left} : Blow) :: rest).reverse
      own.filter (0 < ·.size) ++ (wall.filter strikes).map fun b => ⟨b,w.versus d id,s,some id,b.force⟩

/-- All units of one of the two times strike at once. -/
def War.strike (r : Rules) (d : CardDuel) (w : War) (keen : Bool) : CardDuel :=
  (w.blows d keen).foldl (init := d) fun d x =>
    let b := x.by_
    let d := match x.target with
      | none =>
        let n := if b.words.light then x.size/2 else x.size
        let n := if d.barred r x.against .fights then 0 else d.halved r x.against n
        if n = 0 then d else (d.hit x.against n).note r .scores x.side b.card b.id n
      | some id => match d.body? id with
        | none => d
        | some (t,c) =>
          let e := d.touch id fun c => let y := wound r x.size b.words.venom c; if c.words.firm && 0 < c.health then {y with health := max 1 y.health} else y
          match e.body? id with
          | some (_,y) =>
            let e := if y.health < c.health then e.note r .hurt t c.card id (c.health-y.health) else e
            if y.health = 0 && 0 < c.health then (e.note r .slain t c.card id).note r .slays x.side b.card b.id else e
          | none => e
    if b.words.drain then d.heal r x.side x.size else d

end Gamelib.CardDuel
