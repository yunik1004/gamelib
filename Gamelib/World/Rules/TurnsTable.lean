import Gamelib.World.Rules.TurnsText

/-! A closed game inside the world: chess on the deck of a ship, a bet between two guilds, or a puzzle on a wall. The caller gives the game as a `Closed`. Its table is a thing with the fact
`game`, the name of the rules. The ties `seat` of the table name the players in their order.

The world holds the record of the game: the fact `moves` lists all moves, and the stat `seed` gives the dice. So everybody can read the game, a copy of the world holds all of it, and the position
in the memory of the rule is only a shortcut. An order with the name of the game as its verb and the move as its `what` plays a move. Its target is the table, and only somebody with a seat at two
tables must name it. The mark `asked` is 1 for everybody who shall choose.

The stake: the fact `stake` names a good and the stat `stake` its number. All players pay it at once into the table, or the game does not begin. The winners share it in equal parts. A rest and
the stake of a game without a winner stay with the table. For a draw, name all players as winners.

The order `undo` takes the last move back while the game goes on. The stat `undo` of the table allows it: 1 for the player who made this move, and 2 for everybody at the table. The dice fall in the
same way again, so a player can learn from a move that it takes back. -/

namespace Gamelib.World.Rules.Turns
open Text
open Lab (Dice)

/-- A game with its own rules and its own state. Players count from 0.
* `step` gives the new state and news as kind, text and amount. They become events of the player, so a match in a puzzle can strike an enemy by a reaction.
* `moves` lists what a computer player tries. It must use only what this player knows.
* `hide` deals everything again that a player does not know, the dice included. Computer players think about such states, so without it they know the secrets of the game. -/
structure Closed (S M : Type) where
  start : Nat → Dice → S
  asks : S → Nat → Bool
  read : String → Option M
  write : M → String
  legal : S → Nat → M → Bool
  step : S → Nat → M → S × List (String × String × Float)
  over? : S → Option (List Nat)
  moves : S → Nat → List M
  hide : S → Nat → Dice → S := fun s _ _ => s

/-- A table for a closed game. -/
def tableOf (game : String) (seats : List Id) (seed : Nat) (stake : Option (String × Nat) := none) (name : String := "table") : Thing where
  name
  kind := "table"
  facts := [("game",game)] ++ (stake.map fun (g,_) => ("stake",g)).toList
  stats := [("seed",seed.real)] ++ (stake.map fun (_,n) => ("stake",n.real)).toList
  ties := seats.zipIdx.map fun (i,k) => (i,"seat",k.real + 1)

/-- The positions that the rule remembers: the table, its record and the state. -/
abbrev Positions (S : Type) := Array (Id × String × S)

namespace Closed
variable {S M : Type} (g : Closed S M)

/-- The state after a record. `luck` tells after which move a player imagined the hidden parts, as number, seat and seed. -/
def replay (seats seed : Nat) (moves luck : String) : S := Id.run do
  let list := (moves.splitOn ";").filter (· != "")
  let l := (luck.splitOn ",").filterMap (·.toNat?)
  let hide (k : Nat) (s : S) : S := if l[0]? == some k && l.length == 3 then g.hide s (l.getD 1 0) (.ofSeed (l.getD 2 0)) else s
  let mut s := hide 0 (g.start seats (.ofSeed seed))
  for m in list, k in [0:list.length] do
    match m.splitOn ":" with
    | n :: rest => if let (some i,some x) := (n.toNat?,g.read (":".intercalate rest)) then s := (g.step s i x).1
    | [] => pure ()
    s := hide (k+1) s
  return s

private def record (t : Thing) : String := (t.fact? "moves").getD "" ++ "|" ++ (t.fact? "luck").getD ""
/-- The position on a table now. -/
def at_ (w : World) (kept : Positions S) (i : Id) : Option S := (w.thing? i).map fun t => match kept.find? fun (j,r,_) => j == i && r == record t with
  | some (_,_,s) => s
  | none => g.replay (seatsOf w i).size (t.base "seed").toUInt64.toNat ((t.fact? "moves").getD "") ((t.fact? "luck").getD "")

/-- The orders of somebody for all tables of this game. -/
def orders (name : String) (kept : Positions S) (w : World) (i : Id) : Array Order :=
  (w.heads ++ (w.all.filter fun (_,t) => !t.parts.isEmpty && (t.fact? "game").isSome).map (·.1)).flatMap fun k =>
    if ((w.thing? k).bind (·.fact? "game")) != some name || ((w.thing? k).bind (·.fact? "state")).getD "" == "over" then #[] else
    match (seatsOf w k).idxOf? i,g.at_ w kept k with
    | some n,some s => if g.asks s n then ((g.moves s n).map fun m => ({who := i,verb := name,target := some k,what := g.write m} : Order)).toArray else #[]
    | _,_ => #[]

end Closed

/-- All tables with the fact `game` equal to `name`. -/
def tables {S M : Type} (name : String) (g : Closed S M) : Rule (Positions S) := .keep s!"tables {name}" (fun _ => #[]) fun w kept => Id.run do
  let mut out : Array Change := #[]
  let mut new : Positions S := #[]
  for (k,t) in w.all do
    if t.fact? "game" != some name then continue
    let seats := seatsOf w k
    let stake := (t.stats.find? (·.1 == "stake")).elim 0 fun x => x.2.toUInt64.toNat
    let good := (t.fact? "stake").getD ""
    match t.fact? "state" with
    | some "over" => continue
    | none =>
      if stake == 0 || good == "" then out := out.push (.learn k "state" "play") else
        out := out ++ #[.learn k "state" "pay",.deal (seats.toList.map fun i => ⟨some i,some k,good,stake⟩)]
      continue
    | some "pay" =>
      if (w.events.any fun e => e.kind == "refused" && e.whom == some k) then out := out ++ #[.learn k "state" "over",.event {kind := "cannot",who := some k,what := s!"{name}>stake"}]
      else if t.count good < stake*seats.size then continue
      else out := out.push (.learn k "state" "play")
      continue
    | some _ =>
      let some start := g.at_ w kept k | continue
      let mut s := start
      let mut moves := (t.fact? "moves").getD ""
      for o in w.orders do
        if o.verb != "undo" || o.target.any (· != k) || !seats.contains o.who || moves == "" then continue
        let list := moves.splitOn ";"
        let may := w.stat k "undo"
        if 2 ≤ may || 1 ≤ may && ((list.getLastD "").splitOn ":").head? == (seats.idxOf? o.who).map toString then
          moves := ";".intercalate list.dropLast
          s := g.replay seats.size (t.base "seed").toUInt64.toNat moves ((t.fact? "luck").getD "")
          out := out.push (.event {kind := "undone",who := some o.who,whom := some k,what := name})
        else out := out.push (.event {kind := "cannot",who := some o.who,whom := some k,what := s!"{name}>undo"})
      for o in w.orders do
        if o.verb != name || o.target.any (· != k) then continue
        let some n := seats.idxOf? o.who | continue
        match g.read o.what with
        | some m =>
          if (g.over? s).isNone && g.asks s n && g.legal s n m && 0 < w.stat o.who "act" 1 then
            let (x,news) := g.step s n m
            s := x
            moves := (if moves == "" then "" else moves ++ ";") ++ s!"{n}:{o.what}"
            out := out.push (.event {kind := "used",who := some o.who,whom := some k,what := name})
            for (kind,what,amount) in news do out := out.push (.event {kind,who := some o.who,whom := some k,what,amount})
          else out := out.push (.event {kind := "cannot",who := some o.who,whom := some k,what := s!"{name}>move"})
        | none => out := out.push (.event {kind := "cannot",who := some o.who,whom := some k,what := s!"{name}>move"})
      if moves != (t.fact? "moves").getD "" then out := out.push (.learn k "moves" moves)
      new := new.push (k,moves ++ "|" ++ (t.fact? "luck").getD "",s)
      match g.over? s with
      | none => for i in seats, n in [0:seats.size] do if g.asks s n then out := out.push (.mark {who := i,stat := "asked",plus := 1})
      | some won =>
        let won := won.filterMap (seats[·]?)
        let share := if won.isEmpty then 0 else t.count good/won.length
        out := out ++ #[.learn k "state" "over",.learn k "winners" (idText won),.event {kind := "over",who := some k,what := name}]
        for i in won do out := out.push (.event {kind := "won",who := some i,whom := some k,what := name,amount := share.real})
        if 0 < share && good != "" then out := out.push (.deal (won.map fun i => ⟨some k,some i,good,share⟩))
  return (out,new)

end Gamelib.World.Rules.Turns
