import Gamelib.Simulation.Masquerade.Talk

/-! Play whole games with secret roles and explain them.

`Masquerade.issues` reads the data. The other checks play games with computer players: win shares, the information of each role, blind first votes, time without a seat, claims that are always safe and tables on
which one team has no more hope. They compare versions of a design and do not predict people, because real talk decides many real games. -/

namespace Gamelib.Masquerade
open Lab

/-- The skill of a player with this seat and this card. -/
abbrev Levels := Nat → Nat → Skill

variable (g : Masquerade)

/-! ## Mistakes in the data -/

private def repeats (l : List String) : List String := (l.filter fun x => 1 < l.count x).eraseDups

def issues : List Issue := Id.run do
  let c := g.cast
  let b := c.book
  let roles := c.roles.toList
  let names := roles.map (·.name)
  let mut out := []
  if roles.isEmpty then out := out ++ [.noRole]
  -- Tables of all pairs of roles stay small below this number.
  if 64 < roles.length then out := out ++ [.manyRoles]
  out := out ++ (repeats names).map .repeated
  for r in roles do
    if c.teams.size ≤ r.team then out := out ++ [.badTeam r.name]
    let words := r.sees.flatten ++ r.acts.flatMap (·.shows.flatten)
    out := out ++ (words.filter (!names.contains ·)).eraseDups.map (.unknown r.name)
  for n in g.sizes do
    let l := g.cards n
    if l.isEmpty then out := out ++ [.noSet n]
    else
      if l.length != n+g.middle then out := out ++ [.badSet n (n+g.middle) l.length]
      out := out ++ (l.filter (!names.contains ·)).eraseDups.map (.strange n)
      let teams := (l.filterMap c.find?).map fun i => (c.role i).team
      if teams.eraseDups.length = 1 then out := out ++ [.oneTeam n]
    out := out ++ (g.opening ++ g.round).flatMap (·.faults b n)
  if g.sizes.isEmpty then out := out ++ [.noSet 0]
  out := out ++ (names.filter fun r => !g.sizes.any fun n => (g.cards n).contains r).map .unused
  if !g.goals.any (·.ends) then out := out ++ [.noGoal]
  if g.limit = 0 || g.round.isEmpty then out := out ++ [.noRounds]
  return out.eraseDups

/-! ## One game -/

/-- Shuffle a list. -/
def shuffle (l : Array Nat) (dice : Dice) : Array Nat × Dice :=
  (List.range l.size).foldl (init := (l,dice)) fun (l,dice) k =>
    let i := l.size-1-k
    let (j,dice) := dice.roll (i+1)
    (l.swapIfInBounds i j,dice)

/-- The table after these cards are dealt in this order. -/
def seat (b : Book) (n : Nat) (cards : Array Nat) (skill : Levels) (dice : Dice) : State := Id.run do
  let card (i : Nat) := cards.getD i 0
  let mut s : State := {seats := n, start := cards, cards, thinks := cards, alive := Array.replicate n true, marks := Array.replicate n 0, shown := Array.replicate n none, work := Array.replicate n 0, idle := Array.replicate n 0, dice}
  let (lead,d) := dice.roll n
  -- The samples of the players have their own dice, so another size of a sample changes no roll of the game.
  let (own,d) := d.roll (2^53)
  let mut minds := #[]
  let mut think : Dice := .ofSeed own
  for i in [0:n] do
    let see := b.sees.getD (card i) #[]
    let (m,d) := b.mind (skill i (card i)) n cards (some (i,card i)) (fun j => see.getD (card j) 0) think
    think := d
    minds := minds.push m
  let (crowd,_) := b.mind Skill.regular n cards none (fun _ => 0) think
  s := {s with minds, crowd, lead, dice := d}
  return g.prepare b s

/-- Deal the cards of a table size by chance. Names that do not exist count as the first role, so run `issues` first. -/
def deal (b : Book) (n : Nat) (skill : Levels) (dice : Dice) : State :=
  let (cards,dice) := shuffle ((g.cards n).map fun r => (g.cast.find? r).getD 0).toArray dice
  g.seat b n cards skill dice

/-- The first goal that ends the game now. -/
def over (b : Book) (s : State) : Option Goal := g.goals.find? fun x => x.ends && x.holds b s

/-- Play one phase and count the time. -/
def _root_.Gamelib.Masquerade.Phase.play (p : Phase) (b : Book) (s : State) : State :=
  let after := p.run b s
  -- A phase can also count its own time, such as a walk that ends early.
  let t := p.seconds s+(after.clock-s.clock)
  {after with clock := s.clock+t, idle := if p.ghosts then after.idle else after.idle.mapIdx fun i k => if s.here i then k else k+t}

/-- Play phases until a goal ends the game. -/
def phases (b : Book) (l : List Phase) (s : State) : State := Turns.through (fun s => (g.over b s).isSome) (l.map (·.play b)) s

/-- The round after this one. The lead goes to the next living seat. -/
def round_ (b : Book) (s : State) : State :=
  let s := g.phases b g.round {s with day := s.day+1}
  if (g.over b s).isSome then s else
  let next := Turns.after? s.seats s.here s.lead
  {s with lead := next.getD s.lead, done := g.limit ≤ s.day}

/-- Play at most `n` more rounds, and list the table before each round and at the end. -/
def rounds (b : Book) (n : Nat) (s : State) : List State := Turns.trail (fun s => (g.over b s).isSome || s.done) (g.round_ b) n s

/-- The end of a game. `why` is the goal that ended it, or `none` if the limit of rounds came first. -/
structure Result where
  seats : Nat
  start : Array Nat
  cards : Array Nat
  won : Array Bool
  why : Option String
  days : Nat
  clock : Nat
  idle : Array Nat
  alive : Array Bool
  score : Array Nat
  /-- Thousandths of a bit from the role and from private results. -/
  known : Array Nat
  learned : Array Nat
  log : Array (Nat × Nat × Event)
  deriving Repr, Inhabited

def result (b : Book) (s : State) : Result :=
  let last := g.over b s
  let more := g.goals.filter fun x => !x.ends && last.isSome && x.holds b s
  {seats := s.seats, start := s.start, cards := s.cards, won := (Array.range s.seats).map fun i => (last.toList ++ more).any (·.wins b s i), why := last.map (·.name)
   days := s.day, clock := s.clock, idle := s.idle, alive := s.alive, score := s.score, known := s.minds.map (·.known), learned := s.minds.map (·.learned), log := s.log}

/-- Finish a game from any table. -/
def finish (b : Book) (s : State) : State := ((g.rounds b (g.limit+1) s).getLast?).getD s

def start_ (b : Book) (n : Nat) (skill : Levels) (dice : Dice) : State := g.phases b g.opening (g.deal b n skill dice)

def play (n : Nat) (skill : Levels) (dice : Dice) : Result := let b := g.cast.book; g.result b (g.finish b (g.start_ b n skill dice))

/-- Games of all seeds from `first` on. -/
def trial (n : Nat) (skill : Levels) (runs : Nat := 200) (first : Nat := 0) (tasks : Nat := 16) : List Result := sweep runs (fun k => g.play n skill (.ofSeed (first+k))) tasks

/-! ## Reports. Rates are exact fractions. -/

private def part (a b : Nat) : Rat := (a : Rat)/max 1 b

/-- The share of games in which a player of this team wins. Games without such a player do not count. -/
def teamRate (l : List Result) (t : Nat) : Rat :=
  let mine (r : Result) := (List.range r.seats).filter fun i => (g.cast.role (r.cards.getD i 0)).team == t
  let l := l.filter fun r => !(mine r).isEmpty
  part (l.countP fun r => (mine r).any fun i => r.won.getD i false) l.length

/-- The share of players with this first card who win. -/
def roleRate (l : List Result) (role : String) : Rat :=
  let k := (g.cast.find? role).getD g.cast.roles.size
  let rows := l.flatMap fun r => (List.range r.seats).filterMap fun i => if r.start.getD i 0 == k then some (r.won.getD i false) else none
  part (rows.countP id) rows.length

/-- How often each goal ended a game. The name is empty if no goal did. -/
def endings (_ : Masquerade) (l : List Result) : List (String × Nat) := let names := l.map fun r => r.why.getD ""; names.eraseDups.map fun w => (w,names.count w)

/-- The mean bits that a role gets from the start and from its private results. -/
def bits (l : List Result) (role : String) : Rat × Rat :=
  let k := (g.cast.find? role).getD g.cast.roles.size
  let rows := l.flatMap fun r => (List.range r.seats).filterMap fun i => if r.start.getD i 0 == k then some (r.known.getD i 0,r.learned.getD i 0) else none
  (part (rows.map (·.1)).sum (1000*rows.length),part (rows.map (·.2)).sum (1000*rows.length))

/-- Votes of honest players in the first vote of a game that are no better than chance: the chance of the chosen seat is at most `margin` thousandths above the mean of all seats. A player who passes also
knows nothing. Players who listen to nothing do not count. -/
def blind (l : List Result) (margin : Nat := 50) : Rat :=
  let b := g.cast.book
  let rows := l.flatMap fun r =>
    let votes := r.log.toList.filterMap fun (day,_,e) => match e with | .voted i x sure base => some (day,i,x,sure,base) | _ => none
    let first := (votes.head?.map (·.1)).getD 0
    votes.filterMap fun (day,i,x,sure,base) => if day == first && b.isHonest (r.start.getD i 0) && base != 0 then some (x.isNone || sure ≤ base+margin) else none
  part (rows.countP id) rows.length

/-- The first seat that a vote removes. -/
def Result.firstOut (r : Result) (cause : Cause := .vote) : Option Nat := r.log.toList.findSome? fun (_,_,e) => match e with | .left i c => if c == cause then some i else none | _ => none

/-- The share of first votes that remove a liar, and the share of a choice by chance. -/
def firstHit (l : List Result) : Rat × Rat :=
  let b := g.cast.book
  let bad (r : Result) (i : Nat) := !b.isHonest (r.cards.getD i 0)
  let rows := l.filterMap fun r => r.firstOut.map fun i => (bad r i,part ((List.range r.seats).countP (bad r)) r.seats)
  (part (rows.countP (·.1)) rows.length,(rows.map (·.2)).sum/max 1 rows.length)

/-- For each role, how often its players are the first ones to leave by a cause, compared with an equal chance for all seats. The number one is fair. -/
def firstLeavers (l : List Result) (cause : Cause) : List (String × Rat) :=
  let l := l.filterMap fun r => (r.firstOut cause).map (r,·)
  (List.range g.cast.roles.size).filterMap fun k =>
    let fair := (l.map fun (r,_) => part ((r.start.toList.take r.seats).count k) r.seats).sum
    if fair = 0 then none else some ((g.cast.role k).name,(l.countP fun (r,i) => r.start.getD i 0 == k)/fair)

/-- The mean part of the game that the first player to leave spends without a seat, and the greatest part of any player. -/
def away (_ : Masquerade) (l : List Result) : Rat × Rat :=
  let rows := l.map fun r => part (r.idle.foldl max 0) r.clock
  (rows.sum/max 1 rows.length,rows.foldl max 0)

def minutes (_ : Masquerade) (l : List Result) : Rat := part (l.map (·.clock)).sum (60*l.length)
def days (_ : Masquerade) (l : List Result) : Rat := part (l.map (·.days)).sum l.length

/-- What happens after a claim about the own role. `trusted` counts claims after which an outside observer trusts the speaker more than before, and `out` counts speakers whom the next vote removes. -/
structure Saying where
  role : String
  honest : Bool
  said : Nat := 0
  trusted : Nat := 0
  out : Nat := 0
  won : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def sayings (l : List Result) : List Saying := Id.run do
  let b := g.cast.book
  let mut rows : Array (Saying × Saying) := (Array.range b.cast.roles.size).map fun k => ({role := (b.cast.role k).name, honest := true},{role := (b.cast.role k).name, honest := false})
  for r in l do
    let log := r.log.toList
    for (day,_,e) in log do
      if let .said c _ before after := e then
        if let some k := c.role? then
          let honest := b.isHonest (r.start.getD c.by_ 0)
          let gone := log.any fun (d,_,e) => d == day && e == .left c.by_ .vote
          let add (x : Saying) := {x with said := x.said+1, trusted := x.trusted+(if before < after then 1 else 0), out := x.out+(if gone then 1 else 0), won := x.won+(if r.won.getD c.by_ false then 1 else 0)}
          rows := rows.modify k fun (x,y) => if honest then (add x,y) else (x,add y)
  return rows.toList.flatMap fun (x,y) => [x,y].filter (0 < ·.said)

/-- A problem of the claims about one role. -/
inductive Tell where
  /-- Only honest players say it, so it shows a team by itself. -/
  | proof (role : String)
  /-- No vote ever removed a liar who said it. -/
  | safe (role : String)
  /-- An outside observer never trusts the speaker more. -/
  | doubted (role : String)
  deriving Repr, DecidableEq, Inhabited

/-- Find these problems in the trials. Claims with less than `least` cases do not count. -/
def tells (l : List Result) (least : Nat := 20) : List Tell :=
  let rows := g.sayings l
  let sum (role : String) (honest : Bool) (f : Saying → Nat) := ((rows.filter fun x => x.role == role && x.honest == honest).map f).sum
  ((rows.map (·.role)).eraseDups).flatMap fun role =>
    let a := sum role true (·.said)
    let z := sum role false (·.said)
    (if least ≤ a && z = 0 then [.proof role] else []) ++ (if least ≤ z && sum role false (·.out) = 0 then [.safe role] else []) ++
    if least ≤ a+z && sum role true (·.trusted) + sum role false (·.trusted) = 0 then [.doubted role] else []

/-- Votes that ended in a tie without a rule. -/
def openTies (_ : Masquerade) (l : List Result) : Nat := (l.map fun r => r.log.countP fun (_,_,e) => match e with | .tied _ false => true | _ => false).sum

/-- Votes with a tie, as a share of all votes. -/
def ties (_ : Masquerade) (l : List Result) : Rat :=
  let day (r : Result) (p : Event → Bool) := ((r.log.toList.filter fun (_,_,e) => p e).map (·.1)).eraseDups.length
  part (l.map fun r => day r fun | .tied .. => true | _ => false).sum (l.map fun r => day r fun | .voted .. => true | _ => false).sum

/-! ## Changes of the cards -/

/-- The same game with another card for each card with this name. The seeds deal the same places. -/
def without (role plain : String) : Masquerade := {g with cards := fun n => (g.cards n).map fun r => if r == role then plain else r}

/-- The change of the win share of a team if a plain card replaces the role, and the number of seeds with another winner. -/
def worth (role plain : String) (team n : Nat) (skill : Levels) (runs : Nat := 200) (first : Nat := 0) : Rat × Nat :=
  let x := g.trial n skill runs first
  let y := (g.without role plain).trial n skill runs first
  (g.teamRate x team-g.teamRate y team,(x.zip y).countP fun (x,y) => x.why != y.why)

/-- Roles that change no result in all these games. `plain` gives the replacement of each role, and roles without one are not tested. -/
def idle (plain : String → Option String) (n : Nat) (skill : Levels) (runs : Nat := 100) : List String :=
  let x := (g.trial n skill runs).map fun r => (r.why,r.won)
  ((g.cards n).eraseDups).filter fun role => match plain role with
    | none => false
    | some p => ((g.without role p).trial n skill runs).map (fun r => (r.why,r.won)) == x

/-! ## Tables without hope -/

/-- A team that won none of the continuations of a table, although its game went on for `more` rounds. -/
structure Lost where
  seed : Nat
  day : Nat
  team : Nat
  more : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Continue each table before a round `tries` times, and list the first table of each game on which a team won nothing, if at least `least` more rounds follow. The game itself is one of these
continuations, and the others have other dice. A team with hope at a later table also had hope before, so the check goes from the last table back to the first. This is a sample: a team with a very
small chance can appear here. -/
def hopeless (n : Nat) (skill : Levels) (runs : Nat := 40) (tries : Nat := 20) (least : Nat := 2) (first : Nat := 0) (tasks : Nat := 16) : List Lost :=
  let won (r : Result) (t : Nat) : Bool := (List.range n).any fun i => (g.cast.role (r.cards.getD i 0)).team == t && r.won.getD i false
  (sweep runs (fun k => Id.run do
    -- Each game has its own book. Threads that share one wait for each other.
    let b := g.cast.book
    let tables := (g.rounds b (g.limit+1) (g.start_ b n skill (.ofSeed (first+k)))).toArray
    let last := g.result b (tables.back?.getD default)
    let mut lost := (List.range g.cast.teams.size).filter fun t => !won last t
    let mut out := []
    for back in [least:tables.size] do
      let i := tables.size-1-back
      let s := tables.getD i default
      lost := lost.filter fun t => (List.range n).any fun j => (g.cast.role (s.card j)).team == t
      for j in [1:tries] do
        if lost.isEmpty then break
        let r := g.result b (g.finish b {s with dice := .ofSeed (scramble (.ofNat ((first+k)*1009+j+77))).toNat})
        lost := lost.filter fun t => !won r t
      if lost.isEmpty then break
      out := lost.map fun t => ⟨first+k,i+1,t,back⟩
    return out) tasks).flatten

end Gamelib.Masquerade
