import Gamelib.Simulation.CardDuel.Design
import Gamelib.Verification.Balance.Stored

/-! Questions with the answer yes or no about one duel, written as data. So `Lab.StoredTrials` can keep the answers of thousands of duels, and its mark covers the rules, the decks and the players.
A `Goal` names such a question for any design, with the target for the share of duels that say yes. The game keeps long trials, and a faulty version plays the same question in a few duels. -/

namespace Gamelib.CardDuel
open Lab

/-! ## What players do in their turns -/

/-- One duel, played again move by move. `turns` holds for each turn whether it began with two cards to play or more and left one of them unused. `mine` and `theirs` hold the cards that the first
and the second player played, used or built. -/
structure Lived where
  turns : List Bool := []
  mine : List Nat := []
  theirs : List Nat := []
  deriving Inhabited
/-- A `Move.swing`, such as a call of several units, stands under this number in the lists of cards. -/
def called : Nat := 1000000
/-- The card of a move, and `called` for a swing. -/
def Move.card? : Move → Option Nat
  | .play c .. | .cover c .. | .build c .. | .use _ _ c .. => some c
  | .swing _ => some called
  | _ => none
def live (r : Rules) (x y : Entry) (dice : Dice) : Lived := Id.run do
  let mut d := start r x.deck y.deck (x.style.keeps r) (y.style.keeps r) dice
  let mut out : Lived := {}
  let mut turn := 0
  let mut can : List Nat := []
  let mut did : List Nat := []
  for m in (playMoves r x y dice).2 do
    if d.window.isNone && !d.choosing && d.turn != turn then
      if turn != 0 then out := {out with turns := (2 ≤ can.length && can.any (!did.contains ·)) :: out.turns}
      turn := d.turn
      can := ((legal r d).filterMap fun | .play c .. | .cover c .. | .build c .. => some c | _ => none).eraseDups
      did := []
    if let some c := m.card? then
      did := c :: did
      if (d.window.getD d.active).place = 0 then out := {out with mine := c :: out.mine} else out := {out with theirs := c :: out.theirs}
    d := d.step r m
  return out

/-! ## Questions -/

/-- A question about one duel. `mine` is the entry that the question is about. -/
inductive Ask where
  /-- The entry wins. A duel without a winner counts for the player who began. -/
  | wins
  /-- The player with the first turn wins. Of the duels without a winner, every second one counts. -/
  | opens
  /-- The duel takes from `low` to `high` seconds, with these seconds for a move and for the thoughts of a turn. -/
  | lasts (low high move think : Nat)
  /-- Nobody waits longer than `most` seconds for one turn. -/
  | waits (most move think : Nat)
  /-- No turn is endless or has more than `most` moves. -/
  | calm (most : Nat)
  /-- The winner was behind by this many points in the second half, see `Report.comeback`. -/
  | comeback (margin : Int)
  /-- The winner was behind at the half. An even table at the half says no. -/
  | behind
  /-- The duel ends in or before this turn. -/
  | early (turn : Nat)
  /-- The loser made fewer than `moves` moves in the first `turns` own turns. -/
  | lost (turns moves : Nat)
  /-- The loser had a chance to answer in the duel. -/
  | heard
  /-- No player could answer in the turn of the other one. -/
  | silent
  /-- One turn by chance, of those with this many moves or more, gave the other player a chance to answer. A duel without such a turn says no. -/
  | open_ (moves : Nat)
  /-- One finished turn by chance began with two cards to play or more, and one of them stayed in the hand. -/
  | choice
  /-- The entry played, used or built one of these cards, or `called`. -/
  | plays (cards : List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- One item of the list by chance. The seed of the duel chooses it. -/
private def oneOf (l : List Bool) (seed : Nat) : Bool := l.getD (seed*2654435761/65536%(max 1 l.length)) false

/-- Duels for one question: each entry against each other entry, or against the decks of `field` if there are any. -/
structure Duels where
  ask : Ask := .wins
  rules : Rules
  entries : List Entry
  field : List Entry := []
  deriving Repr

/-- The answer of one duel. The seed gives the dice, the decks and the player who begins, so each entry begins every second duel. With one entry the wins are those of `wonAt`. -/
def Duels.play (q : Duels) (seed : Nat) : Bool :=
  let began := seed%2 = 0
  let n := max 1 q.entries.length
  let k := seed/2
  let e := q.entries.getD (k%n) default
  let foes := if q.field.isEmpty then q.entries.eraseIdx (k%n) else q.field
  let f := foes.getD (k/n%(max 1 foes.length)) default
  let dice := Dice.ofSeed seed
  let seen (ok : Report → Bool) : Bool :=
    ok <| if began then report (CardDuel.play q.rules e f dice) true e.deck.cards f.deck.cards else report (CardDuel.play q.rules f e dice) false e.deck.cards f.deck.cards
  let lived : Unit → Lived := fun _ => if began then live q.rules e f dice else live q.rules f e dice
  match q.ask with
  | .wins => seen fun x => x.won.getD began
  | .opens => seen fun x => (x.won.map (· == began)).getD (k%2 = 0)
  | .lasts low high move think => seen fun x => let s := x.seconds move think; low ≤ s && s ≤ high
  | .waits most move think => seen fun x => x.longest*move+think ≤ most
  | .calm most => seen fun x => !x.endless && x.longest ≤ most
  | .comeback margin => seen (·.comeback margin)
  | .behind => seen fun x => let c := Match.course x; c.won.any fun w => let lead := c.lead.getD (c.lead.length/2) 0; lead != 0 && decide (0 < lead) != w
  | .early turn => seen (·.by turn)
  | .lost turns moves => seen (·.nongame turns moves)
  | .heard => seen (·.heard true)
  | .silent => seen fun x => x.log.all (·.chances = 0)
  | .open_ moves => seen fun x => oneOf ((x.log.filter (moves ≤ ·.moves)).map (0 < ·.chances)) seed
  | .choice => oneOf (lived ()).turns seed
  | .plays cards => let l := lived (); (if began then l.mine else l.theirs).any cards.contains

/-- The yes of this many duels from the seed `first` on. Each worker has its own copy of the rules and decks. -/
def Duels.count (q : Duels) (games first : Nat) (tasks : Nat := 12) : Wins := ⟨(sweepWith games (fun _ => anew q) (fun q k => q.play (first+k)) tasks).countP id,games⟩

/-! ## Goals -/

/-- A question for any design, with the target for the share of duels that say yes. -/
structure Goal where
  /-- The claim in words. It also names the trials. -/
  name : String
  /-- The trials of a design, often one for each deck. -/
  rows : Design → List Duels
  low : Rat := 0
  high : Rat := 1
  /-- Duels for each trial of the game. Choose the number before the trial. -/
  games : Nat := 3000
  /-- Count all trials as one, and do not ask each of them. -/
  whole : Bool := false
  deriving Inhabited

namespace Goal

/-- The results that the target judges. -/
def sides (q : Goal) (l : List Wins) : List Wins := if q.whole then [⟨(l.map (·.won)).sum,(l.map (·.games)).sum⟩] else l
/-- Each result lies clearly in the target. A target that begins with zero or ends with one is open on this side. -/
def holds (q : Goal) (l : List Wins) : Bool := !l.isEmpty && (q.sides l).all fun w => w.games != 0 && (q.low ≤ 0 || w.above q.low) && (1 ≤ q.high || w.below q.high)
/-- One result lies clearly outside of the target. Ask this for a faulty version. That no result is clear would prove nothing. -/
def misses (q : Goal) (l : List Wins) : Bool := (q.sides l).any fun w => w.below q.low || w.above q.high

/-- The names, the setups and the numbers of duels of all trials of these goals. -/
def setups (l : List Goal) (g : Design) : List (String × Duels × Nat) := l.flatMap fun q => (q.rows g).zipIdx.map fun (d,k) => (s!"{q.name} {k}",d,q.games)
/-- The trials of this goal among the stored ones. -/
def kept (q : Goal) (t : StoredTrials Duels) : List Wins := (t.rows.filter fun r => r.name.startsWith (q.name++" ") && (r.name.drop (q.name.length+1)).all Char.isDigit).map (·.wins)
/-- Play this many duels now for each trial of a design. -/
def now (q : Goal) (g : Design) (games : Nat) (first : Nat := 1490000000) : List Wins := (q.rows g).zipIdx.map fun (d,k) => d.count games (first+1000000*k)
/-- The goal with only one of its trials. That is often enough for a faulty design. -/
def only (q : Goal) (k : Nat) : Goal := {q with rows := fun g => ((q.rows g).drop k).take 1}
/-- The name and `false` if a few duels of this faulty design show clearly that the goal is missed. -/
def spoiled (q : Goal) (g : Design) (games : Nat) : String × Bool := (q.name,!q.misses (q.now g games))

end Goal

namespace Design
variable (g : Design)

/-- One trial for each entry against the full decks, without the full deck of the same place. -/
def facing (l : List Entry) (ask : Ask := .wins) : List Duels := l.zipIdx.map fun (e,i) => {ask,rules := g.rules,entries := [e],field := g.others i}
/-- One trial in which all full decks meet each other. -/
def mingled (ask : Ask) : List Duels := [{ask,rules := g.rules,entries := g.decks}]
/-- One trial for each full deck: its player with another habit against the usual player. -/
def mirrors (f : Style → Style) : List Duels := g.decks.map fun e => {rules := g.rules,entries := [{e with style := f e.style}],field := [e]}
/-- One trial for each of these pairs of entries. -/
def duelsOf (l : List (Entry × Entry)) : List Duels := l.map fun (e,f) => {rules := g.rules,entries := [e],field := [f]}
/-- All pairs of full decks, each one once. -/
def pairsOf : List (Entry × Entry) := g.who.flatMap fun i => (g.who.drop (i+1)).map fun j => (g.deck i,g.deck j)

end Design

/-! ## The worth of cards in a long trial -/

/-- For each card of deck `i`, the duels in which it left the deck and the won ones among them. The seeds are those of `Duels.play`. -/
def Design.drawnWins (g : Design) (i games first : Nat) (tasks : Nat := 12) : List (Nat × Wins) :=
  let e := g.deck i
  let l := sweepWith games (fun _ => anew (g.rules,e,(g.others i).toArray)) (fun (r,e,field) k =>
    let seed := first+k
    let f := field.getD (seed/2%(max 1 field.size)) default
    if seed%2 = 0 then report (play r e f (.ofSeed seed)) true e.deck.cards f.deck.cards else report (play r f e (.ofSeed seed)) false e.deck.cards f.deck.cards) tasks
  let wins (l : List Report) : Wins := ⟨l.countP fun x => x.won.getD x.began,l.length⟩
  e.deck.cards.eraseDups.map fun c => (c,wins (l.filter (·.drawn.contains c)))

/-- The cards that are not clearly worth less than `most` more than the mean of the deck. The worth is the win rate in duels in which the card left the deck, as in `drawnWorth`. -/
def bombs (l : List (Nat × Wins)) (most : Rat) : List Nat := let mean := Lab.mean (l.map (·.2.rate)); l.filterMap fun (c,w) => if w.below (mean+most) then none else some c
/-- The cards that are clearly worth more than that. -/
def sureBombs (l : List (Nat × Wins)) (most : Rat) : List Nat := let mean := Lab.mean (l.map (·.2.rate)); l.filterMap fun (c,w) => if w.above (mean+most) then some c else none

/-- Stored results of `Design.drawnWins`, one for each deck. `heads` holds the hash of the same answer for the first `look` duels. -/
structure StoredWorth where
  first : Nat
  games : Nat
  look : Nat := 20
  rows : List (List (Nat × Wins))
  heads : List String
  /-- The mark of the rules, the decks and the players. -/
  mark : String

/-- The hash that a short replay must give again. -/
def Design.worthHead (g : Design) (i look first : Nat) : String := toString (hash (reprStr (g.drawnWins i look first)))
/-- Why the stored worth does not belong to this design. `now` is its present mark. -/
def StoredWorth.issues (t : StoredWorth) (g : Design) (now : String) : List String :=
  (if now == t.mark then [] else [s!"The design has the mark {now}, and the worth of the cards has {t.mark}. Play the trial again."]) ++
  (if t.look = 0 || t.rows.length != g.decks.length || t.heads.length != g.decks.length then ["A deck has no trial."] else []) ++
  g.who.filterMap fun i => let x := g.worthHead i t.look t.first; if t.heads[i]? == some x then none else some s!"Deck {i}: the first duels give {x}. Play the trial again."

end Gamelib.CardDuel
