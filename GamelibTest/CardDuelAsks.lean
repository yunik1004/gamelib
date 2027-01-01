import Gamelib.Simulation.CardDuel.Asks

/-! Questions about one duel as data, goals with a target for the share of duels, and stored trials of duels and of the worth of cards. -/
namespace GamelibTest.CardDuelAsks
open Gamelib Gamelib.CardDuel Lab

def cards : Array Card := #[
  {name := "Pawn",kind := .unit,cost := 1,attack := 1,health := 2},{name := "Knight",kind := .unit,cost := 2,attack := 2,health := 3},
  {name := "Ogre",kind := .unit,cost := 4,attack := 4,health := 5},{name := "Bolt",kind := .spell,cost := 1,abilities := [Ability.onPlay [.hurt 3] .any]},
  {name := "Titan",kind := .unit,cost := 1,attack := 9,health := 9},{name := "Dust",kind := .unit,cost := 6,attack := 0,health := 1}]
def r : Rules := {cards,life := 20,hand := 3,second := 4,firstDraw := true}
def entry (name : String) (l : List (Nat × Nat)) : Entry := ⟨{name,cards := l.flatMap fun (c,n) => List.replicate n c},{}⟩
def fair : Entry := entry "fair" [(0,3),(1,3),(2,3),(3,3)]
def weak : Entry := entry "weak" [(0,3),(1,3),(5,3),(3,3)]
def strong : Entry := entry "strong" [(0,3),(1,3),(4,3),(3,3)]
def g : Design := .of r [fair,fair] [weak,weak] #[] (seed := 100) (runs := 60)

/-! One duel -/
/-- Good cards against a list with dust. -/
def q (ask : Ask) : Duels := {ask,rules := r,entries := [fair],field := [weak]}
-- A question about the win gives the same answer as `wonAt`, and the player who began wins if the entry wins the even seeds and loses the odd ones.
#guard (List.range 40).all fun k => (q .wins).play k == wonAt r fair [weak] k && (q .opens).play k == ((q .wins).play k == (k%2 = 0))
-- A duel without a winner counts for the player who began, and every second one counts for the first player.
#guard let u := {q .wins with rules := {r with turns := 1}}; (List.range 8).map u.play == [true,false,true,false,true,false,true,false] &&
  (List.range 8).map ({u with ask := .opens}).play == [true,true,false,false,true,true,false,false]
-- The questions read the same duel as the report.
def seen (k : Nat) : Report := if k%2 = 0 then report (play r fair weak (.ofSeed k)) true else report (play r weak fair (.ofSeed k)) false
#guard (List.range 20).all fun k => let x := seen k
  (q (.calm x.longest)).play k && !(q (.calm (x.longest-1))).play k && (q (.waits (x.longest*2+9) 2 9)).play k && !(q (.waits (x.longest*2+8) 2 9)).play k &&
  (q (.lasts (x.seconds 2 9) (x.seconds 2 9) 2 9)).play k && !(q (.lasts 0 (x.seconds 2 9-1) 2 9)).play k && (q (.early 9)).play k == x.by 9 && (q (.comeback 3)).play k == x.comeback 3 &&
  (q (.lost 3 2)).play k == x.nongame 3 2 && (q .heard).play k == x.heard true
/-- The good list plays its Ogre in the duel with this seed. -/
def ogre (k : Nat) : Bool := if k%2 = 0 then (live r fair weak (.ofSeed k)).mine.contains 2 else (live r weak fair (.ofSeed k)).theirs.contains 2
-- Without answers out of the hand nobody can answer. Each side plays only cards of its own deck.
#guard (List.range 20).all fun k => (q .silent).play k && !(q (.open_ 1)).play k && !(q (.plays [2])).play k == !(ogre k) && !(q (.plays [5])).play k
#guard (List.range 20).any (q (.plays [2])).play && (List.range 40).any (q .choice).play && !(List.range 40).all (q .choice).play
-- A hand of one card never leaves a choice.
#guard let u : Duels := {ask := .choice,rules := {r with hand := 0,second := 0},entries := [entry "one" [(5,12)]]}; !(List.range 10).any ({u with field := u.entries}).play
-- Two entries without a field meet each other, and each one begins every second duel.
#guard (List.range 40).all fun k => ({rules := r,entries := [fair,weak]} : Duels).play k == (if k/2%2 = 0 then wonAt r fair [weak] k else wonAt r weak [fair] k)
#guard (q .wins).count 50 7 == ⟨(List.range 50).countP fun k => (q .wins).play (7+k),50⟩

/-! Goals -/
def even : Goal := {name := "even",rows := fun g => g.facing g.decks,low := 35/100,high := 65/100,games := 400}
#guard (even.rows g).length == 2 && (let w := even.now g 400; even.holds w && !even.misses w)
-- A deck with Titans clearly misses the goal. Ten duels are too few for both answers.
def unfair : Design := g.change ({· with decks := [strong,fair]})
#guard (even.spoiled unfair 200) == ("even",false) && (even.spoiled g 100) == ("even",true)
#guard !even.holds [⟨5,10⟩,⟨5,10⟩] && !even.misses [⟨5,10⟩] && !even.holds [] && !even.holds [⟨0,0⟩]
-- As a whole, the two decks still win half of the duels. Only one trial is enough for a faulty deck.
#guard {even with whole := true}.holds (even.now unfair 400) && ((even.only 0).rows unfair).length == 1
#guard ((even.only 0).spoiled unfair 100).2 == false && ((even.only 5).rows unfair).isEmpty
-- A target that begins with zero or ends with one is open there.
#guard {even with low := 0}.holds [⟨0,400⟩] && {even with high := 1}.holds [⟨400,400⟩] && !even.holds [⟨0,400⟩] && !even.holds [⟨400,400⟩]

/-! Stored trials -/
def goals : List Goal := [even,{even with name := "even 2",rows := fun g => g.duelsOf g.pairsOf,games := 50}]
def empty (g : Design) : List (Stored Duels) := (Goal.setups goals g).zipIdx.map fun ((name,setup,games),k) => {name,setup,first := 1000*k,games,won := 0,head := 0}
def mark (g : Design) : String := toString (hash (reprStr (StoredTrials.setups (empty g))))
def stored (g : Design) : StoredTrials Duels :=
  {rows := ((empty g).zip (StoredTrials.measure (empty g) Duels.play 10)).map fun (x,_,won,head) => {x with won,head},mark := mark g,look := 10}
def trials : Thunk (StoredTrials Duels) := .mk fun _ => stored g
def issues (t : StoredTrials Duels) (g : Design) : List String := t.issues (mark g) Duels.play
#guard trials.get.rows.map (·.name) == ["even 0","even 1","even 2 0"]
-- The name of one goal can begin with the name of another one.
#guard (even.kept trials.get).length == 2 && ((goals.getD 1 default).kept trials.get).map (·.games) == [50] && even.holds (even.kept trials.get)
-- The trials belong to one design. Other decks change the mark, and a wrong answer in the first duels shows.
#guard issues trials.get g == [] && issues trials.get unfair != []
#guard issues {trials.get with rows := trials.get.rows.map fun x => {x with head := x.head^^^1}} g != []

/-! The worth of cards -/
def rich : Design := g.change ({· with decks := [entry "rich" [(0,10),(1,10),(2,9),(4,1)],fair]})
def worth (g : Design) (games : Nat) : StoredWorth :=
  {first := 0,games,look := 10,rows := g.who.map fun i => g.drawnWins i games 0,heads := g.who.map fun i => g.worthHead i 10 0,mark := "a"}
def drawn : Thunk (List (Nat × Wins)) := .mk fun _ => rich.drawnWins 0 600 0
#guard drawn.get.map (·.1) == [0,1,2,4] && drawn.get.all fun (_,w) => w.won ≤ w.games && 0 < w.games && w.games ≤ 600
-- One Titan in a deck of plain cards is surely a bomb, and the plain cards are not.
#guard sureBombs drawn.get (1/20) == [4] && bombs drawn.get (1/2) == []
-- Few duels are not clear: no card is surely a bomb, and none is surely harmless.
#guard let l := [(0,⟨3,5⟩),(1,⟨2,5⟩)]; sureBombs l (1/20) == [] && bombs l (1/20) == [0,1]
#guard (worth rich 20).issues rich "a" == [] && (worth rich 20).issues rich "b" != [] && (worth rich 20).issues g "a" != [] && {worth rich 20 with heads := []}.issues rich "a" != []

end GamelibTest.CardDuelAsks
