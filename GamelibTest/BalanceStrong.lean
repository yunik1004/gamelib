import Gamelib.Verification.Balance.Strong

open Gamelib Lab

/-! Strong players on games with a known answer: Nim, tic-tac-toe, a throw of three seats, a bet with three cards and choices at the same time. Then the ladder, the tuning, the search for
holes and games with roles. -/
namespace BalanceStrongTest

/-- The first choice of a player for a view. -/
def pick {V M : Type} (p : Player V M) (v : V) (seed : Nat := 5) : Option M := (p.choose v {dice := .ofSeed seed}).1

/-! ## Nim: take any number of stones from one heap, and the last stone wins. A player can win exactly if the sum of the heaps without carry is not zero. -/
namespace Nim
structure State where
  heaps : List Nat
  seat : Nat := 0
  deriving Repr, DecidableEq, Inhabited
/-- A heap and a number of stones. -/
abbrev Take := Nat × Nat
def moves (s : State) : Array Take := (s.heaps.zipIdx.flatMap fun (n,i) => (List.range n).map fun k => (i,k+1)).toArray
def take (s : State) (m : Take) : State := {heaps := s.heaps.modify m.1 (· - m.2),seat := 1-s.seat}
def game : Party State Take State where
  asks s i := s.seat = i
  view _ s := s
  step s l := ((l.getD s.seat none).elim s (take s))
  over s := if s.heaps.all (· = 0) then some [1-s.seat] else none
def thinker : Thinker State Take State := {game,who := (·.seat),moves,imagine := fun s _ => s,key := fun s => s.heaps.foldl (fun n h => n*31+h.toUInt64) 7}
def lost (s : State) : Bool := s.heaps.foldl (· ^^^ ·) 0 = 0
def open_ : List State := ((List.range 4).flatMap fun a => (List.range (a+1)).flatMap fun b => (List.range (b+1)).map fun c => ({heaps := [a,b,c]} : State)).filter (!lost ·)
/-- The positions with a win in which the player with this budget takes a wrong move. -/
def wrong (tries : Nat) : Nat := ((parallel open_ fun s => (pick (thinker.player {tries}) s).any fun m => lost (take s m)).filter (!·)).length
end Nim
#guard Nim.open_.length == 15
#guard 3 ≤ Nim.wrong 8 && Nim.wrong 800 == 0

/-! ## Tic-tac-toe -/
namespace Lines
structure State where
  cells : Array Nat := .replicate 9 0
  seat : Nat := 0
  deriving Repr, DecidableEq, Inhabited
def rows : List (List Nat) := [[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],[0,4,8],[2,4,6]]
def moves (s : State) : Array Nat := (Array.range 9).filter fun i => s.cells.getD i 0 = 0
def full (s : State) (i : Nat) : Bool := rows.any fun l => l.all fun c => s.cells.getD c 0 = i+1
def put (s : State) (m : Nat) : State := {cells := s.cells.setIfInBounds m (s.seat+1),seat := 1-s.seat}
def game : Party State Nat State where
  asks s i := s.seat = i
  view _ s := s
  step s l := ((l.getD s.seat none).elim s (put s))
  over s := if full s 0 then some [0] else if full s 1 then some [1] else if s.cells.all (· != 0) then some [] else none
def thinker : Thinker State Nat State := {game,who := (·.seat),moves,imagine := fun s _ => s,key := fun s => s.cells.foldl (fun n c => n*3+c.toUInt64) 0}
def ring : Ring State Nat State := {game,start := fun _ => {},limit := 9}
def strong (tries : Nat) : Player State Nat := thinker.player {tries}
end Lines
-- Win now, and stop a win of the other side.
#guard pick (Lines.strong 200) {cells := #[1,1,0, 2,2,0, 0,0,0]} == some 2 && pick (Lines.strong 200) {cells := #[1,1,0, 2,0,0, 0,0,0],seat := 1} == some 2
-- Between strong players nobody wins, and a weak one loses.
#guard ScoreSum.run 8 ({Lines.ring with start := fun _ => {cells := #[0,0,0,0,1,0,0,0,2]}}.duel (Lines.strong 500) (Lines.strong 500)) == {games := 8}
#guard let s := ScoreSum.run 40 (Lines.ring.duel (Lines.strong 60) (.chance Lines.moves)); 34 ≤ s.sum/1000 && s.stopped == 0

/-! ## Three seats and chance

One seat after the other takes one sure point, or three points with a chance of one half. The greatest sum wins, and equal sums win together. -/
namespace Throw
structure State where
  sums : List Nat := []
  dice : Dice := .ofSeed 0
def game : Party State Bool (List Nat) where
  seats := 3
  asks s i := s.sums.length = i
  view _ s := s.sums
  step s l := let (n,dice) := s.dice.roll 2; {sums := s.sums ++ [if (l.getD s.sums.length none).getD false then 3*n else 1],dice}
  over s := if s.sums.length < 3 then none else some ((List.range 3).filter fun i => s.sums.all (· ≤ s.sums.getD i 0))
def thinker : Thinker State Bool (List Nat) := {game,who := (·.length),moves := fun _ => #[false,true],imagine := fun sums dice => {sums,dice},key := fun l => l.foldl (fun n x => 5*n+x.toUInt64+1) 0}
/-- The exact chances to win of each seat if all play well. -/
def exact : Nat → List Nat → List Rat
  | 0,l => (List.range 3).map fun i => if l.all (· ≤ l.getD i 0) then 1 else 0
  | n+1,l =>
    let safe := exact n (l ++ [1])
    let bold := List.zipWith (fun a b => (a+b)/2) (exact n (l ++ [0])) (exact n (l ++ [3]))
    if safe.getD l.length 0 < bold.getD l.length 0 then bold else safe
def value (l : List Nat) (bold : Bool) : Rat :=
  let after (n : Nat) : Rat := (exact (2-l.length) (l ++ [n])).getD l.length 0
  if bold then (after 0+after 3)/2 else after 1
def views : List (List Nat) := [[],[0],[1],[3],[0,0],[0,1],[1,0],[1,1],[0,3],[3,1],[3,3]]
end Throw
#guard Throw.views.all fun l => (pick (Throw.thinker.player {tries := 600}) l).any fun b => Throw.value l (!b) ≤ Throw.value l b+1/20
-- The check can fail: some views have a clear answer in both ways.
#guard (Throw.views.any fun l => Throw.value l false+1/20 < Throw.value l true) && Throw.views.any fun l => Throw.value l true+1/20 < Throw.value l false

/-! ## Three cards and one bet

Each side pays one and gets one of the cards 0, 1 and 2. The first side passes or bets one more. After a pass, the other side can bet. The answer to a bet is to pay or to give up. With best play
the first side loses 1/18 in a game. -/
namespace Bet
structure State where
  cards : Nat × Nat
  /-- The choices so far. `true` bets or pays. -/
  log : List Bool := []
  deriving Repr, DecidableEq, Inhabited
structure View where
  card : Nat
  log : List Bool
  deriving Repr, DecidableEq, Inhabited
/-- The gain of the first side at the end. -/
def gain (s : State) : Option Int :=
  let show_ (n : Int) : Int := if s.cards.2 < s.cards.1 then n else -n
  match s.log with
  | [false,false] => some (show_ 1) | [true,true] | [false,true,true] => some (show_ 2) | [true,false] => some 1 | [false,true,false] => some (-1) | _ => none
def deals : Array (Nat × Nat) := #[(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
def deal (d : Dice) : State := {cards := deals.getD (d.roll 6).1 (0,1)}
def game : Party State Bool View where
  asks s i := s.log.length%2 = i
  view i s := {card := if i = 0 then s.cards.1 else s.cards.2,log := s.log}
  step s l := {s with log := s.log ++ [(l.getD (s.log.length%2) none).getD false]}
  over s := (gain s).map fun n => [if 0 < n then 0 else 1]
def thinker : Thinker State Bool View where
  game
  who v := v.log.length%2
  moves _ := #[false,true]
  imagine v d :=
    let other := ((Array.range 3).filter (· != v.card)).getD (d.roll 2).1 0
    {cards := if v.log.length%2 = 0 then (v.card,other) else (other,v.card),log := v.log}
  key v := v.log.foldl (fun n b => 2*n+if b then 1 else 0) (v.card.toUInt64+4)
  worth i s := (gain s).elim 0 fun n => if i = 0 then 1000*n else -1000*n
def ring : Ring State Bool View := {game,start := deal,limit := 5,worth := thinker.worth}
/-- The chance to bet or to pay for each view, as an exact number. -/
abbrev Plan := View → Rat
/-- The exact mean gain of the first side. -/
def value (a b : Plan) : Rat :=
  let rec go (cards : Nat × Nat) (log : List Bool) : Nat → Rat
    | 0 => 0
    | n+1 => match gain ⟨cards,log⟩ with
      | some x => x
      | none =>
        let first := log.length%2 = 0
        let p := (if first then a else b) ⟨if first then cards.1 else cards.2,log⟩
        p*go cards (log ++ [true]) n+(1-p)*go cards (log ++ [false]) n
  (deals.toList.map fun c => go c [] 4).sum/6
/-- All plans of one side without chance: two views for each of three cards. -/
def plans (first : Bool) : List Plan := (List.range 64).map fun n v => if n.testBit (2*v.card+(if first then v.log.length/2 else if v.log = [true] then 1 else 0)) then 1 else 0
/-- What the best answers win against a plan: in the second seat, and in the first seat. -/
def holes (p : Plan) : Rat × Rat := (((plans false).map fun b => -value p b).foldl max (-9),((plans true).map fun a => value a p).foldl max (-9))
/-- The chances of a player who learned, for all twelve views, from fast to read numbers. -/
def views : List View := (List.range 3).flatMap fun c => [[],[true],[false],[false,true]].map (⟨c,·⟩)
def planOf (notes : Notes) : Plan :=
  let l := views.map fun v => let l := thinker.chances notes v; (v,((l.getD 1 0 : Nat) : Rat)/(max 1 (l.foldl (· + ·) 0) : Nat))
  fun v => (l.lookup v).getD 0
/-- A player with a chance in percent for each view. -/
abbrev Habit := Array Int
def plan (h : Habit) : Plan := fun v => h.getD (views.findIdx (· == v)) 0/100
def habit (h : Habit) : Player View Bool := .weighted fun v => let n := (h.getD (views.findIdx (· == v)) 0).toNat; [(n,true),(100-n,false)]
def knobs : List (Knob Habit) := weightKnobs ((List.range 12).map toString) 0 100
/-- It bets only with the best card, and always pays. -/
def honest : Habit := #[0,100,0,100, 0,100,0,100, 100,100,100,100]
/-- A play that nobody can exploit: the low card bluffs in one of three cases, and the middle card pays in one of three. -/
def even_ : Plan := fun v => match v.card,v.log with
  | 0,[] | 0,[false] => 1/3 | 0,_ => 0 | 1,[true] => 1/3 | 1,[false,true] => 2/3 | 1,_ => 0 | _,_ => 1
end Bet
-- The value of the game, and that no answer wins more against the even play.
#guard Bet.value Bet.even_ Bet.even_ == -1/18 && Bet.holes Bet.even_ == (1/18,-1/18)
#guard Bet.holes (Bet.plan Bet.honest) == (1/2,1/3)

def near (a b slack : Rat) : Bool := (a-b).abs ≤ slack
/-- A study of the whole game comes near to the value from both sides. A short one leaves holes. -/
def studied (rounds : Nat) : Rat × Rat := Bet.holes (Bet.planOf (Bet.thinker.lessons Bet.deal rounds))
#guard let (a,b) := studied 4000; near a (1/18) (3/100) && near b (-1/18) (3/100)
#guard let (a,b) := studied 5; 1/10 < a+b
-- The study against a fixed player finds the best answer in both seats.
def answer (seat rounds : Nat) : Bet.Plan := Bet.planOf (Bet.thinker.lessons Bet.deal rounds (foes := #[some (Bet.habit Bet.honest),some (Bet.habit Bet.honest)].set! seat none))
#guard near (Bet.value (answer 0 1000) (Bet.plan Bet.honest)) (1/3) (1/100) && near (-Bet.value (Bet.plan Bet.honest) (answer 1 1000)) (1/2) (1/100)

/-! ## Hidden cards -/

/-- States of real games with moves by chance. -/
def seen : List Bet.State := (List.range 24).map fun k => (Bet.game.play #[.chance Bet.thinker.moves,.chance Bet.thinker.moves] (Bet.deal (.ofSeed k)) (.ofSeed k) (k%3)).state
#guard Bet.thinker.misfits seen == []
-- A player that forgets its own card thinks about another game.
#guard {Bet.thinker with imagine := fun v d => {(Bet.deal d) with log := v.log}}.misfits seen != []
-- The other card is hidden, so no player can choose by it.
example (p : Player Bet.View Bool) (m : Mind) : p.choose (Bet.game.view 0 {cards := (1,0)}) m = p.choose (Bet.game.view 0 {cards := (1,2)}) m := Bet.game.blind p 0 rfl m
-- With the best card the search bets or pays, and with the lowest one it never pays.
def careful : Player Bet.View Bool := Bet.thinker.player {tries := 300,doubt := 50}
#guard (List.range 12).all fun k => [[true],[false,true]].all fun log => pick careful ⟨2,log⟩ k == some true && pick careful ⟨0,log⟩ k == some false
-- The honest player bets only with the best card. The search does not read this from the bet, so it pays with the middle card. An `imagine` that knows the habit gives up.
def sly (t : Thinker Bet.State Bool Bet.View) : Player Bet.View Bool := t.player {tries := 100} (foes := #[some (Bet.habit Bet.honest),none])
def reader : Thinker Bet.State Bool Bet.View := {Bet.thinker with imagine := fun v d => if v.log = [true] && v.card != 2 then {cards := (2,v.card),log := v.log} else Bet.thinker.imagine v d}
#guard let paid (t : Thinker Bet.State Bool Bet.View) : Nat := (List.range 20).countP fun k => pick (sly t) ⟨1,[true]⟩ k == some true; 5 ≤ paid Bet.thinker && paid reader == 0

/-! ## Moves at the same time: stone, cloth and shears, and a win with the stone counts twice. The best mix is one half cloth and a quarter of each other one. -/
namespace Hands
def beats (a b : Nat) : Int := if (a,b) = (0,2) then 2 else if (a,b) = (1,0) || (a,b) = (2,1) then 1 else 0
def game : Party (Option (Nat × Nat)) Nat Nat where
  view i _ := i
  step _ l := some ((l.getD 0 none).getD 0,(l.getD 1 none).getD 0)
  over s := s.map fun (a,b) => if 0 < beats a b then [0] else if 0 < beats b a then [1] else []
def thinker : Thinker (Option (Nat × Nat)) Nat Nat where
  game
  who := id
  moves _ := #[0,1,2]
  imagine _ _ := none
  key := (·.toUInt64)
  worth i s := s.elim 0 fun (a,b) => (if i = 0 then 1000 else -1000)*(beats a b-beats b a)
def mix : Array Nat := thinker.chances (thinker.lessons (fun _ => none) 4000) 0
end Hands
#guard let l := Hands.mix; [(0,250),(1,500),(2,250)].all fun (i,n) => n ≤ l[i]!+40 && l[i]! ≤ n+40
-- Against a known player who loves the shears, the search takes the stone. The stake is two wins, so the search needs more curiosity.
#guard (List.range 20).all fun k => pick (Hands.thinker.player {tries := 200,curious := 2000} (foes := #[none,some (.weighted fun _ => [(1,1),(4,2)])])) 0 k == some 0

/-! ## A game of `Lab.Game`: take one to three stones, and the last stone wins -/
namespace Stones
def moves (s : Nat × Bool) : Array Nat := (#[1,2,3] : Array Nat).filter (· ≤ s.1)
def game : Game (Nat × Bool) Nat (Nat × Bool) where
  turn s := .of s.2
  view _ s := s
  step s x y dice := ((s.1 - ((if s.2 then x else y).getD 0),!s.2),dice)
  over s := if s.1 = 0 then some (.won !s.2) else none
def thinker : Thinker ((Nat × Bool) × Dice) Nat (Nat × Bool) := {game := game.party,who := fun v => if v.2 then 0 else 1,moves,imagine := fun v d => (v,d),key := fun v => v.1.toUInt64}
def arena : Arena (Nat × Bool) Nat (Nat × Bool) := {game,start := fun d => ((10,true),d),limit := 20}
/-- The first seat wins from ten stones, if it leaves eight. -/
def question (budget seed : Nat) : Option Int := let p := thinker.player {tries := budget}; ((arena.play p p (.ofSeed seed)).won).map fun w => if w then 1000 else -1000
def duel (now before seed : Nat) : Option Int := ((arena.seat (thinker.player {tries := now}) (thinker.player {tries := before}) (seed/2) (seed%2 = 1)).won).map fun w => if w then 1000 else -1000
def ladder (budgets : List Nat) (runs : Nat) : List Rung := climb budgets duel question runs
end Stones
-- `Game` and `Party` play the same game, and the player fits both.
#guard [(5,1),(6,2),(7,3),(10,2)].all fun (n,m) => pick (Stones.thinker.player {tries := 400}) (n,true) == some m && pick (Stones.thinker.player {tries := 400}) (n,false) == some m

/-! ## The ladder -/

def wins (won lost : Nat) : ScoreSum := .of (List.replicate won (some 1000) ++ List.replicate lost (some (-1000)))
#guard (wins 3 1).mean == 1/2 && (wins 3 1).share == 3/4 && ({} : ScoreSum).share == 1/2 && ({} : ScoreSum).noise? == none
-- A stopped game counts for nobody, and many of them leave the verdict open.
#guard ScoreSum.of [some 1000,none] == {games := 1,sum := 1000,squares := 1000000,stopped := 1} && (ScoreSum.of [some 1000,none]).noise? == none
#guard (wins 600 400).above && !(wins 600 400).above (1/5) && !(wins 51 49).above && !(wins 1 0).above
#guard doubles 25 4 == [25,50,100,200]
-- The deck wins 70 of 100 games between weak players and 50 between strong ones.
#guard settle [(1,wins 700 300),(2,wins 600 400),(4,wins 502 498),(8,wins 500 500),(16,wins 498 502)] (1/10) == .from_ 4
#guard settle [(1,wins 500 500),(2,wins 600 400),(4,wins 700 300)] == .moves
-- Few games, two budgets or stopped games decide nothing.
#guard settle [(1,wins 5 5),(2,wins 5 5),(4,wins 5 5)] == .unsure && settle [(1,wins 500 500),(2,wins 500 500)] == .unsure &&
  settle [(1,wins 500 500),(2,wins 500 500),(4,{wins 500 500 with stopped := 100})] == .unsure
-- Weak players make the start look fair, and strong players show that the first seat always wins.
def steps : List Rung := Stones.ladder [2,8,32,128,256,512] 60
#guard let l := steps
  let shares := l.map (·.result.share)
  -- The answer settles only at 128 tries. The first four steps alone do not settle.
  shares.headD 0 < 3/4 && shares.getLastD 0 == 1 && verdict l (1/10) == .from_ 128 && (skillTo l).any (8 ≤ ·) && !(verdict (l.take 4) (1/10) matches .from_ _)

/-! ## Tuning -/

/-- A dice race to 50 points. A player rolls until the turn has `hold` points, and a one loses the points of the turn. -/
def race (a b : Nat) (seed : Nat) : Option Int := Id.run do
  let hold := #[a,b]
  let mut sums := #[0,0]
  let mut dice := Dice.ofSeed (seed/2)
  for t in [0:400] do
    let i := (t+seed)%2
    let mut pot := 0
    for _ in [0:40] do
      let (n,d) := dice.roll 6
      dice := d
      if n = 0 then
        pot := 0
        break
      pot := pot+n+1
      if hold[i]! ≤ pot || 50 ≤ sums[i]!+pot then break
    sums := sums.modify i (·+pot)
    if 50 ≤ sums[i]! then return some (if i = 0 then 1000 else -1000)
  return none
def holdKnob : List (Knob Nat) := [{name := "hold",get := (·),set := fun _ n => n.toNat,low := 1,high := 60}]
def found : Found Nat := exploit holdKnob 3 (fun p => race p 3) {rounds := 6,brood := 6,runs := 100,check := 600}
-- The search leaves the careful start, and the test on new seeds confirms it.
#guard found.after.above (1/10) && !found.before.above && 8 ≤ found.best && found.best ≤ 40
def family : League Nat := league holdKnob 2 race 3 {rounds := 4,brood := 6,runs := 100,check := 600}
#guard 2 ≤ family.pool.length && family.pool.getLast? == some 2 && family.tests.length == 3 && 10 ≤ family.best && family.best ≤ 35
-- A search among players that are all equal finds nothing.
#guard !(exploit holdKnob 3 (fun _ => race 9 9) {rounds := 2,brood := 4,runs := 50,check := 400}).after.above
-- Tuned habits win against the honest player, near to the best answer: the mean of 1/3 and 1/2.
def cheat : Found Bet.Habit := exploit Bet.knobs (.replicate 12 50) (fun h => Bet.ring.duel (Bet.habit h) (Bet.habit Bet.honest)) {rounds := 40,brood := 8,runs := 100,check := 1500}
-- Against the even play the same habits win nothing, because no answer exists.
#guard let f := cheat
  f.after.above (1/5) && f.after.mean < 1/2 && -Bet.value Bet.even_ (Bet.plan f.best) ≤ 1/18 && Bet.value (Bet.plan f.best) Bet.even_ ≤ -1/18
#guard ({rounds := 3,brood := 4,runs := 10,first := 5} : Practice).fresh == 35 && ({rounds := 3,brood := 4,runs := 10} : Practice).games == 150
#guard dot #[2,-1] #[3,4] == 2 && pick (.weighs (fun _ : Unit => #[1,2,3]) (fun _ x => #[x,x*x]) #[3,-1]) () == some 1

/-! ## Games with roles

Each side names a number, and the side nearer to the secret number of its role wins more often. The answer is known: the secret number itself. -/
namespace Aim
def secrets : Array Nat := #[40,70,10]
def miss (i : Nat) (p : Nat) : Int := ((secrets.getD i 0 : Int)-p).natAbs
/-- The usual players miss by 20, 0 and 0, so the first role is the weak one. -/
def duel (_ : Unit) (i p j q seed : Nat) : Option Scored :=
  let (n,_) := (Dice.ofSeed (seed/2)).roll 100
  -- The seed changes the side that has the low numbers.
  let n := if seed%2 = 0 then n else 99-n
  some (.of (some (decide ((n : Int) < 50+miss j q-miss i p))) (n < 10))
def knobs : List (Knob Nat) := [.nat "number" 0 100 id fun _ n => n]
def roles : Roles Unit Nat := {names := ["red","blue","gray"],world := (),start := fun i => #[20,70,10].getD i 0,knobs := fun _ => knobs,play := duel,foes := fun i => (List.range 3).filter (· != i)}
def budget : Practice := {rounds := 8,brood := 8,runs := 80,check := 600}
end Aim
open Aim in
#guard let red := roles.alone 0 budget
  36 ≤ red.best && red.best ≤ 44 && Roles.mean red.before < 2/5 && 9/20 < Roles.mean red.after && (Roles.worst red.after).any (9/20 < ·.2) && (roles.changes 0 red.best).map (·.1) == ["number"]
-- A role that already plays its best finds nothing.
open Aim in
#guard let gray := roles.alone 2 budget; 6 ≤ gray.best && gray.best ≤ 14 && (Roles.mean gray.after-Roles.mean gray.before).abs ≤ 1/20
-- All roles together: the start shows the weak role, and the last table is even.
open Aim in
#guard let s := roles.league 3 {budget with rounds := 4}
  let even (t : List (List (Nat × Showing))) : Bool := t.all fun l => (Roles.mean l-1/2).abs ≤ 7/100
  s.tables.length == 4 && s.pools.toList.map (·.length) == [4,4,4] && !(s.tables.head?.any even) && s.tables.getLast?.any even
-- A game that pays only on the seeds of the search. The search wins all games, and the test shows that nothing is behind it.
def bait (last : Nat) : Roles Unit Nat := {Aim.roles with play := fun _ _ p _ _ seed => some (.of (some (decide (seed < last ∧ p != 20))))}
#guard let a := (bait Aim.budget.fresh).alone 0 Aim.budget; a.best != 20 && Roles.mean a.after == 0 && Roles.mean ((bait (Aim.budget.fresh+600)).alone 0 Aim.budget).after == 1
#guard let s := (bait (Aim.budget.part 6).first).league 2 Aim.budget; s.tables.getLast?.any (·.all (Roles.mean · == 0))
-- The opponents share the games of a round, and both seats meet each one.
#guard (List.range 6).map (fun k => ({runs := 6,first := 10} : Practice).split 3 (16+k)) == [(0,16),(1,16),(2,16),(0,17),(1,17),(2,17)]
#guard (({brood := 9,runs := 50} : Practice).within 2600).rounds == 5 && (({brood := 9,runs := 50} : Practice).within 2600).games == 2500 && (({} : Practice).within 10).rounds == 0

-- Draws and ends by the clock stand beside the share. A share of one half alone hides them.
def dull : Showing := .of [some (.of none true),some (.of none true),some (.of (some true)),some (.of (some false)),none]
#guard dull.share == 1/2 && dull.drawn == 1/2 && dull.timed == 1/2 && dull.score.stopped == 1 && dull.text == "50 draws 50 clock 50 stopped 1" && (Showing.of [some (.of (some true))]).text == "100"
#guard Roles.worst [(1,dull),(2,.of [some (.of (some false))]),(3,.of [some (.of (some true))])] == some (2,0) && Roles.worst [] == none && Roles.mean [] == 1/2
#guard (Aim.roles.text (Aim.roles.table 40)).length == 3 && ((Aim.roles.text (Aim.roles.table 40)).headD "").startsWith "red: blue "

/-- A player with one field of each kind. -/
structure Mixed where
  many : Nat := 3
  bold : Bool := false
  kind : Option Bool := none
  weights : Array Int := #[1,-2]
  deriving Repr, DecidableEq, Inhabited
def mixed : List (Knob Mixed) := [.nat "many" 0 9 (·.many) ({· with many := ·}),.flag "bold" (·.bold) ({· with bold := ·}),
  .choice "kind" [none,some true] (·.kind) ({· with kind := ·}),.entry "second" 1 (-5) 5 (·.weights) ({· with weights := ·}),.entry "missing" 7 (-5) 5 (·.weights) ({· with weights := ·})]
#guard mixed.map (·.get {}) == [3,0,0,-2,0]
#guard (mixed.zip [7,1,1,4,4]).foldl (fun p (k,v) => k.set p v) {} == ({many := 7,bold := true,kind := some true,weights := #[1,4]} : Mixed)
-- A value that the list of choices does not have is outside, and a place without a choice changes nothing.
#guard outside mixed {kind := some false} == ["kind"] && outside mixed {} == [] && (mixed.getD 2 default).set {} 9 == ({} : Mixed)

/-! ## Whole choices -/

/-- Candidate 37 wins 80 of 100 games, and all others win 45. -/
def coin (good : Nat → Bool) (p seed : Nat) : Option Int := let (n,_) := (Dice.ofSeed (1000*seed+p)).roll 100; some (if n < (if good p then 80 else 45) then 1000 else -1000)
def heats : Heats := {runs := 30,cut := 4,heats := 3,check := 400}
#guard let l := sift (.range 60) (coin (· == 37)) heats; l.length == 1 && l.all fun (p,s) => p == 37 && 7/10 < s.share
-- Among equal candidates somebody comes first by luck. The test on new seeds takes the luck away.
#guard let l := sift (.range 60) (coin fun _ => false) heats; l.all fun (_,s) => !s.above
#guard heats.fresh == 30+120+480 && sift #[] (coin fun _ => true) heats == []
/-- Four places with one of three members. Each right member adds to the chance to win. -/
def squad (worth : List Nat → Nat) (l : List Nat) (seed : Nat) : Option Int := let (n,_) := (Dice.ofSeed seed).roll 100; some (if n < worth l then 1000 else -1000)
def near4 (l : List Nat) : Array (List Nat) := ((List.range 4).flatMap fun i => ((List.range 3).filter (· != l.getD i 0)).map (l.set i ·)).toArray
#guard let f := trade 5 [0,0,0,0] near4 (squad fun l => 20+15*((l.zip [2,1,0,2]).countP fun (a,b) => a = b)) heats; f.best == [2,1,0,2] && f.after.share-f.before.share ≥ 3/10
-- Two members that help only together stay hidden, and the search stays at the start.
#guard (trade 5 [0,0,0,0] near4 (squad fun l => if l.take 2 = [1,1] then 90 else if l = [0,0,0,0] then 50 else 40) heats).best == [0,0,0,0]
end BalanceStrongTest
