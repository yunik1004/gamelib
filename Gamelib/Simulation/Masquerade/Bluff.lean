import Gamelib.Simulation.Masquerade.Basic

/-! A bluffing game for two or more players with hidden hands. A player claims a card to make a move. Another player can challenge the claim, or claim a card that stops the move. The loser of a challenge
loses a card, and the last player with a card wins.

Cards and moves are data. A computer player knows its own hand, the cards on the table and all claims. It counts each hand that an opponent can have and weighs it with the claims. It cannot read a face. -/

namespace Gamelib.Masquerade
open Lab

/-- A move of a bluffing game. -/
structure Move where
  name : String
  /-- The card that the player must claim. Without a card, nobody can challenge the move. -/
  claim : Option String := none
  cost : Nat := 0
  gain : Nat := 0
  /-- Coins from the target. -/
  steal : Nat := 0
  /-- The target loses a card. -/
  strike : Bool := false
  /-- Draw this number of cards and give the same number back. -/
  swap : Nat := 0
  /-- Cards that stop the move. -/
  stops : List String := []
  /-- Each player can stop the move. Without it, only the target can. -/
  open_ : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The rules. `cards` gives the names with their numbers of copies. -/
structure Bluff where
  cards : List (String × Nat)
  moves : Array Move
  hand : Nat := 2
  coins : Nat := 2
  /-- With this number of coins, a player must make this move. -/
  must : Option (Nat × String) := none
  limit : Nat := 200
  deriving Repr, Inhabited

namespace Bluff

inductive Issue where
  | unknownCard (move card : String)
  | repeated (name : String)
  | unknownMove (name : String)
  /-- No move removes a card, so only challenges can end a game. -/
  | noStrike
  /-- No move is free, so a player can have no move. -/
  | noFree
  /-- The deck is too small for this number of players. -/
  | smallDeck (players : Nat)
  /-- No move and no stop uses this card. -/
  | useless (card : String)
  deriving Repr, DecidableEq, Inhabited

def issues (g : Bluff) (players : Nat := 2) : List Issue :=
  let cards := g.cards.map (·.1)
  let moves := g.moves.toList
  let twice (l : List String) := (l.filter fun x => 1 < l.count x).eraseDups.map Issue.repeated
  twice cards ++ twice (moves.map (·.name)) ++
  (moves.flatMap fun m => ((m.claim.toList ++ m.stops).filter (!cards.contains ·)).map (.unknownCard m.name)) ++
  (match g.must with | some (_,m) => if moves.any (·.name == m) then [] else [.unknownMove m] | none => []) ++
  (if moves.any (·.strike) then [] else [.noStrike]) ++ (if moves.any fun m => m.cost = 0 && m.claim.isNone then [] else [.noFree]) ++
  (if (g.cards.map (·.2)).sum < players*g.hand+1 then [.smallDeck players] else []) ++
  (cards.filter fun c => !moves.any fun m => m.claim == some c || m.stops.contains c).map .useless

/-- `heard` holds the cards that each seat claimed since its hand last changed. -/
structure State where
  hands : Array (List Nat)
  open_ : List Nat := []
  coins : Array Nat
  deck : List Nat
  heard : Array (List Nat)
  dice : Dice
  deriving Inhabited

/-- What a player sees. -/
structure View where
  me : Nat
  own : List Nat
  /-- The number of cards of each seat. -/
  sizes : Array Nat
  shown : List Nat
  coins : Array Nat
  heard : Array (List Nat)
  deriving Repr, DecidableEq, Inhabited

def State.view (s : State) (i : Nat) : View := {me := i, own := s.hands.getD i [], sizes := s.hands.map (·.length), shown := s.open_, coins := s.coins, heard := s.heard}

/-- One entry for each claim: the seat, the card, if the seat had it, and if someone challenged it. A stop is a claim too. -/
structure Said where
  seat : Nat
  card : Nat
  true_ : Bool
  doubted : Bool
  stop : Bool
  deriving Repr, DecidableEq, Inhabited

structure Result where
  winner : Option Nat
  turns : Nat
  /-- Each move with its seat. -/
  made : Array (Nat × Nat)
  said : Array Said
  /-- Cards lost to a strike and to a challenge. -/
  struck : Nat
  caught : Nat
  deriving Repr, DecidableEq, Inhabited

variable (g : Bluff)

def card (name : String) : Nat := (g.cards.findIdx? (·.1 == name)).getD g.cards.length
def copies (c : Nat) : Nat := ((g.cards[c]?).map (·.2)).getD 0

/-- All hands of `n` cards from the numbers of free copies, with the number of ways to draw each one. Cards have rising numbers. -/
def hands (free : Nat → Nat) : Nat → Nat → List (List Nat × Nat)
  | 0,n => if n = 0 then [([],1)] else []
  | c+1,n => (List.range (n+1)).flatMap fun k => if free c < k then [] else (hands free c (n-k)).map fun (h,w) => (List.replicate k c ++ h,w*ways (free c) k)
where
  ways : Nat → Nat → Nat
    | _,0 => 1
    | 0,_+1 => 0
    | n+1,k+1 => ways n k+ways n (k+1)

/-- The chance in thousandths that a seat has a card. `trust` is the weight of a hand without a claimed card, in percent of a hand with it. -/
def odds (v : View) (seat c : Nat) (trust : Nat) : Nat :=
  let free (c : Nat) := g.copies c-v.own.count c-v.shown.count c
  let l := (hands free g.cards.length (v.sizes.getD seat 0)).map fun (h,w) => (h,(v.heard.getD seat []).foldl (fun w c => if h.contains c then w*100 else w*trust) w)
  1000*((l.filter (·.1.contains c)).map (·.2)).sum/max 1 (l.map (·.2)).sum

/-- A seat that listens expects fewer lies in the claims of others. -/
def trust (k : Skill) : Nat := 100-min 70 (k.listens*7/10)

/-- The value of a move for a computer player. A coin counts ten. -/
def value (v : View) (m : Move) (target : Nat) : Int :=
  let last := v.sizes.getD target 0 ≤ 1
  10*(m.gain : Int)-9*m.cost+15*(min m.steal (v.coins.getD target 0) : Nat)+(if m.strike then if last then 400 else 110 else 0)+(if m.swap = 0 then 0 else 18)

/-- The chance in thousandths that others challenge a claim. A player who hides thinks about what the others can know: the claim is weak if few copies are left. Other players expect the same chance for each
claim. -/
def caught (k : Skill) (v : View) (c : Nat) : Nat :=
  if !k.hides then 250 else
  let p := g.odds {v with own := [], heard := v.heard.modify v.me (c :: ·)} v.me c 40
  if p < 330 then 850 else if p < 520 then 450 else 200

/-- Choose a move and a target. A player claims a card that it does not have in at most `bluffs` percent of its turns. `banned` moves are out, for a test of their worth. -/
def choose (k : Skill) (banned : List String) (v : View) (living : List Nat) (dice : Dice) : Option (Nat × Nat) × Dice := Id.run do
  let coins := v.coins.getD v.me 0
  let forced := g.must.filter fun (n,_) => n ≤ coins
  let mut dice := dice
  let (bold,d) := dice.chance k.bluffs
  let (wild,d) := d.chance k.slips
  dice := d
  let mut best : Option ((Nat × Nat) × Int) := none
  for i in [0:g.moves.size] do
    let m := g.moves.getD i default
    if coins < m.cost || banned.contains m.name || forced.any (·.2 != m.name) then continue
    let have_ := m.claim.all fun c => v.own.contains (g.card c)
    if !have_ && !bold then continue
    let foes := living.filter (· != v.me)
    for t in if m.strike || 0 < m.steal then foes else [v.me] do
      -- The chance that a stop card is in the hand of the target.
      let stop := (m.stops.map fun c => g.odds v (if m.open_ || t == v.me then foes.headD v.me else t) (g.card c) (trust k)).foldl max 0
      -- A challenge costs the liar a card, or the challenger if the claim is true.
      let caught := (m.claim.map fun c => g.caught k v (g.card c)).getD 0
      let price : Int := if have_ then -40 else if v.own.length = 1 then 400 else 130
      let (noise,d) := dice.roll (if wild then 200 else 12)
      dice := d
      let good := value v m t*(1000-(stop : Int)*2/3)/1000
      let x := (if have_ then good else good*(1000-(caught : Int))/1000)-price*(caught : Int)/1000+noise
      if best.all (·.2 < x) then best := some ((i,t),x)
  return (best.map (·.1),dice)

/-- Doubt a claim. A player challenges if the card is unlikely, or if the claim costs it the last card. -/
def doubt (k : Skill) (v : View) (seat c : Nat) (last : Bool) (dice : Dice) : Bool × Dice :=
  let (bad,dice) := dice.chance k.slips
  if bad then dice.chance 25 else
  let p := g.odds v seat c (trust k)
  (p < (if last then 900 else if v.own.length = 1 then 5*k.doubts else 10*k.doubts),dice)

/-- Claim a card that stops a move: a real one, or a false one with a part of `bluffs`. A player with one card lies more against a strike. -/
def parry (k : Skill) (v : View) (m : Move) (dice : Dice) : Option Nat × Dice :=
  let l := m.stops.map g.card
  match l.find? v.own.contains with
  | some c => (some c,dice)
  | none => let (yes,dice) := dice.chance (if m.strike && v.own.length = 1 then 90 else if m.open_ then k.bluffs/4 else k.bluffs/2); (if yes then l.head? else none,dice)

/-- A seat puts one card of its choice on the table. It keeps different cards. -/
def lose (s : State) (i : Nat) : State :=
  let hand := s.hands.getD i []
  let c := (hand.find? fun c => 1 < hand.count c).orElse fun _ => hand.head?
  match c with
  | some c => {s with hands := s.hands.modify i (·.erase c), open_ := c :: s.open_, heard := s.heard.modify i (·.erase c)}
  | none => s

/-- Put cards back, mix the deck and draw the same number. -/
def renew (s : State) (i : Nat) (back : List Nat) : State := Id.run do
  let mut hand := back.foldl (·.erase ·) (s.hands.getD i [])
  let mut deck := back ++ s.deck
  let mut dice := s.dice
  for _ in back do
    let (k,d) := dice.roll deck.length
    dice := d
    if let some c := deck[k]? then
      hand := c :: hand
      deck := deck.eraseIdx k
  return {s with hands := s.hands.setIfInBounds i hand, deck, dice, heard := s.heard.modify i fun h => back.foldl (·.erase ·) h}

/-- Change up to `count` cards of a hand. Equal cards go first, then the others from the left. A hand of two or more cards keeps one of them.
Nobody knows the new hand, so the old claims of the seat do not count any more. -/
def exchange (s : State) (i count : Nat) : State :=
  let hand := s.hands.getD i []
  let (equal,single) := hand.partition fun c => 1 < hand.count c
  renew {s with heard := s.heard.setIfInBounds i []} i ((equal ++ single).take (min count (max 1 (hand.length-1))))

/-- The number of cards in all places. -/
def total (s : State) : Nat := (s.hands.toList.map (·.length)).sum+s.open_.length+s.deck.length

/-- Play one game. `skill` and `banned` depend on the seat, and seat zero begins. -/
def play (players : Nat) (skill : Nat → Skill) (dice : Dice) (banned : Nat → List String := fun _ => []) : Result := Id.run do
  let mut deck := g.cards.zipIdx.flatMap fun ((_,n),c) => List.replicate n c
  let mut d := dice
  let mut hands : Array (List Nat) := #[]
  for _ in [0:players] do
    let mut hand : List Nat := []
    for _ in [0:g.hand] do
      let (k,d') := d.roll deck.length
      d := d'
      hand := deck.getD k 0 :: hand
      deck := deck.eraseIdx k
    hands := hands.push hand
  let mut s : State := {hands, coins := Array.replicate players g.coins, deck, heard := Array.replicate players [], dice := d}
  let mut r : Result := {winner := none, turns := 0, made := #[], said := #[], struck := 0, caught := 0}
  let living (s : State) := (List.range players).filter fun i => !(s.hands.getD i []).isEmpty
  -- Ask all others about a claim. The answer is true if the claim stands.
  let trial_ (s : State) (r : Result) (seat c : Nat) (stop : Bool) (danger : Nat → Bool) : State × Result × Bool := Id.run do
    let real := (s.hands.getD seat []).contains c
    let mut s := s
    let mut by_ : Option Nat := none
    for k in [1:players] do
      let i := (seat+k)%players
      if by_.isSome || (s.hands.getD i []).isEmpty then continue
      let (no,dice) := g.doubt (skill i) (s.view i) seat c (danger i) s.dice
      s := {s with dice}
      if no then by_ := some i
    let r := {r with said := r.said.push ⟨seat,c,real,by_.isSome,stop⟩, caught := if by_.isSome then r.caught+1 else r.caught}
    match by_ with
    | none => return ({s with heard := s.heard.modify seat fun h => if h.contains c then h else c :: h},r,true)
    | some i => if real then return (renew (lose s i) seat [c],r,true) else return (lose s seat,r,false)
  let mut now := 0
  for t in [0:g.limit] do
    let all := living s
    if all.length ≤ 1 then return {r with winner := all.head?, turns := t}
    let me := now
    let next := Turns.after? players (fun i => !(s.hands.getD i []).isEmpty) now
    now := next.getD now
    if (s.hands.getD me []).isEmpty then continue
    let (x,dice) := g.choose (skill me) (banned me) (s.view me) all s.dice
    s := {s with dice}
    let some (i,target) := x | continue
    let m := g.moves.getD i default
    r := {r with made := r.made.push (me,i)}
    if let some c := m.claim then
      let last (j : Nat) := m.strike && j == target && (s.hands.getD j []).length = 1 && !m.stops.any fun c => (s.hands.getD j []).contains (g.card c)
      let (s',r',ok) := trial_ s r me (g.card c) false last
      s := s'; r := r'
      if !ok then continue
    s := {s with coins := s.coins.modify me (·-m.cost)}
    let mut stopped := false
    for j in if m.stops.isEmpty then [] else if m.open_ then all.filter (· != me) else [target] do
      if stopped || (s.hands.getD j []).isEmpty then continue
      let (c,dice) := g.parry (skill j) (s.view j) m s.dice
      s := {s with dice}
      if let some c := c then
        let (s',r',ok) := trial_ s r j c true fun _ => false
        s := s'; r := r'
        stopped := ok
    if stopped then continue
    let taken := min m.steal (s.coins.getD target 0)
    if 0 < m.steal then s := {s with coins := s.coins.modify target (·-taken)}
    s := {s with coins := s.coins.modify me (·+m.gain+taken)}
    if m.strike && !(s.hands.getD target []).isEmpty then
      s := lose s target
      r := {r with struck := r.struck+1}
    if 0 < m.swap then s := exchange s me m.swap
  let all := living s
  return {r with turns := g.limit, winner := if all.length ≤ 1 then all.head? else none}

/-- A card on the table comes from the hand, so the number of cards of a seat falls by one. -/
theorem lose_open (s : State) (i : Nat) (h : (s.hands.getD i []) ≠ []) : (lose s i).open_.length = s.open_.length+1 := by
  unfold lose
  dsimp only
  cases e : s.hands.getD i [] with
  | nil => exact absurd e h
  | cons a l => cases h' : ((a :: l).find? fun c => 1 < (a :: l).count c) <;> simp

/-! ## Reports -/

def trial (players : Nat) (skill : Nat → Skill) (runs : Nat := 200) (banned : Nat → List String := fun _ => []) (first : Nat := 0) : List Result :=
  sweep runs (fun k => g.play players skill (.ofSeed (first+k)) banned) 16

def winRate (l : List Result) (seat : Nat) : Rat := (l.countP (·.winner == some seat) : Nat)/(max 1 l.length : Nat)

/-- The win share of one seat over all places at the table, so the first turn favors nobody. -/
def rate (players : Nat) (one others : Skill) (runs : Nat := 200) (ban : List String := []) (first : Nat := 0) : Rat :=
  ((List.range players).map fun p => winRate (g.trial players (fun i => if i == p then one else others) (runs/players) (fun i => if i == p then ban else []) first) p).sum/max 1 players

/-- How many win shares a player loses without each move. A move with zero or less has no use for this player. -/
def moveWorth (players : Nat) (k : Skill) (runs : Nat := 400) : List (String × Rat) :=
  let base := g.rate players k k runs
  g.moves.toList.map fun m => (m.name,base-g.rate players k k runs [m.name])

/-- For each card: claims, false claims, challenges, and false claims that stood. -/
def claims (l : List Result) : List (String × Nat × Nat × Nat × Nat) :=
  let all := l.flatMap (·.said.toList)
  g.cards.zipIdx.map fun ((name,_),c) =>
    let mine := all.filter (·.card == c)
    (name,mine.length,mine.countP (!·.true_),mine.countP (·.doubted),mine.countP fun s => !s.true_ && !s.doubted)

/-- Cards that a player can always claim: no false claim ever met a challenge. -/
def alwaysSafe (l : List Result) (least : Nat := 20) : List String := ((g.claims l).filter fun (_,_,lies,_,stood) => least ≤ lies && lies = stood).map (·.1)
/-- Cards whose false claims never stood. -/
def neverStands (l : List Result) (least : Nat := 20) : List String := ((g.claims l).filter fun (_,_,lies,_,stood) => least ≤ lies && stood = 0).map (·.1)

end Bluff
end Gamelib.Masquerade
