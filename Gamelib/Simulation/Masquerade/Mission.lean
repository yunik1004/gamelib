import Gamelib.Simulation.Masquerade.Talk

/-! Missions with secret cards, a last guess of a role, and an elected pair with a pile of decrees.

In a mission, the leader names a team, all players approve or refuse it in public, and each member of an approved team gives a secret card. A liar can spoil the mission. In an election, the leader names a
partner. The leader draws decrees, discards one in secret and gives the rest to the partner, who enacts one. `score` 0 counts good results and `score` 1 counts bad ones. -/

namespace Gamelib.Masquerade
open Lab

/-! ## Approval -/

/-- The role sees a foe in this group from the start, so it knows more than others about the group. -/
def Book.informed (b : Book) (w : World) (i : Nat) (group : List Nat) : Bool :=
  let a := w.self i
  let see := b.sees.getD a #[]
  group.any fun j => j != i && see.getD (w.card j) 0 != 0 && (b.foe a).testBit (w.card j)

/-- The likelihood of an approval vote. A role that sees a foe in the group usually refuses. A liar likes a group with a liar in it, and this is a weak sign because it often hides. -/
def Book.approveLike (b : Book) (group : List Nat) (i : Nat) (yes : Bool) (w : World) : Nat :=
  let p := if b.isHonest (w.self i) then if b.informed w i group then 250 else if group.contains i then 700 else 500
    else if group.any fun j => b.spoils.testBit (w.card j) then 680 else 380
  if yes then p else 1000-p

/-- The usual approval of a computer player. An honest player accepts a group whose greatest danger is not above the mean danger of all others. With `force`, a refusal helps the other team, so the player accepts
more. A role that knows the foes and hides sometimes accepts a bad group. -/
def approve (b : Book) (v : View) (group : List Nat) (force : Bool) (dice : Dice) : Bool × Dice :=
  let k := v.mind.skill
  let (bad,dice) := slip k dice
  if bad then dice.chance 50 else
  let side := v.side
  let others := group.filter (· != v.me)
  if b.isHonest side then
    let fears := v.fears b
    let usual := meanOf v.others fears
    let worst := others.foldl (fun m i => max m (fears.getD i 0)) 0
    let (cover,dice) := dice.chance (if k.hides && b.isStrong v.own && 995 ≤ worst then 20 else 0)
    (cover || worst ≤ usual+(if force then 350 else if group.contains v.me then 60 else 10),dice)
  else
    let pals := v.pals b
    if group.any fun i => i == v.me || pals.contains i then dice.chance (if force then 40 else 85) else dice.chance (if force then 5 else 25)

/-! ## Missions -/

/-- The usual team of a leader. An honest leader takes itself and the seats that it trusts. A liar takes itself and the strangers that others trust. -/
def recruit (b : Book) (v : View) (size : Nat) (dice : Dice) : List Nat × Dice := Id.run do
  let k := v.mind.skill
  let (bad,d) := slip k dice
  let mut dice := d
  let side := v.side
  let honest := b.isHonest side
  let danger := if honest then v.fears b else v.shade b
  let pals := v.pals b
  let mut pool := v.others
  if !honest && size ≤ (pool.filter (!pals.contains ·)).length+1 then pool := pool.filter (!pals.contains ·)
  let mut team := [v.me]
  for _ in [1:size] do
    let (i,d) := if bad then let (l,d) := some_ pool 1 dice; (l.head?,d) else pickBest pool (fun i => 1000-danger.getD i 0) dice
    dice := d
    if let some i := i then
      team := team ++ [i]
      pool := pool.filter (· != i)
  return (team,dice)

/-- The usual secret card. Honest players cannot spoil. The liar with the smallest number in the team spoils, and its partners stay quiet if they know it. A careful liar sometimes keeps a first small mission clean. -/
def sabotage (b : Book) (v : View) (team : List Nat) (need : Nat) (dice : Dice) : Bool × Dice :=
  let k := v.mind.skill
  let (bad,dice) := slip k dice
  if bad then dice.chance 50 else
  let mates := team.filter fun i => i != v.me && (v.pals b).contains i
  if k.hides && need ≤ mates.countP (· < v.me) then (false,dice) else
  if k.hides && mates.length+1 < need then (false,dice) else
  dice.chance (if k.hides && team.length ≤ 2 && v.score.getD 1 0 = 0 then 45 else 92)

/-- The rules of missions. `size n k` is the team size for `n` seats in the mission `k`, counted from zero. -/
structure MissionRule where
  size : Nat → Nat → Nat
  /-- The number of spoiled cards that spoils the mission. -/
  need : Nat → Nat → Nat := fun _ _ => 1
  /-- After this number of refused teams in a row, `refused` runs. The last team needs a rule, so there is no default. -/
  tries : Nat
  refused : Book → State → State := fun _ s => s.gain 1
  /-- Without a vote the leader decides alone. -/
  vote : Bool := true
  seconds : Nat := 240
  team : Book → View → Nat → Dice → List Nat × Dice := recruit
  accept : Book → View → List Nat → Bool → Dice → Bool × Dice := approve
  card : Book → View → List Nat → Nat → Dice → Bool × Dice := sabotage

/-- The likelihood of `spoiled` cards from a team with `m` players who can spoil. -/
def spoilLike (m spoiled : Nat) : Nat := if m < spoiled then 0 else if m = 0 then 1000 else if spoiled = 0 then if m = 1 then 200 else 100 else if spoiled = 1 then 800 else 120

/-- More spoiled cards than players who can spoil are impossible. -/
theorem spoilLike_zero {m spoiled : Nat} : spoilLike m spoiled = 0 ↔ m < spoiled := by
  unfold spoilLike; repeat' split
  all_goals omega

def MissionRule.play (r : MissionRule) (b : Book) (s : State) : State := Id.run do
  let mut s := s
  let k := s.score.getD 0 0+s.score.getD 1 0
  let size := r.size s.living.length k
  let need := r.need s.living.length k
  for t in [0:max 1 r.tries] do
    let force := t+1 = r.tries
    let (team,dice) := r.team b (s.view s.lead) size s.dice
    s := {s with dice}
    let mut votes : List (Nat × Bool) := []
    if r.vote then
      let table := s
      for i in s.living do
        let (yes,dice) := r.accept b (table.view i) team force s.dice
        s := {s with dice}
        votes := (i,yes) :: votes
      let seen := votes
      s := s.public_ (soft := true) (readers := true) fun w => seen.foldl (init := 1000) fun n (i,yes) => max 1 (n*b.approveLike team i yes w/1000)
    let yes := votes.countP (·.2)
    let passed := !r.vote || s.living.length < 2*yes
    s := s.note (.team s.lead team yes passed)
    if passed then
      let table := s
      let mut spoiled := 0
      for i in team do
        if b.spoils.testBit (s.card i) then
          let (x,dice) := r.card b (table.view i) team need s.dice
          s := {s with dice}
          if x then spoiled := spoiled+1
      let n := spoiled
      s := s.public_ fun w => spoilLike (team.countP fun i => b.spoils.testBit (w.card i)) n
      let good := n < need
      return (s.note (.mission team n good)).gain (if good then 0 else 1)
    let next := Turns.after? s.seats s.here s.lead
    s := {s with lead := next.getD s.lead}
  return r.refused b s

def MissionRule.phase (r : MissionRule) (name : String := "mission") : Phase := {
  name, run := r.play, seconds := fun _ => r.seconds
  faults := fun _ n =>
    let wrong := (List.range 5).filter fun k => r.size n k = 0 || n < r.size n k
    (if r.tries = 0 then [.phase name "no rule for the last refused team"] else []) ++ wrong.map fun k => .phase name s!"mission {k+1} with {n} seats has a team of {r.size n k}"}

/-! ## A last guess -/

/-- One player of the team names the seat with this role. It chooses with its own belief, and partners never count. A right guess adds `flag`. -/
def guess (team : Nat) (role flag : String) (when_ : State → Bool) (seconds : Nat := 60) : Phase := {
  name := "guess", seconds := fun s => if when_ s then seconds else 0
  faults := fun b _ => if (b.cast.find? role).isNone then [.phase "guess" s!"no role {role}"] else []
  run := fun b s => Id.run do
    if !when_ s || s.flags.contains flag then return s
    let some me := (List.range s.seats).find? fun i => (b.teams.getD team 0).testBit (s.card i) | return s
    let v := s.view me
    let card := (b.cast.find? role).getD 0
    let odds := v.mind.chances s.seats (1 <<< card)
    let (i,dice) := pickBest ((List.range s.seats).filter (· != me)) (odds.getD · 0) s.dice
    let s := {s with dice}
    let some i := i | return s
    let right := s.card i == card
    let s := s.note (.named me i right)
    return if right then {s with flags := flag :: s.flags} else s}

/-! ## Decrees -/

/-- The number of ways to choose `k` of `n`. -/
def choose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => choose n k+choose n (k+1)

/-- Ask the seat that looks the least dangerous. A liar prefers a partner that it knows. -/
def askPartner (b : Book) (v : View) (l : List Nat) (dice : Dice) : Option Nat × Dice :=
  let danger := if b.isHonest v.own then v.fears b else v.shade b
  let pals := v.pals b
  let (bad,dice) := slip v.mind.skill dice
  if bad then let (l,dice) := some_ l 1 dice; (l.head?,dice) else
  pickBest l (fun i => 1001-danger.getD i 0+if !b.isHonest v.own && pals.contains i then 150 else 0) dice

/-- The rules of an elected pair with a pile of decrees. -/
structure DecreeRule where
  good : Nat
  bad : Nat
  draw : Nat := 3
  pass : Nat := 2
  /-- After so many refused pairs in a row, the first decree of the pile counts. -/
  tries : Nat := 3
  /-- The last elected pair cannot be a partner. The rule rests with five or fewer living seats for the last leader. -/
  terms : Bool := true
  /-- A rule after an elected pair, for example an early end if a role holds the office. -/
  seated : Book → State → Nat → Nat → State := fun _ s _ _ => s
  /-- A power of the leader after a bad decree. The number counts all bad decrees. -/
  power : Book → State → Nat → State := fun _ s _ => s
  seconds : Nat := 150
  partner : Book → View → List Nat → Dice → Option Nat × Dice := askPartner
  accept : Book → View → List Nat → Bool → Dice → Bool × Dice := approve

namespace DecreeRule
variable (r : DecreeRule)

/-- Fill the pile for the first time. Use it for `Masquerade.prepare`. -/
def fill (s : State) : State :=
  let cards := List.replicate r.good true ++ List.replicate r.bad false
  let (l,dice) := (List.range cards.length).foldl (init := (([] : List Nat),s.dice)) fun (l,d) _ => let (k,d) := d.roll (2^32); (l ++ [k],d)
  {s with pile := ((l.zip cards).mergeSort fun x y => x.1 ≤ y.1).map (·.2), trash := [], dice}

/-- Mix the discarded decrees under the pile if fewer than `n` are left. -/
def refill (s : State) (n : Nat) : State :=
  if n ≤ s.pile.length then s else
  let (l,dice) := (s.pile ++ s.trash).foldl (init := (([] : List (Nat × Bool)),s.dice)) fun (l,d) c => let (k,d) := d.roll (2^32); (l ++ [(k,c)],d)
  {s with pile := (l.mergeSort fun x y => x.1 ≤ y.1).map (·.2), trash := [], dice}

/-- The number of good cards that a leader passes and that it says, for `k` good cards in the hand. -/
def passed (honest : Bool) (k : Nat) : Nat := if honest then min r.pass k else k-(r.draw-r.pass)

/-- The chance in thousandths of a bad decree for an honest or a lying leader and partner, if the pile holds `g` good and `x` bad cards that nobody enacted. -/
def risk (g x : Nat) (lead mate : Bool) : Nat :=
  let all := choose (g+x) r.draw
  let bad := (List.range (r.draw+1)).foldl (init := 0) fun n k =>
    let p := r.passed lead k
    if (if mate then p = 0 else p < r.pass) then n+choose g k*choose x (r.draw-k) else n
  1000*bad/max 1 all

def play (b : Book) (s : State) : State := Id.run do
  let mut s := s
  for t in [0:max 1 r.tries] do
    let force := t+1 = r.tries
    let lead := s.lead
    let barred := if r.terms then if s.living.length ≤ 5 then s.pair.drop 1 else s.pair else []
    let pool := s.living.filter fun i => i != lead && !barred.contains i
    let (mate,dice) := r.partner b (s.view lead) pool s.dice
    s := {s with dice}
    let some mate := mate | return s
    let team := [lead,mate]
    let table := s
    let mut votes : List (Nat × Bool) := []
    for i in s.living do
      let (yes,dice) := if i == lead then (true,s.dice) else r.accept b (table.view i) team force s.dice
      s := {s with dice}
      votes := (i,yes) :: votes
    let seen := votes
    s := s.public_ (soft := true) (readers := true) fun w => seen.foldl (init := 1000) fun n (i,yes) => if i == lead then n else max 1 (n*b.approveLike team i yes w/1000)
    let yes := votes.countP (·.2)
    let passed := s.living.length < 2*yes
    s := s.note (.team lead team yes passed)
    if passed then
      s := r.seated b {s with pair := team} lead mate
      s := refill s r.draw
      let hand := s.pile.take r.draw
      let k := hand.count true
      let (h1,h2) := (!b.spoils.testBit (s.card lead),!b.spoils.testBit (s.card mate))
      let p := r.passed h1 k
      -- A partner with a choice enacts the card of its team.
      let good := if h2 then 0 < p else r.pass ≤ p
      let (g,x) := (r.good-s.score.getD 0 0,r.bad-s.score.getD 1 0)
      let cells := #[r.risk g x false false,r.risk g x false true,r.risk g x true false,r.risk g x true true]
      s := s.public_ (soft := true) fun w =>
        let q := cells.getD ((if b.spoils.testBit (w.card lead) then 0 else 2)+(if b.spoils.testBit (w.card mate) then 0 else 1)) 500
        max 1 (if good then 1000-q else q)
      if !good then
        -- Both say how many good cards passed. A liar says a number that hides it, so two different numbers show a liar.
        let one := if h1 then p else 0
        let two := if h2 then p else 0
        if one != two then s := s.public_ (soft := true) fun w => if b.isHonest (w.card lead) && b.isHonest (w.card mate) then 20 else 1000
      let left := (List.replicate k true ++ List.replicate (hand.length-k) false).erase good
      s := (({s with pile := s.pile.drop r.draw, trash := left ++ s.trash}).note (.decree lead mate good)).gain (if good then 0 else 1)
      if !good then s := r.power b s (s.score.getD 1 0)
      return s
    let next := Turns.after? s.seats s.here s.lead
    s := {s with lead := next.getD s.lead}
  s := refill s 1
  let good := s.pile.head?.getD true
  return {(s.gain (if good then 0 else 1)) with pile := s.pile.drop 1}

def phase (name : String := "election") : Phase := {
  name, run := r.play, seconds := fun _ => r.seconds
  faults := fun _ n => (if r.pass = 0 || r.draw ≤ r.pass then [.phase name "the leader must draw more than it passes, and pass at least one"] else []) ++
    (if r.good+r.bad < r.draw then [.phase name "the pile is smaller than a hand"] else []) ++ if r.terms && n < 4 then [.phase name "no partner is left for four or fewer seats"] else []}
end DecreeRule

/-- The leader shows the team of the seat that it fears most to itself. Use it for `DecreeRule.power`. -/
def inspect (b : Book) (s : State) : State :=
  let v := s.view s.lead
  let fears := v.fears b
  let (i,dice) := pickBest v.others (fun i => let f := fears.getD i 0; if f < 500 then f else 1000-f) s.dice
  let s := {s with dice}
  match i with
  | some i => s.tell s.lead {fact := .one i (b.teams.getD (b.cast.role (s.card i)).team 0)}
  | none => s

/-- The leader removes the seat that it fears most. A liar removes the most suspicious stranger. -/
def execute (reveal : Reveal) (b : Book) (s : State) : State :=
  let v := s.view s.lead
  let (i,dice) := elect b v v.others false s.dice
  let s := {s with dice}
  match i with | some i => (s.leave i .power).expose b i reveal | none => s

end Gamelib.Masquerade
