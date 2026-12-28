import Gamelib.Simulation.Masquerade.Night

/-! Talk and votes of a game with secret roles. Talk is a list of claims about roles and results. The listeners weigh each claim with the honesty that they expect from each possible role of the speaker.
This is no conversation: there is no tone, no argument and no question. -/

namespace Gamelib.Masquerade
open Lab

/-! ## Claims -/

/-- The seat and the card of a claim about the own role. -/
def Claim.role? (c : Claim) : Option Nat := match c.fact with
  | .count [j] g 1 1 false => if j == c.by_ && g == 1 <<< g.log2 then some g.log2 else none
  | _ => none

/-- The seat that a claim speaks against. `false` means that it speaks for the seat. -/
def Claim.against? (b : Book) (c : Claim) : Option (Nat × Bool) := match c.fact with
  | .count [j] g least most _ => if j == c.by_ then none else
    if 0 < least then some (j,g &&& b.honest == 0) else if most == 0 then some (j,b.honest &&& (g ^^^ b.honest) == 0) else none
  | _ => none

/-- The likelihood of a claim in a world, in thousandths. `odds` is the chance that an honest speaker makes just this exchange of cards, because a liar must name one of many too. A sample holds only
few worlds with a rare exchange, so an honest speaker with another exchange keeps a part of its weight. -/
def Claim.like (b : Book) (c : Claim) (w : World) (odds : Nat := 1000) : Nat :=
  let r := b.cast.reading
  let honest := b.isHonest (w.self c.by_)
  if c.fact matches .moved .. then if honest then if c.fact.holds w then 1000 else max r.error (odds*3/10) else max 1 (r.smear*odds/1000) else
  if honest then if c.fact.holds w then 1000 else max r.error (1000-min 1000 c.sure) else
  let k := match c.role? with
    | some card => if b.isStrong card then r.strong/max 1 b.strongs else r.plain/max 1 b.plains
    | none => match c.against? b with
      | some (j,bad) =>
        let pal := (b.cast.role (w.card j)).team == (b.cast.role (w.self c.by_)).team
        if bad == pal then r.betray else r.smear
      | none => r.smear
  1000-min 1000 c.sure*(1000-min 1000 k)/1000

/-- The likelihoods of a claim about one seat for all pairs of the card of the speaker and the card of that seat. The answer is `none` if more than two cards matter. A table is much faster than
`Claim.like` for each world. In a game that moves cards, the first card and the present card differ, so there is no table. -/
@[noinline] def Claim.cells (b : Book) (c : Claim) : Option (Nat × Array Nat) := match c.fact with
  | .count [j] _ _ _ _ => if b.moves then none else
    let n := b.cast.roles.size
    some (j,(Array.range (n*n)).map fun k =>
      let cards := ((Array.replicate (max c.by_ j+1) 0).set! j (k%n)).set! c.by_ (if j == c.by_ then k%n else k/n)
      c.like b (.of cards))
  | _ => none

/-- Say something in public. All others weigh it, and the log records the trust of an outside observer. -/
def State.say (s : State) (b : Book) (c : Claim) : State :=
  let trust (s : State) := s.crowd.share fun w => b.isHonest (w.self c.by_)
  let n := b.cast.roles.size
  let next := match c.cells b with
    | some (j,cells) => s.public_ (fun w => cells.getD (w.card c.by_*n+w.card j) 0) (soft := true) (but := some c.by_)
    | none =>
      let odds := if c.fact matches .moved .. then 1000*s.crowd.share (fun w => b.isHonest (w.self c.by_) && c.fact.holds w)/max 1 (trust s) else 1000
      s.public_ (c.like b · odds) (soft := true) (but := some c.by_)
  {next with said := next.said.push c}.note (.said c (c.fact.holds s.world) (trust s) (trust next))

/-- A result that a liar can invent for a role: a group of its investigation that looks bad. -/
def Book.fake (b : Book) (card : Nat) : Option Group := (b.acts.findSome? fun (r,a,groups) => if r == card && a.want == .learn then groups.find? fun g => g &&& b.honest == 0 && g != 0 else none)

/-- The usual talk of a computer player. An honest strong role hides until it found a foe, is in danger or the third round begins. Then it tells its role and all results. A liar claims a plain role or a
strong one with an invented result against a stranger. Each player can accuse the seat that it fears most. Without `roles`, the players only accuse. -/
def speak (roles : Bool) (b : Book) (v : View) (dice : Dice) : List Claim × Dice := Id.run do
  let k := v.mind.skill
  let others := v.others
  let side := v.side
  let fears := v.fears b
  let shade := v.shade b
  let mut dice := dice
  let mut out : List Claim := []
  let claim (fact : Fact) (sure : Nat := 1000) : Claim := {by_ := v.me, fact, sure}
  let accuse := 300
  if b.isHonest side then
    let known := others.filter fun i => 995 ≤ fears.getD i 0 && (v.shown.getD i none).isNone
    if roles then
      let mine := claim (.one v.me (1 <<< v.own))
      let usual := meanOf (v.me :: others) shade
      let danger := usual*5/4 < shade.getD v.me 0
      let results := (v.mind.notes.toList.filter fun n => !v.hasSaid n.fact).map fun n => claim n.fact n.sure
      if b.isStrong v.own then
        if !k.hides || !known.isEmpty || danger || 3 ≤ v.day || b.moves then
          out := (if v.hasSaid mine.fact then [] else [mine]) ++ results
          if 995 ≤ usual || b.moves then out := out else
            out := out ++ ((known.filter fun i => !results.any fun c => (c.against? b) == some (i,true)).map fun i => claim (.one i (b.foe side))).filter (!v.hasSaid ·.fact)
      else
        let (yes,d) := dice.chance k.open_
        dice := d
        if yes && !v.hasSaid mine.fact then out := [mine]
        out := out ++ results
    if out.length < 2 && 0 < k.listens then
      let (i,d) := pickBest others (fears.getD · 0) dice
      dice := d
      if let some i := i then
        let fact := Fact.one i (b.foe side)
        if meanOf others fears+100 ≤ fears.getD i 0 && !v.hasSaid fact then out := out ++ [claim fact accuse]
  else
    let pals := v.pals b
    let strangers := others.filter (!pals.contains ·)
    let (go,d) := dice.chance k.lies
    dice := d
    let (target,d) := pickBest strangers (shade.getD · 0) dice
    dice := d
    if roles && go then
      let cards := (v.mind.worlds.getD 0 default).start.toList
      let taken := others.filterMap (v.claimed ·)
      let role := v.claimed v.me
      let mut role' := role.getD v.own
      if role.isNone then
        let plain := cards.filter fun c => b.isHonest c && !b.isStrong c
        let strong := cards.filter fun c => b.isStrong c && !taken.contains c
        let (bold,d) := dice.chance (if k.hides then 40 else 20)
        let pool := if (bold && !strong.isEmpty) || plain.isEmpty then strong else plain
        let (l,d) := some_ pool 1 d
        dice := d
        if let some c := l.head? then
          role' := c
          out := [claim (.one v.me (1 <<< c))]
      if let (some g,some i) := (b.fake role',target) then
        let fact := Fact.one i g
        if b.isHonest role' && !v.said.any fun c => c.by_ == v.me && c.against? b == some (i,true) then out := out ++ [claim fact]
    if out.isEmpty then
      let (yes,d) := dice.chance 50
      dice := d
      if let (true,some i) := (yes,target) then
        let fact := Fact.one i b.liars
        if !v.hasSaid fact then out := [claim fact accuse]
  return (out,dice)

/-- Rounds of talk. Each living seat speaks once in each round, from the lead on. -/
structure TalkRule where
  rounds : Nat := 1
  /-- Players can tell roles and results. Without it, they only accuse. -/
  roles : Bool := true
  ghosts : Bool := false
  /-- Seconds for one speaker. -/
  each : Nat := 20
  say : Book → View → Dice → List Claim × Dice := speak roles

def TalkRule.play (r : TalkRule) (b : Book) (s : State) : State := Id.run do
  let mut s := s
  for _ in [0:r.rounds] do
    for i in Turns.around s.seats s.lead do
      if s.here i || r.ghosts then
        let (l,dice) := r.say b (s.view i) s.dice
        s := {s with dice}
        for c in l do s := s.say b {c with by_ := i}
    -- Silence says something too: a strong role has a reason to hide.
    if r.roles && s.day ≤ 1 && !b.moves then
      let table := s
      let quiet := s.living.filter fun i => !table.said.any fun c => c.by_ == i && c.role?.isSome
      let k := b.cast.reading.quiet
      for i in quiet do s := s.public_ (fun w => if b.isStrong (w.self i) then 1000 else k) (soft := true) (but := some i)
  return s

def TalkRule.phase (r : TalkRule) (name : String := "talk") : Phase := {name, run := r.play, ghosts := r.ghosts, seconds := fun s => r.rounds*r.each*(if r.ghosts then s.seats else s.living.length)}

/-! ## Votes -/

/-- What happens if several seats have the most votes. -/
inductive Tie where
  | nobody | everybody | chance
  /-- The leader decides with an own vote among the seats of the tie. -/
  | lead
  /-- Vote once more among these seats. After a second tie nobody leaves. -/
  | again
  deriving Repr, DecidableEq, Inhabited

/-- The usual vote. An honest player votes for the seat that it fears most, and it passes if this is no better than chance. A liar joins the vote against the most suspicious stranger, and it drops a
partner that is already lost. A player who wants the vote against itself votes by chance. -/
def elect (b : Book) (v : View) (options : List Nat) (pass : Bool) (dice : Dice) : Option Nat × Dice :=
  let k := v.mind.skill
  let (bad,dice) := slip k dice
  let side := v.side
  if bad || b.courts.testBit side then let (l,dice) := some_ options 1 dice; (l.head?,dice) else
  if b.isHonest side then
    let fears := v.fears b
    let (i,dice) := pickBest options (fears.getD · 0) dice
    if pass && k.hides && i.all fun i => fears.getD i 0 ≤ meanOf options fears+50 then (none,dice) else (i,dice)
  else
    let shade := v.shade b
    let pals := v.pals b
    let strangers := options.filter (!pals.contains ·)
    let l := if k.reads then strangers ++ options.filter fun i => pals.contains i && 900 ≤ shade.getD i 0 else strangers
    if l.isEmpty && pass then (none,dice) else pickBest (if l.isEmpty then options else l) (shade.getD · 0) dice

/-- The rules of a vote. `tie` has no default, because a game must decide it. `again` is only for the second vote of a tie. -/
structure VoteRule where
  tie : Option Tie
  reveal : Reveal := .role
  /-- A player can vote for nobody. If nobody has the most votes, no seat leaves. -/
  pass : Bool := false
  /-- A seat needs more than half of all votes. -/
  majority : Bool := false
  open_ : Bool := true
  /-- Seats that left still vote. -/
  ghosts : Bool := false
  seconds : Nat := 60
  choose : Book → View → List Nat → Bool → Dice → Option Nat × Dice := elect
  /-- The effect on the chosen seats. The default removes them. -/
  out : Book → State → List Nat → State := fun _ s l => l.foldl (·.leave · .vote) s

/-- The likelihood that a player with the card `a` votes against the card `c`. A liar seldom votes against its partner. -/
def Book.ballotLike (b : Book) (a c : Nat) : Nat :=
  let bad := (b.foe a).testBit c
  if b.isHonest a then if bad then 1000 else 750 else if bad then 950 else 400

/-- The seats with the most votes, and the number of these votes. -/
def leaders (votes : Array Nat) : List Nat × Nat :=
  let top := votes.foldl max 0
  if top = 0 then ([],0) else ((List.range votes.size).filter fun i => votes.getD i 0 == top,top)

/-- Without a vote nobody leads, and each leader has the greatest number of votes. -/
theorem leaders_top {votes : Array Nat} {i : Nat} (h : i ∈ (leaders votes).1) : votes.getD i 0 = votes.foldl max 0 ∧ i < votes.size := by
  unfold leaders at h
  simp only at h
  split at h
  · simp at h
  · simp only [List.mem_filter,List.mem_range,beq_iff_eq] at h
    exact ⟨h.2,h.1⟩

/-- One count: the votes of each voter, the leaders and the changed table. -/
def VoteRule.count (r : VoteRule) (b : Book) (s : State) (options : List Nat) : State × List Nat × Bool := Id.run do
  let before := s
  let mut s := s
  let mut votes := Array.replicate s.seats 0
  let mut none_ := 0
  let mut all := 0
  let mut ballots : List (Nat × Nat) := []
  for i in [0:s.seats] do
    if s.here i || r.ghosts then
      let v := before.view i
      let mine := options.filter (· != i)
      let (x,dice) := r.choose b v mine r.pass s.dice
      s := {s with dice}
      let k := (b.cast.role (s.start.getD i 0)).ballots
      all := all+k
      let fears := if v.mind.skill.listens = 0 || !b.isHonest v.own then #[] else v.fears b
      let base := meanOf mine fears
      s := s.note (.voted i x (match x with | some j => fears.getD j 0 | none => 0) base)
      match x with
      | some j => votes := votes.modify j (·+k); ballots := (i,j) :: ballots
      | none => none_ := none_+k
  if r.open_ then
    let slips := ballots
    let n := b.cast.roles.size
    let cells := (Array.range (n*n)).map fun k => b.ballotLike (k/n) (k%n)
    s := s.public_ (soft := true) (readers := true) fun w => slips.foldl (init := 1000) fun x (i,j) => max 1 (x*cells.getD (w.self i*n+w.card j) 0/1000)
  let (l,top) := leaders votes
  if top ≤ none_ || (r.majority && 2*top ≤ all) then return (s,[],false)
  return (s,l,true)

def VoteRule.play (r : VoteRule) (b : Book) (s : State) : State := Id.run do
  let (s',l,_) := r.count b s s.living
  let mut s := s'
  let mut l := l
  if 1 < l.length then
    s := s.note (.tied l r.tie.isSome)
    match r.tie with
    | none | some .nobody => l := []
    | some .everybody => pure ()
    | some .chance => let (k,s') := s.roll l.length; s := s'; l := l.drop k |>.take 1
    | some .lead =>
      let (x,dice) := r.choose b (s.view s.lead) l false s.dice
      s := {s with dice}
      l := x.toList
    | some .again =>
      let (s',l',_) := r.count b s l
      s := s'
      l := if l'.length = 1 then l' else []
  s := r.out b s l
  for i in l do if !s.here i then s := s.expose b i r.reveal
  return s

def VoteRule.phase (r : VoteRule) (name : String := "vote") : Phase := {
  name, run := r.play, ghosts := r.ghosts, seconds := fun _ => r.seconds
  faults := fun _ _ => if r.tie.isNone then [.noTie name] else []}

end Gamelib.Masquerade
