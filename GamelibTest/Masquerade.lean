import Gamelib.Simulation.Masquerade

/-! Six different games with secret roles, boundary cases of each rule and one broken input for each check. All names and numbers are only for these tests. -/

namespace GamelibTest.Masquerade
open Gamelib Gamelib.Masquerade Gamelib.Lab

def all (k : Skill) : Levels := fun _ _ => k
/-- Honest players have one skill and all others another one. -/
def split (g : Masquerade) (honest others : Skill) : Levels := fun _ c => if g.cast.honest c then honest else others

/-- The teams and roles of the first game. -/
def nightCast : Cast := {
  teams := #[⟨"town",true⟩,⟨"pack",false⟩,⟨"fool",false⟩]
  roles := #[{name := "baker", team := 0},{name := "wolf", team := 1, sees := [["wolf","shade"]], acts := [Act.strike]},{name := "shade", team := 1, sees := [["wolf","shade"]], acts := [Act.strike,Act.block]},
    {name := "seer", team := 0, acts := [Act.look [["wolf","shade"]]]},{name := "medic", team := 0, acts := [Act.guard]},{name := "fool", team := 2, courts := true}]}

/-! ## Facts, beliefs and deals -/

def w0 : World := .of #[0,1,2,1]
#guard Fact.holds w0 (.count [1,3] 2 2 2)
#guard !Fact.holds w0 (.count [0,2] 2)
#guard Fact.holds w0 (.count [0,2] 2 0 0)
#guard Fact.holds {w0 with moves := [(0,3)]} (.moved 3 0)
#guard !Fact.holds w0 (.moved 3 0)
-- All different deals of two equal cards and one other card, and then the limit.
#guard (deals (fun _ _ => true) 10 3 0 #[2,1] #[] #[]).size = 3
#guard (deals (fun _ _ => true) 1 3 0 #[2,1] #[] #[]).size = 2
-- The formula for the number of deals agrees with the list of all deals: for an observer, for a role that sees partners and for one that sees nothing.
#guard
  let b := nightCast.book
  let cards := #[3,2,1,4,0,0,5]
  let count (seat : Option (Nat × Nat)) := (b.mind {worlds := 100000} 7 cards seat (fun j => (b.sees.getD 1 #[]).getD (cards.getD j 0) 0) (.ofSeed 0)).1.worlds.size
  let counts := #[2,1,1,1,1,1]
  count none = 2520 && b.ways counts none = 2520 && count (some (2,1)) = 60 && b.ways counts (some (2,1)) = 60
#guard (dealOne (fun _ _ => false) 2 #[0,1] (.ofSeed 1)).1.isNone

def two : Memory := {worlds := #[.of #[0,1],.of #[1,0]], weights := #[Memory.full,Memory.full]}
#guard two.share (·.card 0 == 0) = 500
#guard (two.learn fun w => if w.card 0 = 0 then 1000 else 250).share (·.card 0 == 0) = 800
-- Evidence that no world explains changes nothing except the counter.
#guard let m := two.learn fun _ => 0; m.weights == two.weights && m.lost == 1
-- A fact with the chance one half gives one bit. An uncertain note gives none.
#guard (two.hear {fact := .one 0 1}).learned = 1000 && (two.hear {fact := .one 0 1}).share (·.card 0 == 0) = 1000
#guard (two.hear {fact := .one 0 1, sure := 500}).learned = 0
#guard ((two.learn fun w => w.card 0).belief).worlds == [World.of #[1,0]]
#guard two.chances 2 2 == #[500,500]

/-! ## 1. Nights: an order, a block, protection, an investigation, a role that wants the vote -/

def fool : Goal := .outcome "fool out" "fool" fun _ s i => s.log.any fun (_,_,e) => e == .left i .vote
def nights : Masquerade := {
  name := "nights", sizes := [5,6,7,8,9]
  cast := nightCast
  cards := fun n => ["wolf","seer","medic"] ++ (if 7 ≤ n then ["shade"] else []) ++ (if 8 ≤ n then ["fool"] else []) ++ List.replicate (n-3-(if 7 ≤ n then 1 else 0)-(if 8 ≤ n then 1 else 0)) "baker"
  round := [({} : NightRule).phase,({} : TalkRule).phase,({tie := some .nobody, pass := true} : VoteRule).phase]
  goals := [fool,.team "town" 0 fun b s => Goal.gone b s (·.hunters),.team "pack" 1 fun b s => Goal.parity b s (·.hunters)]}
#guard nights.issues == []

def book : Book := nights.cast.book
/-- Seats: seer, shade, wolf, medic, baker. -/
def cards : Array Nat := #[3,2,1,4,0]
def dark : Night := {day := 1, alive := .replicate 5 true, cards, thinks := cards, marks := .replicate 5 0, hits := .replicate 5 0, saves := .replicate 5 0, blocked := .replicate 5 false}
/-- Fixed targets for each action. -/
def plan (block strike look guard : Nat) (_ : Nat) (a : Act) (_ : List Nat) (d : Dice) : List Nat × Dice :=
  ([if a.name == "block" then block else if a.name == "strike" then strike else if a.name == "look" then look else guard],d)
def night (block strike look guard : Nat) : Night := (resolve book 5 [] dark (plan block strike look guard) (.ofSeed 0)).1
def falls (n : Night) : List Nat := (List.range 5).filter (({} : NightRule).falls n)
-- The guard saves the seat, a blocked guard does not, and two wolves strike once together.
#guard falls (night 4 0 2 0) == []
#guard falls (night 3 0 2 0) == [0]
#guard (night 4 0 2 0).hits == #[1,0,0,0,0]
-- The investigation finds the wolf, and a blocked one finds nothing.
#guard (night 4 0 2 0).notes == #[(0,.one 2 (book.cast.group ["wolf","shade"]))]
#guard (night 4 0 4 0).notes == #[(0,.count [4] (book.cast.group ["wolf","shade"]) 0 0)]
#guard (night 0 4 2 0).notes == #[]
-- No target twice in a row, and no more uses than allowed.
#guard (Act.guard).options {dark with day := 2} 5 3 [(3,"guard",1,[0])] == [1,2,4]
#guard (Act.guard).options {dark with day := 3} 5 3 [(3,"guard",1,[0])] == [0,1,2,4]
#guard (resolve {book with acts := book.acts.map fun (r,a,g) => (r,{a with uses := some 1},g)} 5 [(2,"strike",1,[0])] {dark with day := 2} (plan 4 0 2 3) (.ofSeed 0)).1.hits == #[1,0,0,0,0]

/-! ## Votes -/

def seated (g : Masquerade) (l : Array Nat) (k : Skill := .expert) : State := g.seat g.cast.book l.size l (all k) (.ofSeed 1)
/-- Votes with fixed answers. -/
def ballot (tie : Option Tie) (votes : List (Option Nat)) (second : List (Option Nat) := []) (majority : Bool := false) : VoteRule :=
  {tie, majority, choose := fun _ v l _ d => (((if l.length < 4 && !second.isEmpty then second else votes).getD v.me none),d)}
def outs (r : VoteRule) : List Nat := let s := r.play book (seated nights cards); (List.range 5).filter (!s.here ·)
#guard outs (ballot (some .nobody) [some 1,some 0,some 1,some 1,some 2]) == [1]
#guard outs (ballot (some .nobody) [some 1,some 0,some 1,some 0,some 2]) == []
#guard outs (ballot (some .everybody) [some 1,some 0,some 1,some 0,some 2]) == [0,1]
#guard (outs (ballot (some .chance) [some 1,some 0,some 1,some 0,some 2])).length = 1
#guard outs (ballot (some .again) [some 1,some 0,some 1,some 0,some 2] [some 1,some 0,some 1,some 1,some 1]) == [1]
#guard outs (ballot (some .again) [some 1,some 0,some 1,some 0,some 2] [some 1,some 0,some 1,some 0,none]) == []
-- Nobody leads without a vote, against as many passes, or without more than half of the votes.
#guard outs (ballot (some .nobody) [none,none,none,none,none]) == []
#guard outs (ballot (some .nobody) [some 1,none,none,some 1,none]) == []
#guard outs (ballot (some .nobody) [some 1,some 0,some 1,some 2,none] [] true) == []
-- A tie without a rule stays open, and the report counts it.
#guard let s := (ballot none [some 1,some 0,some 1,some 0,some 2]).play book (seated nights cards); s.living.length = 5 && s.log.any fun (_,_,e) => e == .tied [0,1] false
-- A role with two votes.
#guard outs (ballot (some .nobody) [some 1,some 0,some 1,some 0,some 2]) == [] &&
  (let b := ({nights.cast with roles := nights.cast.roles.modify 3 ({· with ballots := 2})} : Cast).book
   !((ballot (some .nobody) [some 1,some 0,some 1,some 0,some 2]).play b (seated nights cards)).here 1)

/-! ## A player cannot read a hidden card -/

/-- Exchange two hidden cards that the seer cannot tell apart. Its view stays the same, so all its choices stay the same. -/
def hiddenSwap (a b : Array Nat) (i : Nat) : Bool :=
  let v (l : Array Nat) := (seated nights l).view i
  let (x,y) := (v a,v b)
  x.mind.weights == y.mind.weights && x.mind.worlds == y.mind.worlds && (speak true book x (.ofSeed 3)).1 == (speak true book y (.ofSeed 3)).1 && (elect book x x.others false (.ofSeed 3)).1 == (elect book y y.others false (.ofSeed 3)).1
#guard hiddenSwap #[3,2,1,4,0] #[3,4,1,2,0] 0
-- A wolf sees its partner, so for the wolf these two deals differ.
#guard !hiddenSwap #[3,2,1,4,0] #[3,4,1,2,0] 2
#guard ((seated nights #[3,2,1,4,0]).view 2).pals book == [1] && ((seated nights #[3,2,1,4,0]).view 0).pals book == []
/-- The targets of the wolf at seat 2 in forty nights. The wolf at seat 1 is its partner, and it has heard that seat 0 is the seer. -/
def strikes (mixes : Nat) (hides := true) : List Nat :=
  let v := ((seated nights #[3,2,1,4,0] {Skill.expert with mixes,hides}).tell 2 {fact := .one 0 (1 <<< 3)}).view 2
  (book.acts.toList.find? (·.2.1.name == "strike")).elim [] fun (_,a,_) => ((List.range 40).flatMap fun k => (prowl book a v [0,1,3,4] (.ofSeed k)).1).eraseDups
-- `mixes` moves the wolf from one kind of seat to all seats but the one of its partner. A wolf that does not hide never mixes, and the default is one half.
#guard (strikes 100).length = 3 && !(strikes 100).contains 1 && (strikes 0).length < 3 && strikes 100 false == strikes 0 false && (default : Skill).mixes = 50
/-- The choices depend on nothing but the view. -/
theorem same_view {s t : State} {i : Nat} (h : s.view i = t.view i) (d : Dice) : speak true book (s.view i) d = speak true book (t.view i) d := by rw [h]

/-! ## 2. Missions: secret cards, refused teams, a last guess -/

def envoys : Masquerade := {
  name := "envoys", sizes := [5,6,7,8,9,10]
  cast := {
    teams := #[⟨"crown",true⟩,⟨"plot",false⟩]
    roles := #[{name := "envoy", team := 0},{name := "watcher", team := 0, sees := [["plotter","dagger"]]},{name := "plotter", team := 1, sees := [["plotter","dagger"]]},{name := "dagger", team := 1, sees := [["plotter","dagger"]]}]}
  cards := fun n => let bad := (n+2)/3; ["watcher","dagger"] ++ List.replicate (bad-1) "plotter" ++ List.replicate (n-bad-1) "envoy"
  round := [({roles := false} : TalkRule).phase,
    ({size := fun n k => (if n < 7 then [2,3,2,3,3] else [2,3,3,4,4]).getD k 3+(if 8 ≤ n then 1 else 0), need := fun n k => if 7 ≤ n && k = 3 then 2 else 1, tries := 5} : MissionRule).phase,
    guess 1 "watcher" "found" fun s => s.score.getD 0 0 = 3]
  goals := [.team "guess" 1 fun _ s => s.flags.contains "found",.team "missions" 0 fun _ s => s.score.getD 0 0 = 3 && s.log.any fun (_,_,e) => e matches .named ..,.team "spoiled" 1 fun _ s => s.score.getD 1 0 = 3]
  limit := 5}
#guard envoys.issues == []
#guard spoilLike 1 2 = 0 && 0 < spoilLike 2 1 && spoilLike 0 0 = 1000
-- One spoiled card proves that the team holds a liar.
#guard
  let r : MissionRule := {size := fun _ _ => 2, tries := 1, vote := false, team := fun _ _ _ d => ([0,1],d), card := fun _ _ _ _ d => (true,d)}
  let s := r.play envoys.cast.book (seated envoys #[0,2,1,3,0])
  s.score.getD 1 0 = 1 && s.crowd.share (fun w => 2 ≤ w.card 0 || 2 ≤ w.card 1) = 1000
-- After the last refused team, the rule for it runs.
#guard let r : MissionRule := {size := fun _ _ => 2, tries := 3, accept := fun _ _ _ _ d => (false,d)}; let s := r.play envoys.cast.book (seated envoys #[0,2,1,3,0]); s.score.getD 1 0 = 1 && (s.log.countP fun (_,_,e) => e matches .team ..) = 3

/-! ## 3. A walk through rooms: tasks, a cooldown, witnesses, bodies -/

def walk : CrewRule := {rooms := #[[1,2,3],[0,4],[0,5],[0,6],[1,5],[2,4,6],[3,5]], secret := #[[],[6],[],[],[],[],[1]], sites := [1,2,4,5,6], cool := 12}
def ship : Masquerade := {
  name := "ship", sizes := [5,6,7,8,9,10]
  cast := {teams := #[⟨"crew",true⟩,⟨"stowaways",false⟩], roles := #[{name := "hand", team := 0},{name := "stowaway", team := 1, sees := [["stowaway"]]}]}
  cards := fun n => let bad := if n < 7 then 1 else 2; List.replicate bad "stowaway" ++ List.replicate (n-bad) "hand"
  prepare := CrewRule.tasks 6
  round := [walk.phase,({} : TalkRule).phase,({tie := some .nobody, pass := true} : VoteRule).phase]
  goals := [.team "caught" 0 fun b s => s.count b.liars = 0,.team "work" 0 fun _ s => worked s,.team "taken" 1 fun b s => Goal.parity b s (·.liars)]}
#guard ship.issues == []
#guard walk.toward 0 4 = 1 && walk.toward 4 4 = 4 && walk.toward 1 6 = 0
-- With an endless cooldown nobody falls, and the crew works.
#guard let s := ({walk with cool := 1000}).play ship.cast.book (ship.prepare ship.cast.book (seated ship #[1,0,0,0,0])); s.living.length = 5 && 0 < s.score.getD 2 0 && !s.log.any fun (_,_,e) => e matches .found ..
-- A killer that does not care about witnesses: a player who saw the strike knows the killer.
#guard (List.range 30).any fun k =>
  let s := ({walk with cool := 3, rash := 100}).play ship.cast.book {ship.prepare ship.cast.book (seated ship #[1,0,0,0,0]) with dice := .ofSeed k}
  s.living.any fun i => i != 0 && (s.minds.getD i {}).share (fun w => w.card 0 = 1) = 1000

-- Two killers who do not know each other can strike each other. Partners who see each other never do.
def strangers : Masquerade := {ship with cast := {ship.cast with roles := ship.cast.roles.modify 1 ({· with sees := []})}}
def betrayed (g : Masquerade) : Bool := (List.range 40).any fun k =>
  let s := ({walk with cool := 2}).play g.cast.book {g.prepare g.cast.book (seated g #[1,1,0,0,0]) with dice := .ofSeed k}
  !s.here 0 || !s.here 1
#guard betrayed strangers && !betrayed ship

/-! ## 4. An elected pair, a pile of decrees, powers -/

def law : DecreeRule := {
  good := 6, bad := 11
  seated := fun b s _ mate => if 3 ≤ s.score.getD 1 0 && some (s.card mate) == b.cast.find? "heir" then {s with flags := "seated" :: s.flags} else s
  power := fun b s k => if k = 2 then inspect b s else if k = 4 || k = 5 then execute .nothing b s else s}
def council : Masquerade := {
  name := "council", sizes := [5,6,7,8,9,10]
  cast := {teams := #[⟨"free",true⟩,⟨"order",false⟩], roles := #[{name := "citizen", team := 0},{name := "agent", team := 1, sees := [["agent","heir"]]},{name := "heir", team := 1}]}
  cards := fun n => let bad := (n-1)/2; "heir" :: List.replicate (bad-1) "agent" ++ List.replicate (n-bad) "citizen"
  prepare := fun _ s => law.fill s
  round := [({roles := false} : TalkRule).phase,law.phase]
  goals := [.team "heir seated" 1 fun _ s => s.flags.contains "seated",.team "good laws" 0 fun _ s => s.score.getD 0 0 = 5,.team "bad laws" 1 fun _ s => s.score.getD 1 0 = 6,
    .team "heir gone" 0 fun b s => s.count (b.cast.group ["heir"]) = 0]}
#guard council.issues == []
-- Two honest players enact a bad decree only from three bad cards: 165 of 680 hands. Liars make it more likely.
#guard law.risk 6 11 true true = 1000*165/680 && law.risk 6 11 true true < law.risk 6 11 false true && law.risk 6 11 false true ≤ law.risk 6 11 true false && law.risk 6 11 true false < law.risk 6 11 false false
-- No decree appears or vanishes.
#guard (List.range 20).all fun k =>
  let s := (List.range 12).foldl (fun s _ => law.play council.cast.book s) (council.prepare council.cast.book {seated council #[0,1,2,0,0] with dice := .ofSeed k})
  s.pile.length+s.trash.length+s.score.getD 0 0+s.score.getD 1 0 = 17

/-! ## 5. One night with exchanged cards and one vote -/

def voted (s : State) : Bool := s.log.any fun (_,_,e) => e matches .voted ..
def out (g : Group) (s : State) : Bool := (List.range s.seats).any fun i => !s.here i && g.testBit (s.card i)
def oneNight : Masquerade := {
  name := "one night", sizes := [4,5,6,7,8], middle := 3
  cast := {
    teams := #[⟨"inn",true⟩,⟨"imps",false⟩,⟨"grump",false⟩]
    roles := #[{name := "guest", team := 0},{name := "imp", team := 1, sees := [["imp"]]},{name := "reader", team := 0, acts := [Act.look [["imp"],["grump"]]]},{name := "thief", team := 0, acts := [Act.rob]},
      {name := "joker", team := 0, acts := [Act.mingle]},{name := "sleeper", team := 0, acts := [Act.dip]},{name := "grump", team := 2, courts := true}]}
  cards := fun n => ["imp","imp","reader","thief","joker","sleeper","grump"] ++ List.replicate (n-4) "guest"
  round := [({reveal := .nothing} : NightRule).phase,({rounds := 2} : TalkRule).phase,({tie := some .everybody} : VoteRule).phase]
  goals := [.outcome "grump out" "grump" (ends := true) fun _ s i => voted s && !s.here i,.team "imp out" 0 fun b s => voted s && out (b.teams.getD 1 0) s,
    .team "imps stay" 1 fun b s => voted s && (List.range s.seats).any fun i => (b.teams.getD 1 0).testBit (s.card i),
    .team "all honest" 0 fun _ s => voted s && s.living.length = s.seats,{name := "wrong guest", holds := fun _ s => voted s, wins := fun _ _ _ => false}]
  limit := 1}
#guard oneNight.issues == []
-- The thief knows its new card. The victim does not.
#guard
  let b := oneNight.cast.book
  let n := (resolve b 3 [] {dark with alive := .replicate 3 true, cards := #[3,1,0,0,0,0], thinks := #[3,1,0,0,0,0]} (fun _ _ _ d => ([1],d)) (.ofSeed 0)).1
  n.cards == #[1,3,0,0,0,0] && n.thinks == #[1,1,0,0,0,0] && n.notes == #[(0,.moved 0 1),(0,.one 1 2)]
-- After the night, the thief wants what its new card wants. It is almost sure of the card, because a joker could still move it.
#guard (List.range 20).all fun k =>
  let s := ({reveal := .nothing} : NightRule).play oneNight.cast.book {oneNight.seat oneNight.cast.book 5 #[3,1,0,2,0,1,4,5] (all .expert) (.ofSeed k) with day := 1}
  let v := s.view 0
  let p := v.mind.share fun w => w.card 0 == s.card 0; v.side == s.card 0 && 650 ≤ p && p < 1000

/-! ## 6. A duel with claims and challenges -/

def court : Bluff := {
  cards := [("tax",3),("thief",3),("blade",3),("envoy",3),("shield",3)], must := some (10,"revolt")
  moves := #[{name := "wage", gain := 1},{name := "grant", gain := 2, stops := ["tax"], open_ := true},{name := "revolt", cost := 7, strike := true},{name := "levy", claim := "tax", gain := 3},
    {name := "rob", claim := "thief", steal := 2, stops := ["thief","envoy"]},{name := "stab", claim := "blade", cost := 3, strike := true, stops := ["shield"]},{name := "trade", claim := "envoy", swap := 2}]}
#guard court.issues == [] && court.issues 8 == [.smallDeck 8]
#guard ({court with cards := court.cards ++ [("idol",1)]}).issues == [.useless "idol"]
#guard ({court with moves := court.moves.push {name := "beg", claim := "saint"}, must := some (10,"war")}).issues == [.unknownCard "beg" "saint",.unknownMove "war"]
#guard ({court with moves := #[{name := "levy", claim := "tax", gain := 3}], cards := [("tax",9)], must := none}).issues == [.noStrike,.noFree]
#guard ({court with cards := court.cards ++ [("tax",1)]}).issues == [.repeated "tax"]
def deskView : Bluff.View := {me := 0, own := [0,1], sizes := #[2,2], shown := [], coins := #[2,2], heard := #[[],[]]}
-- Two of thirteen unseen cards are the tax card: 1 - (11/13)(10/12) = 23/78. A claim makes it more likely, and three visible copies make it impossible.
#guard court.odds deskView 1 0 100 = 23000/78
#guard court.odds deskView 1 0 100 < court.odds {deskView with heard := #[[],[0]]} 1 0 30
#guard court.odds {deskView with own := [0,0], shown := [0]} 1 0 100 = 0
-- A trade and a lost card keep all cards.
#guard let s : Bluff.State := {hands := #[[0,1],[2,3]], coins := #[2,2], deck := [0,1,2,3,4,4], heard := #[[],[]], dice := .ofSeed 1}
  Bluff.total (Bluff.renew s 0 [0]) = 10 && Bluff.total (Bluff.lose s 0) = 10 && (Bluff.lose {s with hands := #[[3,1,1],[2]]} 0).open_ == [1]
-- An exchange makes and loses no card, also with equal cards in a large hand.
#guard let s : Bluff.State := {hands := #[[0,0,1,2]], coins := #[2], deck := [3,3,4], heard := #[[0]], dice := .ofSeed 1}
  let all (s : Bluff.State) := (s.hands.toList.flatten ++ s.deck).mergeSort
  [1,2,3,4,5].all fun n => let x := Bluff.exchange s 0 n; all x == all s && (x.hands.getD 0 []).length == 4 && x.heard == #[[]]
-- A game that ends in its last turn has a winner.
#guard let r := court.play 2 (fun _ => .regular) (.ofSeed 3); let last := {court with limit := r.turns}
  r.turns < court.limit && last.play 2 (fun _ => .regular) (.ofSeed 3) == r
#guard let l := court.trial 2 (fun _ => .regular) 100; l.all fun (r : Bluff.Result) => r.winner.isSome
#guard 7/10 < court.rate 2 .expert .novice 200 && 11/20 < court.rate 2 .expert .regular 400
-- If nobody doubts a claim, a false thief is always safe. A false blade against the last card still meets a challenge.
#guard court.alwaysSafe (court.trial 2 (fun _ => {Skill.novice with doubts := 0, slips := 0}) 60) == ["thief"]
-- If everybody doubts each claim, no lie stands.
#guard !(court.neverStands (court.trial 2 (fun _ => {Skill.novice with doubts := 201, slips := 0}) 300)).isEmpty

/-! ## Broken data -/

def broken (g : Masquerade) (i : Issue) : Bool := g.issues.contains i
def role (r : Role) : Masquerade := {nights with cast := {nights.cast with roles := nights.cast.roles.push r}}
#guard broken {nights with cast := {nights.cast with roles := #[]}} .noRole
#guard broken (role {name := "wolf", team := 0}) (.repeated "wolf")
#guard broken (role {name := "spy", team := 0, sees := [["wolff"]]}) (.unknown "spy" "wolff")
#guard broken (role {name := "spy", team := 0, acts := [Act.look [["wolff"]]]}) (.unknown "spy" "wolff")
#guard broken (role {name := "ghost", team := 7}) (.badTeam "ghost") && broken (role {name := "ghost", team := 7}) (.unused "ghost")
#guard broken {nights with sizes := [5,6], cards := fun n => if n = 5 then nights.cards 5 else []} (.noSet 6)
#guard broken {nights with sizes := []} (.noSet 0)
#guard broken {nights with cards := fun _ => nights.cards 5} (.badSet 6 6 5)
#guard broken {nights with cards := fun n => "wolff" :: (nights.cards n).drop 1} (.strange 5 "wolff")
#guard broken {nights with cards := fun n => .replicate n "baker"} (.oneTeam 5)
#guard broken {nights with goals := []} .noGoal && broken {nights with limit := 0} .noRounds
#guard broken {nights with round := [({tie := none} : VoteRule).phase]} (.noTie "vote")
#guard broken {envoys with round := [({size := fun _ _ => 6, tries := 0} : MissionRule).phase]} (.phase "mission" "mission 1 with 5 seats has a team of 6")
#guard broken {envoys with round := [({size := fun _ _ => 2, tries := 0} : MissionRule).phase]} (.phase "mission" "no rule for the last refused team")
#guard broken {envoys with round := [guess 1 "king" "x" fun _ => true]} (.phase "guess" "no role king")
#guard broken {council with round := [({law with pass := 3}).phase]} (.phase "election" "the leader must draw more than it passes, and pass at least one")
#guard broken {ship with round := [({walk with sites := [9]}).phase]} (.phase "walk" "no room [9]")
#guard broken {ship with round := [({walk with rooms := #[[1],[0],[]], secret := #[], sites := [1,2]}).phase]} (.phase "walk" "no way to the rooms [2]")
#guard broken {ship with round := [({walk with ticks := 5}).phase]} (.phase "walk" "the cooldown is longer than a walk")

/-! ## Whole games -/

def games : List (Masquerade × Nat) := [(nights,7),(envoys,7),(ship,7),(council,7),(oneNight,5)]
-- The same seed gives the same game, and each game has an end.
#guard games.all fun (g,n) => (List.range 3).all fun k => let r := g.play n (all .regular) (.ofSeed k); r.log == (g.play n (all .regular) (.ofSeed k)).log && r.why.isSome
-- Honest players win more if they are better, and each kind of game can be lost by both teams.
#guard games.all fun (g,n) =>
  let rate (k : Skill) := g.teamRate (g.trial n (split g k .regular) 150) 0
  rate .novice < rate .expert && 0 < rate .novice && rate .expert < 1

def town : List Result := nights.trial 7 (all .expert) 200
-- The seer learns, the baker does not, and a wolf knows its partner: one of six seats, so log 6 bits.
#guard 1 < (nights.bits town "seer").2 && (nights.bits town "baker") == (0,0) && (nights.bits town "wolf").1 = 2585/1000
#guard let (hit,luck) := nights.firstHit town; luck = 2/7 && luck < hit
#guard ((nights.endings town).map (·.2)).sum = 200 && nights.openTies town = 0
#guard let (first,most) := nights.away town; 0 < first && first ≤ most && most < 1
#guard 0 < nights.blind (nights.trial 7 (all .regular) 100) && nights.blind [] = 0
#guard (nights.firstLeavers town .night).any (· == ("wolf",0))
-- A liar can say everything, so no claim is a proof. If liars never claim a role, each claim shows an honest player.
#guard !(nights.tells town).any (· matches .proof _)
#guard (nights.tells (nights.trial 7 (split nights .expert {Skill.expert with lies := 0}) 100)).contains (.proof "seer")
-- A vote that removes nobody makes each false claim safe.
#guard let g := {nights with round := [({falls := fun _ _ => false} : NightRule).phase,({} : TalkRule).phase,({tie := some .nobody, out := fun _ s _ => s} : VoteRule).phase], limit := 2}
  (g.tells (g.trial 7 (all .expert) 60)).contains (.safe "baker")
-- Listeners who expect only liars never trust a claim more.
#guard let g := {nights with cast := {nights.cast with reading := {plain := 1000, strong := 1000, error := 1000}}}; (g.tells (g.trial 5 (all .expert) 60)).any (· matches .doubted _)
#guard nights.openTies (({nights with round := nights.round.dropLast ++ [({tie := none} : VoteRule).phase]}).trial 7 (all .novice) 40) ≠ 0

-- The seer matters. Without talk, a role that is only another name for a baker changes nothing, and the check finds it.
#guard let (gain,other) := nights.worth "seer" "baker" 0 7 (all .expert) 200; 1/20 < gain && 20 < other
def twins : Masquerade := {nights with round := nights.round.eraseIdx 1, cast := {nights.cast with roles := nights.cast.roles.push {name := "miller", team := 0}}, cards := fun n => (nights.cards n).map fun r => if r == "medic" then "miller" else r}
#guard (twins.idle (fun r => if r == "miller" || r == "seer" then some "baker" else none) 5 (all .novice) 40) == ["miller"]

-- A pack that cannot strike and must still survive wins at the end of a long game, but a town without votes has no hope from the start.
def doomed : Masquerade := {nights with round := [({falls := fun _ _ => false} : NightRule).phase], limit := 4, goals := [.team "end" 1 fun _ s => s.done]}
#guard (doomed.hopeless 5 (all .novice) 3 4) == [⟨0,1,0,4⟩,⟨1,1,0,4⟩,⟨2,1,0,4⟩]
#guard (nights.hopeless 5 (all .regular) 20 20).length < 15

end GamelibTest.Masquerade
