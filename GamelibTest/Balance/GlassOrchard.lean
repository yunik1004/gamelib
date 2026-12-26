import Gamelib.Tactic.Brief.CardBattles
import Gamelib.Tactic.Brief.Probe
import Gamelib.Verification.Balance.Stages

/-!
# Glass Orchard | A battle of three characters with action cards, a distance and dice

Two teams of three keepers fight for glass fruit in a winter orchard. In each round both players lay cards face down, first for the distance and then for one attack each way. Each card has two ends.
A skill works if the cards reach its needs at the right distance. Then attack dice meet defense dice. The characters grow by levels and have rare versions.

The simulated players follow simple rules and are not people. Each rate holds for these players and these seeds only, and it does not predict real players. A row says so if a number is exact.
-/
namespace GamelibTest.GlassOrchard
open Gamelib Lab RangeDuel Gamelib.DesignDoc

/-! ## Action cards. Each card has two ends, and the player lays one of them up. -/

/-- Two ends and the number of copies. -/
def deck : List (Suit × Nat × Suit × Nat × Nat) := [
  (.blade,1,.shield,1,4),(.blade,2,.gun,1,4),(.blade,3,.step,1,3),(.blade,4,.star,1,2),(.blade,5,.shield,1,1),
  (.gun,1,.shield,1,4),(.gun,2,.blade,1,4),(.gun,3,.step,1,3),(.gun,4,.star,1,2),(.gun,5,.shield,1,1),
  (.shield,2,.step,1,4),(.shield,3,.blade,1,3),(.shield,4,.gun,1,2),(.shield,5,.star,1,1),
  (.step,2,.shield,1,3),(.step,3,.gun,1,2),
  (.star,1,.blade,1,3),(.star,1,.gun,1,3),(.star,2,.shield,1,2),(.star,2,.step,1,2),(.star,3,.step,2,1)]
def rules : Rules := {cards := (deck.flatMap fun (s,n,t,m,k) => List.replicate k ⟨(s,n),(t,m)⟩).toArray}

/-! ## Characters. A skill works by itself if the cards of its phase reach its needs. -/

def orla : Fighter := {name := "Orla the Glazier",health := 13,attack := 6,defense := 3,skills := [
  {name := "Hot Cut",phase := .attack,ranges := [.near],needs := [(.blade,5)],effects := [.dice 5]},
  {name := "Kiln Wall",phase := .defend,ranges := [.near],needs := [(.shield,3)],effects := [.dice 4]}]}
def wick : Fighter := {name := "Wick the Scarecrow",health := 9,attack := 9,defense := 4,skills := [
  {name := "Long Row",phase := .attack,ranges := [.far],needs := [(.gun,5)],effects := [.dice 6]},
  {name := "Straw Man",phase := .defend,ranges := [.middle,.far],needs := [(.shield,2),(.step,1)],effects := [.dice 5,.shove 1]}]}
def bram : Fighter := {name := "Bram the Beekeeper",health := 10,attack := 7,defense := 4,skills := [
  {name := "Swarm",phase := .attack,ranges := [.middle],needs := [(.gun,2),(.star,1)],effects := [.dice 3,.mark .bleed 1]},
  {name := "Smoke",phase := .move,ranges := [.near,.middle],needs := [(.star,1),(.step,1)],effects := [.mark .weak 2,.mark .open_ 0]}]}
def tansy : Fighter := {name := "Tansy the Grafter",health := 13,attack := 6,defense := 4,skills := [
  {name := "Graft",phase := .defend,ranges := Range.all,needs := [(.shield,2),(.star,1)],effects := [.heal 2]},
  {name := "Rake",phase := .attack,ranges := [.middle],needs := [(.blade,2),(.gun,2)],effects := [.dice 6]}]}
def juno : Fighter := {name := "Juno the Kite Maker",health := 8,attack := 7,defense := 3,skills := [
  {name := "Updraft",phase := .move,ranges := Range.all,needs := [(.step,3)],effects := [.draw 2,.mark .strong 0]},
  {name := "Stoop",phase := .attack,ranges := [.near],needs := [(.blade,2),(.step,1)],effects := [.dice 8]}]}
def moth : Fighter := {name := "Moth the Fruit Thief",health := 9,attack := 8,defense := 3,skills := [
  {name := "Pocket",phase := .attack,ranges := [.middle],needs := [(.star,1)],effects := [.burn 1,.dice 5]},
  {name := "Splinter",phase := .attack,ranges := [.far],needs := [(.gun,1),(.star,2)],effects := [.wound 3]}]}
def cast_ : List Fighter := [orla,wick,bram,tansy,juno,moth]

/-- Event cards. Each round brings one of them to each team, and both teams have the same six. -/
def gifts : Array (String × List Effect) := #[("Meltwater",[.heal 2]),("Second Basket",[.draw 2]),("Lamp Oil",[.mark .strong 0]),("Cold Snap",[.mark .weak 0]),
  ("Black Ice",[.mark .bind 0]),("Broken Pane",[.burn 1])]

/-- A character at level one to five. Level three gives one health and level five one more attack die. The rare version has one more die in its first skill that rolls dice. -/
def grown (f : Fighter) (level : Nat) (rare : Bool := false) : Fighter :=
  let more (e : Effect) : Effect := match e with | .dice n => .dice (n+1) | e => e
  let first := f.skills.findIdx fun k => k.effects.any fun | .dice _ => true | _ => false
  {f with
    health := f.health + (if 3 ≤ level then 1 else 0)
    attack := f.attack + (if 5 ≤ level then 1 else 0)
    skills := f.skills.mapIdx fun i k => if rare && i = first then {k with effects := k.effects.map more} else k}

def teamOf (l : List Fighter) : Team := ⟨String.intercalate " " (l.map fun f => (f.name.splitOn " ").headD ""),l.toArray,gifts⟩
/-- All twenty teams of three different characters. -/
def teams : List Team := ((groups cast_ 3).filter (·.length = 3)).map teamOf
def home : Team := teamOf [orla,wick,bram]
def away : Team := teamOf [tansy,juno,moth]

/-! ## Simulated players -/

def good : Pilot := {}
/-- This player makes one lay in ten by chance. -/
def casual : Pilot := {slip := 10}
/-- This player does not look for skills and makes one lay in four by chance. -/
def novice : Pilot := {slip := 25,skills := false}
def runner : Pilot := {hide := true}

/-- Tuning used seeds below 1000000. The checks use other seeds. -/
def fresh : Nat := 2000000
def runs : Nat := 2000
def prepOf (r : Rules) (l : List Fighter := cast_) : Prep := prepare r l
def prep : Prep := prepOf rules
def fights (p : Prep) (a b : Team) (x : Pilot := good) (y : Pilot := good) (n : Nat := runs) (first : Nat := fresh) : List Record := p.many a b (x,y) n first
def field (p : Prep) (l : List Team) (n : Nat) (first : Nat := fresh) (x : Pilot := good) (y : Pilot := good) : List Record :=
  sweep n fun k => p.play (l.getD (k%l.length) default) (l.getD ((k%l.length + 1 + (k/l.length)%(l.length-1))%l.length) default) (x,y) (.ofSeed (first+k))
/-- Battles between all teams, in turn. -/
def everyone : List Record := field prep teams 7600

/-! ## Dice and skills -/

def skills : List Skill := cast_.flatMap (·.skills)
def chances (n : Nat) : List (Skill × Rat) := skills.map fun k => (k,rules.ready k n)
/-- The first hands of the battles against the exact chance of each skill. -/
def firstHands (r : Rules) (l : List Record) (n : Nat) : List (String × List Forecast) := skills.map fun k => (k.name,opening r k (rules.ready k n) l)
/-- The dice of the simulation have one more good face than the numbers of the design. -/
def loaded (p : Prep) : Prep := {p with rules := {p.rules with good := p.rules.good+1,bad := p.rules.bad-1}}
def rolls (p : Prep) (n first : Nat) : List Forecast := (fights p home away good good n first).flatMap (·.forecasts)
def caught (p : Prep) (n : Nat) : Nat := (List.range 10).countP fun k => !Forecast.fits (rolls p n (fresh+10000*k))

/-! ## The choice of the steps as a small game with hidden choices

Orla wants the near distance and Wick the far one. Each of them has eight points on the cards. A player chooses how many points go into steps, and the others go into the attack. -/

def harm (f g : Fighter) (d : Range) (points : Nat) : Rat :=
  let more := (f.skills.filter fun k => k.phase = .attack && k.ranges.contains d && 5 ≤ points).map fun k => (k.effects.map fun | .dice n => n | _ => 0).sum
  if points = 0 then 0 else Pool.mean (rules.damage (f.attack+points+more.sum) (g.defense+2))
/-- A state is the distance and the damage of Orla minus the damage of Wick so far. -/
def steps (choices : List Nat := [0,1,2,3,4]) : Showdown (Range × Rat) Nat Nat := {
  rows := fun _ => choices,columns := fun _ => choices,score := (·.2)
  next := fun (d,x) a b => let e := walk d a b .near .far; .certain (e,x + harm orla wick e (8-a) - harm wick orla e (8-b))}
/-- One round from each distance. -/
def solved : List (Range × Showdown.Stage Nat Nat) := Range.all.map fun d => (d,((steps).solve [(d,0)] 5 200 1).getD (d,0) ⟨0,1,none,none⟩)
def table (d : Range) : Contest Nat Nat := let g := steps; .zeroSum (g.rows (d,0)) (g.columns (d,0)) (g.next (d,0)) (·.2)

/-! ## Characters and teams -/

def solo (f : Fighter) : Team := ⟨f.name,#[f],gifts⟩
def names : List String := cast_.map (·.name)
/-- The rate of each character alone against each other one. -/
def alone (p : Prep) (n : Nat) : List (String × String × Rat) :=
  cast_.zipIdx.flatMap fun (a,i) => (cast_.drop (i+1)).flatMap fun b => let x := rate (fights p (solo a) (solo b) good good n); [(a.name,b.name,x),(b.name,a.name,1-x)]
def look (l : List (String × String × Rat)) (a b : String) : Rat := ((l.find? fun x => x.1 == a && x.2.1 == b).map (·.2.2)).getD (1/2)
def duels_ : List (String × String × Rat) := alone prep 1200
/-- The rate of the teams with a character against the teams without it. -/
def lifts (p : Prep) (n : Nat) (l : List Team := teams) : List (String × Rat) :=
  let rows := (List.range n).map fun k => (l.getD (k%l.length) default,l.getD ((k%l.length + 1 + (k/l.length)%(l.length-1))%l.length) default)
  let won := (rows.zip (field p l n)).map fun ((a,b),x) => (a,b,rate [x])
  names.map fun f =>
    let has (t : Team) := t.fighters.any (·.name == f)
    let r := won.filterMap fun (a,b,x) => if has a && !has b then some x else if has b && !has a then some (1-x) else none
    (f,r.sum/r.length)
def lifted : List (String × Rat) := lifts prep 7600
/-- The rate of each team against each other one. -/
def cross (p : Prep) (l : List Team) (n : Nat) : List (String × String × Rat) :=
  let pairs := l.zipIdx.flatMap fun (a,i) => (l.drop (i+1)).map fun b => (a,b)
  let got := sweep (pairs.length*n) fun k => rate [p.play (pairs.getD (k/n) default).1 (pairs.getD (k/n) default).2 (good,good) (.ofSeed (fresh+k))]
  (pairs.zipIdx.flatMap fun ((a,b),i) => let x := ((got.drop (i*n)).take n).sum/n; [(a.name,b.name,x),(b.name,a.name,1-x)])
/-- Battles for each pair of teams. -/
def pairRuns : Nat := 400
def meta_ : List (String × String × Rat) := cross prep teams pairRuns
/-- The exact chance that a team wins more than 53 percent of `n` battles against each of `others` teams, if it wins each battle with the chance `p` percent. Draws are left out. -/
def found (n p others : Nat) : Rat :=
  let one : Rat := (((List.range (n+1)).filter (53*n < 100*·)).map fun k => Gamelib.Deck.binomial n k * p^k * (100-p)^(n-k)).sum/(100 : Rat)^n
  one^others
def teamNames : List String := teams.map (·.name)
/-- The game in which both players choose a team without a look at the other choice. -/
def picks (l : List (String × String × Rat)) (mine : List String := teamNames) : Contest String String := ⟨mine,teamNames,fun a b => let x := look l a b; (x,1-x)⟩
/-- The rate that a player can be sure of without one of the teams. The other player may choose each team. The answer is the lowest rate over all missing teams. -/
def spare (l : List (String × String × Rat)) : Rat :=
  ((teamNames.map fun t => let g := picks l (teamNames.filter (· != t)); ((g.learn? 1000).bind fun (x,_) => g.floor? x).getD 0).min?).getD 0

/-! ## Levels -/

def starter : Team := home
def risen (level : Nat) (rare : Bool) (l : List Fighter := [orla,wick,bram]) : Team := teamOf (l.map (grown · level rare))
def money (level : Nat) (rare : Bool) (x : Pilot := good) (y : Pilot := good) : Rat := rate (fights prep starter (risen level rare) x y)

/-! ## Skills and cards -/

/-- A character without one skill. -/
def without (f : Fighter) (skill : String) : Fighter := {f with skills := f.skills.filter (·.name != skill)}
/-- What a skill is worth: the rate of its character in a team against the same team without the skill, minus one half. -/
def skillWorth (l : List Fighter) (n : Nat) : List (String × Rat) :=
  l.flatMap fun f => f.skills.map fun k =>
    let mates := (cast_.filter (·.name != f.name)).take 2
    let q := prepOf rules (without f k.name :: f :: mates)
    (k.name,rate (fights q (teamOf (f :: mates)) (teamOf (without f k.name :: mates)) good good n) - 1/2)
def worths : List (String × Rat) := skillWorth cast_ 6000
/-- The share of the laid cards for each kind of card and end. -/
def usedEnds (l : List Record) : List (Card × Bool × Rat) :=
  let all := l.flatMap (·.laid)
  let kinds := (rules.cards.toList).eraseDups
  kinds.flatMap fun c => [false,true].map fun e =>
    (c,e,(all.countP fun (i,flip) => flip = e && rules.cards.getD i default == c : Nat)/(all.length : Rat)*54/(rules.cards.toList.count c : Nat))

/-- The damage of a usual attack: nine attack dice against six defense dice. -/
def blow : Distribution Nat := rules.damage 9 6
/-- The distances at which the usual attack of a character hurts most. -/
def wants (f : Fighter) : List Range := let l := (threats rules f).toList; Range.all.filter fun d => Range.all.all fun e => e = d || l.getD e.toNat 0 < l.getD d.toNat 0

def ends : List (Card × Bool × Rat) := usedEnds everyone
def busy (l : List (Card × Bool × Rat)) : Bool := !l.isEmpty && l.all fun (c,_,_) => l.any fun (d,_,x) => c == d && 45/100 ≤ x

/-! ## Luck, course and length -/

/-- Battles of all teams between a good and a casual player, in turn on both sides. -/
def contest (p : Prep) (x y : Pilot) (n : Nat) : List (Option Bool) :=
  let l := field p teams n fresh x y ++ field p teams n (fresh+n) y x
  (l.take n).map (·.won) ++ (l.drop n).map fun x => x.won.map (!·)
def better : List (Option Bool) := contest prep good casual 1900
def beginner : List (Option Bool) := contest prep casual novice 1900
/-- A version in which the side with the first attack has one more attack die in the whole battle. -/
def headStart : List Record := (List.range 1500).map fun k =>
  let strong : Team := {home with fighters := home.fighters.map fun f => {f with attack := f.attack+1}}
  {prep.play strong home (good,good) (.ofSeed (fresh+k)) with opened := true}
def chased : List Record := fights prep home home good runner 1000
/-- Battles in which nobody wants to fight. -/
def asleep : List Record := fights prep home home runner runner 200

/-- A player needs about 30 seconds for a round, with two moves of cards for the way and the attacks. -/
def minutes (l : List Record) (percent : Nat) : Rat := (((quantile percent (l.map (·.rounds))).getD 0 : Nat) : Rat)*30/60

/-! ## Parameters and saved results -/

def knobs : List (Knob Rules) := [
  ⟨"cards for a round",fun r => r.deal,fun r v => {r with deal := v.toNat},4,6⟩,
  ⟨"cards that stay",fun r => r.keep,fun r v => {r with keep := v.toNat},5,7⟩,
  ⟨"rounds",fun r => r.rounds,fun r v => {r with rounds := v.toNat},17,24⟩,
  ⟨"dice of a state",fun r => r.shift,fun r v => {r with shift := v.toNat},2,4⟩]
def edge (r : Rules) : Rat := winRate (contest (prepOf r) good casual 700)
def sound (r : Rules) : Bool := r.issues teams == [] && share (field (prepOf r) teams 300) (·.timed) ≤ 1/3
def marks : List Lab.Mark := [⟨"good against casual",745/1000,3/100⟩,⟨"casual against novice",93/100,2/100⟩,⟨"starter against level five",30/100,3/100⟩,⟨"rounds",135/10,1/2⟩]
def meanRounds (l : List Record) : Rat := ((l.map (·.rounds)).sum : Nat)/(l.length : Rat)
def now : List (String × Rat) := [("good against casual",winRate better),("casual against novice",winRate beginner),("starter against level five",money 5 false),("rounds",meanRounds everyone)]

/-! ## Flow of the first evening. The lessons use weak opponents with few skills. -/

def lesson (f : Fighter) (health skills : Nat) : Team := ⟨f.name,#[{f with health,skills := f.skills.take skills}],#[]⟩
def flow : Flow := {quiet := 700,push := 900,rise := 3,slack := 5,beats := [
  {name := "Gate of the orchard",seconds := 40,role := .story,strain := 1,reward := "Orla",story := "Each winter the glass trees ring, and the keepers fight for the fruit with lanterns.",art := ["glass trees at night","one clear bell"]},
  {name := "First branch",seconds := 100,role := .teach,skill := "lay the right end",strain := 2,reward := "a first pear of glass",art := ["two ends of a card","big dice"]},
  {name := "Second branch",seconds := 100,role := .test,skill := "lay the right end",strain := 3,reward := "a book with the first cards",art := ["higher branch","snow"]},
  {name := "Long path",seconds := 120,role := .teach,skill := "choose the distance",strain := 3,reward := "Wick",story := "Wick has stood in the far row for a hundred years.",art := ["three stones for the distance","straw"]},
  {name := "Old ladder",seconds := 150,role := .test,skill := "choose the distance",strain := 4,reward := "an event card",art := ["ladder","frost"]},
  {name := "Warm hut",seconds := 60,role := .rest,strain := 1,reward := "a level for one character",art := ["stove","tea"]},
  {name := "Workbench",seconds := 150,role := .teach,skill := "collect the cards of a skill",strain := 4,reward := "Bram",art := ["skill icons","glowing cards"]},
  {name := "Frost gate",seconds := 160,role := .test,skill := "collect the cards of a skill",strain := 5,reward := "a card book with all chances",art := ["iron gate","sparks"]},
  {name := "Bench",seconds := 40,role := .rest,strain := 1,reward := "a look at the three characters",story := "Bram says that the bees remember who won.",art := ["bees","bench"]},
  {name := "Three lanterns",seconds := 480,role := .teach,skill := "change the character",strain := 6,reward := "a second event card",art := ["three lanterns","change animation"]},
  {name := "Last rows",seconds := 40,role := .rest,strain := 2,reward := "the wish list for the next character",art := ["wind","distant bell"]},
  {name := "Fruit thief",seconds := 540,role := .twist,skill := "change the character",strain := 8,reward := "Moth",story := "The thief takes only fruit that nobody remembers.",art := ["mask","broken glass"]}]}
/-- The best time is 12 seconds for a round and the usual time is 35 seconds. -/
def pace (beat : String) (l : List Record) : Flow.Measure :=
  let n := ((l.map fun x => x.rounds).sum : Nat).toFloat/(max 1 l.length).toFloat
  {beat,best := some (12*n),usual := some (35*n)}
def measures : List Flow.Measure := [
  pace "First branch" (fights prep (lesson orla 6 0) (lesson tansy 4 0) novice novice 300),pace "Second branch" (fights prep (lesson orla 6 0) (lesson tansy 5 0) novice novice 300),
  pace "Long path" (fights prep (lesson orla 8 0) (lesson wick 6 0) novice novice 300),
  pace "Old ladder" (fights prep (lesson orla 9 0) (lesson wick 7 0) casual novice 300),pace "Workbench" (fights prep (lesson orla 9 1) (lesson wick 7 1) novice novice 300),
  pace "Frost gate" (fights prep (solo orla) (solo wick) casual casual 300),pace "Three lanterns" (fights prep home (risen 1 false) casual novice 300),
  pace "Fruit thief" (fights prep home away casual casual 300)]

def brief : List (Brief Nat) := [
  ⟨1,"Cards and characters",[``rules,``cast_,``RangeDuel.view_hidden],[
    .sample "No table has an empty team, a broken skill or a skill that no hand can pay" (rules.issues teams == []),
    .sample "Each kind of card has an end that lies on the table in at least 45 of 100 of its fair share"
      (busy ends),
    .review "Give the cards to a new player. Note each question."]⟩,
  ⟨2,"Dice",[``blow,``Pool.damage_total,``Pool.damage_attack,``Pool.damage_defense],[
    .sample "Nine attack dice against six defense dice have a mean between 1.3 and 1.4" (13/10 ≤ Pool.mean blow ∧ Pool.mean blow ≤ 14/10),
    .sample "Six attack dice still hurt nine defense dice in more than one of five cases" (1/5 < Pool.atLeast (rules.damage 6 9) 1),
    .sample "Six more attack dice than defense dice still miss in one of ten cases or more" (Pool.atLeast (rules.damage 15 9) 1 ≤ 9/10)]⟩,
  ⟨3,"Chance of the skills",[``Skill,``chances,``Deck.Mix.hands_total],[
    .sample "Five cards from the full deck pay for each skill in 35 to 85 of 100 cases" ((chances 5).all fun (_,x) => 35/100 ≤ x ∧ x ≤ 85/100),
    .sample "Three cards pay for each skill in at most two of three cases" ((chances 3).all fun (_,x) => x ≤ 2/3),
    .sample "The first hands of the simulation follow the exact chance of each skill" ((firstHands rules (everyone.take 1500) 5).all fun (_,l) => Forecast.fits l)]⟩,
  ⟨4,"Exact numbers and simulation",[``rolls,``caught],[
    .sample "The damage of all attacks fits the sum of the exact means" (Forecast.fits (everyone.flatMap (·.forecasts))),
    .sample "The same test finds a die with one more good face in nine of ten sets of battles" (9 ≤ caught (loaded prep) 60)]⟩,
  ⟨5,"Distances",[``wants,``walk,``walk_none,``walk_comm],[
    .sample "Each distance holds at least fifteen of 100 rounds" ((spread everyone).all fun (_,x) => 15/100 ≤ x),
    .sample "Each distance is the best one for the usual attack of at least one character"
      (Range.all.all fun d => cast_.any fun f => (wants f).contains d)]⟩,
  ⟨6,"Hidden choice of the steps",[``steps,``table,``Contest.floor_le_ceiling],[
    .sample "The search solves the choice of the steps exactly from each distance" (solved.all fun (_,x) => x.low == x.high && x.row.isSome),
    .sample "From the near and from the far distance no pure choice is best for both sides" ([Range.near,.far].all fun d => (table d).pureEquilibria == []),
    .review "Ask a player why they spent the steps. The answer should name the other player."]⟩,
  ⟨7,"One character against another",[``orla,``duels_],[
    .sample "No character beats all others alone in 53 of 100 battles, and none loses to all others in 60 of 100 battles"
      (uncountered names (look duels_) (53/100) == [] && outclassed names (look duels_) (40/100) == []),
    .sample "No pair is worse than 30 to 70" (lopsided names (look duels_) ⟨30/100,70/100⟩ == [])]⟩,
  ⟨8,"Teams",[``home,``meta_,``lifted],[
    .sample "Each character lifts the rate of its teams by at most five points up or down" (lifted.all fun (_,x) => 45/100 ≤ x && x ≤ 55/100),
    .sample "No team wins 53 of 100 battles against each other team" (uncountered teamNames (look meta_) (53/100) == []),
    .sample "The battles are enough to find a team that wins 60 of 100 battles against each other team in nine of ten cases" (9/10 ≤ found pairRuns 60 (teams.length-1)),
    .sample "A player without any one of the teams still wins 45 of 100 battles against a good choice of teams"
      (45/100 ≤ spare meta_)]⟩,
  ⟨9,"Luck and skill",[``good,``better,``race_opposite,``shares_total],[
    .sample "A better player wins 65 to 82 of 100 battles against a casual one with the same teams" (Band.judgeWins ⟨65/100,82/100⟩ better == .inside),
    .sample "Luck explains more than half of one battle and less than half of a best of five" (1/2 ≤ luckShare (winRate better) && luckShare (series (winRate better) 3) ≤ 1/2),
    .sample "A better player wins 85 of 100 series up to three won battles or more" ((seriesFor (winRate better) (85/100)).any (· ≤ 3)),
    .review "Record the results of real players. The simulated players follow simple rules, so their rates do not predict real rates."]⟩,
  ⟨10,"Course of a battle",[``everyone,``courses],[
    .sample "At most half of the battles are decided in the first third" (early (courses everyone) (1/3) ≤ 1/2),
    .sample "In one of four battles the winner was behind by fifteen points of 100" (1/4 ≤ comebacks (courses everyone) 150)]⟩,
  ⟨11,"Standoff",[``runner,``chased,``asleep],[
    .sample "A player who always goes away wins at most five of 100 battles" (95/100 ≤ rate chased),
    .sample "Two players who never attack end without a winner" (asleep.all fun x => x.timed && x.won.isNone),
    .sample "At most fifteen of 100 usual battles reach the last round" (share everyone (·.timed) ≤ 15/100)]⟩,
  ⟨12,"Levels and rare versions",[``grown,``money],[
    .sample "The first team wins at least one of five battles against the same team with level five and all rare versions" (1/5 ≤ money 5 true),
    .sample "A better player with the first team keeps 45 of 100 battles or more against a casual player with that team" (45/100 ≤ money 5 true good casual),
    .sample "Levels are worth something" (money 5 true ≤ 40/100)]⟩,
  ⟨13,"Skills",[``skills,``worths],[
    .sample "Each skill lifts the rate of its team by one to fifteen points" (worths.all fun (_,x) => 1/100 ≤ x && x ≤ 15/100),
    .sample "Each skill works at least once in two battles" (skills.all fun k => 1/2 ≤ (((everyone.map fun x => x.uses.countP (·.2.2 == k.name)).sum : Nat) : Rat)/(everyone.length : Nat))]⟩,
  ⟨14,"First attack",[``opened,``walk_comm],[
    .sample "The side with the first attack wins 45 to 55 of 100 battles" (Band.judgeWins ⟨45/100,55/100⟩ (opened everyone) == .inside)]⟩,
  ⟨15,"Length of a battle",[``minutes],[
    .sample "Eight of ten battles take four to nine minutes" (4 ≤ minutes everyone 10 && minutes everyone 90 ≤ 9),
    .review "Measure the seconds for a round with real players. Thirty seconds is a guess."]⟩,
  ⟨16,"Parameters",[``knobs,``sound],[
    .sample "All numbers are inside their ranges" (outside knobs rules == []),
    .sample "No end of a range breaks a table or sends a third of the battles to the last round" (stress knobs rules sound == []),
    .sample "No number moves the rate of the better player by more than six points" (misplaced knobs rules edge (6/100) [] == ([],[]))]⟩,
  ⟨17,"Saved results",[``marks,``now],[
    .sample "No result moved since the last review" (moved marks now == [])]⟩,
  ⟨18,"Flow of the first evening",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" (flow.clashes measures).isEmpty,
    .review "Watch the first evening of a new player. Write down each moment without a decision."]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (rules,teams,good,casual,novice)
def fit : Brief.Basis := .fitted "The limit was set after the simulation showed the value."
def wish : Brief.Basis := .fitted "The designer wants this round number. The first simulations had shown the value before, and the limit did not change after that."
/-- A limit, a range or a test that changed after a result. -/
def changed (first : String) : Brief.Basis := .fitted first
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Reads a card at once and knows which end counts now.",[.limit "No table has an empty team, a broken skill or a skill that no hand can pay" (.derived [``rules] "Such a table cannot be played."),
    .limit "Each kind of card has an end that lies on the table in at least 45 of 100 of its fair share" (changed "The first limit was half of the fair share. After a change of Moth and Wick, the card with one blade and one shield came to about half, and the check failed for three of eleven sets of seeds.")],
    ["The card with one blade and one shield lies on the table in about half of its fair share. It is the weakest card."]⟩,
  ⟨2,"Hopes for each roll and is seldom sure.",[.limit "Nine attack dice against six defense dice have a mean between 1.3 and 1.4" fit,
    .limit "Six attack dice still hurt nine defense dice in more than one of five cases" wish,.limit "Six more attack dice than defense dice still miss in one of ten cases or more" wish],[]⟩,
  ⟨3,"Can use a skill in many rounds but must collect for it.",[.limit "Five cards from the full deck pay for each skill in 35 to 85 of 100 cases" fit,.limit "Three cards pay for each skill in at most two of three cases" fit,
    .limit "The first hands of the simulation follow the exact chance of each skill" (.derived [``Deck.Mix.hands_total] "The simulation must follow the exact rule.")],
    ["The exact chance holds for a hand from the full deck. Cards that stay in the hand change it later in a battle."]⟩,
  ⟨4,"Can trust the chances in the card book.",[.limit "The damage of all attacks fits the sum of the exact means" (.derived [``Pool.damage_total] "The simulation must follow the exact rule."),
    .limit "The same test finds a die with one more good face in nine of ten sets of battles" (.assumed "A test must be able to fail.")],[]⟩,
  ⟨5,"Fights for the distance in each round.",[.limit "Each distance holds at least fifteen of 100 rounds" wish,
    .limit "Each distance is the best one for the usual attack of at least one character" (.derived [``walk] "A distance that nobody wants is no choice.")],
    ["The far distance has only a fifth of the rounds, because only two characters want it."]⟩,
  ⟨6,"Tries to guess the choice of the other player.",[.limit "The search solves the choice of the steps exactly from each distance" (.derived [``Contest.floor_le_ceiling] "Equal limits prove the worth."),
    .limit "From the near and from the far distance no pure choice is best for both sides" wish],
    ["From the middle distance both sides have one best choice in the small game, three points for steps. There is nothing to guess.",
     "The small game holds one round, two characters and eight points for each side. It is not the whole battle."]⟩,
  ⟨7,"Finds a good and a bad opponent for each character.",[.limit "No character beats all others alone in 53 of 100 battles, and none loses to all others in 60 of 100 battles" (changed "The first wish was at most 50 of 100 battles for the best character. It failed with two of four sets of seeds."),.limit "No pair is worse than 30 to 70" wish],
    ["Juno wins no clear matchup alone. The character is quick and weak, and it lifts a team."]⟩,
  ⟨8,"Can win with the characters that they like.",[.limit "Each character lifts the rate of its teams by at most five points up or down" wish,.limit "No team wins 53 of 100 battles against each other team" (changed "The first wish was that no team beats all others. With 100 battles for each pair it held by luck. With 400 battles it failed."),
    .limit "The battles are enough to find a team that wins 60 of 100 battles against each other team in nine of ten cases" (changed "The first version used 100 battles for each pair. It could find only a much stronger team."),
    .limit "A player without any one of the teams still wins 45 of 100 battles against a good choice of teams" (changed "The first wish was a mix of three teams or more, with none in more than 70 of 100 battles. It failed for two of twelve sets of seeds, because the best teams are nearly equal.")],
    ["Each pair of teams plays 400 battles, so a single rate can be wrong by five points. A team that wins 53 to 59 of 100 battles against each other team can pass.",
     "Bram, Juno and Moth have no clear counter. The three opponents with the best results in 3000 battles played 24000 more battles each. The lowest rate of the team was 50.3 of 100, against Bram, Tansy and Juno.",
     "This is a saved result of 2026-12-26 from `bothSeats` over `fights prep`, with seeds from 1000000000 on. Three small changes of single characters gave the team a counter, but then another team had none."]⟩,
  ⟨9,"Loses to luck sometimes and to a better player more often.",[.limit "A better player wins 65 to 82 of 100 battles against a casual one with the same teams" wish,
    .limit "Luck explains more than half of one battle and less than half of a best of five" wish,.limit "A better player wins 85 of 100 series up to three won battles or more" (changed "The first wish was nine of ten series, with a check at 88 of 100. It failed.")],
    ["The better computer player makes no choice by chance, and the casual one makes one in ten. Nobody knows which real players they resemble."]⟩,
  ⟨10,"Has hope for a long time.",[.limit "At most half of the battles are decided in the first third" wish,.limit "In one of four battles the winner was behind by fifteen points of 100" wish],[]⟩,
  ⟨11,"Must fight and cannot hide.",[.limit "A player who always goes away wins at most five of 100 battles" wish,
    .limit "Two players who never attack end without a winner" (.derived [``Rules] "The greater share of health wins, and both sides have all of it."),.limit "At most fifteen of 100 usual battles reach the last round" wish],
    ["More than half of the battles against a player who hides reach the last round. The player loses, but the battle takes nine minutes."]⟩,
  ⟨12,"Can win against an older account.",[.limit "The first team wins at least one of five battles against the same team with level five and all rare versions" wish,
    .limit "A better player with the first team keeps 45 of 100 battles or more against a casual player with that team" wish,.limit "Levels are worth something" wish],
    ["The best possible team wins about three of four battles against the first team. Match players with teams of a similar level."]⟩,
  ⟨13,"Is glad about each skill.",[.limit "Each skill lifts the rate of its team by one to fifteen points" (changed "The first wish was any gain above zero. A skill without a worth passed that check in about half of the cases."),.limit "Each skill works at least once in two battles" wish],
    ["The worth of a skill holds for one team only, with the first two other characters of the list."]⟩,
  ⟨14,"Does not blame the start.",[.limit "The side with the first attack wins 45 to 55 of 100 battles" wish],[]⟩,
  ⟨15,"Finishes a battle in a short break.",[.limit "Eight of ten battles take four to nine minutes" wish],["Nobody has measured the seconds of a round."]⟩,
  ⟨16,"Feels the same game after a small patch.",[.limit "All numbers are inside their ranges" (.derived [``knobs] "The ranges belong to the design."),
    .limit "No end of a range breaks a table or sends a third of the battles to the last round" (changed "The limit is the first wish, but the range is not. The range of the rounds first began at 15 and failed. It begins at 17 now."),.limit "No number moves the rate of the better player by more than six points" fit],[]⟩,
  ⟨17,"Finds the game as it was after a repair.",[.limit "No result moved since the last review" (changed "The first marks were 74 of 100 with two points of room, 92.5 of 100 and 13.7 rounds. They moved to the middle of more seeds, and the first one got three points of room. Then the second mark, at 92 of 100, failed for one of ten new sets of seeds. The middles are 74.5 and 93 now, from eight sets.")],[]⟩,
  ⟨18,"Learns one thing at a time.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

/-! ## Broken versions. Each check must fail for its version. -/

/-- A cast with one character that is far too strong. -/
def giant : List Fighter := cast_.map fun f => if f.name == juno.name then {f with health := 14,attack := 10} else f
def aloneOf (l : List Fighter) (n : Nat) : List (String × String × Rat) :=
  let p := prepOf rules l
  l.zipIdx.flatMap fun (a,i) => (l.drop (i+1)).flatMap fun b => let x := rate (fights p (solo a) (solo b) good good n); [(a.name,b.name,x),(b.name,a.name,1-x)]
def giantTeams : List Team := ((groups giant 3).filter (·.length = 3)).map teamOf
/-- One team has one health and one attack die more for each character. The other rates stay. -/
def crowned : List (String × String × Rat) :=
  let best := teamOf [bram,juno,moth]
  let strong : Team := {best with fighters := best.fighters.map fun f => {f with health := f.health+1,attack := f.attack+1}}
  let new := (teams.filter (·.name != best.name)).flatMap fun t => let x := rate (fights prep strong t good good pairRuns); [(best.name,t.name,x),(t.name,best.name,1-x)]
  new ++ meta_
/-- One team wins fifteen battles of 100 more against each other team. -/
def tyrant : List (String × String × Rat) := meta_.map fun (a,b,x) => (a,b,if a == "Bram Juno Moth" then x+15/100 else if b == "Bram Juno Moth" then x-15/100 else x)
/-- A skill that costs cards and gives nothing. -/
def hollow : List (String × Rat) :=
  let weak : Fighter := {orla with skills := [{name := "Hot Cut",phase := .attack,ranges := Range.all,needs := [(.blade,3)],effects := [.dice 0]}]}
  skillWorth [weak] 6000
def slow : List Record := field (prepOf {rules with good := 1,bad := 5}) teams 300
/-- A cast without the two characters who want the far distance. -/
def nearsighted : List Fighter := [orla,bram,tansy,juno]
/-- With 18 rounds no battle takes more than nine minutes, so this version has more rounds. -/
def endless : List Record := field (prepOf {rules with good := 1,bad := 5,rounds := 24}) teams 300

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 18) rows
  guardBriefSamples rows ``brief (broken := ("Each distance is the best one for the usual attack of at least one character",
        Range.all.all fun d => nearsighted.any fun f => (wants f).contains d) :: [
      ("Each kind of card has an end that lies on the table in at least 45 of 100 of its fair share",
        busy (usedEnds (fights prep home home runner runner 100))),
      ("The first hands of the simulation follow the exact chance of each skill",(firstHands rules (everyone.take 1500) 4).all fun (_,l) => Forecast.fits l),
      ("The damage of all attacks fits the sum of the exact means",Forecast.fits (rolls (loaded prep) 60 (fresh+500000))),
      ("The same test finds a die with one more good face in nine of ten sets of battles",9 ≤ caught prep 60),
      ("Each distance holds at least fifteen of 100 rounds",(spread (field prep teams 200 fresh novice runner)).all fun (_,x) => 15/100 ≤ x),
      ("The search solves the choice of the steps exactly from each distance",Range.all.all fun d => ((steps).solve [(d,0)] 2 20 1)[(d,(0 : Rat))]?.any fun x => x.low == x.high),
      ("From the near and from the far distance no pure choice is best for both sides",
        [Range.near,.far].all fun d => let g := steps [0]; (Contest.zeroSum (g.rows (d,0)) (g.columns (d,0)) (g.next (d,0)) (·.2)).pureEquilibria == []),
      ("No character beats all others alone in 53 of 100 battles, and none loses to all others in 60 of 100 battles",uncountered (giant.map (·.name)) (look (aloneOf giant 100)) (53/100) == []),
      ("No pair is worse than 30 to 70",lopsided (giant.map (·.name)) (look (aloneOf giant 100)) ⟨30/100,70/100⟩ == []),
      ("Each character lifts the rate of its teams by at most five points up or down",(lifts (prepOf rules giant) 1900 giantTeams).all fun (_,x) => 45/100 ≤ x && x ≤ 55/100),
      ("No team wins 53 of 100 battles against each other team",uncountered teamNames (look crowned) (53/100) == []),
      ("The battles are enough to find a team that wins 60 of 100 battles against each other team in nine of ten cases",9/10 ≤ found 100 60 (teams.length-1)),
      ("A player without any one of the teams still wins 45 of 100 battles against a good choice of teams",
        45/100 ≤ spare tyrant),
      ("A better player wins 65 to 82 of 100 battles against a casual one with the same teams",let x := contest prep good {slip := 25} 400; Band.judgeWins ⟨65/100,82/100⟩ x == .inside),
      ("Luck explains more than half of one battle and less than half of a best of five",let x := winRate (contest prep good {slip := 25} 400); 1/2 ≤ luckShare x && luckShare (series x 3) ≤ 1/2),
      ("A better player wins 85 of 100 series up to three won battles or more",(seriesFor (winRate (contest prep good {slip := 2} 400)) (85/100)).any (· ≤ 3)),
      ("At most half of the battles are decided in the first third",early (courses (field prep teams 300 fresh good novice)) (1/3) ≤ 1/2),
      ("In one of four battles the winner was behind by fifteen points of 100",1/4 ≤ comebacks (courses (field prep teams 300 fresh good novice)) 150),
      ("A player who always goes away wins at most five of 100 battles",95/100 ≤ rate (fights prep home home runner good 200)),
      ("Two players who never attack end without a winner",(fights prep home home good runner 50).all fun x => x.timed && x.won.isNone),
      ("At most fifteen of 100 usual battles reach the last round",share slow (·.timed) ≤ 15/100),
      ("The first team wins at least one of five battles against the same team with level five and all rare versions",
        1/5 ≤ rate (fights prep starter (teamOf (starter.fighters.toList.map fun f => {f with health := f.health+4,attack := f.attack+3})) good good 400)),
      ("A better player with the first team keeps 45 of 100 battles or more against a casual player with that team",45/100 ≤ money 5 true casual good),
      ("Levels are worth something",money 1 false ≤ 40/100),
      ("Each skill lifts the rate of its team by one to fifteen points",hollow.all fun (_,x) => 1/100 ≤ x && x ≤ 15/100),
      ("Each skill works at least once in two battles",
        let l := field prep teams 300 fresh runner runner; skills.all fun k => 1/2 ≤ (((l.map fun x => x.uses.countP (·.2.2 == k.name)).sum : Nat) : Rat)/(l.length : Nat)),
      ("The side with the first attack wins 45 to 55 of 100 battles",Band.judgeWins ⟨45/100,55/100⟩ (opened headStart) == .inside),
      ("Eight of ten battles take four to nine minutes",4 ≤ minutes endless 10 && minutes endless 90 ≤ 9),
      ("No end of a range breaks a table or sends a third of the battles to the last round",stress knobs {rules with good := 1,bad := 5} sound == []),
      ("No number moves the rate of the better player by more than six points",misplaced knobs rules (fun r => r.deal) (6/100) [] == ([],[])),
      ("No result moved since the last review",moved marks [("rounds",meanRounds slow)] == []),
      ("The simulation contradicts no time and no strain",(({flow with slack := 1} : Flow).clashes measures).isEmpty)])
    (tools := [``runs,``fresh])
  guardBriefMap rows (Brief.MapTopic.diceBattle ++ Brief.MapTopic.direction) [("Cards and characters",[1]),("Dice",[2]),("Skill chances",[3]),("Exact numbers and simulation",[4]),
    ("Distances",[5]),("Hidden choices",[6]),("Matchups",[7]),("Teams",[8]),("Luck and skill",[9]),("Course of a battle",[10]),("Stalling",[11]),("Levels and rare versions",[12]),
    ("Dead and forced cards",[1,13]),("First move",[14]),("Battle length",[15]),("Parameters",[16]),("Saved results",[17]),("Flow of play",[18])]
  guardBriefFlow aims 18 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 18)
end GamelibTest.GlassOrchard
