import Gamelib.Tactic.Brief.Aims
import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe
import Gamelib.Verification.Balance.Lab
import Gamelib.Verification.Evaluation.Brief

/-!
# Lantern Descent | The balance of a run through eight floors

A hero goes down eight floors with one guardian each. After each fight but the last the player takes one of three
relics and buys upgrades with gold. A lost fight ends the run. All numbers of the game are in `Table`, and the checks play the same rules.
-/
namespace GamelibTest.LanternDescent
open Gamelib Lab Gamelib.DesignDoc

/-! ## Rules. Numbers are whole. Rates are percent. -/

structure Hero where
  name : String
  health : Nat
  attack : Nat
  armor : Nat
  crit : Nat
  deriving Repr, DecidableEq, Inhabited

inductive Relic where | blade | plate | charm | ember | leech | purse | mirror
  deriving Repr, DecidableEq, Inhabited
open Relic
def relics : List Relic := [blade,plate,charm,ember,leech,purse,mirror]

structure Table where
  heroes : List Hero
  foeHealth : Nat
  foeAttack : Nat
  /-- Growth of the guardians for each floor. -/
  foeGrowth : Nat
  /-- The part of the health that a hero gets back after a fight. -/
  rest : Nat
  gold : Nat
  goldGrowth : Nat
  price : Nat
  priceGrowth : Nat
  attackStep : Nat
  armorStep : Nat
  /-- Attack that each armor upgrade adds, as a blow with the shield. -/
  bash : Nat
  bladeRate : Nat
  plateGain : Nat
  charmGain : Nat
  /-- Damage of the ember in each round for each floor. -/
  emberBurn : Nat
  leechRate : Nat
  purseRate : Nat
  /-- Gold that the purse pays at once, as a part of the income of the floor. -/
  purseNow : Nat
  /-- The part of a blow that the mirror returns. Armor does not reduce it. -/
  mirrorRate : Nat
  deriving Repr, DecidableEq, Inhabited

/-- What the player owns. -/
structure Build where
  hero : Hero
  relics : List Relic := []
  attackUp : Nat := 0
  armorUp : Nat := 0
  gold : Nat := 0
  deriving Repr, Inhabited

def floors : Nat := 8
def grow (base rate n : Nat) : Nat := base*(100+rate)^n/100^n
def has (b : Build) (r : Relic) : Nat := b.relics.count r
/-- Armor of 100 halves the damage. More armor helps less and less. -/
def taken (damage armor : Nat) : Nat := max 1 (damage*100/(100+armor))

/-- One fight. The hero strikes first. The answer is the health after the fight, and zero is a defeat. A fight ends after sixty rounds. -/
def fight (t : Table) (b : Build) (floor health : Nat) (dice : Dice) : Nat × Dice × Nat := Id.run do
  let attack := (b.hero.attack + t.attackStep*b.attackUp + t.bash*b.armorUp)*(100 + t.bladeRate*has b blade)/100
  let armor := b.hero.armor + t.armorStep*b.armorUp + t.plateGain*has b plate
  let crit := b.hero.crit + t.charmGain*has b charm
  let mut foe := grow t.foeHealth t.foeGrowth floor
  let hit := grow t.foeAttack t.foeGrowth floor
  let mut own := health
  let mut d := dice
  for round in [0:60] do
    let (big,d') := d.chance crit
    let (swing,d'') := d'.roll 21
    d := d''
    let blow := attack*(90+swing)/100*(if big then 2 else 1)
    own := min b.hero.health (own + blow*t.leechRate*has b leech/100)
    foe := foe - (blow + t.emberBurn*(10+3*floor)/10*has b ember)
    if foe = 0 then return (own,d,round+1)
    let pain := taken hit armor
    own := own - pain
    foe := foe - hit*t.mirrorRate*has b mirror/100
    if own = 0 then return (0,d,round+1)
  return (0,d,60)

/-- How a player chooses an upgrade and a relic. -/
inductive Policy where
  /-- Upgrades and relics by chance. This stands for a new player. -/
  | random
  | attack
  | armor
  /-- The cheaper upgrade first, and relics that the build does not have yet. -/
  | even
  deriving Repr, DecidableEq

def cost (t : Table) (count : Nat) : Nat := grow t.price t.priceGrowth count
def shop (t : Table) (p : Policy) (b : Build) (dice : Dice) : Build × Dice := Id.run do
  let mut b := b
  let mut d := dice
  for _ in [0:20] do
    let (coin,d') := d.roll 2
    d := d'
    let first : Bool := match p with
      | .random => coin = 0
      | .attack => true
      | .armor => false
      | .even => b.attackUp ≤ b.armorUp
    let price := cost t (b.attackUp+b.armorUp)
    if b.gold < price then break
    b := if first then {b with attackUp := b.attackUp+1,gold := b.gold-price} else {b with armorUp := b.armorUp+1,gold := b.gold-price}
  return (b,d)

def order : Policy → List Relic
  | .attack => [blade,charm,ember,leech,mirror,purse,plate]
  | .armor => [plate,leech,mirror,ember,blade,charm,purse]
  | _ => [leech,blade,plate,ember,charm,mirror,purse]
def pick (p : Policy) (b : Build) (offer : List Relic) (chance : Nat) : Relic :=
  let least (f : Relic → Nat) := (offer.minOn? f).getD blade
  match p with
  | .random => offer.getD chance blade
  | .even => least fun r => 10*has b r + (order .even).idxOf r
  | p => least (order p).idxOf

/-- The result of one run: the cleared floors, the gold income of each floor, the rounds of each fight and the build. -/
structure Result where
  cleared : Nat := 0
  gold : List Rat := []
  rounds : List Nat := []
  build : Build
  deriving Inhabited
def Result.won (r : Result) : Bool := r.cleared == floors

/-- `start` holds relics from the start. `gift` replaces the choice after a floor: no relic or a given one. -/
def play (t : Table) (hero : Hero) (p : Policy) (start : List Relic := []) (dice : Dice) (choose : Bool := true)
    (gift : Nat → Option (Option Relic) := fun _ => none) : Result := Id.run do
  let mut b : Build := {hero,relics := start}
  let mut health := hero.health
  let mut d := dice
  let mut r : Result := {build := b}
  for floor in [0:floors] do
    let (left,d',rounds) := fight t b floor health d
    d := d'
    r := {r with rounds := r.rounds ++ [rounds]}
    if left = 0 then return {r with build := b}
    health := min hero.health (left + hero.health*t.rest/100)
    let income := grow t.gold t.goldGrowth floor*(100 + t.purseRate*has b purse)/100
    b := {b with gold := b.gold+income}
    -- The last fight has no offer, because nothing comes after it.
    if floor+1 < floors then
      let (x,d') := d.roll relics.length
      let (y,d') := d'.roll (relics.length-1)
      let (z,d') := d'.roll (relics.length-2)
      let (chance,d') := d'.roll 3
      let one := relics.getD x blade
      let two := (relics.erase one).getD y blade
      let three := ((relics.erase one).erase two).getD z blade
      let taken : Option Relic := match gift floor with
        | some x => x
        | none => if choose then some (pick p b [one,two,three] chance) else none
      if let some x := taken then
        b := {b with relics := x :: b.relics,gold := b.gold + (if x = purse then grow t.gold t.goldGrowth floor*t.purseNow/100 else 0)}
      let (b',d') := shop t p b d'
      b := b'
      d := d'
    r := {r with cleared := floor+1,gold := r.gold ++ [(b.gold : Rat)]}
  return {r with build := b}

/-! ## Numbers -/

/-- The first version. The checks below show what was wrong with it. -/
def draft : Table := {
  heroes := [⟨"Guard",112,14,40,5⟩,⟨"Duelist",85,25,10,25⟩,⟨"Alchemist",107,18,20,10⟩]
  foeHealth := 55, foeAttack := 8, foeGrowth := 33, rest := 30
  gold := 30, goldGrowth := 25, price := 20, priceGrowth := 20, attackStep := 6, armorStep := 9, bash := 0
  bladeRate := 26, plateGain := 44, charmGain := 9, emberBurn := 6, leechRate := 7, purseRate := 13, purseNow := 0, mirrorRate := 17 }

/-- The corrected version. Three rules changed, because no price could repair them. An armor upgrade also adds a blow with the shield. The
Guard has health in place of armor, because more armor hardly helped a hero with much armor. The purse pays gold at once, because it was
worth nothing after the fifth floor. -/
def table : Table := {
  heroes := [⟨"Guard",116,18,15,5⟩,⟨"Duelist",87,27,10,25⟩,⟨"Alchemist",106,18,20,10⟩]
  foeHealth := 56, foeAttack := 14, foeGrowth := 30, rest := 36
  gold := 30, goldGrowth := 25, price := 20, priceGrowth := 20, attackStep := 6, armorStep := 7, bash := 4
  bladeRate := 23, plateGain := 27, charmGain := 12, emberBurn := 7, leechRate := 7
  purseRate := 15, purseNow := 130, mirrorRate := 28 }

/-- The numbers that a designer may change and their ranges. -/
def heroKnob (i : Nat) (name : String) (get : Hero → Nat) (set : Hero → Nat → Hero) (low high : Int) : Knob Table :=
  ⟨name,fun t => get (t.heroes.getD i default),fun t v => {t with heroes := t.heroes.modify i (set · v.toNat)},low,high⟩
def knobs : List (Knob Table) := [
  ⟨"foe health",(·.foeHealth),fun t v => {t with foeHealth := v.toNat},30,90⟩,
  ⟨"foe attack",(·.foeAttack),fun t v => {t with foeAttack := v.toNat},6,20⟩,
  ⟨"foe growth",(·.foeGrowth),fun t v => {t with foeGrowth := v.toNat},15,40⟩,
  ⟨"rest",(·.rest),fun t v => {t with rest := v.toNat},10,50⟩,
  ⟨"attack step",(·.attackStep),fun t v => {t with attackStep := v.toNat},3,12⟩,
  ⟨"armor step",(·.armorStep),fun t v => {t with armorStep := v.toNat},5,25⟩,
  ⟨"bash",(·.bash),fun t v => {t with bash := v.toNat},0,6⟩,
  ⟨"blade",(·.bladeRate),fun t v => {t with bladeRate := v.toNat},5,40⟩,
  ⟨"plate",(·.plateGain),fun t v => {t with plateGain := v.toNat},10,80⟩,
  ⟨"charm",(·.charmGain),fun t v => {t with charmGain := v.toNat},5,40⟩,
  ⟨"ember",(·.emberBurn),fun t v => {t with emberBurn := v.toNat},1,8⟩,
  ⟨"leech",(·.leechRate),fun t v => {t with leechRate := v.toNat},2,20⟩,
  ⟨"purse",(·.purseRate),fun t v => {t with purseRate := v.toNat},10,60⟩,
  ⟨"purse now",(·.purseNow),fun t v => {t with purseNow := v.toNat},50,300⟩,
  ⟨"mirror",(·.mirrorRate),fun t v => {t with mirrorRate := v.toNat},5,40⟩,
  heroKnob 0 "guard health" (·.health) (fun h v => {h with health := v}) 90 160,
  heroKnob 1 "duelist health" (·.health) (fun h v => {h with health := v}) 60 110,
  heroKnob 1 "duelist attack" (·.attack) (fun h v => {h with attack := v}) 16 28,
  heroKnob 2 "alchemist health" (·.health) (fun h v => {h with health := v}) 80 130,
  heroKnob 2 "alchemist attack" (·.attack) (fun h v => {h with attack := v}) 12 24]

/-! ## Checks -/

def policies : List Policy := [.attack,.armor,.even]
/-- With 600 runs, the checks below changed their answers with the seeds. -/
def runs : Nat := 12000
def trialOf (t : Table) (p : Policy) (h : Hero) (start : List Relic := []) (n : Nat := runs) : Trial :=
  trial n fun d => (play t h p start d).won
def rateOf (t : Table) (p : Policy) (h : Hero) : Rat := (trialOf t p h).rate
/-- The mean rate of a new player over all heroes. -/
def newcomer (t : Table) (start : List Relic := []) (n : Nat := runs) : Rat :=
  (t.heroes.map fun h => (trialOf t .random h start n).rate).sum/t.heroes.length
def best (t : Table) (h : Hero) : Rat := (policies.map fun p => rateOf t p h).foldl max 0
/-- Runs that reach the offer after `floor`: how much more often a new player wins with this relic than without one. -/
def worthAt (t : Table) (n floor : Nat) (x : Relic) : Rat :=
  let rows := t.heroes.flatMap fun h => (List.range n).filterMap fun k =>
    let base := play t h .random [] (.ofSeed k) true fun f => if f = floor then some none else none
    if base.cleared ≤ floor then none else
      let own := play t h .random [] (.ofSeed k) true fun f => if f = floor then some (some x) else none
      some ((if own.won then 1 else 0) - (if base.won then 1 else 0) : Int)
  if rows.isEmpty then 0 else (rows.sum : Rat)/rows.length
/-- Floors that each relic and each pair adds, in `n` runs for each hero. No other relic comes into this build. -/
def gains (t : Table) (n : Nat) : List (List Relic × Rat) :=
  let depth (set : List Relic) := (t.heroes.map fun h => ((plays n fun d => (play t h .random set d false).cleared).sum)).sum
  let base := depth []
  (relics.map ([·]) ++ groups relics 2).map fun set => (set,((depth set : Rat) - base)/(n*t.heroes.length))
/-- The pairs that are worth a quarter more than their parts. -/
def strong (t : Table) : List (List Relic) := let l := gains t 2000; (combos relics (fun set => (l.lookup set).getD 0) 2 (5/4)).map (·.1)
/-- All fights end before the limit of sixty rounds. -/
def ends (t : Table) : Bool :=
  t.heroes.all fun h => (Policy.random :: policies).all fun p => (List.range 40).all fun k =>
    (play t h p [] (.ofSeed k)).rounds.all (· < 60)
/-- Upgrades that a player without a purse can pay after each floor. -/
def bought (t : Table) : List Nat := Id.run do
  let mut gold := 0
  let mut count := 0
  let mut out := []
  for floor in [0:floors] do
    gold := gold + grow t.gold t.goldGrowth floor
    let mut now := 0
    for _ in [0:20] do
      if gold < cost t count then break
      gold := gold - cost t count
      count := count+1
      now := now+1
    out := out ++ [now]
  return out

/-! ## Results. Each value is computed once. -/

def target : Band := ⟨1/10,3/10⟩
def reached (t : Table) : Bool := t.heroes.all fun h => target.judge (trialOf t .random h).won runs == .inside
/-- The rate of each plan for each hero. -/
def plans (t : Table) : List (Policy × List (Hero × Rat)) := policies.map fun p => (p,t.heroes.map fun h => (h,rateOf t p h))
def look (rows : List (Policy × List (Hero × Rat))) (p : Policy) (h : Hero) : Rat := (((rows.lookup p).getD []).lookup h).getD 0
def before := plans draft
def after := plans table
/-- No plan loses to one other plan with each hero, and no plan is the best one with each hero, by five points. -/
def choice (t : Table) (rows : List (Policy × List (Hero × Rat))) : Bool :=
  dead policies t.heroes (look rows) (1/20) == [] && dominant policies t.heroes (look rows) (1/20) == []
/-- The plans that win less often than a choice by chance with some hero. -/
def traps (t : Table) (rows : List (Policy × List (Hero × Rat))) : List (Policy × Hero) := trap policies t.heroes (look rows) (rateOf t .random)
/-- For each hero the best plan wins ten points more than a choice by chance. -/
def skilled (t : Table) (rows : List (Policy × List (Hero × Rat))) : Bool :=
  t.heroes.all fun h => rateOf t .random h + 1/10 < (policies.map fun p => look rows p h).foldl max 0
/-- Relics and offers with a gain outside five to thirty points: the first, the fourth and the last offer. -/
def offers (t : Table) : List (Relic × Nat) := mistimed relics [0,3,6] (fun x f => worthAt t 200 f x) ⟨5/100,30/100⟩
/-- Pairs that win at most ten points less often than the best pair. -/
def good (t : Table) : List (List Relic) := rivals (groups relics 2) (newcomer t · 200) (1/10)
/-- Five good pairs or more without a relic that is in all of them. -/
def open_ (t : Table) : Bool := let l := good t; 5 ≤ l.length && shared l == []
/-- The numbers for changes that the player should feel. All others are for small corrections. -/
def levers : List String := ["foe health","foe attack","foe growth","attack step","bash"]
/-- Numbers on the wrong side: five percent of another number moves the rate of a new player by more than five points, or of a lever by less. -/
def wrong : List String × List String := misplaced knobs table (newcomer · [] 300) (5/100) levers
/-- The rates of an earlier review. A change of the numbers or of the rules shows up here. -/
def marks : List Mark := [
  ⟨"newcomer",238/1000,1/50⟩,⟨reprStr Policy.attack,296/1000,1/50⟩,⟨reprStr Policy.armor,352/1000,1/50⟩,⟨reprStr Policy.even,357/1000,1/50⟩]
def now (t : Table) (rows : List (Policy × List (Hero × Rat))) : List (String × Rat) :=
  ("newcomer",newcomer t) :: rows.map fun row => (reprStr row.1,(row.2.map Prod.snd).sum/row.2.length)
/-- The runs of the Duelist that a change turns into losses, and the ones that it turns into wins. -/
def turned (t : Table) : Nat × Nat :=
  let h := table.heroes.getD 1 default
  let (lost,won) := (trialOf table .even h).flips (trialOf t .even h)
  (lost.length,won.length)
/-- A version with hard guardians, in which two relics are worth much more together. The check must find this pair. -/
def harsh : Table := {table with foeAttack := 20, foeHealth := 90}

def brief : List (Brief Nat) := [
  ⟨1,"Rules of a run",[``fight,``play],[
    .sample "Every fight ends, also at the ends of all ranges" (stress knobs table ends == []),
    .review "Play ten runs by hand. Compare the length of the fights with the simulation."]⟩,
  ⟨2,"Numbers and ranges",[``table,``knobs,``levers],[
    .sample "All numbers are inside their ranges" (outside knobs table == []),
    .sample "Only the five levers move the win rate by more than five points" (wrong == ([],[]))]⟩,
  ⟨3,"Target for a new player",[``target,``reached],[
    .sample "A new player wins between ten and thirty percent with each hero" (reached table),
    .review "Record the wins of new players. A random plan is only a stand-in for them."]⟩,
  ⟨4,"Three plans",[``policies,``after],[
    .sample "The first version made a plan of armor useless" ((dead policies draft.heroes (look before) (1/20)).contains (.armor,.attack)),
    .sample "Now no plan is useless and no plan is always the best" (choice table after),
    .sample "No plan is worse than a choice by chance with any hero" (traps table after == []),
    .sample "This check finds the plan of armor in the first version"
      ((traps draft before).any (·.1 == .armor)),
    .sample "For each hero the best plan wins more often than a new player" (skilled table after)]⟩,
  ⟨5,"Relics",[``relics,``offers],[
    .sample "Each relic helps at the first, the fourth and the last offer" (offers table == []),
    .sample "The purse of the first version is worth nothing at the last offer" (worthAt draft 200 6 purse == 0),
    .review "Ask players which relic they never take and why."]⟩,
  ⟨6,"Pairs of relics",[``gains,``good],[
    .sample "No pair is worth a quarter more than its parts" (strong table == []),
    .sample "Five pairs or more are about as good as the best one, and no relic is in all of them"
      (open_ table),
    .sample "The check finds ember and purse in a version with hard guardians"
      (strong harsh == [[ember,purse]])]⟩,
  ⟨7,"Gold and prices",[``bought,``cost],[
    .sample "The gold of each floor pays one or two upgrades" ((bought table).all fun n => 1 ≤ n && n ≤ 2),
    .sample "Without growth of the income a floor pays nothing" ((bought {table with goldGrowth := 0}).contains 0)]⟩,
  ⟨8,"Saved results",[``marks,``now],[
    .sample "No result moved since the last review" (moved marks (now table after) == []),
    .sample "One more point of attack for the guardians costs at least five wins for each win that it gives"
      (let (lost,won) := turned {table with foeAttack := 15}; 0 < won && 5*won ≤ lost)]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

/-- The version of the numbers that a play test depends on. -/
def version : String := Brief.version table
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Sees the end of each fight coming.",[.limit "Every fight ends, also at the ends of all ranges" (.derived [``fight] "A fight without an end stops the game.")],[]⟩,
  ⟨2,"Feels a difference after a patch only where the designer wants it.",[.limit "Only the five levers move the win rate by more than five points" .chosen],[]⟩,
  ⟨3,"Loses the first runs and wants to try again.",[.limit "A new player wins between ten and thirty percent with each hero" .chosen],
    ["In a comparison with real fights, choices by chance did much worse than real players. So new players can win more often than this check says."]⟩,
  ⟨4,"Chooses a plan and defends it.",[
    .limit "Now no plan is useless and no plan is always the best" (.derived [``policies] "A useless plan is no choice."),
    .limit "No plan is worse than a choice by chance with any hero" (.derived [``policies] "A plan that loses to chance is a trap."),
    .limit "For each hero the best plan wins more often than a new player" .chosen],[]⟩,
  ⟨5,"Is glad about each offer of relics.",[.limit "Each relic helps at the first, the fourth and the last offer" .chosen],[]⟩,
  ⟨6,"Finds a good pair without a pair that ends the search.",[.limit "No pair is worth a quarter more than its parts" .chosen,
    .limit "Five pairs or more are about as good as the best one, and no relic is in all of them" .chosen],
    ["Only one pair is worth five percent more than its parts. Good pairs are strong relics side by side, so there is little to discover."]⟩,
  ⟨7,"Buys something after each fight.",[.limit "The gold of each floor pays one or two upgrades" (.derived [``cost] "An empty shop is a wasted stop.")],[]⟩,
  ⟨8,"Finds the game as it was after a repair.",[.limit "No result moved since the last review" .seen],[]⟩]

/-! ## Questions for other evaluators. They receive only these lines, not the brief. -/

def about : String := "A hero goes down eight floors with one guardian each. After each fight but the last the player takes one of three relics and buys upgrades. " ++
  "A lost fight ends the run, and the next run starts at the first floor. A run has up to eight fights. "
def cases_ : List (Brief.LimitCase Nat) := [
  {key := 2, sample := "Only the five levers move the win rate by more than five points", context := about ++
      "The designers change numbers in patches. Players should feel changes of five numbers, the levers: health, attack and growth of the guardians, attack per upgrade and shield damage per upgrade. The other 15 numbers are for small corrections.",
    limit := "A change of five percent of any of the other 15 numbers moves the win rate of a player with random choices by at most 5 points."},
  {key := 3, sample := "A new player wins between ten and thirty percent with each hero", context := about ++
      "The player chooses one of three heroes.",
    limit := "A new player wins between 10 and 30 percent of the runs with each hero."},
  {key := 4, sample := "For each hero the best plan wins more often than a new player", context := about ++
      "A plan is a rule for all choices, such as buying only attack.",
    limit := "For each hero the best of three plans wins at least 10 points more often than random choices, which win about 24 percent.",
    related := ["No plan wins less often than random choices with any hero.","No plan is the best one with all heroes, and none loses to one other plan with all heroes."],
    decoys := ["For each hero the best of three plans wins at most 1 point more often than random choices, which win about 24 percent."]},
  {key := 5, sample := "Each relic helps at the first, the fourth and the last offer", context := about ++
      "The game has seven relics. Random choices win about 24 percent of the runs. Players own up to seven relics and can own the same relic twice.",
    limit := "At the first, the fourth and the last offer, each of the seven relics raises the win rate by 5 to 30 points compared with no relic.",
    decoys := ["At the first offer, each of the seven relics raises the win rate by 5 to 30 points compared with no relic. Later offers have no limit."]},
  {key := 6, sample := "No pair is worth a quarter more than its parts", context := about ++
      "The game has seven relics. The value of a relic is the number of floors that it adds to a run.",
    limit := "No pair of relics adds 25 percent or more floors than the sum of its two relics alone.",
    related := ["At least five of the 21 pairs win at most 10 points less often than the best pair, and no relic is in all of these pairs."]},
  {key := 6, sample := "Five pairs or more are about as good as the best one, and no relic is in all of them", context := about ++
      "The game has seven relics, so there are 21 pairs.",
    limit := "At least five pairs win at most 10 points less often than the best pair, and no relic is in all of these pairs.",
    related := ["No pair adds 25 percent or more floors than the sum of its two relics alone."],
    decoys := ["At least one pair wins at most 10 points less often than the best pair."]}]
def questions (rows : List (Brief Nat)) : Except String (List (Brief.LimitQuestion Nat)) :=
  Brief.limitQuestions rows aims cases_ [(8,"No result moved since the last review","It compares versions. It does not claim a good value.")]

/-- Answers of two AI evaluators. Each reason is one sentence from the answer. Both evaluators rejected the three decoys. The long number identifies the text
that they read. These are opinions, so they confirm no row. -/
def heard : List (Nat × String × Brief.Opinion) := [
  (3,"A new player wins between ten and thirty percent with each hero",⟨"Codex CLI 0.180.0","2026-12-24","15104888108598710746","fits",
    "A new player would lose most early runs but win often enough to see that another attempt could succeed with any hero."⟩),
  (6,"No pair is worth a quarter more than its parts",⟨"Codex CLI 0.180.0","2026-12-24","4863368087373986471","misses the aim",
    "A player could still find two individually strong relics that make every other pairing feel worse and stop searching."⟩),
  (2,"Only the five levers move the win rate by more than five points",⟨"Codex CLI 0.180.0","2026-12-24","15454116561444051445","misses the aim",
    "Players could notice unintended changes in fight difficulty even if the random-choice win rate barely moves."⟩),
  (4,"For each hero the best plan wins more often than a new player",⟨"Codex CLI 0.180.0","2026-12-24","444834289529166798","too loose",
    "The best plan has a meaningful advantage over random play, but the limit allows all three plans to perform nearly alike, leaving little reason to defend one over another."⟩),
  (6,"Five pairs or more are about as good as the best one, and no relic is in all of them",⟨"Codex CLI 0.180.0","2026-12-24","3655920748830035399","too loose",
    "A pair that wins 15% of runs could qualify alongside one that wins 25%."⟩),
  (5,"Each relic helps at the first, the fourth and the last offer",⟨"Codex CLI 0.180.0","2026-12-24","1343874817270567136","too loose",
    "Four of the seven offers go unchecked."⟩),
  (3,"A new player wins between ten and thirty percent with each hero",⟨"Claude Code 2.1.358","2026-12-24","15104888108598710746","too loose",
    "The high end lets too much through: at a steady 30 percent, about 3 in 10 new players would win their very first run and about half would win within two, so many would notice an early victory instead of first losses that they want to avenge."⟩),
  (6,"No pair is worth a quarter more than its parts",⟨"Claude Code 2.1.358","2026-12-24","4863368087373986471","too strict",
    "The cap does stop a runaway pair, but in an eight-floor run it leaves little room for a pair to feel special."⟩),
  (2,"Only the five levers move the win rate by more than five points",⟨"Claude Code 2.1.358","2026-12-24","15454116561444051445","fits",
    "A shift of at most 6 points is about one extra win or loss in 17 or more runs, so a player would hardly notice a small correction to one of the other 15 numbers against normal run-to-run luck."⟩),
  (4,"For each hero the best plan wins more often than a new player",⟨"Claude Code 2.1.358","2026-12-24","444834289529166798","too loose",
    "The limit allows the best plan to win about 34 percent against 24 percent for random choices, which is only one extra win in ten runs."⟩),
  (6,"Five pairs or more are about as good as the best one, and no relic is in all of them",⟨"Claude Code 2.1.358","2026-12-24","3655920748830035399","fits",
    "Judging from the passage only: five or more of 21 pairs close to the best means a player can come across a good pair in ordinary runs, yet most pairs are not guaranteed to be good, so finding one still matters."⟩),
  (5,"Each relic helps at the first, the fourth and the last offer",⟨"Claude Code 2.1.358","2026-12-24","1343874817270567136","fits",
    "Judging from the passage only: the 5-point floor means no relic is a dud, and checking the first, fourth and last offers covers early, middle and late in a run."⟩)]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 8) rows
  guardBriefSamples rows ``brief
    (broken := [("Every fight ends, also at the ends of all ranges",ends {table with foeHealth := 1000000,foeAttack := 0}),
      ("Only the five levers move the win rate by more than five points",brittle knobs table (newcomer · [] 300) (5/100) == []),
      ("A new player wins between ten and thirty percent with each hero",reached harsh),
      ("The first version made a plan of armor useless",(dead policies table.heroes (look after) (1/20)).contains (.armor,.attack)),
      ("Now no plan is useless and no plan is always the best",choice draft before),
      ("No plan is worse than a choice by chance with any hero",traps draft before == []),
      ("This check finds the plan of armor in the first version",(traps table after).any (·.1 == .armor)),
      ("For each hero the best plan wins more often than a new player",let t := {table with attackStep := 0,armorStep := 0,bash := 0}; skilled t (plans t)),
      ("Each relic helps at the first, the fourth and the last offer",offers {table with plateGain := 0} == []),
      ("The purse of the first version is worth nothing at the last offer",worthAt table 200 6 purse == 0),
      ("No pair is worth a quarter more than its parts",strong harsh == []),
      ("The check finds ember and purse in a version with hard guardians",strong table == [[ember,purse]]),
      ("Five pairs or more are about as good as the best one, and no relic is in all of them",open_ {table with leechRate := 25,bladeRate := 5,emberBurn := 1}),
      ("No result moved since the last review",moved marks (now harsh (plans harsh)) == []),
      ("One more point of attack for the guardians costs at least five wins for each win that it gives",
        let (lost,won) := turned {table with foeAttack := 13}; 0 < won && 5*won ≤ lost)])
    (tools := [``runs])
  guardBriefTopics rows Brief.MapTopic.balance [("Rules",[1]),("Parameters",[2]),("Win rate target",[3]),("Choices",[4,5]),
    ("Combinations",[6]),("Income and prices",[7]),("Saved results",[8])]
  guardBriefAims rows aims version (admitted := List.range' 1 8)
  let .ok asked := questions rows | throwError "a weak limit has no question"
  unless asked.length == 9 && (asked.filter (·.decoy)).length == 3 do throwError "expected six limits and three decoys"
  let request : Evaluation.Request := ⟨"limits",version,"passages.txt",asked.map (·.criterion),⟨["a","b"],2⟩⟩
  unless request.validate.isOk do throwError "invalid request"
  -- The limit of row 2 changed from six to five points after the answers, so its opinions are outdated. No opinion confirms a row.
  let .ok all := Brief.hear aims heard | throwError "an opinion names an unknown row"
  guardBriefAims rows all version (admitted := List.range' 1 8)
  let now := Brief.standing (← Lean.getEnv) rows all version (Brief.askedNow asked)
  unless now.map (fun s => (s.opinions.length,s.outdated.length)) == [(0,0),(0,2),(2,0),(2,0),(2,0),(4,0),(0,0),(0,0)] do throwError "{repr now}"
end GamelibTest.LanternDescent
