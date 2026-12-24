import Gamelib.Tactic.Brief.Aims
import Gamelib.Tactic.Brief.Maps
import Gamelib.Verification.Balance.Lab

/-!
# Lantern Descent | The balance of a run through eight floors

A hero goes down eight floors with one guardian each. After each fight the player buys upgrades with gold and takes one
of three relics. A lost fight ends the run. All numbers of the game are in `Table`, and the checks play the same rules.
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

def play (t : Table) (hero : Hero) (p : Policy) (start : List Relic := []) (dice : Dice) (choose : Bool := true) : Result := Id.run do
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
    let (b',d') := shop t p b d
    let (x,d') := d'.roll relics.length
    let (y,d') := d'.roll (relics.length-1)
    let (z,d') := d'.roll (relics.length-2)
    let (chance,d') := d'.roll 3
    d := d'
    let one := relics.getD x blade
    let two := (relics.erase one).getD y blade
    let three := ((relics.erase one).erase two).getD z blade
    b := if choose then {b' with relics := pick p b' [one,two,three] chance :: b'.relics} else b'
    r := {r with cleared := floor+1,gold := r.gold ++ [(b.gold : Rat)]}
  return {r with build := b}

/-! ## Numbers -/

/-- The first version. The checks below show what was wrong with it. -/
def draft : Table := {
  heroes := [⟨"Guard",112,14,40,5⟩,⟨"Duelist",85,25,10,25⟩,⟨"Alchemist",107,18,20,10⟩]
  foeHealth := 55, foeAttack := 8, foeGrowth := 33, rest := 30
  gold := 30, goldGrowth := 25, price := 20, priceGrowth := 20, attackStep := 6, armorStep := 9, bash := 0
  bladeRate := 26, plateGain := 44, charmGain := 9, emberBurn := 6, leechRate := 7, purseRate := 13, mirrorRate := 17 }

/-- The corrected version. The armor upgrade got a blow with the shield, because no price and no armor value could save a
player who buys only armor. -/
def table : Table := {draft with
  heroes := [⟨"Guard",106,14,40,5⟩,⟨"Duelist",85,25,10,25⟩,⟨"Alchemist",107,18,20,10⟩]
  foeAttack := 13, foeGrowth := 30, rest := 36, armorStep := 7, bash := 4
  bladeRate := 23, plateGain := 28, charmGain := 13, purseRate := 20, mirrorRate := 12 }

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
  ⟨"mirror",(·.mirrorRate),fun t v => {t with mirrorRate := v.toNat},5,40⟩,
  heroKnob 0 "guard health" (·.health) (fun h v => {h with health := v}) 90 160,
  heroKnob 1 "duelist health" (·.health) (fun h v => {h with health := v}) 60 110,
  heroKnob 1 "duelist attack" (·.attack) (fun h v => {h with attack := v}) 16 28,
  heroKnob 2 "alchemist health" (·.health) (fun h v => {h with health := v}) 80 130,
  heroKnob 2 "alchemist attack" (·.attack) (fun h v => {h with attack := v}) 12 24]

/-! ## Checks -/

def policies : List Policy := [.attack,.armor,.even]
def runs : Nat := 600
def trialOf (t : Table) (p : Policy) (h : Hero) (start : List Relic := []) (n : Nat := runs) : Trial :=
  trial n fun d => (play t h p start d).won
def rateOf (t : Table) (p : Policy) (h : Hero) : Rat := (trialOf t p h).rate
/-- The mean rate of a new player over all heroes. -/
def newcomer (t : Table) (start : List Relic := []) (n : Nat := runs) : Rat :=
  (t.heroes.map fun h => (trialOf t .random h start n).rate).sum/t.heroes.length
def best (t : Table) (h : Hero) : Rat := (policies.map fun p => rateOf t p h).foldl max 0
/-- How much a relic at the start helps a new player. -/
def help (t : Table) : List (Relic × Rat) :=
  let base := newcomer t
  relics.map fun r => (r,newcomer t [r] - base)
/-- Floors that a set of relics adds. No other relic comes into this build. -/
def gain (t : Table) (n : Nat) (set : List Relic) : Rat :=
  let depth (set : List Relic) := (t.heroes.map fun h => ((List.range n).map fun k => (play t h .random set (.ofSeed k) false).cleared).sum).sum
  ((depth set : Rat) - depth [])/(n*t.heroes.length)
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
def newcomers : List Verdict := table.heroes.map fun h => target.judge (trialOf table .random h).won runs
/-- The rate of each plan for each hero. -/
def plans (t : Table) : List (Policy × List (Hero × Rat)) := policies.map fun p => (p,t.heroes.map fun h => (h,rateOf t p h))
def look (rows : List (Policy × List (Hero × Rat))) (p : Policy) (h : Hero) : Rat := (((rows.lookup p).getD []).lookup h).getD 0
def before := plans draft
def after := plans table
def helps := help table
/-- The rates of an earlier review. A change of the numbers or of the rules shows up here. -/
def marks : List Mark := [
  ⟨"newcomer",203/1000,1/50⟩,⟨reprStr Policy.attack,322/1000,1/50⟩,⟨reprStr Policy.armor,272/1000,1/50⟩,⟨reprStr Policy.even,311/1000,1/50⟩]
def now : List (String × Rat) := ("newcomer",newcomer table) :: after.map fun row => (reprStr row.1,(row.2.map Prod.snd).sum/row.2.length)
/-- Knobs whose step of five percent moves the rate of a new player by more than ten points. -/
def care : List String := brittle knobs table (newcomer · [] 150) (1/10)
/-- A version with a stronger blade and leech. The check must find a pair that is too good. -/
def greedy : Table := {table with leechRate := 14, bladeRate := 45}

def brief : List (Brief Nat) := [
  ⟨1,"Rules of a run",[``fight,``play],[
    .sample "Every fight ends, also at the ends of all ranges" (stress knobs table ends == []),
    .review "Play ten runs by hand. Compare the length of the fights with the simulation."]⟩,
  ⟨2,"Numbers and ranges",[``table,``knobs],[
    .sample "All numbers are inside their ranges" (outside knobs table == []),
    .sample "Only three numbers are sensitive" (care == ["foe attack","foe growth","bash"])]⟩,
  ⟨3,"Target for a new player",[``target,``newcomers],[
    .sample "A new player wins between ten and thirty percent with each hero" (newcomers.all (· == .inside)),
    .review "Record the wins of new players. A random plan is only a stand-in for them."]⟩,
  ⟨4,"Three plans",[``policies,``after],[
    .sample "The first version made a plan of armor useless" ((dead policies draft.heroes (look before) (1/20)).contains (.armor,.attack)),
    .sample "Now no plan is useless and no plan is always the best"
      (dead policies table.heroes (look after) (1/20) == [] && dominant policies table.heroes (look after) (1/20) == []),
    .sample "For each hero the best plan wins more often than a new player"
      (table.heroes.all fun h => rateOf table .random h + 1/10 < (policies.map fun p => look after p h).foldl max 0)]⟩,
  ⟨5,"Relics",[``relics,``helps],[
    .sample "Each relic helps, and none helps by more than 35 points" (helps.all fun c => 1/20 < c.2 && c.2 < 35/100),
    .review "Ask players which relic they never take and why."]⟩,
  ⟨6,"Pairs of relics",[``gain],[
    .sample "No pair is worth half again as much as its parts" (combos relics (gain table 150) 2 == []),
    .sample "The check finds plate and leech in a version with strong relics"
      ((combos relics (gain greedy 150) 2 (5/4)).map (·.1) == [[plate,leech]])]⟩,
  ⟨7,"Gold and prices",[``bought,``cost],[
    .sample "The gold of each floor pays one or two upgrades" ((bought table).all fun n => 1 ≤ n && n ≤ 2),
    .sample "Without growth of the income a floor pays nothing" ((bought {table with goldGrowth := 0}).contains 0)]⟩,
  ⟨8,"Saved results",[``marks,``now],[
    .sample "No result moved since the last review" (moved marks now == []),
    .sample "One more point of attack for the guardians costs wins and gives none"
      (let h := table.heroes.getD 1 default
       let (lost,won) := (trialOf table .even h).flips (trialOf {table with foeAttack := 14} .even h)
       30 < lost.length && won.length ≤ 3)]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

/-- The version of the numbers that a play test depends on. -/
def version : String := Brief.version table
/-- The result was known first. -/
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def wish : Brief.Basis := .assumed "A choice of the designer. No play test supports it yet."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Sees the end of each fight coming.",[.limit "Every fight ends, also at the ends of all ranges" (.derived [``fight] "A fight without an end stops the game.")],[]⟩,
  ⟨2,"Feels a difference after a patch only where the designer wants it.",[.limit "Only three numbers are sensitive" fit],[]⟩,
  ⟨3,"Loses the first runs and wants to try again.",[.limit "A new player wins between ten and thirty percent with each hero" wish],[]⟩,
  ⟨4,"Chooses a plan and defends it.",[
    .limit "Now no plan is useless and no plan is always the best" (.derived [``policies] "A useless plan is no choice."),
    .limit "For each hero the best plan wins more often than a new player" wish],[]⟩,
  ⟨5,"Is glad about each offer of relics.",[.limit "Each relic helps, and none helps by more than 35 points" fit],[]⟩,
  ⟨6,"Finds a good pair without a pair that ends the search.",[.limit "No pair is worth half again as much as its parts" wish],[]⟩,
  ⟨7,"Buys something after each fight.",[.limit "The gold of each floor pays one or two upgrades" (.derived [``cost] "An empty shop is a wasted stop.")],[]⟩,
  ⟨8,"Finds the game as it was after a repair.",[.limit "No result moved since the last review" fit],[]⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 8) rows
  guardBriefMap rows Brief.MapTopic.balance [("Rules",[1]),("Parameters",[2]),("Win rate target",[3]),("Choices",[4,5]),
    ("Combinations",[6]),("Income and prices",[7]),("Saved results",[8])]
  guardBriefAims rows aims version (admitted := List.range' 1 8)
end GamelibTest.LanternDescent
