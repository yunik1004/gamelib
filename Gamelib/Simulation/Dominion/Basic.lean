import Gamelib.Simulation.Supply
import Gamelib.Space.Hex
import Gamelib.Verification.Balance.Party

/-! The data and the state of a turn-based strategy game with towns, armies, research, treaties and ruling houses. `Dominion.lean` has the introduction and the limits. -/

namespace Gamelib.Dominion
open Lab (Dice)

/-! ## Gains -/

/-- What a cell, a building or a rule gives in one turn. The five parts have fixed roles: food feeds people, work makes buildings and troops, coin pays, lore finds technologies, and fame widens
borders. The game can give them other names. -/
structure Gain where
  food : Int := 0
  work : Int := 0
  coin : Int := 0
  lore : Int := 0
  fame : Int := 0
  deriving Repr, DecidableEq, Inhabited

namespace Gain
/-- Change each of the five numbers. -/
def map (f : Int → Int) (a : Gain) : Gain := ⟨f a.food,f a.work,f a.coin,f a.lore,f a.fame⟩
/-- The sum, number by number. -/
def add (a b : Gain) : Gain := ⟨a.food+b.food,a.work+b.work,a.coin+b.coin,a.lore+b.lore,a.fame+b.fame⟩
instance : Add Gain := ⟨add⟩
/-- Each number times `n`. -/
def times (a : Gain) (n : Int) : Gain := a.map (·*n)
/-- Add percents, one for each part. -/
def rated (a p : Gain) : Gain :=
  let f (x y : Int) := if x ≤ 0 then x else max 0 (x*(100+y)/100)
  ⟨f a.food p.food,f a.work p.work,f a.coin p.coin,f a.lore p.lore,f a.fame p.fame⟩
/-- The same percent for all parts. -/
def all (n : Int) : Gain := ⟨n,n,n,n,n⟩
/-- The sum of the parts with weights. -/
def dot (a w : Gain) : Int := a.food*w.food+a.work*w.work+a.coin*w.coin+a.lore*w.lore+a.fame*w.fame
end Gain

/-! ## Content. Texts name other entries, and an empty text names nothing -/

/-- A kind of ground. `cost` is the price of a step in moves. `guard` helps a defender, in percent. Nobody enters a `shut` cell. Only a power with the technology `tech` enters the others. -/
structure Terrain where
  name : String
  gain : Gain := {}
  cost : Nat := 1
  guard : Int := 0
  water : Bool := false
  shut : Bool := false
  tech : String := ""
  /-- A town can stand here. -/
  home : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- A find on the map. `gain` and `joy` count for the owner of the cell with the technology `tech`. Several finds of one kind give their joy once. -/
structure Resource where
  name : String
  gain : Gain := {}
  joy : Int := 0
  tech : String := ""
  /-- The names of the terrains that can hold it. -/
  on : List String
  /-- So many lie near each start, and so many on the rest of the map. -/
  near : Nat := 0
  far : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- What a building needs around its town: a river at the town, water beside it, a river mouth in the borders, a terrain or a find in the borders. -/
inductive Place where
  | river | water | mouth | terrain (name : String) | find (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- `gain` is added to the output of the town, and `rate` raises it in percent. `guard` is the strength of the walls. `after` is another building of the same town. -/
structure Building where
  name : String
  cost : Nat
  upkeep : Nat := 0
  gain : Gain := {}
  rate : Gain := {}
  joy : Int := 0
  guard : Nat := 0
  tech : String := ""
  after : String := ""
  place : Option Place := none
  /-- A power can have only one, or the world can. -/
  one : Bool := false
  wonder : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `gain` counts for each town, `rate` for all output of the power in percent, and `might` for its troops in percent. -/
structure Tech where
  name : String
  cost : Nat
  needs : List String := []
  gain : Gain := {}
  rate : Gain := {}
  joy : Int := 0
  might : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- A kind of troop. `reach` over one shoots, and nobody strikes back. `versus` holds percents against troops with a tag. `storm` is a percent against towns. -/
structure Troop where
  name : String
  tag : String := ""
  cost : Nat
  upkeep : Nat := 1
  attack : Nat := 0
  guard : Nat := 0
  reach : Nat := 1
  moves : Nat := 2
  versus : List (String × Int) := []
  storm : Int := 0
  tech : String := ""
  /-- A find in the borders. -/
  uses : String := ""
  /-- It can found a town. A town gives one of its people for it. -/
  settles : Bool := false
  /-- Closed borders do not stop it. -/
  roams : Bool := false
  /-- It sees so many cells farther than other troops. No troop sees farther than three cells. -/
  eyes : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- What a ruler is like. `rate` changes all output in percent and `might` the strength of troops. `charm` moves the opinion of others in each turn. `calm` lowers the chance of a crisis at the
death of the ruler. -/
structure Trait where
  name : String
  rate : Gain := {}
  might : Int := 0
  charm : Int := 0
  calm : Int := 0
  joy : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-! ## Numbers of the rules -/

/-- The numbers for growth, borders, joy and prices of towns. -/
structure TownRules where
  /-- The food that a town with so many people needs for one more. -/
  grow : Nat → Nat := fun n => 10+5*n
  eats : Nat := 2
  /-- The least distance of two towns, and the farthest cell that a town can own, at most 3. -/
  gap : Nat := 3
  reach : Nat := 2
  /-- The fame that a town with so many cells needs for one more. -/
  widen : Nat → Nat := fun n => 4*n
  /-- What the cell of the town gives at least, and what a cell at a river gives in addition. -/
  center : Gain := {food := 2, work := 1, coin := 1}
  river : Gain := {food := 1}
  /-- Joy: a base, a loss for each town, and one point lost for so many people. -/
  joy : Int := 8
  perTown : Int := 2
  crowd : Nat := 4
  /-- Each missing point of joy lowers all output by this percent. -/
  gloom : Int := 6
  /-- A new building or settler costs so many percent more for each town. A technology too. -/
  sprawl : Nat := 5
  study : Nat := 8
  /-- A technology costs so many percent less for each known power that has it, but never less than 40 percent. -/
  teach : Nat := 8
  /-- Turns without output after a conquest. -/
  restless : Nat := 4
  /-- Work for the next order that a town without orders keeps. The rest becomes coin, two for one. -/
  carry : Nat := 10
  /-- The coin for each missing point of work, if a power buys the first item of a line. Zero forbids it. -/
  rush : Nat := 3
  deriving Inhabited

/-- The numbers for fights, supply, repair and sight. -/
structure WarRules where
  /-- The damage of an even attack. A troop has 100 points of health, and a town too. -/
  hurt : Nat := 30
  /-- The dice change it to a percent between these two. -/
  luck : Nat × Nat := (80,120)
  /-- Percents: for each other friend beside the target, for a defender behind a river, and for each turn that a troop has rested, at most `digs` times. -/
  flank : Int := 10
  river : Int := 25
  dig : Int := 10
  digs : Nat := 3
  /-- Health for each turn of rest at home and elsewhere in supply. A troop without supply loses `hunger`. -/
  heal : Nat × Nat := (20,10)
  hunger : Nat := 12
  /-- The price in moves of a way of supply from the nearest town. -/
  supply : Nat := 5
  /-- More moves to cross a river. -/
  ford : Nat := 1
  /-- The strength of a town with so many people, and its health for each turn without an enemy beside it. -/
  wall : Nat → Nat := fun n => 6+n
  mend : Nat := 15
  /-- A town shoots at one enemy beside it with this percent of its strength. -/
  shot : Nat := 60
  /-- How many cells a troop and a town see. -/
  sight : Nat := 2
  outlook : Nat := 3
  deriving Inhabited

/-- What the rules for a succession can read. -/
structure Rite where
  age : Nat
  /-- Heirs of age who are older than the new ruler and were passed over. -/
  passed : Nat
  /-- The dead ruler has named this heir. -/
  named : Bool
  /-- No child is left, and a cousin takes the throne. -/
  cousin : Bool
  towns : Nat
  vassals : Nat
  calm : Int
  weary : Int
  deriving Repr, DecidableEq, Inhabited

/-- The numbers for rulers, heirs and crises. -/
structure CourtRules where
  /-- Years of one turn. -/
  years : Nat := 2
  adult : Nat := 16
  first : Nat := 26
  /-- The chance of death in one turn at this age, and the chance of a birth, in 1000. -/
  death : Nat → Nat := fun a => if a < 40 then 5 else (a-40)*6
  birth : Nat → Nat := fun a => if a < 46 then 160 else 40
  heirs : Nat := 3
  /-- The chance of a crisis in percent. -/
  crisis : Rite → Int := fun r => 5+(if r.cousin then 50 else 0)+(if r.age < 16 then 30 else 0)+15*r.passed-(if r.named then 10 else 0)+2*r.towns+5*r.vassals+r.weary/5-r.calm
  /-- In a crisis: its turns, the output that is lost in percent, and the chance that a town falls away. The capital never does. -/
  turmoil : Nat := 5
  slump : Int := 30
  revolt : Nat := 25
  /-- The price of a teacher in coin. An heir learns one more trait. -/
  tutor : Nat := 40
  deriving Inhabited

/-- The numbers for opinions, treaties, weariness and peace. -/
structure ParleyRules where
  /-- Opinions run from -100 to 100. Each turn they move by `drift` toward a goal: a base and the sum of the points below. -/
  base : Int := 0
  drift : Nat := 2
  /-- Points for each pair of cells that touch, at most five, for a common enemy, trade, a league, a marriage, and each claim that the other one has. -/
  border : Int := -4
  enemy : Int := 30
  trade : Int := 15
  league : Int := 25
  wed : Int := 20
  claims : Int := -10
  /-- The envy of a power whose score is over 125 percent of the mean, for each 25 percent more. -/
  envy : Int := -10
  /-- Changes at once: a war without and with a claim for all who know both sides, a broken treaty, a refused offer, a gift for each ten coins, at most 20. -/
  attack : Int := -30
  claimed : Int := -10
  broken : Int := -40
  refused : Int := -3
  gift : Int := 4
  /-- What each side gets from a trade treaty. -/
  goods : Gain := {coin := 2, lore := 1}
  /-- The most partners in a league. With `lapses`, a league ends with the death of a ruler. -/
  partners : Nat := 1
  /-- The most marriages of a house at one time. A marriage ends when one of the two rulers dies. -/
  weddings : Nat := 1
  lapses : Bool := true
  truce : Nat := 10
  /-- The coin that a vassal pays, in percent of its income. -/
  tribute : Nat := 25
  /-- Weariness: for each turn as attacker and defender, a lost troop, a lost town and the refusal of fair terms. It falls by `rest` in peace. Ten points cost one joy. -/
  attacker : Int := 2
  defender : Int := 1
  loss : Int := 4
  fall : Int := 8
  stubborn : Int := 6
  rest : Int := 3
  /-- The price of a claim on a town in coin. -/
  claim : Nat := 40
  /-- Points of a war: a beaten troop, and a town with so many people. Terms of peace cost the points of the ceded towns, one point for each `coins` coins, and `kneel` for a vassal. A claim
  halves the price. -/
  kill : Int := 5
  town : Nat → Int := fun n => 10+2*n
  coins : Nat := 5
  kneel : Int := 50
  deriving Inhabited

/-- All content and numbers. -/
structure Rules where
  terrains : List Terrain
  resources : List Resource := []
  buildings : List Building := []
  techs : List Tech := []
  troops : List Troop
  traits : List Trait := []
  /-- What a town prefers when it chooses the cells for its people. -/
  focuses : List (String × Gain) := [("even",{food := 3, work := 3, coin := 2, lore := 2, fame := 1})]
  town : TownRules := {}
  war : WarRules := {}
  court : CourtRules := {}
  parley : ParleyRules := {}
  /-- What each power has at the start beside its capital. -/
  kit : List String := []
  coin : Nat := 20
  /-- Coin, lore and fame for each river mouth that a power sees for the first time. -/
  sighting : Gain := {}
  deriving Inhabited

/-! ## The state -/

/-- Cells are numbers. Six neighbors of a cell stand in the order of `Hex.neighbors`, and a neighbor outside of the map has the number of all cells. `disc` holds the cells within one, two and
three steps, the nearest first. -/
structure Grid where
  width : Nat
  height : Nat
  near : Array (Array Nat)
  disc : Array (Array (Array Nat))
  deriving Inhabited

namespace Grid
/-- The number of cells. -/
def size (g : Grid) : Nat := g.near.size
end Grid

/-- The map of one game. `river` holds one bit for each side of a cell. A mouth is a cell where a river meets the water. -/
structure Land where
  terrain : Array Nat
  /-- The number of a find plus one, or zero. -/
  find_ : Array Nat
  river : Array Nat
  mouths : Array Nat
  starts : Array Nat
  /-- The seed that made this map. Earlier seeds broke a rule. -/
  seed : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- What a town makes. -/
inductive Item where
  | build (building : Nat)
  | raise (troop : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A town. `owner` is the number of seats for a free town. `gone` marks an entry without a town. -/
structure Town where
  gone : Bool := false
  owner : Nat
  founder : Nat
  cell : Nat
  people : Nat := 1
  food : Int := 0
  stock : Nat := 0
  fame : Int := 0
  /-- Orders with the work that each one still needs. -/
  line : List (Item × Nat) := []
  has : Array Bool := #[]
  cells : Nat := 1
  health : Nat := 100
  focus : Nat := 0
  restless : Nat := 0
  shot : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- One troop on the map. The number of a lost troop can go to a new one. -/
structure Army where
  gone : Bool := false
  owner : Nat
  kind : Nat
  cell : Nat
  health : Nat := 100
  moves : Nat := 0
  dug : Nat := 0
  /-- The cell that the troop walks to, and the way. The troop goes on in each turn. -/
  goal : Option Nat := none
  way : List Nat := []
  hungry : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A ruler or an heir. The traits are positions in the list of the rules. -/
structure Person where
  age : Nat
  traits : List Nat := []
  tutored : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- All that belongs to one player apart from towns and troops. -/
structure Power where
  coin : Int := 0
  lore : Int := 0
  fame : Int := 0
  known : Array Bool := #[]
  study : Option Nat := none
  ruler : Person := {age := 30}
  heirs : Array Person := #[]
  /-- The named heir. -/
  named : Option Nat := none
  reigns : Nat := 1
  turmoil : Nat := 0
  weary : Int := 0
  capital : Nat := 0
  lord : Option Nat := none
  /-- The turn in which the power lost its last town. -/
  out : Option Nat := none
  seen : Array Bool := #[]
  met : Array Bool := #[]
  /-- The last look at each town. -/
  maps : Array Town := #[]
  /-- Turns in a row in which each goal of the game holds. -/
  streaks : Array Nat := #[]
  /-- The coin of the last turn, before gifts and prices. -/
  income : Int := 0
  /-- A rumor of the strength of the army in steps of 25. Everybody who knows the power hears it. -/
  rumor : Nat := 0
  joy : Int := 0
  /-- Sums over the technologies. -/
  gain : Gain := {}
  rate : Gain := {}
  might : Int := 0
  bliss : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- What the first power thinks about the second one, and what binds them. Treaties and wars stand in both directions. -/
structure Bond where
  opinion : Int := 0
  war : Bool := false
  began : Bool := false
  /-- The points of the first power in this war. The other direction holds the negative number. -/
  points : Int := 0
  /-- No war before this turn. -/
  truce : Nat := 0
  trade : Bool := false
  league : Bool := false
  wed : Bool := false
  /-- Towns that the first power claims, and a claim to the throne of the second one after a crisis. -/
  claims : List Nat := []
  throne : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What the loser of a peace gives. An empty list keeps all things as they are now. -/
structure Terms where
  loser : Nat
  towns : List Nat := []
  coin : Nat := 0
  kneel : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What two powers can agree on. -/
inductive Deal where
  | trade | league | wed | peace (terms : Terms)
  deriving Repr, DecidableEq, Inhabited

/-- A deal that waits for an answer until the turn of the other power ends. -/
structure Offer where
  from_ : Nat
  to : Nat
  deal : Deal
  deriving Repr, DecidableEq, Inhabited

/-- What a player can order. -/
inductive Order where
  /-- Study a technology next. -/
  | study (tech : Nat)
  /-- Put an item at the end of the line of a town. -/
  | make (town : Nat) (item : Item)
  /-- Clear the line of a town. -/
  | clear (town : Nat)
  /-- Pay for the rest of the first item in the line. -/
  | buy (town : Nat)
  | focus (town focus : Nat)
  /-- Walk to a cell. The troop goes on in later turns. -/
  | go (army cell : Nat)
  | stay (army : Nat)
  | strike (army cell : Nat)
  | settle (army : Nat)
  | disband (army : Nat)
  | war (power : Nat)
  | offer (power : Nat) (deal : Deal)
  /-- Answer the offer of a power. The deal stands here again, so nobody accepts another one by mistake. -/
  | answer (power : Nat) (deal : Deal) (yes : Bool)
  /-- End a trade, a league or a vow to a lord. -/
  | leave (power : Nat)
  | gift (power coin : Nat)
  | claim (town : Nat)
  | name (heir : Nat)
  | tutor (heir trait : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- One war between two powers from its start to its end. -/
structure WarNote where
  attacker : Nat
  target : Nat
  start : Nat
  stop : Option Nat := none
  claim : Bool := false
  /-- The target had a league at the start. -/
  shielded : Bool := false
  /-- The attacker came to help somebody else, or the target did. -/
  called : Bool := false
  /-- Towns that the attacker got in fights or in the peace, and towns that it lost to the target. -/
  taken : Nat := 0
  lost : Nat := 0
  /-- Coin that the attacker got in the peace. It is negative if the attacker paid. -/
  coin : Int := 0
  /-- The target made a vow to the attacker, or the other way round. -/
  vow : Bool := false
  knelt : Bool := false
  /-- The target held a goal during the war and lost it before the end of the war. -/
  broke : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The record of a game. Nobody can see it during the game. Decisions are accepted orders. -/
structure Log where
  wars : Array WarNote := #[]
  /-- For each seat, the decisions of each turn. -/
  decisions : Array (Array Nat) := #[]
  /-- Orders against the rules, with their seats. A player who knows the rules gives few of them. -/
  refused : Array (Nat × Order) := #[]
  /-- For each seat, how often it finished each building, each troop and each technology. -/
  built : Array (Array Nat) := #[]
  raised : Array (Array Nat) := #[]
  battles : Nat := 0
  killed : Nat := 0
  starved : Nat := 0
  taken : Nat := 0
  founded : Nat := 0
  crises : Nat := 0
  successions : Nat := 0
  revolts : Nat := 0
  vassals : Nat := 0
  leagues : Nat := 0
  trades : Nat := 0
  weddings : Nat := 0
  /-- Seats and turns: a power fell, or came back. -/
  falls : Array (Nat × Nat) := #[]
  returns : Array (Nat × Nat) := #[]
  /-- The scores at the start of each turn. -/
  course : Array (Array Int) := #[]
  deriving Repr, DecidableEq, Inhabited

/-- The end of a game. Without a goal, the best score at the limit won. -/
structure Verdict where
  winner : Nat
  goal : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- The whole state. A player never gets it, see `view`. -/
structure World where
  turn : Nat := 1
  seat : Nat := 0
  /-- How often the present seat has given orders in this turn. -/
  round : Nat := 0
  land : Land
  towns : Array Town := #[]
  armies : Array Army := #[]
  powers : Array Power
  /-- The entry `a*seats+b` is what `a` thinks about `b`. -/
  bonds : Array Bond
  /-- The number of the town plus one that owns a cell, or zero. -/
  owner : Array Nat
  /-- The number of the army plus one that stands on a cell, or zero. -/
  at_ : Array Nat
  /-- The town plus one on a cell. -/
  site : Array Nat
  /-- Wonders that stand. -/
  wonders : Array Bool
  offers : Array Offer := #[]
  scores : Array Int := #[]
  won : Option Verdict := none
  dice : Dice := ⟨0⟩
  log : Log := {}
  deriving Inhabited

/-! ## Rules as numbers -/

/-- The rules with numbers in place of names. A number is the position plus one, and zero stands for nothing. A name that does not exist gives a number that nobody has, so `issues` must be empty. -/
structure Book where
  r : Rules
  grid : Grid
  seats : Nat
  terrains : Array Terrain
  resources : Array Resource
  buildings : Array Building
  techs : Array Tech
  troops : Array Troop
  traits : Array Trait
  focuses : Array Gain
  terrainTech : Array Nat
  findTech : Array Nat
  buildTech : Array Nat
  buildAfter : Array Nat
  /-- The place of a building: 0 none, 1 river, 2 water, 3 mouth, then terrains, then finds. -/
  buildPlace : Array Nat
  troopTech : Array Nat
  troopUses : Array Nat
  needs : Array (Array Nat)
  /-- For each seat, things that this seat cannot have. A trial uses it for the worth of a thing. -/
  bars : Nat → List String := fun _ => []
  deriving Inhabited

/-- A goal ends the game for its power as soon as `progress` has reached 100 in `holds` turns in a row. All players see the progress of the powers that they know. -/
structure Goal where
  name : String
  holds : Nat := 1
  progress : Book → World → Nat → Nat
  deriving Inhabited

/-- How a map is made. The land comes from two fields of numbers from 0 to 999 with equal shares of cells: height and wetness. -/
structure Shape where
  width : Nat
  height : Nat
  /-- The height of a cell without chance, for example lower in the middle. -/
  base : Nat → Nat → Int := fun _ _ => 0
  /-- The range of the chance. -/
  rough : Nat := 1000
  /-- The name of the terrain for height and wetness. -/
  ground : Nat → Nat → String
  rivers : Nat := 0
  length : Nat := 5
  /-- The weights that measure a start, and the largest difference of two starts in percent. -/
  taste : Gain := {food := 3, work := 3, coin := 2, lore := 2, fame := 1}
  spread : Nat := 12
  /-- The least distance of two starts. -/
  apart : Nat := 6
  deriving Inhabited

end Dominion

/-- A whole game. `rounds` is the number of times that a player gives orders in one turn, so a player can react to the result of a fight. -/
structure Dominion where
  rules : Dominion.Rules
  shape : Dominion.Shape
  seats : Nat := 4
  limit : Nat := 100
  goals : List Dominion.Goal
  score : Dominion.Book → Dominion.World → Nat → Int
  rounds : Nat := 2
  deriving Inhabited

namespace Dominion
/-- The game with its rules as numbers. -/
structure Game where
  book : Book
  shape : Shape
  limit : Nat
  goals : Array Goal
  score : Book → World → Nat → Int
  rounds : Nat
  deriving Inhabited

/-! ## Small helpers -/

namespace World
variable (w : World)
/-- The power on a seat. -/
def power (i : Nat) : Power := w.powers.getD i default
/-- A town by its number. An unknown number gives a town that is gone. -/
def town (t : Nat) : Town := w.towns.getD t {gone := true, owner := 99, founder := 99, cell := 0}
/-- A troop by its number. An unknown number gives a troop that is gone. -/
def army (a : Nat) : Army := w.armies.getD a {gone := true, owner := 99, kind := 0, cell := 0}
/-- What the power `a` thinks about `b`, and their treaties. -/
def bond (a b : Nat) : Bond := w.bonds.getD (a*w.powers.size+b) {}
/-- The seat exists, and its power is not out. -/
def alive (i : Nat) : Bool := i < w.powers.size && (w.power i).out.isNone
/-- The towns of a power by their numbers. -/
def townsOf (i : Nat) : List Nat := (List.range w.towns.size).filter fun t => let x := w.town t; !x.gone && x.owner = i
/-- The troops of a power by their numbers. -/
def armiesOf (i : Nat) : List Nat := (List.range w.armies.size).filter fun a => let x := w.army a; !x.gone && x.owner = i
/-- How many towns a power has. -/
def townCount (i : Nat) : Nat := w.towns.foldl (fun n t => if !t.gone && t.owner = i then n+1 else n) 0
/-- The people in all towns of a power. -/
def people (i : Nat) : Nat := w.towns.foldl (fun n t => if !t.gone && t.owner = i then n+t.people else n) 0
/-- The powers that made a vow to `i`. -/
def vassals (i : Nat) : List Nat := (List.range w.powers.size).filter fun j => w.alive j && (w.power j).lord = some i
/-- River mouths in the borders of a power. -/
def mouths (i : Nat) : Nat := w.land.mouths.foldl (fun n c => let t := w.owner.getD c 0; if t ≠ 0 && (w.town (t-1)).owner = i then n+1 else n) 0
/-- Two powers fight, or one of them is no power: free towns are open to all. -/
def hostile (a b : Nat) : Bool := a ≠ b && (w.powers.size ≤ a || w.powers.size ≤ b || (w.bond a b).war)
/-- Troops of these powers cross each other's borders. -/
def friends (a b : Nat) : Bool := a = b || (w.bond a b).league || (w.power a).lord = some b || (w.power b).lord = some a
/-- The power has at least one war with another power. -/
def atWar (i : Nat) : Bool := (List.range w.powers.size).any fun j => (w.bond i j).war
/-- The power that owns a cell. -/
def lordOf (c : Nat) : Option Nat := let t := w.owner.getD c 0; if t = 0 then none else some (w.town (t-1)).owner
/-- A river runs between a cell and its neighbor number `d`. -/
def river (c d : Nat) : Bool := (w.land.river.getD c 0 >>> d) &&& 1 = 1
/-- A power has this find in its borders. -/
def finds (i find : Nat) : Bool := (List.range w.land.find_.size).any fun c => w.land.find_.getD c 0 = find && w.lordOf c = some i
end World

namespace Book
variable (b : Book)
/-- The least number of steps between two cells. -/
def far (x y : Nat) : Nat :=
  let w := max 1 b.grid.width
  let hex (c : Nat) : Hex := let r := c/w; ⟨(c%w : Nat)-(r/2 : Nat),r⟩
  (hex x).distance (hex y)
/-- The number of a town on this cell. It comes from the place alone, so it tells nothing about other towns.
If towns keep a distance of three steps, no two of them share a block of two by two cells, and each block has one number. -/
def slot (c : Nat) : Nat :=
  let w := max 1 b.grid.width
  if 3 ≤ b.r.town.gap then c/w/2*((w+1)/2)+c%w/2 else c
/-- All numbers that towns can have. -/
def slots : Nat := if 3 ≤ b.r.town.gap then (b.grid.height+1)/2*((max 1 b.grid.width+1)/2) else b.grid.size
/-- All cells within `r` steps, the nearest ones first. `r` is at most three. -/
def disc (r c : Nat) : Array Nat := (b.grid.disc.getD r #[]).getD c #[]
/-- How far a kind of troop sees. -/
def sight (kind : Nat) : Nat := min 3 (b.r.war.sight+(b.troops.getD kind default).eyes)
/-- The six neighbors in a fixed order. The number of all cells stands for a side at the edge. -/
def near (c : Nat) : Array Nat := b.grid.near.getD c #[]
/-- The power has the technology, or needs none. -/
def knows (p : Power) (tech : Nat) : Bool := tech = 0 || p.known.getD (tech-1) false
/-- The ground of a cell. -/
def terrain (w : World) (c : Nat) : Terrain := b.terrains.getD (w.land.terrain.getD c 0) default
/-- A river runs between two neighbors. -/
def riverTo (w : World) (c e : Nat) : Bool := match (b.near c).findIdx? (· = e) with | some d => w.river c d | none => false
/-- What a cell gives to a power. -/
def yield (w : World) (p : Power) (c : Nat) : Gain :=
  let g := (b.terrain w c).gain
  let g := if w.land.river.getD c 0 ≠ 0 && !(b.terrain w c).water then g+b.r.town.river else g
  let f := w.land.find_.getD c 0
  if f = 0 then g else if knows p (b.findTech.getD (f-1) 0) then g+(b.resources.getD (f-1) default).gain else g
/-- The place that a building needs, see `Book.buildPlace`. -/
def placed (w : World) (t place : Nat) : Bool :=
  let x := w.town t
  let own (f : Nat → Bool) : Bool := (b.disc b.r.town.reach x.cell).any fun c => w.owner.getD c 0 = t+1 && f c
  match place with
  | 0 => true
  | 1 => w.land.river.getD x.cell 0 ≠ 0
  | 2 => (b.near x.cell).any fun c => c < b.grid.size && (b.terrain w c).water
  | 3 => own w.land.mouths.contains
  | n => if n < 4+b.terrains.size then own fun c => w.land.terrain.getD c 0 = n-4 else own fun c => w.land.find_.getD c 0 = n-3-b.terrains.size
/-- A trial takes this thing away from the seat. -/
def barred (i : Nat) (name : String) : Bool := (b.bars i).contains name
/-- The price of a technology for a power now. More towns raise it, and known powers with the technology lower it, down to 40 percent. -/
def techCost (w : World) (i k : Nat) : Nat :=
  let base := (b.techs.getD k default).cost
  let p := w.power i
  let taught := (List.range w.powers.size).countP fun j => j ≠ i && p.met.getD j false && (w.power j).known.getD k false
  base*(max 40 (100+b.r.town.study*(w.townCount i-1)-b.r.town.teach*taught))/100
/-- A technology that the power can study now. -/
def open_ (w : World) (i k : Nat) : Bool :=
  let p := w.power i
  k < b.techs.size && !p.known.getD k true && (b.needs.getD k #[]).all (knows p ·) && !b.barred i (b.techs.getD k default).name
/-- The town can put this item into its line. A line holds a building once. -/
def allowed (w : World) (t : Nat) (item : Item) : Bool :=
  let x := w.town t
  let i := x.owner
  let p := w.power i
  match item with
  | .build k =>
    let y := b.buildings.getD k default
    k < b.buildings.size && !x.has.getD k true && knows p (b.buildTech.getD k 0) && !x.line.any (·.1 == item) &&
    (let a := b.buildAfter.getD k 0; a = 0 || x.has.getD (a-1) false) && !(y.wonder && w.wonders.getD k false) &&
    (!y.one || w.towns.all fun z => z.gone || z.owner ≠ i || !(z.has.getD k false || z.line.any (·.1 == item))) && !b.barred i y.name && b.placed w t (b.buildPlace.getD k 0)
  | .raise k =>
    k < b.troops.size && knows p (b.troopTech.getD k 0) && !b.barred i (b.troops.getD k default).name && (let f := b.troopUses.getD k 0; f = 0 || w.finds i f)
/-- The price of an item for a town now. -/
def cost (w : World) (t : Nat) (item : Item) : Nat :=
  let n := w.townCount (w.town t).owner-1
  let more (c : Nat) := c*(100+b.r.town.sprawl*n)/100
  match item with
  | .build k => more (b.buildings.getD k default).cost
  | .raise k => let y := b.troops.getD k default; if y.settles then more y.cost else y.cost
end Book

/-- The game as numbers. -/
def Shape.grid (s : Shape) : Grid :=
  let (w,h) := (max 1 s.width,s.height)
  let n := w*h
  let near := (Array.range n).map fun c =>
    let r := c/w
    let x : Hex := ⟨(c%w : Nat)-(r/2 : Nat),r⟩
    (x.neighbors.map fun (y : Hex) => if y.r < 0 || h ≤ y.r then n else let q := y.q+y.r/2; if q < 0 || w ≤ q then n else (y.r*w+q).toNat).toArray
  let wider (discs : Array (Array Nat)) := discs.map fun l => l.foldl (init := l) fun out c => (near.getD c #[]).foldl (init := out) fun out e => if e < n && !out.contains e then out.push e else out
  let zero := (Array.range n).map fun c => #[c]
  let one := wider zero
  let two := wider one
  {width := w,height := h,near,disc := #[zero,one,two,wider two]}

/-- Turn the names into numbers. `bars` takes things away from single seats. -/
def game (d : Dominion) (bars : Nat → List String := fun _ => []) : Game :=
  let r := d.rules
  let number (l : List String) (s : String) : Nat := if s == "" then 0 else l.idxOf s+1
  let tech := number (r.techs.map (·.name))
  let find_ := number (r.resources.map (·.name))
  let place : Option Place → Nat
    | none => 0 | some .river => 1 | some .water => 2 | some .mouth => 3
    | some (.terrain s) => 3+number (r.terrains.map (·.name)) s
    | some (.find s) => 3+r.terrains.length+find_ s
  { shape := d.shape,limit := d.limit,goals := d.goals.toArray,score := d.score,rounds := max 1 d.rounds
    book := {
      r,grid := d.shape.grid,seats := d.seats,bars
      terrains := r.terrains.toArray,resources := r.resources.toArray,buildings := r.buildings.toArray,techs := r.techs.toArray,troops := r.troops.toArray
      traits := r.traits.toArray,focuses := (r.focuses.map (·.2)).toArray
      terrainTech := (r.terrains.map (tech ·.tech)).toArray,findTech := (r.resources.map (tech ·.tech)).toArray,buildTech := (r.buildings.map (tech ·.tech)).toArray
      buildAfter := (r.buildings.map (number (r.buildings.map (·.name)) ·.after)).toArray,buildPlace := (r.buildings.map (place ·.place)).toArray
      troopTech := (r.troops.map (tech ·.tech)).toArray,troopUses := (r.troops.map (find_ ·.uses)).toArray,needs := (r.techs.map fun t => (t.needs.map tech).toArray).toArray } }

end Dominion
end Gamelib
