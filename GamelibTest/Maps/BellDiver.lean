import Gamelib.Simulation.Perk
import Gamelib.Space.Blockout.Brawl
import Gamelib.Tactic.Brief.Maps
import Gamelib.Verification.Balance.Audit
import Gamelib.Tactic.Brief.Probe
import Gamelib.Verification.Balance.Career

/-!
# Bell Diver | A run through a wreck and a trench, again and again

A diver goes down to ring a lost bell. The way leads through three rooms of a wreck, past the boatswain, through three rooms of a trench and to the warden of the bell.
Four voices of the sea give upgrades for one run. A lost fight pulls the diver back to the ship. There the pearls of the run buy permanent upgrades.

Lengths are meters and times are seconds. The first axis points along the way through a room. The players of the simulation follow simple rules, so the rates compare versions of the
design. They do not predict real players.
-/
namespace GamelibTest.BellDiver
open Gamelib Blockout Brawl Lab Gamelib.DesignDoc

/-! ## Rooms. The solids have real sizes. -/

def slab (name : String) (x0 x1 y0 y1 : Float) (z0 : Float := -1) (z1 : Float := 0) : Solid :=
  .box name ⟨(x0+x1)/2,(y0+y1)/2,(z0+z1)/2⟩ ⟨x1-x0,y1-y0,z1-z0⟩
def post (name : String) (x y : Float) (size : Float := 2) : Solid := slab name (x-size/2) (x+size/2) (y-size/2) (y+size/2) 0 3
/-- Four walls around a room and everything inside it. -/
def hall (wide deep : Float) (inside : List Solid) : Blockout := {solids := #[
  slab "west wall" (-1) 0 (-1) (deep+1) (-1) 4,slab "east wall" wide (wide+1) (-1) (deep+1) (-1) 4,
  slab "south wall" 0 wide (-1) 0 (-1) 4,slab "north wall" 0 wide deep (deep+1) (-1) 4] ++ inside.toArray}
def plain (wide deep : Float) (inside : List Solid) : Blockout := hall wide deep (slab "floor" 0 wide 0 deep :: inside)

def hold := plain 20 14 [post "crates" 7 4,post "barrels" 13 10]
def galley := plain 18 16 [slab "counter" 8 10 5 11 0 3]
/-- Two holes in the deck. A push can throw an enemy into them. -/
def bow := hall 22 12 [slab "deck south" 0 22 0 1,slab "deck west" 0 8 1 4,slab "deck east" 12 22 1 4,slab "deck middle" 0 22 4 8,
  slab "deck north west" 0 13 8 11,slab "deck north east" 17 22 8 11,slab "deck north" 0 22 11 12]
def engine := plain 22 18 [post "boiler" 7 5,post "pump" 7 13,post "shaft" 15 5,post "wheel" 15 13]
def vents := plain 20 16 [post "chimney" 10 8]
def kelp := plain 22 14 [post "stem A" 7 10,post "stem B" 11 5,post "stem C" 16 9]
/-- A bridge joins two shelves. The small rock in the north has no way over the ground. -/
def shelf := hall 24 14 [slab "west shelf" 0 8 0 14,slab "bridge" 8 15 4 8,slab "east shelf" 15 24 0 14,slab "rock" 10.5 12.5 11 14]
/-- In the first version the rock was only one meter away from the shelf, so everybody walked there. -/
def firstShelf := hall 24 14 [slab "west shelf" 0 9 0 14,slab "bridge" 9 14 4 8,slab "east shelf" 14 24 0 14,slab "rock" 10 13 11 14]
def bell := plain 24 20 [post "arch A" 8 14,post "arch B" 16 6]

/-! ## Enemies. Every attack shows itself before it hits. -/

def crab : Enemy := {name := "crab",health := 50,speed := 4.5,strikes := [
  {name := "pinch",area := .arc 1.8 90,damage := 7,windup := 0.65,recover := 0.7,every := 1.5}]}
def spitter : Enemy := {name := "spitter",health := 40,speed := 3,keep := 6,strikes := [
  {name := "spit",area := .shot 14 9,damage := 6,windup := 0.7,recover := 0.6,every := 2.2,first := 0.5}]}
def lancer : Enemy := {name := "lancer",health := 65,speed := 4,strikes := [
  {name := "thrust",area := .line 6 1.2 true,damage := 10,windup := 0.8,recover := 1,every := 3,first := 0.5}]}
def mortar : Enemy := {name := "mortar",health := 45,speed := 2.5,keep := 5,strikes := [
  {name := "shell",area := .blast 12 2,damage := 11,windup := 1.1,recover := 0.8,every := 3,locks := 0.9}]}
def turtle : Enemy := {name := "turtle",health := 90,shell := 60,speed := 3,radius := 0.8,strikes := [
  {name := "stomp",area := .ring 2.6,damage := 12,windup := 0.9,recover := 1.1,every := 3}]}
/-- An enemy of the trench has more health and hits harder. -/
def deep (e : Enemy) : Enemy := e.scale 1.85 1.6

def boatswain : Enemy := {
  name := "boatswain",health := 600,speed := 4.5,radius := 0.8,steady := true
  strikes := [{name := "charge",area := .line 9 2 true,damage := 13,windup := 0.9,recover := 1.1,every := 5,first := 2},
    {name := "chain",area := .arc 3 140,damage := 9,windup := 0.6,recover := 0.7,every := 1.8}]
  phases := [(0.5,[{name := "whirl",area := .ring 3.6,damage := 13,windup := 0.9,recover := 0.8,every := 4},
    {name := "charge",area := .line 9 2 true,damage := 14,windup := 0.8,recover := 1,every := 4},
    {name := "chain",area := .arc 3 140,damage := 10,windup := 0.6,recover := 0.6,every := 1.6}])]}
def warden : Enemy := {
  name := "warden",health := 1250,speed := 4,radius := 1,steady := true
  strikes := [{name := "toll",area := .ring 4,damage := 17,windup := 1,recover := 0.9,every := 5,first := 3},
    {name := "sweep",area := .arc 3.5 160,damage := 12,windup := 0.7,recover := 0.7,every := 2},
    {name := "sparks",area := .shot 16 8 5 14,damage := 9,windup := 0.8,recover := 0.8,every := 4}]
  phases := [(0.6,[{name := "falling clapper",area := .blast 14 2.6,damage := 18,windup := 1.1,recover := 0.6,every := 3.5,locks := 0.9},
    {name := "sweep",area := .arc 3.5 160,damage := 13,windup := 0.7,recover := 0.6,every := 1.8},
    {name := "sparks",area := .shot 16 9 7 14,damage := 9,windup := 0.8,recover := 0.7,every := 3.5}]),
   (0.25,[{name := "toll",area := .ring 4.5,damage := 20,windup := 0.9,recover := 0.6,every := 3},
    {name := "sweep",area := .arc 3.5 160,damage := 14,windup := 0.6,recover := 0.5,every := 1.6}])]}

/-! ## Encounters. Each room of a region has two of them. -/

structure Chamber where
  name : String
  level : Blockout
  start : Vec
  plans : List (List Wave)
  traps : List Trap := []
  deriving Repr, Inhabited
def Chamber.brawl (c : Chamber) (plan : Nat) : Brawl :=
  {name := c.name,level := c.level,start := c.start,traps := c.traps,waves := c.plans.getD (plan % max 1 c.plans.length) []}
/-- The ground holds the places of all plans. -/
def Chamber.ground (c : Chamber) : Ground := {c.brawl 0 with waves := c.plans.flatten}.ground
def vent (i : Nat) (x y : Float) : Trap := {name := "vent",zone := ⟨⟨x,y,0⟩,⟨3,3,1⟩⟩,damage := 12,every := 5,first := 2+1.5*i.toFloat}

def wave (foes : List (Enemy × Vec)) (after : Nat := 1) : Wave := {foes,after}
def wreck : List Chamber := [
  ⟨"Cargo hold",hold,⟨2,7,0⟩,[
    [wave [(crab,⟨11,5,0⟩),(crab,⟨11,9,0⟩),(spitter,⟨17,7,0⟩)] 0,wave [(crab,⟨10,2,0⟩),(crab,⟨10,12,0⟩),(lancer,⟨16,7,0⟩)],wave [(lancer,⟨16,3,0⟩),(lancer,⟨16,11,0⟩),(spitter,⟨18,7,0⟩)]],
    [wave [(lancer,⟨11,5,0⟩),(lancer,⟨12,7,0⟩)] 0,wave [(spitter,⟨17,3,0⟩),(spitter,⟨17,11,0⟩),(crab,⟨10,7,0⟩)],wave [(turtle,⟨15,7,0⟩),(crab,⟨10,12,0⟩),(crab,⟨10,2,0⟩)]]],[]⟩,
  ⟨"Galley",galley,⟨2,8,0⟩,[
    [wave [(crab,⟨6,3,0⟩),(crab,⟨6,13,0⟩),(spitter,⟨13,8,0⟩)] 0,wave [(turtle,⟨13,8,0⟩),(spitter,⟨16,3,0⟩)],wave [(lancer,⟨12,3,0⟩),(crab,⟨12,13,0⟩)]],
    [wave [(mortar,⟨15,8,0⟩),(crab,⟨7,3,0⟩),(crab,⟨7,13,0⟩)] 0,wave [(crab,⟨12,3,0⟩),(crab,⟨12,13,0⟩),(lancer,⟨13,8,0⟩)],wave [(mortar,⟨15,3,0⟩),(mortar,⟨15,13,0⟩),(lancer,⟨6,8,0⟩)]]],[]⟩,
  ⟨"Bow walk",bow,⟨2,6,0⟩,[
    [wave [(crab,⟨9,6,0⟩),(lancer,⟨14,6,0⟩),(spitter,⟨19,6,0⟩)] 0,wave [(crab,⟨13,5,0⟩),(crab,⟨13,7,0⟩),(spitter,⟨19,10,0⟩)],wave [(lancer,⟨14,5,0⟩),(lancer,⟨14,7,0⟩),(crab,⟨6,9,0⟩)]],
    [wave [(spitter,⟨18,3,0⟩),(spitter,⟨18,9,0⟩),(crab,⟨9,6,0⟩)] 0,wave [(turtle,⟨15,6,0⟩),(crab,⟨12,6,0⟩)],wave [(crab,⟨9,5,0⟩),(crab,⟨9,7,0⟩),(spitter,⟨19,6,0⟩)]]],[]⟩]
def trench : List Chamber := [
  ⟨"Vent field",vents,⟨2,8,0⟩,[
    [wave [(deep crab,⟨9,4,0⟩),(deep crab,⟨9,12,0⟩),(deep mortar,⟨17,8,0⟩)] 0,wave [(deep lancer,⟨14,4,0⟩),(deep lancer,⟨14,12,0⟩),(deep crab,⟨13,8,0⟩)]],
    [wave [(deep turtle,⟨13,8,0⟩),(deep crab,⟨9,4,0⟩)] 0,wave [(deep spitter,⟨17,3,0⟩),(deep spitter,⟨17,13,0⟩),(deep turtle,⟨14,8,0⟩)]]],
    [vent 0 6 4,vent 1 14 12,vent 2 14 4]⟩,
  ⟨"Kelp forest",kelp,⟨2,7,0⟩,[
    [wave [(deep lancer,⟨11,9,0⟩),(deep lancer,⟨13,4,0⟩),(deep spitter,⟨19,7,0⟩)] 0,wave [(deep crab,⟨11,2,0⟩),(deep crab,⟨11,12,0⟩),(deep mortar,⟨19,7,0⟩)]],
    [wave [(deep crab,⟨9,7,0⟩),(deep crab,⟨11,8,0⟩),(deep crab,⟨13,7,0⟩)] 0,wave [(deep turtle,⟨13,7,0⟩),(deep mortar,⟨19,3,0⟩),(deep spitter,⟨19,11,0⟩)],wave [(deep lancer,⟨13,7,0⟩),(deep lancer,⟨8,12,0⟩)]]],[]⟩,
  ⟨"Two shelves",shelf,⟨2,6,0⟩,[
    [wave [(deep crab,⟨7,3,0⟩),(deep crab,⟨7,10,0⟩),(deep mortar,⟨11.5,12.5,0⟩)] 0,wave [(deep lancer,⟨16,5,0⟩),(deep lancer,⟨16,8,0⟩),(deep spitter,⟨22,6,0⟩)]],
    [wave [(deep spitter,⟨11.5,12.5,0⟩),(deep turtle,⟨11,6,0⟩)] 0,wave [(deep crab,⟨16,3,0⟩),(deep crab,⟨16,9,0⟩),(deep lancer,⟨18,6,0⟩)]]],[]⟩]
def lairs : List Chamber := [
  ⟨"Engine room",engine,⟨3,9,0⟩,[[⟨[(boatswain,⟨15,9,0⟩)],0,0.5⟩,⟨[(crab,⟨12,3,0⟩),(crab,⟨12,15,0⟩)],1,15⟩]],[]⟩,
  ⟨"Bell",bell,⟨3,10,0⟩,[[⟨[(warden,⟨16,10,0⟩)],0,0.5⟩,⟨[(deep crab,⟨13,3,0⟩),(deep crab,⟨13,17,0⟩)],1,15⟩,⟨[(deep spitter,⟨21,3,0⟩),(deep spitter,⟨21,17,0⟩)],1,15⟩]],[]⟩]
def chambers : List Chamber := wreck ++ lairs.take 1 ++ trench ++ lairs.drop 1
/-- Every room with its ground. All checks share it. -/
def grounds : Array (Chamber × Ground) := (chambers.map fun c => Task.spawn fun _ => (c,c.ground)).toArray.map Task.get

/-! ## Upgrades of one run -/

/-- Undertow pushes, furnace burns, brine slows and eel jumps from enemy to enemy. The hull belongs to no voice. -/
inductive Voice where | undertow | furnace | brine | eel | hull
  deriving Repr, DecidableEq, Inhabited
inductive Slot where | hook | anchor | dash
  deriving Repr, DecidableEq, Inhabited
def voices : List Voice := [.undertow,.furnace,.brine,.eel]

/-- The build of a run. `Kit.hero` turns it into a fighter. -/
structure Kit where
  health : Float := 80
  gifts : List (Slot × Voice × Nat) := []
  power : Float := 1
  scald : Float := 0
  layers : Nat := 4
  /-- Layers of scald that each hit adds to the usual ones. -/
  more : Nat := 0
  push : Float := 0
  slam : Float := 10
  /-- More damage of the strikes that push. -/
  surge : Float := 0
  soft : Float := 0.1
  weak : Float := 0
  crit : Nat := 0
  chain : Nat := 0
  bonus : List (String × Float) := []
  /-- Curses that every push leaves. -/
  drag : Bool := false
  charges : Nat := 1
  /-- Seconds until a dash returns. -/
  refill : Float := 1
  feast : Float := 0
  armor : Float := 0
  revive : List Float := []
  deriving Repr, Inhabited

def at3 (a b c : Float) (tier : Nat) : Float := [a,b,c].getD tier c
def Kit.strike (k : Kit) (slot : Slot) (s : Strike) : Strike :=
  let s := {s with damage := s.damage*k.power,crit := k.crit,chain := k.chain,against := k.bonus}
  let scald : Curse := {name := "scald",lasts := 4,most := k.layers,burn := 3.5+k.scald}
  let cold : Curse := {name := "cold",lasts := 3,slow := 0.3,soft := k.soft,weak := k.weak}
  -- The anchor comes rarely, so its gifts are stronger.
  let rare : Float := if slot == .anchor then 0.2 else 0
  match k.gifts.lookup slot with
  | none => s
  | some (.undertow,t) => {s with damage := s.damage*(at3 1.45 1.6 1.8 t + rare + k.surge),push := s.push + k.push + (if slot == .hook then 0.75 else 2.5),curses := if k.drag then [cold] else []}
  | some (.furnace,t) => {s with curses := List.replicate ((if slot == .anchor then 2 else 1) + t + k.more) scald}
  | some (.brine,t) => {s with damage := s.damage*(at3 1.18 1.33 1.48 t + rare),curses := [cold]}
  | some (.eel,t) => {s with damage := s.damage*at3 1.15 1.25 1.35 t,chain := s.chain + 1 + t/2}
  | some (.hull,_) => s
def Kit.hero (k : Kit) : Hero := {
  health := k.health,armor := k.armor,feast := k.feast,slam := k.slam,revive := k.revive
  strikes := [k.strike .anchor {name := "anchor",area := .ring 3,damage := 30,windup := 0.3,recover := 0.4,every := 3,stagger := 0.5},
    k.strike .hook {name := "hook",area := .arc 2.4 130,damage := 17,windup := 0.15,recover := 0.2,stagger := 0.1}]
  dash := {charges := k.charges,refill := k.refill,strike := if (k.gifts.lookup .dash).isSome then some (k.strike .dash {name := "wake",area := .ring 2.5,damage := 12}) else none}}

abbrev Boon := Perk String (List Voice) Slot Kit
def gift (name : String) (slot : Slot) (v : Voice) : Boon :=
  {key := name,family := [v],slot := some slot,needs := [],apply := fun t k => {k with gifts := (slot,v,t) :: k.gifts}}
def passive (name : String) (v : Voice) (needs : List String) (apply : Nat → Kit → Kit) : Boon :=
  {key := name,family := [v],needs := if needs.isEmpty then [] else [needs],apply}
def tides := ["riptide hook","surge anchor","breaker dash"]
def fires := ["scald hook","boiler anchor","steam dash"]
def salts := ["cold hook","frost anchor","mist dash"]
def sparks := ["live hook","storm anchor","spark dash"]
def pool : List Boon := [
  gift "riptide hook" .hook .undertow,gift "surge anchor" .anchor .undertow,gift "breaker dash" .dash .undertow,
  passive "heavy tide" .undertow tides fun t k => {k with slam := k.slam + 15,surge := k.surge + at3 0.35 0.45 0.55 t},
  passive "long wave" .undertow tides fun t k => {k with push := k.push + 0.5,power := k.power + at3 0.16 0.22 0.28 t},
  gift "scald hook" .hook .furnace,gift "boiler anchor" .anchor .furnace,gift "steam dash" .dash .furnace,
  passive "bellows" .furnace fires fun t k => {k with scald := k.scald + at3 2 3 4 t},
  passive "white heat" .furnace fires fun t k => {k with layers := k.layers + 2 + t,more := k.more + 1},
  gift "cold hook" .hook .brine,gift "frost anchor" .anchor .brine,gift "mist dash" .dash .brine,
  passive "brittle" .brine salts fun t k => {k with soft := k.soft + at3 0.32 0.4 0.48 t},
  passive "numb" .brine salts fun t k => {k with weak := k.weak + at3 0.3 0.38 0.46 t},
  gift "live hook" .hook .eel,gift "storm anchor" .anchor .eel,gift "spark dash" .dash .eel,
  passive "bright eyes" .eel sparks fun t k => {k with crit := k.crit + 12 + 4*t},
  passive "long arc" .eel sparks fun t k => {k with chain := k.chain + 1,power := k.power + at3 0.08 0.12 0.16 t},
  passive "thick glass" .hull [] fun t k => {k with health := k.health + at3 16 24 32 t},
  passive "warm lamp" .hull [] fun t k => {k with feast := k.feast + at3 1.1 1.5 1.9 t},
  passive "third fin" .hull [] fun t k => {k with charges := k.charges + 1,refill := k.refill - 0.4,armor := k.armor + at3 0.05 0.08 0.11 t},
  passive "whetstone" .hull [] fun t k => {k with power := k.power + at3 0.12 0.17 0.22 t},
  {key := "geyser",family := [.furnace,.undertow],needs := [fires,tides],apply := fun _ k => {k with bonus := ("scald",1.35) :: k.bonus}},
  {key := "thermal shock",family := [.furnace,.brine],needs := [fires,salts],apply := fun _ k => {k with bonus := ("cold",1.6) :: k.bonus}},
  {key := "cold current",family := [.undertow,.brine],needs := [tides,salts],apply := fun _ k => {k with drag := true,soft := k.soft + 0.15}},
  {key := "salt lightning",family := [.brine,.eel],needs := [salts,sparks],apply := fun _ k => {k with crit := k.crit + 8,bonus := ("cold",1.25) :: k.bonus}}]

/-! ## Permanent upgrades. Pearls buy them on the ship. -/

def ship : Career.Shop := {items := [
  ⟨"lungs",[15,25,40,60,80],[]⟩,
  ⟨"steel hook",[20,35,55,80],[]⟩,
  ⟨"second breath",[70,150],[(0,1)]⟩,
  ⟨"spare fin",[90],[(0,2)]⟩,
  ⟨"old charts",[25,50,90],[]⟩,
  ⟨"air tank",[20,45,75],[]⟩,
  ⟨"oilskin",[30,50,75,100,130],[]⟩]}
def level (l : List Nat) (i : Nat) : Nat := l.getD i 0
def start (l : List Nat) : Kit := {
  health := 90 + 8*(level l 0).toFloat,power := 1 + 0.06*(level l 1).toFloat
  revive := List.replicate (level l 2) 35,charges := 1 + level l 3,armor := 0.05*(level l 6).toFloat}

/-! ## One run. A door shows its reward, and the player gets it after the fight behind it. -/

inductive Reward where
  | voice (v : Voice)
  | pearls
  | air
  deriving Repr, DecidableEq, Inhabited
/-- Rewards and their weights. Two doors never show the same reward. -/
def rewards : List (Reward × Nat) := voices.map (fun v => (.voice v,4)) ++ [(.voice .hull,4),(.pearls,3),(.air,3)]

/-- The two doors after a room. The first two doors of a run always show a voice. -/
def doors (first : Bool) (dice : Dice) : List Reward × Dice := dice.several (if first then rewards.take voices.length else rewards) 2

/-- How a player chooses doors and upgrades. -/
inductive Plan where
  /-- By chance. This stands for a new player. -/
  | drift
  /-- Pearls first, and all other choices in their order. -/
  | miser
  /-- One voice first. -/
  | devoted (v : Voice)
  /-- Fill the three slots, then take the highest tier. -/
  | even
  deriving Repr, DecidableEq, Inhabited

structure Run where
  cleared : Nat := 0
  pearls : Nat := 0
  owned : List (String × Nat) := []
  /-- The health at the end of each room. -/
  trace : List Float := []
  time : Float := 0
  lost : List (String × Float) := []
  deriving Repr, Inhabited
def depth : Nat := 8
def Run.won (r : Run) : Bool := r.cleared == depth

def best {A : Type} (l : List A) (score : A → Int) : Option A :=
  (l.foldl (init := (none : Option (A × Int))) fun b a => let s := score a; if b.all (·.2 < s) then some (a,s) else b).map (·.1)
def door (p : Plan) (hurt : Bool) (offer : List Reward) (dice : Dice) : Reward × Dice :=
  let (i,d) := dice.roll offer.length
  let pick := match p with
    | .drift => offer[i]?
    | .miser => best offer fun (r : Reward) => if r == Reward.pearls then 9 else 5 - i
    | .devoted v => best offer fun (r : Reward) => if hurt && r == Reward.air then 10 else if r == Reward.voice v then 9 else match r with | .voice .hull => 6 | .voice _ => 5 | .air => 3 | .pearls => 1
    | .even => best offer fun (r : Reward) => if hurt && r == Reward.air then 10 else match r with | .voice .hull => 6 | .voice _ => 7 | .air => 3 | .pearls => 1
  (pick.getD .air,d)
def choose (p : Plan) (offer : List (Boon × Nat)) (dice : Dice) : Option (Boon × Nat) × Dice :=
  let (i,d) := dice.roll offer.length
  let score (b : Boon × Nat) : Int := (if 1 < b.1.family.length then 20 else 0) + (if b.1.slot.isSome then 10 else 0) + (3*b.2 : Nat)
  (match p with
    | .drift => offer[i]?
    | _ => best offer score,d)

/-- Play one run with these permanent upgrades. `early` holds upgrades from the start, and without `picks` the player takes no other upgrades. -/
def dive (rooms : Array (Chamber × Ground)) (levels : List Nat) (plan : Plan) (pilot : Pilot) (dice : Dice) (early : List (String × Nat) := [])
    (picks : Bool := true) (press : Nat := 0) (move : Vec := {}) : Run := Id.run do
  let mut r : Run := {owned := early}
  let mut d := dice
  let mut health : Float := 1e9
  let mut revive := (start levels).revive
  let mut order : List Nat := []
  for part in [[0,1,2],[3],[4,5,6],[7]] do
    let (l,d') := d.several (part.map (·,1)) part.length
    order := order ++ l
    d := d'
  for room in order do
    let some (c,g) := rooms[room]? | return r
    let (offer,d1) := doors (r.cleared = 0) d
    let kit := Perk.build pool r.owned (start levels)
    let (reward,d2) := door plan (health < 0.45*kit.health) offer d1
    let (variant,d3) := d2.roll 2
    let (seed,d4) := d3.roll 1000000007
    d := d4
    let hard := 1 + 0.1*press.toFloat
    let f := {(c.brawl variant).scale hard hard with start := c.start + move}.fight g {kit.hero with revive} pilot (.ofSeed seed) (min health kit.health)
    r := {r with time := r.time + f.time,lost := f.lost ++ r.lost}
    if !f.won then return {r with trace := r.trace ++ [0]}
    revive := f.revive
    health := f.health + 3*(level levels 5).toFloat
    r := {r with cleared := r.cleared+1,pearls := r.pearls + 5 + if room = 3 || room = 7 then 15 else 0,trace := r.trace ++ [f.health]}
    if room = 3 then health := health + 0.5*kit.health
    match reward with
    | .pearls => r := {r with pearls := r.pearls + 12}
    | .air => health := health + 0.35*kit.health
    | .voice v =>
      if picks && r.cleared < depth then
        let (cards,d5) := Perk.offer pool (r.owned.map (·.1)) 3 (fun p => if p.family.contains v then 1 else 0) d
        let (tiers,d6) := cards.foldl (init := (([] : List (Boon × Nat)),d5)) fun (out,d) c =>
          let luck := 14*level levels 4
          let (t,d) := d.pick [(0,72-luck),(1,22+luck/2),(2,6+luck/2)]
          (out ++ [(c,t.getD 0)],d)
        let (card,d7) := choose plan tiers d6
        d := d7
        if let some (b,t) := card then
          let more := (Perk.build pool (r.owned ++ [(b.key,t)]) (start levels)).health - kit.health
          health := health + more
          r := {r with owned := r.owned ++ [(b.key,t)]}
  return r

/-- A player who learns. After about twenty runs the player sees three of four attacks. -/
def newbie : Pilot := {notice := 45,react := 0.35,pause := 0.2}
def learner (n : Nat) : Pilot :=
  let k := (min n 20).toFloat/20
  {notice := 45 + 30*min n 20/20,react := 0.35 - 0.08*k,pause := 0.2 - 0.14*k}
def adept : Pilot := learner 20

/-- After a first win the player can ask for more pressure. Each win adds a step, and two losses in a row take one away. -/
def pressure (past : List Run) : Nat :=
  (past.foldr (init := (0,0)) fun r (steps,lost) => if r.won then (min 10 (steps+1),0) else if lost = 1 then (steps-1,0) else (steps,1)).1

/-! ## Measures. The checks use seeds that the work on the numbers did not use. Each function gets the rooms as an argument, so its tasks share them. -/

abbrev Rooms := Array (Chamber × Ground)
def fresh : Nat := 800000
def milli (x : Float) : Rat := ((x*1000).round.toInt64.toInt : Rat)/1000
def mean (l : List Float) : Float := l.sum/(max 1 l.length).toFloat
def share (l : List Bool) : Rat := (l.countP id : Rat)/(max 1 l.length : Nat)

/-- Fights in one plan of a room with a hero whom nobody can kill, so each fight ends with a win. -/
def spar (rooms : Rooms) (h : Hero) (place : Nat × Nat) (count : Nat) (pilot : Pilot := adept) (move : Vec := {}) : List Fight :=
  match rooms[place.1]? with
  | none => []
  | some (c,g) => let b := c.brawl place.2; (List.range count).map fun k => {b with start := b.start + move}.fight g {h with health := 5000} pilot (.ofSeed (fresh+k))
def harm (l : List Fight) : Float := mean (l.map fun f => (f.lost.map (·.2)).sum)
/-- Every plan of every room. -/
def places (rooms : Rooms) : List (Nat × Nat) := (rooms.toList.zipIdx).flatMap fun ((c,_),i) => (List.range c.plans.length).map (i,·)
/-- A usual build for a part of the run: a new player in the wreck and three upgrades in the trench. -/
def usual (room : Nat) : Kit := if room < 4 then start [1,1] else Perk.build pool [("cold hook",0),("whetstone",0),("boiler anchor",0)] (start [1,1])
def near : List Vec := [⟨0,0,0⟩,⟨1,0,0⟩,⟨-1,0,0⟩,⟨0,1,0⟩,⟨0,-1,0⟩]
/-- The lost health in each plan of a room, from the start and from four places one meter away. -/
def costs (rooms : Rooms) (count : Nat) (moves : List Vec := near) : List ((Nat × Nat) × List Rat) :=
  let l := places rooms
  l.zip (sweep l.length fun i => let p := l.getD i (0,0)
    moves.map fun move => milli (harm (spar rooms (usual p.1).hero p count adept move)))

/-- Rooms like this that the build survives in a row. Health, armor, speed of the kills and healing all count. -/
def stamina (rooms : Rooms) (k : Kit) (place : Nat × Nat) (count : Nat) : Float :=
  k.health/max 1 (mean ((spar rooms k.hero place count).map fun f => 5000 - f.health))
/-- Two rooms of the wreck, one of the trench and the last guardian. -/
def tour : List (Nat × Nat) := [(0,0),(2,1),(5,0),(7,0)]
/-- How much longer the build survives with an upgrade of the lowest tier, as a share. The player owns what the upgrade needs. -/
def worths (rooms : Rooms) (pool : List Boon) (keys : List String) (tour : List (Nat × Nat)) (count : Nat) : List (String × List Rat) :=
  let needs (k : String) := ((Perk.reach? pool k).getD []).filter (· != k)
  let builds := (keys.flatMap fun k => [needs k,needs k ++ [k]]).eraseDups
  let rows := sweep (builds.length*tour.length) fun i =>
    let kit := Perk.build pool ((builds.getD (i/tour.length) []).map (·,0)) (start [])
    stamina rooms kit (tour.getD (i % tour.length) (0,0)) count
  let at_ (b : List String) (j : Nat) := rows.getD (builds.idxOf b*tour.length + j) 1
  keys.map fun k => (k,(List.range tour.length).map fun j => milli (at_ (needs k ++ [k]) j/at_ (needs k) j - 1))
def average (l : List Rat) : Rat := l.sum/(max 1 l.length : Nat)

/-- How much faster a build kills everybody in two crowded rooms. A set with two upgrades for one slot is no build and gains nothing. -/
def speeds (rooms : Rooms) (pool : List Boon) (sets : List (List String)) (count : Nat) : List (List String × Rat) :=
  let time (l : List String) := (([(1,0),(5,0)] : List (Nat × Nat)).map fun p => ((spar rooms (Perk.build pool (l.map (·,1)) (start [])).hero p count).map (·.time)).sum).sum
  let times := sweep (sets.length+1) fun i => time (if i = 0 then [] else sets.getD (i-1) [])
  sets.zip ((times.drop 1).map fun t => milli (times.headD 0/max 1 t - 1))
def fits (l : List String) : Bool :=
  let slots := (l.filterMap (Perk.find? pool)).filterMap (·.slot)
  slots.eraseDups.length == slots.length

/-- Many runs with the same rules. -/
def fleet (rooms : Rooms) (levels : List Nat) (plan : Plan) (pilot : Pilot) (count : Nat) (press : Nat := 0) (move : Vec := {}) : List Run :=
  sweep count fun k => dive rooms levels plan pilot (.ofSeed (fresh+k)) [] true press move
def wins (l : List Run) : Rat := share (l.map (·.won))
/-- Careers of many players. A player who learns also asks for pressure after a win. -/
def careers (rooms : Rooms) (plan : Plan) (learns : Bool) (players runs : Nat) (shop : Career.Shop := ship) : List (List (Career.Entry Run)) :=
  sweep players fun k => Career.play shop shop.cheapest (dice := .ofSeed (fresh+k)) (runs := runs) fun levels past d =>
    let r := dive rooms levels plan (learner (if learns then past.length else 0)) d [] true (if learns then pressure past else 0)
    (r,r.pearls)

/-! ## Results. Each value is computed once. -/

def items : List String := (pool.map (·.key)).filter fun k => !["thick glass","warm lamp","third fin"].contains k
/-- Pairs that kill faster than their parts. The value is the factor above the sum of the parts. -/
def pairsOf (rooms : Rooms) (pool : List Boon) (items : List String) : List (List String × Rat) :=
  let l := speeds rooms pool (items.map ([·]) ++ (Lab.groups items 2).filter fits) 60
  let gain (s : List String) : Rat := (l.lookup s).getD 0
  (combos items gain 2 (5/4) (1/10)).map fun (s,g) => (s,g/(s.map fun x => max 0 (gain [x])).sum)

def matches_ : List (List String × Rat) := pairsOf grounds pool items
def calm (l : List (List String × Rat)) : Bool := l.all (·.2 < 5/2)
/-- A version with a much stronger thermal shock. -/
def hotShock : List Boon := (pool.filter (·.key != "thermal shock")) ++
  [{key := "thermal shock",family := [.furnace,.brine],apply := fun _ k => {k with bonus := ("cold",5) :: k.bonus}}]
/-- The worth of every upgrade over the rooms of the tour. -/
def worthRows : List (String × List Rat) := worths grounds pool (pool.map (·.key)) tour 150
def useful : Band := ⟨3/100,60/100⟩
def askew (rows : List (String × List Rat)) : List String := (rows.filter fun r => 0 < useful.miss (average r.2)).map (·.1)
/-- Upgrades that compete: the four gifts for one slot, and the upgrades of one voice without a slot. -/
def rivalSets : List (List String) :=
  ([Slot.hook,.anchor,.dash].map fun s => (pool.filter (·.slot == some s)).map (·.key)) ++
  (voices ++ [Voice.hull]).map fun v => (pool.filter fun p => p.family == [v] && p.slot.isNone).map (·.key)
/-- Upgrades that lose to one rival in every room of the tour. -/
def beaten (rows : List (String × List Rat)) : List (String × String) :=
  rivalSets.flatMap fun set => dead set (List.range tour.length) (fun k i => ((rows.lookup k).getD []).getD i 0) (1/10)
/-- The first version of white heat only raised the limit of the layers. -/
def firstHeat : List Boon := (pool.filter (·.key != "white heat")) ++
  [passive "white heat" .furnace fires fun t k => {k with layers := k.layers + 2 + t}]
/-- Upgrades whose tiers give the same hero. An upgrade of two voices has no tiers. -/
def flat (pool : List Boon) : List String :=
  (pool.filter fun p => p.family.length < 2 && [0,1].any fun t =>
    let needs := ((Perk.reach? pool p.key).getD []).filter (· != p.key)
    let kit (t : Nat) := (p.apply t (Perk.build pool (needs.map (·,0)) (start []))).hero
    kit t == kit (t+1)).map (·.key)
/-- A version in which the cold hook takes damage away. -/
def weakHook : List Boon := pool.map fun p => if p.key == "cold hook" then {p with apply := fun _ k => {k with power := k.power*0.6}} else p
def firstFin : List Boon := (pool.filter (·.key != "third fin")) ++ [passive "third fin" .hull [] fun _ k => {k with charges := k.charges + 1}]

/-- Plans of a player who thinks about the build. -/
def plans : List Plan := .even :: voices.map .devoted
/-- Win rates in a calm run and in a run with much pressure. The first row belongs to a player who chooses by chance. -/
def planRows (rooms : Rooms) (count : Nat) : List (Plan × List Rat) :=
  (.drift :: plans).map fun p => (p,[wins (fleet rooms [2,2] p adept count),wins (fleet rooms [4,3,1,0,1,1,2] p adept count 6)])
def rate (l : List (Plan × List Rat)) (p : Plan) (i : Nat) : Rat := ((l.lookup p).getD []).getD i 0

def planTable : List (Plan × List Rat) := planRows grounds 800
def open_ (plans : List Plan) : Bool :=
  dead plans [0,1] (rate planTable) (5/100) == [] && dominant plans [0,1] (rate planTable) (5/100) == []

def reached (r : Run) : Rat := r.cleared
/-- Careers of players who learn and of players who never learn. -/
def learners : List (List (Career.Entry Run)) := careers grounds .drift true 120 30
def stubborn (shop : Career.Shop := ship) (players : Nat := 40) : List (List (Career.Entry Run)) := careers grounds .drift false players 40 shop
/-- Blocks of five runs after which a player gets no deeper, before the player reaches the last guardian most of the time. -/
def standstill (l : List (List (Career.Entry Run))) : List Nat := Career.walls (Career.blocks 5 (Career.curve l reached)) 7 (1/4)
/-- A shop with prices five times as high. -/
def dearShip : Career.Shop := {items := ship.items.map fun i => {i with prices := i.prices.map (5*·)}}
/-- The first shop had no upgrade against damage and no second breath. -/
def firstShip : Career.Shop := {items := ship.items.take 2}

def early (l : List (List (Career.Entry Run))) : Bool := Career.wonBy l Run.won 10 ≤ 1/3 && 9/10 ≤ Career.wonBy l Run.won 18
/-- The number of the first won run, or 99 without a win. -/
def firstWins (l : List (List (Career.Entry Run))) : List Nat := l.map fun c => ((c.findIdx? (·.result.won)).map (· + 1)).getD 99
/-- The first wins of a lucky, a usual and an unlucky player: five of 100 players are luckier, and five have less luck. -/
def patience (l : List (List (Career.Entry Run))) : Bool := (luck (firstWins l)).any fun (lucky,_,unlucky) => 6 ≤ lucky && unlucky ≤ 20
/-- The usual player who never learns against the usual player who learns. -/
def gap (slow fast : List (List (Career.Entry Run))) : List Pace :=
  pace [("never learns",quantile 50 (firstWins slow)),("learns",quantile 50 (firstWins fast))] 6 30 3
def firstRun : Band := ⟨0,3/100⟩
def skillOnly : Band := ⟨5/100,25/100⟩
def tense : Band := ⟨35/100,70/100⟩
def judge (b : Band) (l : List Run) : Verdict := b.judge (l.countP (·.won)) l.length

/-- The cost of a room plan: the mean over the five starts. -/
def band (first last : Nat) (l : List ((Nat × Nat) × List Rat)) : List Rat := (l.filter fun r => first ≤ r.1.1 && r.1.1 ≤ last).map fun r => average r.2
def within (b : Band) (l : List Rat) : Bool := !l.isEmpty && l.all fun x => b.miss x = 0
/-- The greatest change of a cost by a start one meter away, as a share of the cost. -/
def wobble (l : List ((Nat × Nat) × List Rat)) : Rat :=
  (l.map fun (_,r) => (r.map fun x => (x - r.headD 0).abs).foldl max 0/max 1 (average r)).foldl max 0
def costTable : List ((Nat × Nat) × List Rat) := costs grounds 200
def gentle (l : List ((Nat × Nat) × List Rat)) : Bool := within ⟨9,22⟩ (band 0 2 l) && within ⟨18,32⟩ (band 4 6 l)
def guarded (l : List ((Nat × Nat) × List Rat)) : Bool := within ⟨40,60⟩ (band 3 3 l) && within ⟨75,100⟩ (band 7 7 l)
/-- A version with twice the damage. -/
def cruel (rooms : Rooms) : Rooms :=
  rooms.map fun (c,g) => ({c with plans := c.plans.map fun p => p.map fun w => {w with foes := w.foes.map fun (e,at_) => (e.scale 1 2,at_)}},g)
def sighted (rooms : Rooms) (notice : Nat) (react : Float := adept.react) : Rat :=
  average ((places rooms).map fun p => milli (harm (spar rooms (usual p.1).hero p 30 {adept with notice,react})))
def finned (rooms : Rooms) (dash : Dash) : Rat :=
  average ((places rooms).map fun p => milli (harm (spar rooms {(usual p.1).hero with dash} p 30)))
/-- Strikes that nobody can leave on foot after the usual reaction. -/
def dashOnly (l : List Enemy) : List String :=
  (l.flatMap fun e => (e.strikes ++ e.phases.flatMap (·.2)).filterMap fun s =>
    if (s.slack (Kit.hero {}).speed newbie.react).any (· < 0) then some (e.name ++ ": " ++ s.name) else none).eraseDups
def falls (rooms : Rooms) (gifts : List String) : Nat :=
  ((spar rooms (Perk.build pool (gifts.map (·,0)) (start [])).hero (6,0) 60).map (·.falls)).sum
def island (level : Blockout) : Bool :=
  let g := survey level [⟨2,6,0⟩,⟨11,12,0⟩]
  (g.next? ⟨2,6,0⟩ ⟨11,12,0⟩).isNone && 10.5 < (g.leap ⟨11.5,7,0⟩ ⟨0,1,0⟩ (Kit.hero {}).dash.length).y
def hidden (level : Blockout) : Float := (survey level [⟨2,8,0⟩]).cover ⟨13,8,0⟩
/-- The doors of a run: two different rewards, and a voice behind each of the first ones. -/
def doorsHold : Bool := (List.range 300).all fun k =>
  let (first,d) := doors true (.ofSeed (fresh+k))
  let (later,_) := doors false d
  [first,later].all (fun l => l.length == 2 && l.eraseDups.length == 2) && first.all fun r => voices.any fun v => r == .voice v
/-- The rewards that some door of these runs shows. -/
def shown : Nat := (((List.range 300).flatMap fun k => (doors false (.ofSeed (fresh+k))).1).eraseDups).length
/-- The share of upgrades above the lowest tier. -/
def tiers (rooms : Rooms) (levels : List Nat) : Rat := share ((fleet rooms levels .drift adept 200 3).flatMap fun r => r.owned.map (0 < ·.2))
/-- Rooms that the first level of each other item adds under pressure. -/
def gains (rooms : Rooms) (count : Nat) (items : List Nat) : List Rat :=
  let depth (l : List Nat) := average ((fleet rooms l .drift adept count 3).map reached)
  let base := depth []
  items.map fun i => depth ((List.replicate 7 0).set i 1) - base
def spread (l : List Rat) : Rat := l.foldl max 0 - l.foldl min 1
/-- Win rates with all starts moved by one meter. -/
def shifted (rooms : Rooms) (count : Nat) (moves : List Vec := near) : List Rat :=
  moves.map fun m => wins (fleet rooms [2,2] .drift adept count 0 m)

/-! ## Flow of play in one full run. The times and the strain are estimates of the designer. -/

def flow : Flow := {quiet := 90, push := 100, beats := [
  {name := "Deck of the ship",seconds := 30,role := .story,strain := 1,reward := "a dive suit",
    story := "The bell rang once a year. Since it sank, nobody in the town grows older.",art := ["rain","harbor lamp","ship cook"]},
  {name := "Cargo hold",seconds := 40,role := .teach,skill := "leave a marked area",strain := 3,reward := "first voice",art := ["red cone on the floor","crab","muffled hit"]},
  {name := "Two doors",seconds := 15,role := .rest,strain := 1,reward := "a choice",art := ["door signs of four voices"]},
  {name := "Bow walk",seconds := 40,role := .teach,skill := "throw an enemy into a pit",strain := 4,reward := "second upgrade",
    story := "The crew cut the rope of the bell.",art := ["broken deck","falling crab","bubbles"]},
  {name := "Galley",seconds := 40,role := .test,skill := "leave a marked area",strain := 4,reward := "third upgrade",art := ["counter","mortar shell","pans"]},
  {name := "Air pocket",seconds := 15,role := .rest,strain := 1,art := ["air bubble","lamp"]},
  {name := "Engine room",seconds := 60,role := .test,skill := "leave a marked area",strain := 7,reward := "half of the health back",
    story := "The boatswain still guards the cut rope.",art := ["pistons","chain","boatswain theme"]},
  {name := "Edge of the trench",seconds := 20,role := .rest,strain := 2,art := ["blue light","long view down"]},
  {name := "Vent field",seconds := 40,role := .twist,skill := "leave a marked area",strain := 6,reward := "fifth upgrade",art := ["steam before a blast","orange floor"]},
  {name := "Two shelves",seconds := 40,role := .test,skill := "throw an enemy into a pit",strain := 6,reward := "sixth upgrade",art := ["bridge","rock with a mortar"]},
  {name := "Kelp wall",seconds := 15,role := .rest,strain := 2,art := ["kelp","slow music"]},
  {name := "Kelp forest",seconds := 45,role := .test,skill := "leave a marked area",strain := 7,reward := "seventh upgrade",art := ["stems","shadows"]},
  {name := "Rope to the bell",seconds := 15,role := .rest,strain := 3,story := "The warden is the bell founder.",art := ["rope","low tone"]},
  {name := "Bell",seconds := 90,role := .test,skill := "leave a marked area",strain := 9,reward := "one more year for the town",art := ["bell","warden theme","sparks"]}]}
/-- The shortest fight of a good player and the usual fight and hits of a new one. The build is the usual one for the part of the run. -/
def measure (rooms : Rooms) (beat : String) (place : Nat × Nat) : Flow.Measure :=
  let time (p : Pilot) := (spar rooms (usual place.1).hero place 40 p).map (·.time)
  {beat,best := some ((time adept).foldl min 1e9),usual := some (mean (time newbie)),trouble := some (harm (spar rooms (usual place.1).hero place 40 newbie)/10)}
def measuresOf (rooms : Rooms) : List Flow.Measure := [("Cargo hold",0,0),("Galley",1,0),("Bow walk",2,0),("Engine room",3,0),("Vent field",4,0),
  ("Kelp forest",5,1),("Two shelves",6,0),("Bell",7,0)].map fun (b,p) => measure rooms b p
def measures : List Flow.Measure := measuresOf grounds

def brief : List (Brief Nat) := [
  ⟨1,"Rooms",[``grounds,``chambers,``bow],[
    .sample "Every room plan has valid solids, free starts, ways for all enemies and a warning before each attack"
      (grounds.all fun (c,g) => issues c.level == [] && (List.range c.plans.length).all fun i => (c.brawl i).issues g newbie.react == []),
    .sample "The counter of the galley hides a third of the floor from its spitter" (1/3 < hidden galley),
    .sample "Nobody walks to the rock between the shelves, but a dash from the bridge lands on it"
      (island shelf),
    .review "Walk through each room in the engine and check the camera behind the posts."]⟩,
  ⟨2,"Diver",[``Kit.hero,``dashOnly],[
    .sample "On foot a new player can leave every attack of the common enemies. Only the guardians have attacks that need a dash"
      (dashOnly [crab,spitter,lancer,mortar,turtle] == [] && dashOnly [boatswain,warden] != []),
    .sample "Without a dash the diver loses more than one and a half times as much health" (3/2*finned grounds {} < finned grounds {charges := 0}),
    .sample "A player who sees no attack coming loses ten times as much as a player who sees all of them" (10*sighted grounds 100 < sighted grounds 0)]⟩,
  ⟨3,"Enemies",[``crab,``spitter,``lancer,``mortar,``turtle,``boatswain,``warden],[
    .sample "A push throws enemies into the gaps between the shelves, and the plain hook does not"
      (falls grounds [] == 0 && 20 ≤ falls grounds ["riptide hook"]),
    .review "Show each attack to a new player without a word. Ask where it will hit."]⟩,
  ⟨4,"Difficulty of the rooms",[``Chamber.brawl,``costs,``usual],[
    .sample "Each plan of the wreck costs 9 to 22 health, and each plan of the trench 18 to 32"
      (gentle costTable),
    .sample "The boatswain costs 40 to 60 health and the warden 75 to 100"
      (guarded costTable),
    .sample "A start one meter away changes the cost of a plan by at most a third" (wobble costTable ≤ 1/3)]⟩,
  ⟨5,"Doors",[``doors,``rewards],[
    .sample "In 300 runs two doors show two different rewards, and each first door shows a voice" doorsHold,
    .sample "All seven rewards appear" (shown == 7),
    .review "Ask players at each door why they chose it."]⟩,
  ⟨6,"Upgrades of a run",[``pool,``worthRows],[
    .sample "A legal order of offers leads to each of the 28 upgrades" (Perk.issues pool == [] && pool.length == 28),
    .sample "Every tier changes the hero" (flat pool == []),
    .sample "The check finds the third fin of the first version, whose tiers were all the same" (flat firstFin == ["third fin"]),
    .sample "Each upgrade makes a build last 3 to 60 percent longer" (askew (worthRows) == []),
    .sample "No upgrade loses to one rival by ten points in every room of the tour" (beaten (worthRows) == []),
    .sample "The first white heat was worth less than five percent in two common rooms"
      ((worths grounds firstHeat ["white heat"] [(0,0),(2,1)] 40).all fun r => r.2.all (· < 1/20))]⟩,
  ⟨7,"Combinations",[``pairsOf,``matches_],[
    .sample "At least three pairs kill a quarter faster than the sum of their parts" (3 ≤ matches_.length),
    .sample "No pair reaches two and a half times the sum of its parts" (calm matches_),
    .review "Let players name their favorite pair after ten runs."]⟩,
  ⟨8,"Plans for a build",[``plans,``planRows],[
    .sample "Five plans: none loses to one other plan by five points both in a calm and in a hard run, and none is the best by five points in both"
      (open_ plans),
    .sample "Each plan wins more often than choices by chance" (trap plans [0,1] (rate planTable) (rate planTable .drift) == []),
    .sample "Starts one meter away change the win rate of a run by less than ten points"
      (spread (shifted grounds 400) < 1/10)]⟩,
  ⟨9,"Shop on the ship",[``ship,``start],[
    .sample "A player can buy every level of all seven items" (ship.stuck == [] && ship.items.length == 7),
    .sample "In the first 30 runs nobody waits longer than three runs for a purchase" (learners.all fun c => Career.drought ship c ≤ 3),
    .sample "The first level of six items makes a run under pressure longer" ((gains grounds 300 [0,1,2,3,5,6]).all (0 < ·)),
    .sample "Full charts double the share of rare upgrades" (2*tiers grounds [] < tiers grounds [0,0,0,0,3])]⟩,
  ⟨10,"Results by run number",[``learners,``stubborn,``pressure,``tense],[
    .sample "The first run ends with a win in less than three of 100 cases" (judge firstRun (fleet grounds [] .drift newbie 400) == .inside),
    .sample "Of players who learn, at most a third wins within ten runs and nine of ten within 18"
      (early learners),
    .sample "A lucky player who learns wins first after five runs or more, and an unlucky one within 20" (patience learners),
    .sample "A player who never learns needs at most three times as many runs for the first win" (gap stubborn learners == []),
    .sample "Nine of ten players who never learn win within 40 runs" (9/10 ≤ Career.wonBy stubborn Run.won 40),
    .sample "Until the last guardian, each five runs bring a player who never learns a quarter of a room deeper" (standstill stubborn == []),
    .sample "With only two items in the shop this player stands still" (standstill (stubborn firstShip) != []),
    .sample "A learned player without any permanent upgrade wins 5 to 25 percent" (judge skillOnly (fleet grounds [] .drift adept 1200) == .inside),
    .sample "With pressure, runs 21 to 30 stay between 35 and 70 percent" (let (w,n) := Career.tally learners Run.won 20 10; tense.judge w n == .inside),
    .sample "Without pressure a full shop wins more than 95 percent" (95/100 < wins (fleet grounds [5,4,2,1,3,3,5] .drift adept 200))]⟩,
  ⟨11,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" ((flow.clashes measures).isEmpty),
    .review "Record the time of each beat with five new players."]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (chambers,ship,(pool.map fun p => (p.key,p.needs,(p.apply 0 {}).hero)))
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def wish : Brief.Basis := .assumed "A choice of the designer. No play test supports it yet."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Sees the way through a room at once.",[
    .limit "Every room plan has valid solids, free starts, ways for all enemies and a warning before each attack" (.derived [``chambers] "A blocked enemy or a hidden attack breaks the room."),
    .limit "The counter of the galley hides a third of the floor from its spitter" wish,
    .limit "Nobody walks to the rock between the shelves, but a dash from the bridge lands on it" (.derived [``shelf] "The rock asks for the dash.")],[]⟩,
  ⟨2,"Blames the own timing and not the game after a hit.",[
    .limit "On foot a new player can leave every attack of the common enemies. Only the guardians have attacks that need a dash" wish,
    .limit "Without a dash the diver loses more than one and a half times as much health" wish,
    .limit "A player who sees no attack coming loses ten times as much as a player who sees all of them" wish],
    ["The simulated player always knows the edge of an area. A real player must read it from the picture."]⟩,
  ⟨3,"Laughs when a crab falls into the gap.",[.limit "A push throws enemies into the gaps between the shelves, and the plain hook does not" wish],[]⟩,
  ⟨4,"Feels each part of the way as harder than the last one.",[
    .limit "Each plan of the wreck costs 9 to 22 health, and each plan of the trench 18 to 32" fit,
    .limit "The boatswain costs 40 to 60 health and the warden 75 to 100" fit,
    .limit "A start one meter away changes the cost of a plan by at most a third" fit],
    ["The build for the trench is one example. Another build can find another room harder."]⟩,
  ⟨5,"Thinks for a moment at each door.",[
    .limit "In 300 runs two doors show two different rewards, and each first door shows a voice" (.derived [``doors] "Two equal doors are no choice."),
    .limit "All seven rewards appear" (.derived [``rewards] "A reward that never appears is missing.")],[]⟩,
  ⟨6,"Is glad about each offer.",[
    .limit "A legal order of offers leads to each of the 28 upgrades" (.derived [``pool] "An upgrade that nobody gets is wasted work."),
    .limit "Every tier changes the hero" (.derived [``pool] "A higher tier promises more."),
    .limit "The check finds the third fin of the first version, whose tiers were all the same" fit,
    .limit "Each upgrade makes a build last 3 to 60 percent longer" wish,
    .limit "No upgrade loses to one rival by ten points in every room of the tour" wish,
    .limit "The first white heat was worth less than five percent in two common rooms" fit],[]⟩,
  ⟨7,"Finds a pair that belongs together.",[
    .limit "At least three pairs kill a quarter faster than the sum of their parts" wish,
    .limit "No pair reaches two and a half times the sum of its parts" wish],
    ["Only pairs are tested, and only for the speed of kills. A set of three upgrades can still be too strong."]⟩,
  ⟨8,"Tries another voice in the next run.",[
    .limit "Five plans: none loses to one other plan by five points both in a calm and in a hard run, and none is the best by five points in both" wish,
    .limit "Each plan wins more often than choices by chance" (.derived [``plans] "A plan that loses to chance is a trap."),
    .limit "Starts one meter away change the win rate of a run by less than ten points" fit],[]⟩,
  ⟨9,"Brings something home from each lost run.",[
    .limit "A player can buy every level of all seven items" (.derived [``ship] "The shop must not show an item that nobody can buy."),
    .limit "In the first 30 runs nobody waits longer than three runs for a purchase" wish,
    .limit "The first level of six items makes a run under pressure longer" wish,
    .limit "Full charts double the share of rare upgrades" wish],[]⟩,
  ⟨10,"Loses, learns and wins after some evenings.",[
    .limit "The first run ends with a win in less than three of 100 cases" wish,
    .limit "Of players who learn, at most a third wins within ten runs and nine of ten within 18" fit,
    .limit "A lucky player who learns wins first after five runs or more, and an unlucky one within 20" fit,
    .limit "A player who never learns needs at most three times as many runs for the first win" fit,
    .limit "Nine of ten players who never learn win within 40 runs" wish,
    .limit "Until the last guardian, each five runs bring a player who never learns a quarter of a room deeper" wish,
    .limit "With only two items in the shop this player stands still" fit,
    .limit "A learned player without any permanent upgrade wins 5 to 25 percent" wish,
    .limit "With pressure, runs 21 to 30 stay between 35 and 70 percent" wish,
    .limit "Without pressure a full shop wins more than 95 percent" fit],
    ["The speed of learning is a guess. The first wins move with it."]⟩,
  ⟨11,"Rests after each hard part.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 11) rows
  guardBriefSamples rows ``brief (tries := 200)
    -- Each broken version is a small sample of a worse design. The changes of the check would play thousands of runs for each of these rows.
    (broken := [
      ("Without a dash the diver loses more than one and a half times as much health",3/2*finned grounds {safe := 0,length := 1} < finned grounds {charges := 0}),
      ("A player who sees no attack coming loses ten times as much as a player who sees all of them",10*sighted grounds 100 9 < sighted grounds 0 9),
      ("Each plan of the wreck costs 9 to 22 health, and each plan of the trench 18 to 32",gentle (costs (cruel grounds) 20)),
      ("The boatswain costs 40 to 60 health and the warden 75 to 100",guarded (costs (cruel grounds) 20)),
      ("A start one meter away changes the cost of a plan by at most a third",wobble (costs grounds 3 [{},⟨-30,0,0⟩]) ≤ 1/3),
      ("Each upgrade makes a build last 3 to 60 percent longer",askew (worths grounds weakHook ["cold hook"] tour 5) == []),
      ("No upgrade loses to one rival by ten points in every room of the tour",beaten (worths grounds weakHook (rivalSets.headD []) tour 60) == []),
      ("The first white heat was worth less than five percent in two common rooms",
        (worths grounds pool ["white heat"] [(0,0),(2,1)] 40).all fun r => r.2.all (· < 1/20)),
      ("At least three pairs kill a quarter faster than the sum of their parts",3 ≤ (pairsOf grounds pool ["riptide hook","storm anchor","mist dash","whetstone"]).length),
      ("No pair reaches two and a half times the sum of its parts",calm (pairsOf grounds hotShock ["cold hook","thermal shock"])),
      ("Five plans: none loses to one other plan by five points both in a calm and in a hard run, and none is the best by five points in both",open_ (.drift :: plans)),
      ("Each plan wins more often than choices by chance",trap [.drift] [0,1] (rate planTable) (rate planTable .even) == []),
      ("Starts one meter away change the win rate of a run by less than ten points",spread (shifted grounds 40 [{},⟨-30,0,0⟩]) < 1/10),
      ("In the first 30 runs nobody waits longer than three runs for a purchase",(careers grounds .drift true 4 30 dearShip).all fun c => Career.drought dearShip c ≤ 3),
      ("The first level of six items makes a run under pressure longer",(gains grounds 40 [7]).all (0 < ·)),
      ("Full charts double the share of rare upgrades",2*tiers grounds [] < tiers grounds [0,0,0,0,1]),
      ("The first run ends with a win in less than three of 100 cases",judge firstRun (fleet grounds [] .drift adept 400) == .inside),
      ("Of players who learn, at most a third wins within ten runs and nine of ten within 18",early stubborn),
      ("A lucky player who learns wins first after five runs or more, and an unlucky one within 20",patience stubborn),
      ("A player who never learns needs at most three times as many runs for the first win",gap (stubborn firstShip) learners == []),
      ("Nine of ten players who never learn win within 40 runs",9/10 ≤ Career.wonBy (stubborn firstShip) Run.won 40),
      ("Until the last guardian, each five runs bring a player who never learns a quarter of a room deeper",standstill (stubborn firstShip) == []),
      ("With only two items in the shop this player stands still",standstill stubborn != []),
      ("A learned player without any permanent upgrade wins 5 to 25 percent",judge skillOnly (fleet grounds [] .drift newbie 400) == .inside),
      ("With pressure, runs 21 to 30 stay between 35 and 70 percent",judge tense (fleet grounds [5,4,2,1,3,3,5] .drift adept 200) == .inside),
      ("Without pressure a full shop wins more than 95 percent",95/100 < wins (fleet grounds [5,4,2,1,3,3,5] .drift adept 100 8)),
      ("The simulation contradicts no time and no strain",(({flow with beats := flow.beats.map fun b => {b with seconds := 10}} : Flow).clashes measures).isEmpty)])
    (tools := [``fresh,``spar,``places,``costs,``stamina,``worths,``worthRows,``speeds,``fleet,``careers,``tour,``items,``tiers,``gains,``shifted,``planRows,``measure,``measuresOf,
      ``sighted,``finned,``falls,``milli,``mean,``share,``average,``learners,``stubborn,``firstWins,``shown,``doorsHold])
  guardBriefMap rows (Brief.MapTopic.delve ++ Brief.MapTopic.direction) [("Solids",[1]),("Hero",[2]),("Enemies",[3]),("Room fights",[4]),("Doors",[5]),
    ("Upgrades",[6]),("Combinations",[7]),("Build variety",[8]),("Permanent upgrades",[9]),("Results by run",[10]),("Win rate target",[10]),("Flow of play",[11])]
  guardBriefFlow aims 11 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 11)
end GamelibTest.BellDiver
