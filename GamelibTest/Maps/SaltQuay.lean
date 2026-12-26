import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# Salt Quay | Two teams fight for two stores in a harbor

Five attackers carry a charge to one of two stores. Five defenders hold the stores. The teams change sides after twelve rounds and buy their
weapons with the money of earlier rounds.

Lengths are meters. The attackers start in the west and the defenders in the east. Store A lies in the north and store B in the south.
The soldiers of the simulation follow plans and have average aim. The rates compare plans and maps. They do not predict real players.
-/
namespace GamelibTest.SaltQuay
open Gamelib Blockout Blockout.Skirmish Gamelib.DesignDoc

/-! ## Map -/

def block (name : String) (x0 x1 y0 y1 : Float) (high : Float := 4) : Solid := .slab name x0 x1 y0 y1 0 high
/-- The fences break the straight lane between the stores. -/
def fences : List Solid := [block "north fence" 66 73 32 33,block "south fence" 61 68 16 17]
def quay (more : List Solid := fences) : Blockout := {runner := {speed := 5.5}, solids := #[
  .box "ground" ⟨36,22,-0.5⟩ ⟨74,46,1⟩,
  block "west" (-1) 0 (-1) 45,block "east" 72 73 (-1) 45,block "south" (-1) 73 (-1) 0,block "north" (-1) 73 44 45,
  block "warehouse" 10 44 28 36,block "offices" 10 44 8 18,block "crane" 50 62 17 32,
  block "gate A" 48 50 34 40.5,block "gate B" 46 48 3.5 18,
  block "crate A" 56 58 35 37 2,block "stack A" 61 63 40 42 2,block "crate B" 58 60 7 9 2,block "stack B" 64 66 2 4 2] ++ more.toArray}
def storeA : Vec := ⟨58,39,0⟩
def storeB : Vec := ⟨62,6,0⟩
def stores : Array Zone := #[⟨storeA + ⟨0,0,1⟩,⟨8,8,3⟩⟩,⟨storeB + ⟨0,0,1⟩,⟨8,8,3⟩⟩]

/-! ## Weapons. The number is the place in the price list. -/

def pistol : Gun := {name := "pistol", damage := 34, every := 0.32, hit := 0.34, near := 12, far := 75, moving := 0.4}
def carbine : Gun := {name := "carbine", damage := 34, every := 0.3, hit := 0.34, near := 12, moving := 0.35}
def rifle : Gun := {name := "rifle", damage := 36, every := 0.3, hit := 0.35, near := 12}
def kits : Array (Gun × Float) := #[(pistol,0.2),(carbine,0.25),(rifle,0.3)]
def arm (kit : Nat) (l : List Soldier) : List Soldier :=
  l.map fun s => {s with gun := (kits.getD kit default).1, armor := (kits.getD kit default).2}

/-! ## Plans -/

def walk (i : Nat) (stops : List (Vec × Float)) : Soldier := {start := ⟨3,18+2*i.toFloat,0⟩, stops, gun := rifle, armor := 0.3}
def rush (store : Vec) : List Soldier := (List.range 5).map fun i => walk i [(store + ⟨i.toFloat*0.5-1,-1,0⟩,99)]
/-- Three attackers take the outer lane, and two come through the middle. -/
def split (lane middle store : Vec) : List Soldier :=
  (List.range 5).map fun i => walk i (if i < 3 then [(lane,1.5),(store,99)] else [(⟨46,24,0⟩,1.5),(middle,0),(store,99)])
def smoke (x y : Float) : Smoke := ⟨⟨x,y,1⟩,3,9,19⟩
def splitA := split ⟨43,40,0⟩ ⟨55,34,0⟩ storeA
def splitB := split ⟨43,4,0⟩ ⟨46,24,0⟩ storeB
def raids : List Raid := [⟨"rush A",rush storeA,[]⟩,⟨"rush B",rush storeB,[]⟩,⟨"split A",splitA,[]⟩,⟨"split B",splitB,[]⟩,
  ⟨"split A, smoke in the lane",splitA,[smoke 63 33]⟩,⟨"rush A, smoke at the stack",rush storeA,[smoke 64 38]⟩,
  ⟨"rush B, smoke in the corner",rush storeB,[smoke 70 15]⟩,⟨"split B, smoke at the stack",splitB,[smoke 66 8]⟩]
/-- The result of `Skirmish.posts` against all plans. The search used other seeds than the samples. -/
def hold : List Vec := [⟨65,13,0⟩,⟨71,10,0⟩,⟨69,12,0⟩,⟨65,10,0⟩,⟨68,11,0⟩]
/-- The best places of a search without smokes. -/
def naive : List Vec := [⟨63,23,0⟩,⟨71,16,0⟩,⟨70,14,0⟩,⟨49,4,0⟩,⟨70,15,0⟩]
def round (places : List Vec := hold) (level : Blockout := quay) : Skirmish :=
  {level, sites := stores, attack := rush storeA
   defend := (places.zipIdx).map fun (p,i) => {start := ⟨69,18+2*i.toFloat,0⟩, stops := [(p,1e6)], gun := rifle, armor := 0.3}}
/-- Won rounds of the attackers. All rounds share the ways and lines of sight of one level. -/
def tally (l : List Skirmish) (runs : Nat := 200) : List Nat :=
  ((l.foldl (init := (([] : List Nat),((l.head?).map (·.ground)).getD {nav := default})) fun (out,g) m =>
    let (b,g) := m.series g runs 5000
    (b.countP (·.attack) :: out,g)).1).reverse
def against (places : List Vec) : List Nat := tally (raids.map (round places).raided)
def strongest (l : List Nat) : Nat := l.foldl max 0
/-- The strongest plan of the attackers wins about half of its rounds. -/
def target : Lab.Band := ⟨45/100,65/100⟩

/-! ## Sightlines -/

def eye (x y : Float) : Vec := ⟨x,y,1.5⟩
/-- A place in the lane between the stores that sees both of them. -/
def overlooks (level : Blockout) : Bool :=
  [eye 63 20,eye 65 20,eye 67 20,eye 65 24,eye 67 24,eye 70 24,eye 65 28,eye 70 28].any fun p =>
    [storeA,storeB].all fun s => level.sees p (s + ⟨0,0,1.1⟩)

/-! ## Weapons and money -/

/-- Won rounds of 100 for each kit of the attackers and of the defenders, with the two strongest plans. -/
def table : List (List Nat) :=
  let plans := [4,6].filterMap (raids[·]?)
  let cells := (List.range 3).flatMap fun a => (List.range 3).flatMap fun d => plans.map fun r =>
    let m := round.raided r
    {m with attack := arm a m.attack, defend := arm d m.defend}
  let won := tally cells 100
  (List.range 3).map fun a => (List.range 3).map fun d => (won.getD (6*a+2*d) 0 + won.getD (6*a+2*d+1) 0)/2
def odds (table : List (List Nat)) (a d : Nat) : Rat := ((table.getD a []).getD d 0 : Nat)/100
def purse : RoundEconomy := {kits := #[⟨"pistol",0⟩,⟨"carbine",2000⟩,⟨"rifle",3900⟩], start := 800, cap := 12000, win := 3250, loss := [1400,1900,2400,2900,3400]}
/-- Both teams save their money, both spend it at once, or only the first one saves. -/
def reports (table : List (List Nat)) : List RoundEconomy.Report :=
  [(RoundEconomy.patient,RoundEconomy.patient),(RoundEconomy.eager,RoundEconomy.eager),(RoundEconomy.patient,RoundEconomy.eager)].map fun (a,b) =>
    purse.report (odds table) a b 1000
/-- One better kit helps, and one worse kit leaves a chance. The rows are the attackers. -/
def fairTiers (t : List (List Nat)) : Bool :=
  let at_ (a d : Nat) := (t.getD a []).getD d 0
  [0,1].all fun k => at_ k (k+1) + 10 ≤ at_ k k && at_ k k + 10 ≤ at_ (k+1) k && 15 ≤ at_ k (k+1) && at_ (k+1) k ≤ 90

/-! ## Flow of one round. The times and the strain are estimates of the designer. -/

def flow : Flow := {slack := 10, beats := [
  {name := "Buy", seconds := 20, role := .story, strain := 2, reward := "a kit", story := "The harbor sells to both sides.",
    art := ["price board","coins","rain on tin"]},
  {name := "Run", seconds := 15, role := .rest, strain := 3, story := "The tide runs out of the harbor.", art := ["steps on planks","ropes","gulls"]},
  {name := "First shots", seconds := 5, role := .teach, skill := "read a lane", strain := 6, reward := "a place", art := ["muzzle light","echo from the crane"]},
  {name := "Hold the lane", seconds := 15, role := .test, skill := "read a lane", strain := 7, reward := "a free way", art := ["white smoke","short calls"]},
  {name := "Charge", seconds := 40, role := .twist, skill := "read a lane", strain := 9, reward := "the round", art := ["ticks that get faster","red lamp"]},
  {name := "Next purchase", seconds := 15, role := .rest, strain := 3, reward := "money for the round",
    story := "The board shows who saved.", art := ["price board","tally in chalk"]}]}
/-- The shortest time between two moments of the simulated rounds that have both. -/
def shortest (from_ until_ : Bout → Option Float) : Option Float :=
  let l := (round.raided (raids.getD 1 default)).bouts 60 5000
  (l.filterMap fun b => match from_ b,until_ b with | some x,some y => some (y-x) | _,_ => none).foldl (fun m x => some (m.elim x (min x))) none
def measures : List Flow.Measure :=
  let first (b : Bout) : Option Float := (b.deaths.head?).map (·.1)
  let plant (b : Bout) : Option Float := b.plant.map (·.2)
  [{beat := "Run", best := (round.arrivals.filterMap (·.2.1)).foldl (fun m x => some (m.elim x (min x))) none},
   {beat := "First shots", best := shortest (·.contact) first},
   {beat := "Hold the lane", best := shortest first fun b => some b.time},
   {beat := "Charge", best := shortest plant fun b => some b.time}]

/-- Broken versions for the samples that play many rounds. A changed plan makes them slow, so the check gets one raid or a table that is written by hand. -/
def broken : List (String × Bool) :=
  let first (places : List Vec) := strongest (tally ((raids.take 1).map (round places).raided))
  let equal := List.replicate 3 [50,50,50]
  [("The strongest listed plan wins 45 to 65 of 100 rounds",target.judge (first naive) 200 == .inside),
   ("The draft defense loses at least 70 of 100 rounds to the strongest plan",140 ≤ first hold),
   -- Three kits without a difference.
   ("One better kit helps and does not decide the round",fairTiers equal),
   ("A team that saves wins more often than a team that spends",((reports equal)[2]?).any (11/20 < ·.first)),
   -- A better kit wins each round.
   ("The first round decides less than two of three matches",(reports [[50,0,0],[100,50,0],[100,100,50]]).all (·.opening < 2/3)),
   -- No round gives money.
   ("Two teams that save meet with rifles in at least half of the rounds",
     1/2 ≤ (({purse with win := 0,loss := [0]}).report (odds equal) RoundEconomy.patient RoundEconomy.patient 1000).level)]

def brief : List (Brief Nat) := [
  ⟨1,"Harbor",[``quay,``round],[
    .sample "The solids, plans and weapons are valid" (round.issues == [] && raids.all fun r => (round.raided r).issues == [])]⟩,
  ⟨2,"Arrival",[``round],[
    .sample "The defenders reach each store at least seven seconds before the attackers"
      (round.arrivals.all fun (_,a,d) => match a,d with | some a,some d => d + 7 ≤ a | _,_ => false),
    .sample "A run between the stores takes less time than the run of the attackers to a store"
      ((round.rotation 0 1).any fun t => round.arrivals.all fun (_,a,_) => a.any (t < ·)),
    .review "Measure the running speed in the engine. Then correct the times."]⟩,
  ⟨3,"Sightlines",[``overlooks,``fences],[
    .sample "No listed place in the lane sees both stores" (!overlooks quay),
    .sample "Without the fences one place sees both stores" (overlooks (quay [])),
    .sample "The first contact needs more than two seconds" ((round.contact?).any (2 < ·.1))]⟩,
  ⟨4,"Plans",[``raids,``target],[
    .sample "The strongest listed plan wins 45 to 65 of 100 rounds" (target.judge (strongest (against hold)) 200 == .inside),
    .review "Ask experienced players for a plan that is not in the list. Add it and repeat the search."]⟩,
  ⟨5,"Defense",[``hold,``naive],[
    .sample "The draft defense loses at least 70 of 100 rounds to the strongest plan" (140 ≤ strongest (against naive)),
    .review "The found defense waits near store B and retakes store A. Watch whether players accept this."]⟩,
  ⟨6,"Weapons",[``kits,``rifle,``table],[
    .sample "One better kit helps and does not decide the round" (fairTiers table)]⟩,
  ⟨7,"Money",[``purse,``reports],[
    .sample "The price list and the rewards are valid" (purse.issues == []),
    .sample "Three lost rounds pay for a rifle" (purse.recovery == some 3),
    .sample "The first round decides less than two of three matches" ((reports table).all (·.opening < 2/3)),
    .sample "A team that saves wins more often than a team that spends" (((reports table)[2]?).any (11/20 < ·.first)),
    .sample "Two teams that save meet with rifles in at least half of the rounds" (((reports table)[0]?).any (1/2 ≤ ·.level))]⟩,
  ⟨8,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" ((flow.clashes measures).isEmpty)]⟩]

/-! ## Aims. No person has played this map yet, so no aim is confirmed. -/

def version : String := Brief.version (quay,round,raids)
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Knows each corner by its name after one match.",[],[]⟩,
  ⟨2,"Feels that the other team is always a little earlier or later.",[
    .limit "The defenders reach each store at least seven seconds before the attackers" (.derived [``round] "The defenders need time to take their places."),
    .limit "A run between the stores takes less time than the run of the attackers to a store" (.derived [``round] "A wrong guess must stay repairable.")],[]⟩,
  ⟨3,"Chooses one store to watch and fears for the other one.",[
    .limit "No listed place in the lane sees both stores" (.derived [``fences] "One place for both stores would remove the choice."),
    .limit "Without the fences one place sees both stores" .seen,.limit "The first contact needs more than two seconds" .seen],[]⟩,
  ⟨4,"Believes that each plan can work.",[.limit "The strongest listed plan wins 45 to 65 of 100 rounds" (.derived [``target] "Both sides need a chance.")],[]⟩,
  ⟨5,"Discovers that the best place is not inside a store.",[.limit "The draft defense loses at least 70 of 100 rounds to the strongest plan" .seen],[]⟩,
  ⟨6,"Hopes in a round with a pistol.",[.limit "One better kit helps and does not decide the round" (.derived [``kits] "A hopeless round is lost time.")],[]⟩,
  ⟨7,"Argues with the team about the next purchase.",[
    .limit "Three lost rounds pay for a rifle" (.derived [``purse] "A team that is behind needs a way back."),
    .limit "The first round decides less than two of three matches" .seen,
    .limit "A team that saves wins more often than a team that spends" .seen,
    .limit "Two teams that save meet with rifles in at least half of the rounds" .seen],[]⟩,
  ⟨8,"Breathes between two rounds.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 8) rows
  guardBriefSamples rows ``brief (tries := 200) (broken := broken) (tools := [``tally,``strongest,``against,``odds,``fairTiers,``reports,``measures,``shortest,``target])
  guardBriefTopics rows (Brief.MapTopic.rivalry ++ Brief.MapTopic.direction) [("Solids",[1]),("Arrival times",[2]),("Sightlines",[3]),
    ("Attack plans",[4]),("Defense",[1,5]),("Weapons",[6]),("Economy",[7]),("Win rate target",[4]),("Flow of play",[8])]
  guardBriefFlow aims 8 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 8)
end GamelibTest.SaltQuay
