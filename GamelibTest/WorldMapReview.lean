import Gamelib.Space.Blockout.Solid
import Gamelib.World.Map.Review
import Gamelib.World.Rules.FightArms
import Gamelib.World.Rules.FightGoal
import Gamelib.World.Rules.FightMind
import Gamelib.World.Rules.FightShots
import Gamelib.World.Rules.FightWaves
import Gamelib.World.Rules.Strike
import Gamelib.World.Rules.Walk

/-! Exits, waits and weapons of played runs, places for defenders, and plans of towers that are calculated first and then played. -/

namespace GamelibTest.WorldMapReview
open Gamelib World World.Map Blockout
open Rules Rules.Fight

def body (name side : String) (at_ : Vec) (health : Float) (facts : List (String × String) := []) (stats : List (String × Float) := []) : Thing :=
  {name,side,kind := "person",parts := #[{shape := .capsule 0.3 1.4}],mass := 70,frame := {at_ := at_ + ⟨0,0,1.1⟩},
   upright := true,legs := 0.4,facts,stats := [("walk",4)] ++ stats,meters := [("health",⟨health,health,0⟩)]}
def floor : Thing := Solid.box "floor" ⟨0,0,-0.5⟩ ⟨60,60,1⟩

/-! ## Exits and weapons -/
def told (l : List (Float × Event)) (names : List String) : Check.Seen :=
  let last : World := {things := (names.map fun n => ({name := n} : Thing)).toArray}
  ⟨[{result := {won := some ["a"],seconds := 30,last},events := l.toArray}],last⟩
def log : Check.Seen := told [(1,{kind := "swing",who := some 0,what := "axe"}),(1.2,{kind := "landed",who := some 0,whom := some 1,what := "axe"}),
  (1.3,{kind := "slain",who := some 0,whom := some 1,what := "person"}),
  (1.3,{kind := "gone",who := some 1}),(2,{kind := "fire",who := some 2,what := "bow"}),(3,{kind := "fire",who := some 2,what := "bow"}),
  (20,{kind := "gone",who := some 2}),(21,{kind := "gone",who := some 3})] ["a","b","c","crate"]
#guard (log.tapes.flatMap fun t => exits t ["a","b","c"]) == [⟨1,1.3,28.7,some 0⟩,⟨2,20,10,none⟩]
#guard yields log ["axe","bow","spoon"] == [⟨"axe",1,1,1,1⟩,⟨"bow",1,2,0,0⟩,⟨"spoon",0,0,0,0⟩]
#guard (yields log).map (·.worth) == [1,0]

/-! ## Towers. The way makes a turn, so a place at the corner covers the most of it. -/
def way : List Vec := [⟨-20,0,0⟩,⟨0,0,0⟩,⟨0,20,0⟩]
def small : Tower := {name := "small",cost := 50,range := 6,harm := 20}
def big : Tower := {name := "big",cost := 120,range := 10,harm := 30,limit := 1}
def sites : List Vec := [⟨-18,3,2⟩,⟨-9,-3,2⟩,⟨2,-2,2⟩,⟨-3,3,2⟩,⟨3,10,2⟩,⟨12,12,2⟩]
def defense (budget : Nat) : TowerMap := {towers := [small,big],sites,budget,groups := [{name := "walkers",way,health := 100,speed := 4,count := 3,gap := 1}]}
def plans (budget : Nat) : List (TowerPlan × List Float) := (defense budget).plans {things := #[floor]}
#guard (plans 50).map (fun (p,_) => p.map fun (t,at_) => (t.name,at_)) |>.head? |>.any fun p => p == [("small",⟨-3,3,2⟩)]
#guard (plans 220).all (fun (p,_) => p.cost ≤ 220 && (p.countP (·.1.name == "big")) ≤ 1) && (plans 220).length == 4
#guard (plans 300).head?.any (fun (_,l) => l.all (· == 1)) && (plans 50).head?.any (fun (_,l) => l.all (· < 0.7)) && plans 20 == []
-- A wall around the corner makes other places better.
#guard ((defense 50).plans {things := #[floor,Solid.slab "wall" (-10) 0 1 1.3 0 4]}).head?.any fun (p,_) => p.all fun (_,at_) => at_ != ⟨-3,3,2⟩

/-- The same towers in a real game: nobody may reach the keep. -/
def raid : List Raid := [{groups := [{thing := body "walker" "foe" {} 100 [("mind","walker")] [("leak",1)],count := 3,entry := .places [⟨-20,0,1.1⟩],every := 1}],pause := 0.1}]
def rules := walk ++ breach ++ mortal ++ arms [{name := "small",shot := "ball",every := 0.5},{name := "big",shot := "rock",every := 1}] ++ sentries 40 ++
  shots [{name := "ball",speed := 40,amount := 10,life := 1},{name := "rock",speed := 40,amount := 30,life := 1}] ++
  fighters [{name := "walker",tricks := [],patrol := [⟨0,0,1.1⟩,⟨0,20,1.1⟩],stroll := 1,view := 0}] ++ waves (raid[·]?)
def game (p : TowerPlan) := ({
  rules
  start := fun _ => {things := #[floor,{Solid.box "keep" ⟨0,20,0.5⟩ ⟨0.5,0.5,1⟩ with side := "own",stats := [("core",1)],meters := [("lives",⟨1,1,0⟩)]}] ++
    (p.map fun (t,at_) => ({Solid.box t.name at_ ⟨0.5,0.5,0.5⟩ with side := "own",solid := false,stats := [("watch",t.range),(t.name,1)],facts := [("hand",t.name)]} : Thing)).toArray}
  limit := 20
  over := fun w =>
    if w.things.any fun t => t.name == "keep" && t.meters.any (·.2.value ≤ 0) then some ["foe"]
    else if 5 < w.time && !w.things.any fun t => !t.gone && t.side == "foe" then some ["own"] else none
  sides := ["own","foe"] } : Check.Game _)
#guard (settle game "own" [[],((plans 50).headD default).1,((plans 300).headD default).1] 1).map (fun (p,v) => (p.length,v)) == some (4,⟨1,1⟩)
-- Two big towers hold the keep from good places. The search moves one of them away from its useless place.
def pair (l : List Vec) := game (l.map fun p => (big,p))
#guard !(pair [⟨12,12,2⟩,⟨2,-2,2⟩]).wins "own" 0 && (posts pair "own" [⟨12,12,2⟩,⟨2,-2,2⟩] [⟨-20,-9,2⟩,⟨-9,-3,2⟩,⟨3,10,2⟩] 1).2 == ⟨1,1⟩
#guard (posts pair "own" [⟨12,12,2⟩,⟨2,-2,2⟩] [⟨25,25,2⟩] 1) == ([⟨12,12,2⟩,⟨2,-2,2⟩],⟨0,1⟩)

end GamelibTest.WorldMapReview
