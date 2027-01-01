import Gamelib.World.Rules.PeopleStates

/-! Computer generals who plan for all troops of a side together. They weigh what a place is worth against its defenders and the way.

They know their own troops, the owner and place of each land, which are public, and the enemy troops that one of their own troops sees now. They give the order `march`, and another rule carries it
out.

Limits: the plan looks at one moment, so it does not guess where an enemy goes. It does not count food. The simple `generals` of another file need less time and suit weak enemies. -/

namespace Gamelib.World.Rules.People
open Blockout (Vec)

/-- `edge` is the least strength of a team for each point of strength that it sees around its goal. `worth` is the value of a land, and `own` multiplies it for an own land in danger. `prey` is the
value of each point of strength that an enemy loses, and `blood` of each point that the team loses. `slow` are the meters of way that cost one point, and `hold` is the cost of one more troop, which
has no time for another goal. `stay` is the value of a goal that the nearest troop has already, so a side does not turn around at each plan. All enemy troops within `around` meters count as
defenders, and a part of those within twice this way. A team waits for a member who is more than `gather` meters behind. A side whose whole strength is less than `dare` times the strength of its
enemies, as others tell it, stays near its own lands and lets the enemy come, but not longer than `patience` seconds without an enemy in sight. -/
structure Marshal where
  every : Float := 3
  sight : Float := 30
  weak : Float := 0.35
  edge : Float := 1.3
  worth : World → Id → Float := fun w i => 1 + ((w.thing? i).map fun t => t.level "people"/10).getD 0
  slow : Float := 60
  around : Float := 12
  own : Float := 1.5
  prey : Float := 1
  blood : Float := 1
  hold : Float := 0.15
  stay : Float := 0.5
  gather : Float := 5
  dare : Float := 1.2
  patience : Float := 60

/-- The strength that one sees from outside: the stat `might`, or 1, by the part of the health. -/
def force (w : World) (i : Id) : Float := match w.thing? i with
  | some t => t.base "might" 1*(match t.meter? "health" with | some m => 0.5 + m.value/max 1e-9 m.most/2 | none => 1)
  | none => 0

/-- All troops with the stat `general` of one side make one plan each `every` seconds. The side takes the goal with the best value and a team for it, and goes on with the rest. Troops without a goal
come together at the own land that is nearest to the enemy. A troop with less than the part `weak` of its health goes to an own land without enemies. The memory holds the last second of each side
with an enemy in sight, and the goal of each troop. -/
def marshals (c : Marshal := {}) : Rule (List (String × Float) × List (Id × Id)) := .keep "marshals" (fun _ => ([],[])) fun w (s,had) => if !due w c.every then (#[],s,had) else Id.run do
  let mut out := #[]
  let mut s := s
  let mut has : List (Id × Id) := []
  let all := w.things.zipIdx.filterMap fun (t,i) => if !t.gone && 0 < t.base "troop" && 0 < t.level "health" then some (i,t) else none
  let lands := w.things.zipIdx.filterMap fun (t,i) => if !t.gone && 0 < t.base "land" then some (i,t) else none
  let sides := (all.filterMap fun (_,t) => if 0 < t.base "general" && t.side != "" then some t.side else none).toList.eraseDups
  let far (a b : Vec) : Float := (a - b).length
  for side in sides do
    let mine := all.filter fun (_,t) => t.side == side && 0 < t.base "general"
    let some (one,_) := mine[0]? | continue
    let foes := (all.filter fun (j,_) => w.hostile one j && mine.any fun (i,_) => w.sees i j c.sight).map fun (j,u) => (j,u.at_,force w j)
    let danger (p : Vec) : Float := foes.foldl (fun s (_,q,x) => s + x*max 0 (min 1 (2 - far p q/c.around))) 0
    let homes := lands.filter fun (_,t) => t.side == side
    if !foes.isEmpty || !s.any (·.1 == side) then s := (side,w.time) :: s.filter (·.1 != side)
    -- What others tell about the strength of each enemy side, and how much of it is not in sight.
    let others := ((all.filter fun (j,_) => w.hostile one j).map (·.2.side)).toList.eraseDups
    let told := others.map fun n => (n,(all.foldl (fun x (j,t) => if t.side == n then x + force w j else x) (0 : Float)).ceil)
    let hidden (n : String) : Float := max 0 ((told.lookup n).getD 0 - foes.foldl (fun x (j,_,y) => if (w.thing? j).any (·.side == n) then x + y else x) 0)
    let guess (n : String) : Float := hidden n/max 1 ((lands.filter fun (_,t) => t.side == n).size.real)
    let whole := mine.foldl (fun x (i,_) => x + force w i) 0
    let dares := c.dare*told.foldl (fun x (_,y) => max x y) 0 ≤ whole || s.any fun (n,t) => n == side && t + c.patience ≤ w.time
    let close (p : Vec) : Bool := homes.any fun (_,t) => far t.at_ p ≤ 2*c.around
    let home (p : Vec) (calm : Bool) : Option Id := (homes.foldl (init := (none : Option (Float × Id))) fun b (j,t) =>
      let d := far p t.at_; if (!calm || danger t.at_ == 0) && b.all (d < ·.1) then some (d,j) else b).map (·.2)
    let go (i : Id) (j : Id) : Change := .order {who := i,verb := "march",target := some j}
    let mut free := #[]
    for (i,t) in mine do
      let weak := (t.meter? "health").any fun m => m.value < c.weak*m.most
      match if weak then home t.at_ true else none with
      | some j => out := out.push (go i j)
      | none => free := free.push (i,t.at_,force w i)
    -- The goals with their place, their value and their defenders.
    let mut goals : List (Id × Vec × Float × Float) := []
    for (j,t) in lands do
      let x := danger t.at_
      if t.side == side then if 0 < x then goals := (j,t.at_,c.own*c.worth w j,x) :: goals
      else if w.hostile one j && (dares || close t.at_ || t.side == "") then goals := (j,t.at_,c.worth w j,x + guess t.side) :: goals
    for (j,p,_) in foes do if dares || close p then goals := (j,p,0,danger p) :: goals
    for _ in [0:mine.size] do
      if free.isEmpty || goals.isEmpty then break
      let mut best : Option (Float × Id × Vec × Float × List Id) := none
      for (j,p,worth,needs) in goals do
        let way (i : Id) (q : Vec) : Float := far q p - if had.lookup i == some j then c.stay*c.slow/2 else 0
        let near := free.qsort fun (a,x,_) (b,y,_) => way a x < way b y || way a x == way b y && a < b
        let old := if near[0]?.any fun (i,_,_) => had.lookup i == some j then c.stay else 0
        let mut team := []
        let mut power : Float := 0
        for (i,q,x) in near do
          team := i :: team
          power := power + x
          if power < c.edge*needs then continue
          -- The stronger side of a fight keeps the root of the difference of the squares.
          let loss := power - (max 0 (power*power - needs*needs)).sqrt
          let score := old + worth + c.prey*needs - c.blood*loss - far q p/c.slow - c.hold*team.length.real
          if best.all (·.1 < score) then best := some (score,j,p,needs,team)
      let some (_,j,p,needs,team) := best | break
      goals := goals.filter fun (k,q,_,x) => k != j && !(0 < x && far p q ≤ c.around)
      let members := free.filter fun (i,_) => team.contains i
      free := free.filter fun (i,_) => !team.contains i
      let last := members.foldl (fun m (_,q,_) => max m (far q p)) 0
      let middle := (members.foldl (fun s (_,q,_) => s + q) ({} : Vec)).scale (1/max 1 members.size.real)
      has := (members.toList.map fun (i,_,_) => (i,j)) ++ has
      for (i,q,_) in members do
        if 0 < needs && far q p + c.gather < last && far q p < c.around + 4 && c.gather < far q middle then out := out.push (.order {who := i,verb := "march",aim := middle})
        else out := out.push (go i j)
    let enemy := foes.map (·.2.1) ++ lands.filterMap fun (j,t) => if t.side != "" && w.hostile one j then some t.at_ else none
    let near (p : Vec) : Float := enemy.foldl (fun m q => min m (far p q)) 1e18
    let rally := (homes.foldl (init := (none : Option (Float × Id))) fun b (j,t) => let d := near t.at_; if b.all (d < ·.1) then some (d,j) else b).map (·.2)
    for (i,_,_) in free do if let some j := rally then out := out.push (go i j)
  return (out,s,has)

end Gamelib.World.Rules.People
