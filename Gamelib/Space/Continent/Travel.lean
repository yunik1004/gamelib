import Gamelib.Space.Continent.Land

/-! Travel over the land: on foot, in a climb, swimming, on a mount, in a glider and in a boat, with times in tenths of a second.

`Ground.flood` finds the quickest ways from some cells to all others. A climb and a swim use up stamina, and only flat land gives it back, so a wall that is too high stops the traveller.
The search rounds the used stamina up to a sixteenth, so each way that it finds keeps the rules. It can miss a way that needs the last sixteenth.
Steps go to the eight cells around a cell. So a way can be up to eight percent longer than a straight line. A glider goes in sixteen directions from a ledge and keeps its direction.
A step between two cells hides what lies between their middles. So a wall is only a wall if it is higher than the cell times `slope`: with cells of 40 meters and a slope of 60 percent, 24 meters.
A boat goes under a bridge without a check of its height.
The traveller meets no enemy here. A way down a wall is a climb, if the traveller has no `drop`. A mount comes when the traveller calls it, and this takes no time. -/

namespace Gamelib.Continent

/-- What a traveller can do with some gear. Speeds are in centimeters for each second. A zero means that the traveller lacks the skill. -/
structure Mover where
  walk : Nat := 400
  /-- The steepest slope in percent without a climb. -/
  slope : Nat := 60
  /-- The speed up a wall, and the height that full stamina allows in centimeters. -/
  climb : Nat := 80
  climbs : Nat := 5000
  /-- The longest fall in centimeters for each step. A traveller who lets go of a wall needs no stamina for the way down. Zero means that the traveller never lets go. -/
  drop : Nat := 0
  /-- The speed in deep water, and the distance that full stamina allows. -/
  swim : Nat := 150
  swims : Nat := 12000
  /-- Tenths of a second that bring all stamina back. -/
  rest : Nat := 80
  ride : Nat := 0
  rideSlope : Nat := 40
  glide : Nat := 0
  /-- Meters forward for each ten meters down, and the longest flight in meters. -/
  ratio : Nat := 60
  glides : Nat := 1000
  sail : Nat := 0
  /-- The steepest water in percent for a boat and a swimmer. Steeper water is a fall that stops both, up and down. -/
  rapids : Nat := 8
  /-- Tenths of a second to step into a boat. -/
  board : Nat := 50
  /-- Tenths of a second to travel by the map to a known post. Loading comes on top. -/
  fast : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- The quickest ways of one search. A node is a cell with a number: 0 with full stamina, up to 16 with less, and 17 in a boat. -/
structure Flood where
  size : Nat
  cost : Array Nat
  from_ : Array Nat
  deriving Inhabited

/-- The arrays of a search, which the next search can use again. A map of a world needs thousands of short searches, and new arrays would take most of the time.
`touched` holds each node with a time, and some of them more than once. -/
structure Desk where
  cost : Array Nat
  from_ : Array Nat
  /-- The nodes that wait for each time. -/
  wait : Array (List Nat)
  touched : Array Nat := #[]
  deriving Inhabited

/-- A time above all real ones. -/
def never : Nat := 1000000000

namespace Ground
variable (g : Ground)

/-- A traveller can stand and rest here. -/
@[inline] def rests (m : Mover) (i : Nat) : Bool := g.made.getD i 0 ≠ 0 || (g.depth i ≤ 100 && g.steep.getD i 0 ≤ m.slope)

/-- The directions of a flight. -/
private def rays : Array (Int × Int × Nat) :=
  #[(1,0,100),(-1,0,100),(0,1,100),(0,-1,100),(1,1,141),(1,-1,141),(-1,1,141),(-1,-1,141),
    (2,1,224),(2,-1,224),(-2,1,224),(-2,-1,224),(1,2,224),(1,-2,224),(-1,2,224),(-1,-2,224)]

/-- Empty arrays for searches up to `limit`. -/
def desk (limit : Nat) : Desk := {cost := .replicate (18*g.size) never,from_ := .replicate (18*g.size) never,wait := .replicate (limit+1) []}

/-- The search of `flood` on arrays that are empty at the start. -/
def search (m : Mover) (closed : Nat) (docks : Array Bool) (starts : List (Nat × Nat)) (limit : Nat) (wanted : Array Bool) (enough : Nat) (desk : Desk) : Desk := Id.run do
  let n := g.size
  let ⟨cost0,pred0,wait0,touched0⟩ := desk
  let mut cost := cost0
  let mut pred := pred0
  let mut wait := wait0
  let mut touched := touched0
  let mut left := 0
  for (i,t) in starts do
    if i < n && t ≤ limit && t < cost[i]! then
      cost := cost.set! i t
      touched := touched.push i
      wait := wait.modify t (i :: ·)
      left := left+1
  let mut found := 0
  let straight := g.cell*100
  let slanted := g.cell*141
  for t in [0:limit+1] do
    if left = 0 then break
    -- A step can cost nothing only with bad data, so each time has one list.
    let now := wait[t]!
    if now.isEmpty then continue
    wait := wait.set! t []
    for u in now do
      left := left-1
      if cost[u]! ≠ t then continue
      let i := u%n
      let level := u/n
      if level = 0 && 0 < enough && wanted.getD i false then
        found := found+1
        if enough ≤ found then return ⟨cost,pred,wait,touched⟩
      let x := i%g.across
      let y := i/g.across
      let mut out : List (Nat × Nat) := []
      let here := g.top i
      let steepHere := g.made[i]! = 0 && m.slope < g.steep[i]!
      let deepHere := g.made[i]! = 0 && 120 < g.depth i
      for k in [0:9] do
        if k = 4 then continue
        let vx := x+k%3
        let vy := y+k/3
        if vx = 0 || vy = 0 || g.across < vx || g.down < vy then continue
        let j := (vy-1)*g.across+(vx-1)
        if g.zones[j]! &&& closed ≠ 0 then continue
        let dist := if k%2 = 1 then straight else slanted
        let bridge := g.made[j]! = 2
        let dry := g.made[j]! ≠ 0
        let depth := g.depth j
        let boatHere := level = 17
        let calm := 100*(g.top j-here).natAbs ≤ m.rapids*dist
        if (boatHere || level = 0 && docks.getD i false) && 0 < m.sail && (calm || !boatHere) && (bridge || g.made[j]! = 0 && 30 < depth) then
          out := (17*n+j,t+1+dist*10/m.sail+(if boatHere then 0 else m.board)) :: out
          if boatHere then continue
        if boatHere then
          if !dry && 100 < depth then continue
          if dry || g.steep[j]! ≤ m.slope then out := (j,t+1+dist*10/m.walk) :: out
          continue
        if !dry && 120 < depth then
          -- Swim.
          if m.swims = 0 || m.swim = 0 || !calm && deepHere then continue
          let used := level+(dist*16+m.swims-1)/m.swims
          if used ≤ 16 then out := (used*n+j,t+1+dist*10/m.swim) :: out
          continue
        let c := g.covers.getD g.cover[j]! default
        if c.walk = 0 then continue
        let rise := (g.top j-here).natAbs
        let steepThere := !dry && m.slope < g.steep[j]!
        let mut used := level
        let mut time := 0
        if steepThere || steepHere && !deepHere || m.slope*dist < 100*rise then
          -- Let go, or climb, also to the side.
          if g.top j < here && rise ≤ m.drop then
            out := (if steepThere then max 1 level*n+j else j,t+1+rise/10+(if steepThere then 0 else level*m.rest/16)) :: out
            continue
          if m.climbs = 0 || m.climb = 0 then continue
          let effort := max rise (dist/2)
          used := level+(effort*16+m.climbs-1)/m.climbs
          if 16 < used then continue
          time := effort*10/m.climb
        else
          let wet := !dry && 30 < depth
          let slow := 100+rise*100/dist
          let foot := dist*1000/max 1 m.walk*100/c.walk*slow/10000*(if wet then 2 else 1)
          let hoof := if 0 < m.ride && !wet && 0 < c.ride && 100*rise ≤ m.rideSlope*dist then dist*1000/m.ride*100/c.ride*slow/10000 else never
          time := min foot hoof
        if !steepThere then out := (j,t+1+time+used*m.rest/16) :: out
        else out := (max 1 used*n+j,t+1+time) :: out
      if 0 < m.glide && level ≠ 17 && g.ledge[i]! then
        for (dx,dy,len) in rays do
          let mut vx : Int := x
          let mut vy : Int := y
          let mut dist := 0
          for _ in [0:m.glides*100/(g.cell*len)+1] do
            vx := vx+dx
            vy := vy+dy
            dist := dist+g.cell*len
            if vx < 0 || vy < 0 || g.across ≤ vx || g.down ≤ vy || m.glides*100 < dist then break
            let j := (vy*g.across+vx).toNat
            if g.zones[j]! &&& closed ≠ 0 then break
            let high : Int := here+200-dist*10/max 1 m.ratio
            let ground := g.top j
            if high < ground then break
            if g.rests m j && (g.covers.getD g.cover[j]! default).walk ≠ 0 then out := (j,t+1+dist*10/m.glide+(high-ground).toNat/100) :: out
      for (v,s) in out do
        if s ≤ limit && s < cost[v]! then
          cost := cost.set! v s
          pred := pred.set! v u
          touched := touched.push v
          wait := wait.modify s (v :: ·)
          left := left+1
  return ⟨cost,pred,wait,touched⟩

/-- Find the quickest ways from `starts`, given as cells with a time. `closed` holds the bits of the shut zones and `docks` the cells where a boat waits.
The search stops at `limit`, or as soon as `enough` cells of `wanted` are reached. -/
def flood (m : Mover) (closed : Nat) (docks : Array Bool) (starts : List (Nat × Nat)) (limit : Nat := 60000) (wanted : Array Bool := #[]) (enough : Nat := 0) : Flood :=
  let d := g.search m closed docks starts limit wanted enough (g.desk limit)
  ⟨g.size,d.cost,d.from_⟩
end Ground

/-- Make the arrays empty again. -/
def Desk.clear (d : Desk) : Desk := Id.run do
  let ⟨cost0,pred0,wait0,touched⟩ := d
  let mut cost := cost0
  let mut pred := pred0
  let mut wait := wait0
  -- A node waits at its last time or at an earlier, greater one, so clear each list that is not empty.
  for u in touched do
    cost := cost.setIfInBounds u never
    pred := pred.setIfInBounds u never
  for t in [0:wait.size] do if !wait[t]!.isEmpty then wait := wait.set! t []
  return ⟨cost,pred,wait,#[]⟩

namespace Flood
variable (f : Flood)
/-- The time to a cell in tenths of a second, for a traveller who stands there. -/
def time? (i : Nat) : Option Nat := let c := f.cost.getD i never; if c < never then some c else none
/-- The way to a cell from the start, with the time at each cell. -/
def way (i : Nat) : List (Nat × Nat) := Id.run do
  let mut out := []
  let mut u := i
  for _ in [0:f.size] do
    let c := f.cost.getD u never
    if c = never then return []
    out := (u%f.size,c) :: out
    let v := f.from_.getD u never
    if v = never then return out
    u := v
  return out
end Flood
end Gamelib.Continent
