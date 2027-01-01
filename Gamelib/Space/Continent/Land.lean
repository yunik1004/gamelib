import Gamelib.Core.Decimal
import Gamelib.Verification.Balance.Lab

/-! The land of a large open world as data: coasts, ridges, plateaus, rivers, passes, roads, ground kinds and closed zones. `Land.build` makes a grid of heights from them.

The first axis points east and the second one north. The data is in meters. The grid holds centimeters.
A cell has one height, so the model has no caves, no overhangs and no arches. A thing that is smaller than a cell belongs into the detailed map of a place, see `Continent.Detail`.
The build uses only basic operations and square roots of `Float`, so each computer gives the same land. -/

namespace Gamelib.Continent

/-- A shape on the map. A `line` has a height at each point. The distance to an `area` or a `ball` is negative inside. -/
inductive Trace where
  | line (points : List (Int × Int × Int))
  | area (outline : List (Int × Int))
  | ball (x y : Int) (radius : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- One step of the build. Later forms change the result of earlier ones. Slopes are in percent. -/
inductive Form where
  /-- Raise the land to `foot` plus the height of the line. The height falls with `slope` outside and grows with it inside of an area, up to `top`. -/
  | raise (on : Trace) (slope : Nat) (foot : Int := 0) (top : Int := 100000)
  /-- Cut a bed with the width `2*half`. The banks rise with `slope`. With `water`, the bed is this many decimeters under water. -/
  | carve (on : Trace) (slope : Nat) (foot : Int := 0) (half : Nat := 0) (water : Option Nat := none)
  /-- Make the land even at `foot` plus the height of the line. The effect ends `blend` meters outside. Use it for a pass or a town. -/
  | level (on : Trace) (foot : Int := 0) (half : Nat := 0) (blend : Nat := 100)
  /-- Small hills by chance: up to `most` meters more or less, `wave` meters apart. Land under `least` stays as it is. -/
  | rough (most wave seed : Nat) (least : Int := 0)
  deriving Repr, DecidableEq, Inhabited

/-- A kind of ground. `walk` and `ride` are the pace in percent, and zero means that nobody passes. `tall` is the height of trees or houses in meters, which hide things. `weight` is the memory of
one cell in kilobytes. -/
structure Cover where
  name : String
  walk : Nat := 100
  ride : Nat := 100
  tall : Nat := 0
  weight : Nat := 60
  deriving Repr, DecidableEq, Inhabited

/-- Give a ground kind to all cells of a shape, a band of heights and a least slope. The last paint wins. -/
structure Paint where
  cover : String
  on : Option Trace := none
  low : Int := -100000
  high : Int := 100000
  steep : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A road through the given points. It cuts the land until no part is steeper than `slope` percent, but it never raises its points to fill a valley. It crosses water on a bridge. -/
structure Road where
  name : String
  points : List (Int × Int)
  cover : String := "road"
  slope : Nat := 18
  deriving Repr, DecidableEq, Inhabited

/-- A part of the world that stays shut until the player holds one of the facts in `opens`: a storm, a gate, cold or poison. -/
structure Zone where
  name : String
  on : Trace
  opens : List String
  deriving Repr, DecidableEq, Inhabited

/-- The land of a world of `wide` by `deep` meters. The sea has height zero. -/
structure Land where
  wide : Nat
  deep : Nat
  cell : Nat := 40
  bed : Int := -30
  forms : List Form
  covers : List Cover
  paints : List Paint := []
  roads : List Road := []
  zones : List Zone := []
  deriving Repr, DecidableEq, Inhabited

/-- The built land. All lists have one entry for each cell, row by row from the southwest. Heights are in centimeters. -/
structure Ground where
  across : Nat
  down : Nat
  cell : Nat
  height : Array Int
  /-- The height of the water, or `dry`. -/
  water : Array Int
  /-- The position of the ground kind. -/
  cover : Array Nat
  /-- The slope in percent. -/
  steep : Array Nat
  /-- One for a road and two for a bridge. -/
  made : Array Nat
  /-- One bit for each zone that holds the cell. -/
  zones : Array Nat
  /-- The land falls by ten meters or more to a cell beside this one, so a glider can start here. -/
  ledge : Array Bool
  covers : Array Cover
  deriving Repr, Inhabited

/-- The height of water in a cell without water. -/
def dry : Int := -1000000

namespace Trace
/-- The distance from a point to a segment and the share of the way along it. -/
@[inline] def toSegment (px py ax ay bx b_y : Float) : Float × Float :=
  let (dx,dy) := (bx-ax,b_y-ay)
  let n := dx*dx+dy*dy
  let t := if n ≤ 0 then 0 else min 1 (max 0 (((px-ax)*dx+(py-ay)*dy)/n))
  let (ex,ey) := (px-ax-t*dx,py-ay-t*dy)
  ((ex*ex+ey*ey).sqrt,t)

/-- The corners of a shape as numbers with a height. -/
def corners : Trace → Array (Float × Float × Float)
  | line l => (l.map fun (x,y,z) => (Float.ofInt x,Float.ofInt y,Float.ofInt z)).toArray
  | area l => (l.map fun (x,y) => (Float.ofInt x,Float.ofInt y,0)).toArray
  | ball x y _ => #[(Float.ofInt x,Float.ofInt y,0)]

/-- The distance from a point to the shape and the height of the line at the nearest point. `cs` are the corners of the shape. -/
def near (t : Trace) (cs : Array (Float × Float × Float)) (px py : Float) : Float × Float := Id.run do
  let closed := t matches .area _
  let mut best : Float := 1e12
  let mut z : Float := 0
  let mut odd := false
  if cs.size = 1 then
    let (x,y,h) := cs[0]!
    best := (toSegment px py x y x y).1
    z := h
  for i in [0:if closed then cs.size else cs.size-1] do
    let (ax,ay,az) := cs[i]!
    let (bx,b_y,bz) := cs[(i+1)%cs.size]!
    let (d,s) := toSegment px py ax ay bx b_y
    if d < best then
      best := d
      z := az+(bz-az)*s
    if closed && (py < ay) != (py < b_y) && px < ax+(py-ay)*(bx-ax)/(b_y-ay) then odd := !odd
  match t with
  | .ball _ _ r => return (best-r.toFloat,0)
  | _ => return (if odd then -best else best,z)

/-- The box around the shape with an edge: least and greatest east, then north. -/
def box (t : Trace) (edge : Int) : Int × Int × Int × Int :=
  let l : List (Int × Int) := match t with | .line l => l.map fun (x,y,_) => (x,y) | .area l => l | .ball x y r => [(x-r,y-r),(x+r,y+r)]
  match l with
  | [] => (0,0,0,0)
  | (x,y) :: l => let (a,b,c,d) := l.foldl (fun ((a,b,c,d) : Int × Int × Int × Int) (p : Int × Int) => (min a p.1,max b p.1,min c p.2,max d p.2)) (x,x,y,y); (a-edge,b+edge,c-edge,d+edge)
/-- The greatest height on a line. -/
def peak : Trace → Int
  | .line l => l.foldl (fun m p => max m p.2.2) 0
  | _ => 0
/-- The point lies in the shape or at most `reach` meters away. -/
def holds (t : Trace) (x y : Int) (reach : Nat := 0) : Bool := (t.near t.corners (Float.ofInt x) (Float.ofInt y)).1 ≤ reach.toFloat
end Trace

/-- A value between zero and one for a corner of the grid of hills. -/
private def corner (seed : Nat) (i j : Nat) : Float := ((Lab.Dice.ofSeed (seed*1000003+i*1009+j)).roll 10001).1.toFloat/10000
/-- Smooth hills between minus one and one. -/
private def hills (seed wave : Nat) (x y : Float) : Float :=
  let (u,v) := (x/wave.toFloat,y/wave.toFloat)
  let (i,j) := (u.floor,v.floor)
  let ease (t : Float) := t*t*(3-2*t)
  let (s,t) := (ease (u-i),ease (v-j))
  let (i,j) := (i.toUInt64.toNat,j.toUInt64.toNat)
  let (a,b,c,d) := (corner seed i j,corner seed (i+1) j,corner seed i (j+1),corner seed (i+1) (j+1))
  2*((a*(1-s)+b*s)*(1-t)+(c*(1-s)+d*s)*t)-1

/-- Centimeters as a whole number. -/
private def cm (meters : Float) : Int := (100*meters).round.toInt64.toInt
private def meters (cm : Int) : Float := Float.ofInt cm/100

namespace Ground
variable (g : Ground)
def size : Nat := g.across*g.down
/-- The cell of a point in meters. A point outside gives the nearest cell. -/
def at_ (x y : Int) : Nat := let c := max 1 g.cell; min (y.toNat/c) (g.down-1)*g.across+min (x.toNat/c) (g.across-1)
/-- The middle of a cell in meters. -/
def middle (i : Nat) : Int × Int := ((i%g.across)*g.cell+g.cell/2,(i/g.across)*g.cell+g.cell/2)
/-- Centimeters of water over the ground. -/
def depth (i : Nat) : Nat := (g.water.getD i dry-g.height.getD i 0).toNat
/-- The height on which a traveller moves: the ground or the water. -/
def top (i : Nat) : Int := max (g.height.getD i 0) (g.water.getD i dry)
/-- Meters between two cells. -/
def far (i j : Nat) : Nat :=
  let (a,b) := (g.middle i,g.middle j)
  let (dx,dy) := ((a.1-b.1).natAbs,(a.2-b.2).natAbs)
  Nat.sqrt (dx*dx+dy*dy)
/-- The cells of a box around a cell. -/
def around (i radius : Nat) : List Nat :=
  let (r,x,y) := (radius/max 1 g.cell,i%max 1 g.across,i/max 1 g.across)
  (List.range' (y-r) (min (y+r+1) g.down-(y-r))).flatMap fun v => (List.range' (x-r) (min (x+r+1) g.across-(x-r))).map (v*g.across+·)
/-- Dry land, or water up to 30 centimeters. -/
def land (i : Nat) : Bool := g.made.getD i 0 ≠ 0 || g.depth i ≤ 30
/-- The height at a point in centimeters, smooth between the cells. -/
def smooth (x y : Float) : Float :=
  let c := g.cell.toFloat
  let (u,v) := (max 0 (x/c-0.5),max 0 (y/c-0.5))
  let (i,j) := (u.floor,v.floor)
  let (s,t) := (u-i,v-j)
  let h (i j : Nat) : Float := Float.ofInt (g.height.getD (min j (g.down-1)*g.across+min i (g.across-1)) 0)
  let (i,j) := (i.toUInt64.toNat,j.toUInt64.toNat)
  (h i j*(1-s)+h (i+1) j*s)*(1-t)+(h i (j+1)*(1-s)+h (i+1) (j+1)*s)*t
end Ground

namespace Land
variable (l : Land)
/-- All cells whose middle lies in a box. -/
private def cells (across down : Nat) (b : Int × Int × Int × Int) : Array Nat := Id.run do
  let c := max 1 l.cell
  let (x0,x1,y0,y1) := b
  let mut out := #[]
  for y in [y0.toNat/c:min down (y1.toNat/c+1)] do
    for x in [x0.toNat/c:min across (x1.toNat/c+1)] do out := out.push (y*across+x)
  return out

/-- The points of a road with a height, `gap` meters apart. The cut makes each part as flat as the slope asks. -/
private def trackOf (r : Road) (gap : Nat) (height : Int → Int → Int) : List (Int × Int × Int) := Id.run do
  let mut out : Array (Int × Int × Int) := #[]
  for ((ax,ay),(bx,b_y)) in r.points.zip (r.points.drop 1) do
    let n := max 1 ((Nat.sqrt ((bx-ax).natAbs^2+(b_y-ay).natAbs^2)+gap-1)/gap)
    for k in [0:n] do
      let (x,y) := (ax+(bx-ax)*k/n,ay+(b_y-ay)*k/n)
      out := out.push (x,y,height x y)
  if let some (x,y) := r.points.getLast? then out := out.push (x,y,height x y)
  let length (i : Nat) : Int := let (a,b) := (out[i]!,out[i+1]!); (Nat.sqrt ((b.1-a.1).natAbs^2+(b.2.1-a.2.1).natAbs^2) : Nat)
  let steps := (Array.range (out.size-1)).map fun i => length i*r.slope
  let mut z := out.map (·.2.2)
  for i in [0:steps.size] do z := z.set! (i+1) (min z[i+1]! (z[i]!+steps[i]!))
  for k in [0:steps.size] do
    let i := steps.size-1-k
    z := z.set! i (min z[i]! (z[i+1]!+steps[i]!))
  return (out.zip z).toList.map fun ((x,y,_),z) => (x,y,z)

/-- Build the grid. The time grows with the number of cells near each form. -/
def build : Ground := Id.run do
  let c := max 1 l.cell
  let (n,m) := (max 1 (l.wide/c),max 1 (l.deep/c))
  let mid (k : Nat) : Float := (k*c).toFloat+c.toFloat/2
  let mut h : Array Int := .replicate (n*m) (100*l.bed)
  let mut w : Array Int := .replicate (n*m) dry
  for f in l.forms do
    match f with
    | .raise t slope foot high =>
      let cs := t.corners
      let s := slope.toFloat/100
      for i in l.cells n m (t.box ((t.peak+foot-l.bed)*100/(max 1 slope)+c)) do
        let (d,z) := t.near cs (mid (i%n)) (mid (i/n))
        let v := cm (min (Float.ofInt high) (z+Float.ofInt foot-s*d))
        if h[i]! < v then h := h.set! i v
    | .carve t slope foot half water =>
      let cs := t.corners
      let s := slope.toFloat/100
      for i in l.cells n m (t.box (half+100000/(max 20 slope)+c)) do
        let (d,z) := t.near cs (mid (i%n)) (mid (i/n))
        let bed := z+Float.ofInt foot
        let v := cm (bed+s*max 0 (d-half.toFloat))
        if v < h[i]! then h := h.set! i v
        if let some deep := water then
          let up := cm (bed+deep.toFloat/10)
          if h[i]! < up && d ≤ half.toFloat+c.toFloat then w := w.set! i up
    | .level t foot half blend =>
      let cs := t.corners
      for i in l.cells n m (t.box (half+blend+c)) do
        let (d,z) := t.near cs (mid (i%n)) (mid (i/n))
        let k := min 1 (max 0 (1-(d-half.toFloat)/(max 1 blend).toFloat))
        if 0 < k then h := h.set! i (cm (meters h[i]!*(1-k)+(z+Float.ofInt foot)*k))
    | .rough most wave seed least =>
      for i in [0:n*m] do
        if 100*least ≤ h[i]! then
          -- The hills start softly, so a coast keeps its line.
          let soft := min 1 (meters (h[i]!-100*least)/(2*most.toFloat+1))
          h := h.set! i (h[i]!+cm (soft*most.toFloat*hills seed wave (mid (i%n)) (mid (i/n))))
  for i in [0:n*m] do if h[i]! < 0 && w[i]! < 0 then w := w.set! i 0
  let mut made : Array Nat := .replicate (n*m) 0
  let covers := l.covers.toArray
  let number (name : String) : Nat := (covers.findIdx? (·.name == name)).getD 0
  let mut roadCover : Array Nat := .replicate (n*m) 0
  for r in l.roads do
    let (hs,ws) := (h,w)
    let track := trackOf r 60 fun x y =>
      let i := min (y.toNat/c) (m-1)*n+min (x.toNat/c) (n-1)
      if hs[i]!+30 < ws[i]! then ws[i]!+250 else hs[i]!
    let t : Trace := .line track
    let cs := t.corners
    let (half,blend) := (0.75*c.toFloat,1.5*c.toFloat)
    for i in l.cells n m (t.box (3*c)) do
      let (d,z) := t.near cs (mid (i%n)) (mid (i/n))
      if d ≤ half then
        made := made.set! i (if hs[i]!+30 < ws[i]! then 2 else max 1 made[i]!)
        roadCover := roadCover.set! i (number r.cover)
        if made[i]! = 1 then
          h := h.set! i z.round.toInt64.toInt
          if h[i]! < 0 then h := h.set! i 50
          w := w.set! i dry
      else if d < half+blend && made[i]! = 0 && ws[i]! ≤ hs[i]! then
        let k := 1-(d-half)/blend
        h := h.set! i (Float.ofInt h[i]!*(1-k)+z*k).round.toInt64.toInt
        if h[i]! < w[i]! then h := h.set! i (w[i]!+20)
  let hs := h
  let ws := w
  let up (x y : Nat) : Int := max hs[min y (m-1)*n+min x (n-1)]! ws[min y (m-1)*n+min x (n-1)]!
  let steep := (Array.range (n*m)).map fun i =>
    let (x,y) := (i%n,i/n)
    let (dx,dy) := ((up (x+1) y-up (x-1) y).natAbs,(up x (y+1)-up x (y-1)).natAbs)
    Nat.sqrt (dx*dx+dy*dy)/(2*c)
  let mut cover : Array Nat := .replicate (n*m) 0
  for p in l.paints do
    let k := number p.cover
    let cs := (p.on.map (·.corners)).getD #[]
    let box := match p.on with | some t => t.box c | none => (0,(l.wide : Int),0,(l.deep : Int))
    for i in l.cells n m box do
      if 100*p.low ≤ hs[i]! && hs[i]! ≤ 100*p.high && p.steep ≤ steep[i]! && p.on.all (fun t => (t.near cs (mid (i%n)) (mid (i/n))).1 ≤ 0) then cover := cover.set! i k
  for i in [0:n*m] do if made[i]! ≠ 0 then cover := cover.set! i roadCover[i]!
  let mut zones : Array Nat := .replicate (n*m) 0
  for (z,k) in l.zones.zipIdx do
    let cs := z.on.corners
    for i in l.cells n m (z.on.box c) do
      if (z.on.near cs (mid (i%n)) (mid (i/n))).1 ≤ 0 then zones := zones.modify i (· ||| 1 <<< k)
  let ledge := (Array.range (n*m)).map fun i =>
    let (x,y) := (i%n,i/n)
    hs[i]!-1000 ≥ min (min (up (x+1) y) (up (x-1) y)) (min (up x (y+1)) (up x (y-1)))
  return ⟨n,m,c,h,w,cover,steep,made,zones,ledge,covers⟩

/-- The zones that are shut for a player with these facts, as bits for `Ground.zones`. -/
def shut (held : List String) : Nat := l.zones.zipIdx.foldl (fun s (z,k) => if z.opens.any held.contains then s else s ||| 1 <<< k) 0

inductive Issue where
  /-- A paint or a road names a ground kind that does not exist. -/
  | unknownCover (name : String)
  | repeated (name : String)
  /-- The zone opens with no fact. -/
  | locked (zone : String)
  /-- A road needs two points inside of the world. -/
  | badRoad (name : String)
  /-- The size, the cells or a list are empty, or a grid has more than a million cells. -/
  | badSize
  deriving Repr, DecidableEq
/-- Mistakes in the data. -/
def issues : List Issue :=
  let names := l.covers.map (·.name)
  let inside (p : Int × Int) : Bool := 0 ≤ p.1 && 0 ≤ p.2 && p.1 ≤ l.wide && p.2 ≤ l.deep
  (if l.cell = 0 || l.covers.isEmpty || l.wide < l.cell || l.deep < l.cell || 1000000*l.cell*l.cell < l.wide*l.deep then [.badSize] else []) ++
  ((l.paints.map (·.cover) ++ l.roads.map (·.cover)).filter (!names.contains ·)).eraseDups.map .unknownCover ++
  ((names ++ l.roads.map (·.name) ++ l.zones.map (·.name)).filter fun s => 1 < (names ++ l.roads.map (·.name) ++ l.zones.map (·.name)).count s).eraseDups.map .repeated ++
  (l.zones.filter (·.opens.isEmpty)).map (.locked ·.name) ++ (l.roads.filter fun r => r.points.length < 2 || !r.points.all inside).map (.badRoad ·.name)
end Land
end Gamelib.Continent
