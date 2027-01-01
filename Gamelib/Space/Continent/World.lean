import Gamelib.Core.Grouping.Lookup
import Gamelib.Space.Continent.Travel
import Std.Data.HashMap

/-! The content of a large open world: regions, places and quests on the land of `Continent.Land`. `Continent.build` puts each place on a cell where a traveller can stand.

Most worlds have more small finds than a designer wants to place by hand. A `Rule` states what lies in each region, and the build puts each find at the emptiest of some random spots.
So the finds fill the gaps between the places of the designer. -/

namespace Gamelib

namespace Continent

/-- A region holds all land that is nearer to its middle than to the middle of another region. -/
structure Region where
  name : String
  at_ : Int × Int
  level : Nat
  note : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- How the build moves a place to a good cell near its point. It never uses a cell twice. -/
inductive Siting where
  /-- The cell of the point itself. -/
  | exact
  /-- The nearest cell where a traveller can stand. -/
  | flat (reach : Nat)
  /-- The highest cell where a traveller can stand. -/
  | high (reach : Nat)
  /-- The nearest cell at deep water. -/
  | shore (reach : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A thing to do. `needs` are facts that the player must hold, and `grants` are facts that the player gets. -/
structure Place where
  name : String
  kind : String
  at_ : Int × Int := (0,0)
  siting : Siting := .flat 200
  level : Nat := 1
  /-- The time that a player spends here without the fights. -/
  seconds : Nat := 60
  needs : List String := []
  grants : List String := []
  /-- Goods for the first visit, for example experience and coins. -/
  gains : List (String × Nat) := []
  foes : List (String × Nat) := []
  /-- Meters above the ground. A tall place is a landmark. Zero means that nobody sees it from far away. -/
  tall : Nat := 0
  /-- Meters from which a passer-by notices the place. -/
  notice : Nat := 120
  /-- A player who has been here can come back by the map. -/
  post : Bool := false
  /-- A boat waits here. -/
  dock : Bool := false
  /-- Kilobytes of memory. -/
  weight : Nat := 3000
  note : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- One step of a quest: go to a place and do a task there. If the player has not finished the place itself, this comes first. -/
structure Step where
  place : String
  task : String
  seconds : Nat := 60
  deriving Repr, DecidableEq, Inhabited

structure Quest where
  name : String
  /-- The quest belongs to the main story. -/
  main : Bool := false
  needs : List String := []
  steps : List Step
  grants : List String := []
  gains : List (String × Nat) := []
  note : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- In each region, put `count` finds. `make` gives a find for a region and a number. `keep` lists the allowed ground kinds, and an empty list allows all.
Each find takes the emptiest of `tries` random cells, but at least `gap` meters from each other place. A region without such a cell gets fewer finds. -/
structure Rule where
  make : Region → Nat → Place
  count : Nat
  gap : Nat := 120
  keep : List String := []
  tries : Nat := 40
  seed : Nat := 1

/-- The same find for each region is a constant rule. -/
instance : Inhabited Rule := ⟨{make := fun _ _ => default,count := 0}⟩
end Continent

/-- A large open world. `mover` gives the travel skills of a player who holds some facts, for example a glider. -/
structure Continent where
  land : Continent.Land
  regions : List Continent.Region
  places : List Continent.Place
  rules : List Continent.Rule := []
  quests : List Continent.Quest := []
  /-- The name of the first place. -/
  start : String
  mover : List String → Continent.Mover := fun _ => {}

namespace Continent

instance : Inhabited Continent := ⟨{land := default,regions := [],places := [],start := ""}⟩

/-- The built world. `spots` gives the cell of each place, and `region` the region of each cell. -/
structure World where
  design : Continent
  ground : Ground
  places : Array Place
  spots : Array Nat
  region : Array Nat
  docks : Array Bool
  /-- A traveller in this cell notices some place. -/
  noticed : Array Bool
  /-- The position of each place by its name. -/
  index : Std.HashMap String Nat
  /-- The cells of places, for `Ground.flood`. -/
  marks : Array Bool
  deriving Inhabited

/-- The build found no cell for a place. -/
def nowhere : Nat := 1000000000

/-- A cell where a place of this siting can lie, for a traveller without any gear. -/
private def fits (g : Ground) (used : Array Bool) (i : Nat) : Bool :=
  !used[i]! && g.rests {} i && g.land i && g.made[i]! ≠ 2 && (g.covers.getD g.cover[i]! default).walk ≠ 0

private def site (g : Ground) (used : Array Bool) (p : Place) : Nat := Id.run do
  let home := g.at_ p.at_.1 p.at_.2
  let near (l : List Nat) : Nat := (l.foldl (fun (b,d) i => let e := g.far home i; if e < d then (i,e) else (b,d)) (nowhere,nowhere)).1
  match p.siting with
  | .exact => return home
  | .flat r => return near ((g.around home r).filter (fits g used))
  | .high r => return ((g.around home r).filter (fits g used)).foldl (fun b i => if b = nowhere || g.height[b]! < g.height[i]! then i else b) nowhere
  | .shore r => return near ((g.around home r).filter fun i => fits g used i && (g.around i g.cell).any fun j => 100 < g.depth j)

/-- Build the land, then put the places on it, first those of the designer and then the finds of the rules.
Two drafts with the same land can share one `g`, because the land takes most of the time. -/
def build (c : Continent) (g : Ground := c.land.build) : World := Id.run do
  let regions := c.regions.toArray
  let region := (Array.range g.size).map fun i =>
    let (x,y) := g.middle i
    (regions.foldl (fun (b,d,k) r => let e := (r.at_.1-x).natAbs^2+(r.at_.2-y).natAbs^2; if e < d then (k,e,k+1) else (b,d,k+1)) (0,10^18,0)).1
  let mut used : Array Bool := .replicate g.size false
  let mut places : Array Place := #[]
  let mut spots : Array Nat := #[]
  for p in c.places do
    let i := site g used p
    places := places.push p
    spots := spots.push i
    used := used.setIfInBounds i true
  -- The distance in meters to the nearest place, kept for the rules. Cells with no place in 1200 meters count as equally empty.
  let mut empty : Array Nat := .replicate g.size nowhere
  for s in spots do if s < g.size then
    for i in g.around s 1200 do
      let d := g.far s i
      if d < empty[i]! then empty := empty.set! i d
  let mut lands : Array (Array Nat) := .replicate regions.size #[]
  for i in [0:g.size] do if fits g used i then lands := lands.modify region[i]! (·.push i)
  for r in c.rules do
    let keep := r.keep.map fun s => (g.covers.findIdx? (·.name == s)).getD nowhere
    for h : k in [0:regions.size] do
      let mut dice := Lab.Dice.ofSeed (r.seed*1000+k)
      let l := lands[k]!
      for n in [0:r.count] do
        let mut best := nowhere
        for _ in [0:r.tries] do
          let (a,d) := dice.roll l.size
          dice := d
          let i := l.getD a nowhere
          if i < g.size && (keep.isEmpty || keep.contains g.cover[i]!) && r.gap ≤ empty[i]! && (best = nowhere || empty[best]! < empty[i]!) then best := i
        if best < g.size then
          places := places.push {r.make regions[k] n with at_ := g.middle best,siting := .exact}
          spots := spots.push best
          for i in g.around best 1200 do
            let d := g.far best i
            if d < empty[i]! then empty := empty.set! i d
  let mut docks : Array Bool := .replicate g.size false
  let mut marks := docks
  let mut noticed := docks
  for (p,s) in places.zip spots do if s < g.size then
    marks := marks.set! s true
    if p.dock then docks := docks.set! s true
    for i in g.around s p.notice do if g.far s i ≤ p.notice then noticed := noticed.set! i true
  let index := places.size.fold (fun i _ m => if m.contains (places.getD i default).name then m else m.insert (places.getD i default).name i) (∅ : Std.HashMap String Nat)
  return ⟨c,g,places,spots,region,docks,noticed,index,marks⟩

namespace World
variable (w : World)
/-- The position of a place, or a number behind the last one. -/
def find (name : String) : Nat := w.index.getD name w.places.size
def place (name : String) : Place := w.places.getD (w.find name) default
/-- The cell of a place by its name. -/
def cell (name : String) : Nat := w.spots.getD (w.find name) nowhere
def shut (held : List String) : Nat := w.design.land.shut held
def regionOf (cell : Nat) : Region := (w.design.regions[w.region.getD cell 0]?).getD default
/-- The quickest ways from a place with the gear of some facts. -/
def from_ (held : List String) (place : String) (limit : Nat := 60000) : Flood :=
  w.ground.flood (w.design.mover held) (w.shut held) w.docks [(w.cell place,0)] limit
/-- Fill the gaps of a way. A flight is one step of the search, but a traveller passes all cells under it. The time grows evenly. -/
private def dense (across : Nat) (way : List (Nat × Nat)) : List (Nat × Nat) := Id.run do
  let mut out := #[]
  for ((a,s),(b,t)) in way.zip (way.drop 1) do
    let (ax,ay,bx,b_y) : Int × Int × Int × Int := (a%across,a/across,b%across,b/across)
    let n := max 1 (max (bx-ax).natAbs (b_y-ay).natAbs)
    for k in [0:n] do out := out.push (((ay+(b_y-ay)*k/n)*across+ax+(bx-ax)*k/n).toNat,s+(t-s)*k/n)
  return out.toList ++ way.getLast?.toList
/-- The way between two places as cells with times in tenths of a second, with the cells under a flight. The list is empty if there is no way. -/
def way (held : List String) (a b : String) : List (Nat × Nat) :=
  dense w.ground.across <| (w.ground.flood (w.design.mover held) (w.shut held) w.docks [(w.cell a,0)] 60000 ((Array.replicate w.ground.size false).setIfInBounds (w.cell b) true) 1).way (w.cell b)

inductive Issue where
  | land (issue : Land.Issue)
  | repeated (name : String)
  /-- The start, a quest or a detailed map names a place that does not exist. -/
  | unknown (place : String)
  /-- No good cell lies near the point of the place. -/
  | noSite (place : String)
  /-- Nobody grants this fact. -/
  | noSource (fact : String)
  /-- A quest without a step, or a second quest with the same name. -/
  | badQuest (name : String)
  /-- No place of the designer lies in the region. -/
  | bareRegion (name : String)
  deriving Repr, DecidableEq
/-- Mistakes in the data, before any travel. -/
def issues : List Issue :=
  let c := w.design
  let names := w.places.toList.map (·.name)
  let facts := c.places.flatMap (·.grants) ++ c.quests.flatMap (·.grants)
  let asked := c.places.flatMap (·.needs) ++ c.quests.flatMap (·.needs)
  c.land.issues.map .land ++ (repeatedValues names).map .repeated ++ ((c.start :: c.quests.flatMap (·.steps.map (·.place))).eraseDups.filter (!w.index.contains ·)).map .unknown ++
  ((List.range w.places.size).filter (nowhere ≤ w.spots.getD · nowhere)).map (fun i => .noSite (w.places.getD i default).name) ++
  (asked.eraseDups.filter (!facts.contains ·)).map .noSource ++ (c.land.zones.filter fun z => !z.opens.any facts.contains).map (.noSource ·.name) ++
  ((c.quests.filter fun q => q.steps.isEmpty || 1 < c.quests.countP (·.name == q.name)).map (.badQuest ·.name)) ++
  (c.regions.zipIdx.filter fun (_,k) => !(List.range c.places.length).any fun i => w.region.getD (w.spots.getD i nowhere) nowhere = k).map (.bareRegion ·.1.name)
end World
end Continent
end Gamelib
