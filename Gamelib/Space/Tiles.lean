import Std.Data.HashMap

/-! Build a world from maps with square steps, for a hero who moves in four directions. A map holds blocks with walls, gates, ledges, ice and belts, links such as doors and
stairs, and finds that give a fact or an item. Maps with a corner lie on one common land, and the hero walks over their borders.

Facts never go away, and a gate that is open stays open. Persons, signs and items on the floor are walls, and the hero uses them from the step beside them.
The searches cover every order of steps. `reach`, `oneWay` and `snares` do not know time. `crowded` shows that persons who walk never close a way, `slip` searches with time past one
person, and `heave` searches every order of pushes of the boulders on one map. -/

namespace Gamelib.Tiles

inductive Side where | north | south | west | east
  deriving Repr, DecidableEq, Inhabited
namespace Side
def all : List Side := [.north,.south,.west,.east]
def step : Side → Int × Int | .north => (0,-1) | .south => (0,1) | .west => (-1,0) | .east => (1,0)
def back : Side → Side | .north => .south | .south => .north | .west => .east | .east => .west
end Side

/-- What a step does with the hero. A `gate` opens with all its facts. The hero jumps over a `ledge` in one direction only, slides straight on over `ice` and rides on a `belt`. -/
inductive Kind (K : Type) where
  | free
  | wall
  | gate (needs : List K)
  | ledge (to : Side)
  | ice
  | belt (to : Side)
  deriving Repr, DecidableEq, Inhabited

/-- A rectangle of equal steps. `look` is the name of its picture. -/
structure Block (K : Type) where
  look : String
  kind : Kind K
  x : Nat
  y : Nat
  w : Nat := 1
  h : Nat := 1
  deriving Repr, DecidableEq, Inhabited
def Block.holds {K : Type} (b : Block K) (x y : Nat) : Bool := b.x ≤ x && x < b.x+b.w && b.y ≤ y && y < b.y+b.h

/-- A step that leads to a step of a map: a door, stairs, a pit or a warp. Without the facts it is closed. -/
structure Link (K : Type) where
  x : Nat
  y : Nat
  to : String
  tx : Nat
  ty : Nat
  needs : List K := []
  deriving Repr, DecidableEq, Inhabited

/-- Something that the hero takes from its own step or from a step beside it. -/
structure Find (K : Type) where
  x : Nat
  y : Nat
  grants : K
  needs : List K := []
  deriving Repr, DecidableEq, Inhabited

/-- One map. The first block that holds a step decides, and `base` fills the rest. `corner` is the place on the common land. -/
structure Sheet (K : Type) where
  name : String
  w : Nat
  h : Nat
  blocks : List (Block K)
  links : List (Link K) := []
  finds : List (Find K) := []
  corner : Option (Int × Int) := none
  base : Kind K := .wall
  deriving Repr, Inhabited

variable {K : Type}
namespace Sheet
def block? (s : Sheet K) (x y : Nat) : Option (Block K) := s.blocks.find? (·.holds x y)
def at_ (s : Sheet K) (x y : Nat) : Kind K := ((s.block? x y).map (·.kind)).getD s.base
def look (s : Sheet K) (x y : Nat) : String := ((s.block? x y).map (·.look)).getD ""
end Sheet

/-- All maps with one number for each step. -/
structure World (K : Type) where
  sheets : Array (Sheet K)
  /-- The number of the first step of each map. -/
  first : Array Nat
  /-- The map of each step. -/
  home : Array Nat
  kinds : Array (Kind K)
  doors : Array (Option (Nat × List K))
  land : Std.HashMap (Int × Int) Nat
  deriving Inhabited

namespace World
def find? (w : World K) (name : String) : Option Nat := w.sheets.findIdx? (·.name == name)
def cell? (w : World K) (name : String) (x y : Nat) : Option Nat := do
  let i ← w.find? name
  let s ← w.sheets[i]?
  if x < s.w && y < s.h then some (w.first[i]! + y*s.w + x) else none
/-- The map and the place of a step. -/
def spot [Inhabited K] (w : World K) (c : Nat) : String × Nat × Nat :=
  let i := w.home[c]!
  let s := w.sheets[i]!
  let k := c - w.first[i]!
  (s.name,k%s.w,k/s.w)

def make [Inhabited K] (l : List (Sheet K)) : World K := Id.run do
  let sheets := l.toArray
  let mut first := #[]
  let mut home := #[]
  let mut kinds := #[]
  let mut land : Std.HashMap (Int × Int) Nat := {}
  for (s,i) in l.zipIdx do
    first := first.push kinds.size
    for y in [0:s.h] do
      for x in [0:s.w] do
        if let some (a,b) := s.corner then land := land.insert (a+(x : Int),b+(y : Int)) kinds.size
        kinds := kinds.push (s.at_ x y)
        home := home.push i
  let mut w : World K := {sheets, first, home, kinds, doors := .replicate kinds.size none, land}
  for (s,i) in l.zipIdx do
    for k in s.links do
      if let some c := w.cell? k.to k.tx k.ty then
        if k.x < s.w && k.y < s.h then w := {w with doors := w.doors.set! (first[i]! + k.y*s.w + k.x) (some (c,k.needs))}
  return w

/-- Links that lead to no step, to a wall or to another link, finds outside of their map, and names that two maps share. -/
def issues [Inhabited K] (w : World K) : List String :=
  let names := w.sheets.toList.map (·.name)
  (names.filter fun n => 1 < names.count n).eraseDups.map (s!"{·} has two maps") ++ w.sheets.toList.flatMap fun s =>
    (s.links.filterMap fun k => match w.cell? s.name k.x k.y, w.cell? k.to k.tx k.ty with
      | some a, some b => if (w.kinds[a]! matches .free) && (w.kinds[b]! matches .free) && w.doors[b]!.isNone then none else some s!"{s.name}: the link at {k.x},{k.y} to {k.to} starts or ends on a wall or a link"
      | _, _ => some s!"{s.name}: the link at {k.x},{k.y} to {k.to} has no end") ++
    (s.finds.filter fun f => s.w ≤ f.x || s.h ≤ f.y).map fun f => s!"{s.name}: a find at {f.x},{f.y} is outside"

/-- The next step on the same map or over the border. -/
def next? [Inhabited K] (w : World K) (c : Nat) (s : Side) : Option Nat :=
  let i := w.home[c]!
  let m := w.sheets[i]!
  let k := c - w.first[i]!
  let (dx,dy) := s.step
  let x := (k%m.w : Nat) + dx
  let y := (k/m.w : Nat) + dy
  if 0 ≤ x && 0 ≤ y && x < m.w && y < m.h then some (w.first[i]! + y.toNat*m.w + x.toNat)
  else m.corner.bind fun (a,b) => w.land[(a+x,b+y)]?

/-- The place where the hero stands after a move onto the step `c` in the direction `s`, and whether a closed gate stood in the way. `avoid` turns steps into walls. -/
def enter [Inhabited K] (w : World K) (held : K → Bool) (avoid : Nat → Bool) (s : Side) : Nat → Nat → Option Nat × Bool
  | 0, _ => (none,false)
  | fuel+1, c =>
    if avoid c then (none,false) else
    let stand : Option Nat × Bool := match w.doors[c]! with
      | none => (some c,false)
      | some (d,n) => if n.all held then (if avoid d then none else some d,false) else (none,true)
    let on (t : Side) : Option Nat × Bool := match w.next? c t with
      | none => (some c,false)
      | some d => let (r,shut) := w.enter held avoid t fuel d; (some (r.getD c),shut)
    match w.kinds[c]! with
    | .wall => (none,false)
    | .free => stand
    | .gate n => if n.all held then stand else (none,true)
    | .ledge t => if t != s then (none,false) else match w.next? c s with
      | none => (none,false)
      | some d => match w.kinds[d]! with
        | .free => w.enter held avoid s fuel d
        | .gate _ => w.enter held avoid s fuel d
        | _ => (none,false)
    | .ice => on s
    | .belt t => on t
def move [Inhabited K] (w : World K) (held : K → Bool) (c : Nat) (s : Side) (avoid : Nat → Bool := fun _ => false) : Option Nat × Bool :=
  match w.next? c s with | none => (none,false) | some d => w.enter held avoid s 200 d

/-- The result of a walk: the steps where the hero can stand, and all facts. -/
structure Seen (K : Type) where
  cells : Array Bool
  facts : List K
  deriving Inhabited

/-- Everything that the hero reaches from some steps. With `gather` the hero takes each find on the way, and new facts open more gates. -/
def reach [Inhabited K] [BEq K] (w : World K) (start : List Nat) (held : List K := []) (gather : Bool := true) (avoid : Nat → Bool := fun _ => false) : Seen K := Id.run do
  let mut cells := Array.replicate w.kinds.size false
  let mut facts := held
  let mut wave := start.filter (!avoid ·)
  for c in wave do cells := cells.set! c true
  let mut wait : Array Nat := #[]
  let mut left := (w.sheets.toList.zipIdx.flatMap fun (s,i) => s.finds.map fun f => (w.first[i]! + f.y*s.w + f.x,f))
  for _ in [0:left.length+2] do
    let now := facts
    let have_ := now.contains
    while !wave.isEmpty do
      let mut more := []
      for c in wave do
        let mut shut := false
        for s in Side.all do
          let (d,b) := w.move have_ c s avoid
          shut := shut || b
          if let some d := d then
            if !cells[d]! then
              cells := cells.set! d true
              more := d :: more
        if shut then wait := wait.push c
      wave := more
    if !gather then return ⟨cells,facts⟩
    let done := cells
    let taken := left.filter fun (c,f) => f.needs.all have_ && (done[c]! || Side.all.any fun s => (w.next? c s).any fun d => w.home[d]! == w.home[c]! && done[d]!)
    if taken.isEmpty then return ⟨cells,facts⟩
    left := left.filter fun (c,f) => !(taken.any fun (d,g) => c == d && f.grants == g.grants)
    facts := (taken.map (·.2.grants)).foldl (fun l k => if l.contains k then l else k :: l) facts
    wave := wait.toList
    wait := #[]
  return ⟨cells,facts⟩

/-- The maps with at least one reached step. -/
def entered [Inhabited K] (w : World K) (s : Seen K) : List String := Id.run do
  let mut on := Array.replicate w.sheets.size false
  for c in [0:s.cells.size] do if s.cells[c]! then on := on.set! w.home[c]! true
  return (w.sheets.toList.zipIdx.filter fun (_,i) => on[i]!).map (·.1.name)

/-- Reached steps from which the hero cannot walk back to `start` with the same facts. -/
def oneWay [Inhabited K] [BEq K] (w : World K) (start : List Nat) (held : List K) (cells : Array Bool) : List Nat := Id.run do
  let mut into : Array (List Nat) := .replicate cells.size []
  for c in [0:cells.size] do
    if cells[c]! then
      for s in Side.all do
        if let (some d,_) := w.move held.contains c s then into := into.modify d (c :: ·)
  let mut back := Array.replicate cells.size false
  let mut wave := start
  for c in start do back := back.set! c true
  while !wave.isEmpty do
    let mut more := []
    for c in wave do
      for d in into[c]! do
        if !back[d]! then
          back := back.set! d true
          more := d :: more
    wave := more
  let home := back
  return (List.range cells.size).filter fun c => cells[c]! && !home[c]!
/-- Steps from which the hero can never come home, after a walk that takes everything. -/
def traps [Inhabited K] [BEq K] (w : World K) (start : List Nat) (held : List K := []) : List Nat := let s := w.reach start held; w.oneWay start s.facts s.cells

/-! ## One map -/

/-- One map without its neighbors. Links to other maps are walls there. -/
def alone (s : Sheet K) : Sheet K :=
  {s with corner := none, links := s.links.filter (·.to == s.name), blocks := ((s.links.filter (·.to != s.name)).map fun k => ⟨"",.wall,k.x,k.y,1,1⟩) ++ s.blocks}
/-- The steps where the hero comes onto a map: ends of links from other maps and steps beside another map. -/
def entries [Inhabited K] (w : World K) (name : String) : List (Nat × Nat) :=
  let ends := (w.sheets.toList.filter (·.name != name)).flatMap fun s => s.links.filterMap fun k => if k.to == name then some (k.tx,k.ty) else none
  let rim := match w.find? name with
    | none => []
    | some i => match w.sheets[i]! with
      | s => if s.corner.isNone then [] else (List.range (s.w*s.h)).filterMap fun k =>
        let c := w.first[i]! + k
        if (k%s.w == 0 || k%s.w+1 == s.w || k/s.w == 0 || k/s.w+1 == s.h) && !(w.kinds[c]! matches .wall) && Side.all.any (fun t => (w.next? c t).any fun d => w.home[d]! != i && !(w.kinds[d]! matches .wall)) then some (k%s.w,k/s.w) else none
  (ends ++ rim).eraseDups
/-- The facts of each gate and of each link of a map. -/
def locks [BEq K] (s : Sheet K) : List (List K) := ((s.blocks.filterMap fun b => match b.kind with | .gate n => some n | _ => none) ++ (s.links.map (·.needs)).filter (!·.isEmpty)).eraseDups
def subsets {A : Type} : List A → List (List A) | [] => [[]] | a :: l => let r := subsets l; r ++ r.map (a :: ·)
/-- For each entry of one map and each choice of its open gates, a step from which the hero cannot walk back to that entry on the map. Without such steps, ledges are only short cuts. -/
def snares [Inhabited K] [BEq K] (w : World K) (name : String) : List ((Nat × Nat) × List K × (Nat × Nat)) :=
  match w.sheets.find? (·.name == name) with
  | none => []
  | some s =>
    let v : World K := make [alone s]
    (subsets (locks s)).flatMap fun open_ =>
      let held := open_.flatten.eraseDups
      ((w.entries name).filter fun (x,y) => match s.at_ x y with | .gate n => n.all held.contains | _ => true).flatMap fun p =>
        let a := p.2*s.w+p.1
        let r := v.reach [a] held false
        ((v.oneWay [a] held r.cells).take 1).map fun c => (p,held,(c%s.w,c/s.w))
/-- The number of moves between two steps, or nothing without a way. -/
def way [Inhabited K] [BEq K] (w : World K) (held : List K) (a b : Nat) (avoid : Nat → Bool := fun _ => false) : Option Nat := Id.run do
  let mut seen := Array.replicate w.kinds.size false
  let mut wave := [a]
  seen := seen.set! a true
  for n in [0:w.kinds.size] do
    if wave.contains b then return some n
    if wave.isEmpty then return none
    let mut more := []
    for c in wave do
      for s in Side.all do
        if let (some d,_) := w.move held.contains c s avoid then
          if !seen[d]! then
            seen := seen.set! d true
            more := d :: more
    wave := more
  return none

/-- For each step, the number of moves to the nearest of the `goals` with these facts, or nothing without a way. A ledge counts only in its own direction. -/
def returns [Inhabited K] [BEq K] (w : World K) (held : List K) (goals : List Nat) (avoid : Nat → Bool := fun _ => false) : Array (Option Nat) := Id.run do
  let n := w.kinds.size
  let mut into : Array (List Nat) := Array.replicate n []
  for c in [0:n] do
    if !avoid c && !(w.kinds[c]! matches .wall) then
      for s in Side.all do
        if let (some d,_) := w.move held.contains c s avoid then into := into.modify d (c :: ·)
  let mut out := Array.replicate n none
  let mut wave := goals
  for c in goals do out := out.set! c (some 0)
  for k in [1:n+1] do
    if wave.isEmpty then break
    let mut more := []
    for d in wave do
      for c in into[d]! do
        if out[c]!.isNone then
          out := out.set! c (some k)
          more := c :: more
    wave := more
  return out

/-- The steps that a person sees from a place: straight on to the first wall, over at most `sight` steps. -/
def view [Inhabited K] (w : World K) (c : Nat) (s : Side) (sight : Nat) : List Nat := Id.run do
  let mut l := []
  let mut at_ := c
  for _ in [0:sight] do
    match w.next? at_ s with
    | none => return l
    | some d =>
      if w.home[d]! != w.home[c]! || (w.kinds[d]! matches .wall) || (w.kinds[d]! matches .ledge _) then return l
      l := d :: l
      at_ := d
  return l
/-- One step of each opening of a map. The hero can stand there. The steps of one opening are neighbors. -/
def openings [Inhabited K] (w : World K) (name : String) : List (Nat × Nat) :=
  let l := w.entries name
  l.zipIdx.filterMap fun ((x,y),i) => if (l.take i).any fun (a,b) => (a+1 == x && b == y) || (a == x && b+1 == y) then none else some (x,y)
/-- The finds and links of a map. -/
def marks [Inhabited K] (w : World K) (name : String) : List (Nat × Nat) :=
  match w.sheets.find? (·.name == name) with | none => [] | some s => s.finds.map (fun f => (f.x,f.y)) ++ s.links.map fun k => (k.x,k.y)
def goals [Inhabited K] (w : World K) (name : String) : List (Nat × Nat) := w.entries name ++ w.marks name
/-- The step itself or a step beside it is reached. -/
def beside [Inhabited K] (w : World K) (cells : Array Bool) (c : Nat) : Bool := cells[c]! || Side.all.any fun t => (w.next? c t).any (cells[·]!)

/-- Whether the hero must cross these steps of a map between two entries, or between an entry and a find or a link. All facts of the map count as held. -/
def guards [Inhabited K] [BEq K] (w : World K) (name : String) (seen : List Nat) : Bool :=
  match w.find? name with
  | none => false
  | some i =>
    let s := w.sheets[i]!
    let v : World K := make [alone s]
    let held := (locks s).flatten.eraseDups
    let at_ (p : Nat × Nat) : Nat := p.2*s.w+p.1
    let seen := seen.map (· - w.first[i]!)
    let ends := (((w.entries name).map at_).filter fun c => !seen.contains c) ++ (w.marks name).map at_
    -- Each opening counts as a start, because a ledge lets the hero pass in one direction only.
    ((w.openings name).map at_).any fun p => !seen.contains p &&
      let a := v.reach [p] held false
      let b := v.reach [p] held false seen.contains
      ends.any fun g => v.beside a.cells g && !v.beside b.cells g

/-! ## Persons who turn and walk

The time counts in beats. The hero makes at most one move in a beat. A person waits while the next step is taken, and never pushes anybody. -/

end World
/-- What a person does again and again. `turn` looks into more directions, each for some beats. `pace` rests, walks some steps in one direction, rests and walks back. -/
inductive Habit where
  | still
  | turn (looks : List Side) (beats : Nat)
  | pace (to : Side) (steps beats : Nat)
  deriving Repr, DecidableEq, Inhabited
structure Pose where
  x : Nat
  y : Nat
  look : Side
  deriving Repr, DecidableEq, Inhabited
/-- The pose of each beat until the habit starts again. -/
def Habit.poses (h : Habit) (x y : Nat) (look : Side) : List Pose := match h with
  | .still => [⟨x,y,look⟩]
  | .turn l n => (look :: l).flatMap fun s => .replicate n ⟨x,y,s⟩
  | .pace t k n =>
    let on (i : Nat) (s : Side) : Pose := ⟨(x+t.step.1*i : Int).toNat,(y+t.step.2*i : Int).toNat,s⟩
    .replicate n (on 0 look) ++ (List.range k).map (fun i => on (i+1) t) ++ .replicate n (on k t) ++ (List.range k).map fun i => on (k-1-i) t.back
namespace World

/-- Problems with the walks of persons on one map without persons. Each list of `paths` holds the steps of one person. Without a problem the hero reaches the same steps at each time and
for each group of persons who are there, and can always step out of a walk: no two walks meet, a walk lies on free ground away from doors, ice and belts, all walks together cut nothing off, and
each step of a walk has a free step beside it that belongs to no walk. The check covers each choice of open gates. -/
def crowded [Inhabited K] [BEq K] (w : World K) (name : String) (paths : List (List (Nat × Nat))) : List String :=
  match w.sheets.find? (·.name == name) with
  | none => [s!"{name}: no map"]
  | some s =>
    let v : World K := make [alone s]
    let all := paths.flatMap List.eraseDups
    let walk := all.map fun p => p.2*s.w+p.1
    let on := walk.foldl (fun a c => a.set! c true) (Array.replicate (s.w*s.h) false)
    let doors := w.goals name
    (if all.any fun p => 1 < all.count p then [s!"{name}: two walks meet"] else []) ++
    (all.filter fun p => s.w ≤ p.1 || s.h ≤ p.2 || !(s.at_ p.1 p.2 matches .free)).map (s!"{name}: a walk leaves the free ground at {·}") ++
    ((paths.filter fun p => 1 < p.eraseDups.length).flatten.filter doors.contains).map (s!"{name}: a walk crosses a door or a find at {·}") ++
    ((paths.filter fun p => 1 < p.eraseDups.length).flatten.filter fun p => Side.all.any fun t => (v.next? (p.2*s.w+p.1) t).any fun d => match v.kinds[d]! with | .ice | .belt _ => true | _ => false).map (s!"{name}: a walk touches ice or a belt at {·}") ++
    ((subsets (locks s)).flatMap fun open_ =>
      let held := open_.flatten.eraseDups
      ((w.openings name).filter fun (x,y) => match s.at_ x y with | .gate n => n.all held.contains | _ => true).flatMap fun p =>
        let a := (v.reach [p.2*s.w+p.1] held false).cells
        let b := (v.reach [p.2*s.w+p.1] held false (on[·]!)).cells
        (if (List.range a.size).any fun c => a[c]! && !on[c]! && !b[c]! then [s!"{name}: the walks close a way from {p}"] else []) ++
        (walk.filter fun c => a[c]! && !Side.all.any fun t => match (v.move held.contains c t (on[·]!)).1 with | some d => b[d]! | none => false).map fun c => s!"{name}: no step out of a walk at {c%s.w},{c/s.w}")

/-- The steps of one map where the hero can stand without a look of a person, with all facts of the map. `seen` gives for each beat the steps that the person sees or fills. The hero may wait. -/
def slip [Inhabited K] [BEq K] (w : World K) (name : String) (seen : Array (List Nat)) (start : Nat × Nat) (closed : List Nat := []) : Array Bool :=
  match w.find? name with
  | none => #[]
  | some i => Id.run do
    let s := w.sheets[i]!
    let v : World K := make [alone s]
    let held := (locks s).flatten.eraseDups
    let n := s.w*s.h
    let mask (l : List Nat) : Array Bool := l.foldl (fun a c => a.set! (c - w.first[i]!) true) (Array.replicate n false)
    let bad := (seen.map fun l => mask (l ++ closed))
    let k := bad.size
    let mut done := Array.replicate (n*k) false
    let mut cells := Array.replicate n false
    let a := start.2*s.w+start.1
    let mut wave := [(a,0)]
    done := done.set! a true
    cells := cells.set! a true
    while !wave.isEmpty do
      let mut more := []
      for (c,p) in wave do
        let q := (p+1)%k
        let no : Nat → Bool := (bad[q]![·]!)
        for d in (if no c then [] else [c]) ++ Side.all.filterMap fun t => (v.move held.contains c t no).1 do
          if !done[q*n+d]! then
            done := done.set! (q*n+d) true
            cells := cells.set! d true
            more := (d,q) :: more
      wave := more
    return cells
/-- The hero can pass a person unseen with good timing: from each opening that the person never sees, the hero reaches each goal that a hero without this person reaches. -/
def passes [Inhabited K] [BEq K] (w : World K) (name : String) (seen : Array (List Nat)) (closed : List Nat := []) : Bool :=
  match w.find? name with
  | none => false
  | some i =>
    let s := w.sheets[i]!
    let v : World K := make [alone s]
    let held := (locks s).flatten.eraseDups
    let ever := (seen.toList.flatten.eraseDups).map (· - w.first[i]!)
    let at_ (p : Nat × Nat) : Nat := p.2*s.w+p.1
    let from_ := (w.openings name).filter fun p => !ever.contains (at_ p)
    !from_.isEmpty && from_.all fun p =>
      let a := (v.reach [at_ p] held false).cells
      let b := w.slip name seen p closed
      ((((w.entries name).map at_).filter fun c => !ever.contains c) ++ (w.marks name).map at_).all fun g => !v.beside a g || v.beside b g

/-! ## Boulders

The hero walks against a boulder, and it moves one step on if the ground lets it roll. The hero follows onto the step that it leaves. A hollow swallows one boulder and is ground after that.
When the hero leaves the map, all boulders and hollows are as before. In the map the steps of boulders and hollows are gates. -/

end World
/-- The boulders of a map, the other steps where they can roll, and the hollows. -/
structure Rocks where
  boulders : List (Nat × Nat)
  rolls : List (Nat × Nat)
  hollows : List (Nat × Nat)
  deriving Repr, DecidableEq, Inhabited
/-- The result of a search over all orders of pushes from one opening: the number of positions, the goals that no order reaches although open gates would lead there, and the number of
positions from which the hero cannot come to an exit any more. -/
structure Pushed where
  states : Nat
  missed : List (Nat × Nat)
  stuck : Nat
  /-- Positions from which not every goal can be reached before the hero leaves and comes back. -/
  spoiled : Nat
  deriving Repr, DecidableEq, Inhabited
namespace World
def heave [Inhabited K] [BEq K] (w : World K) (name : String) (r : Rocks) (start : Nat × Nat) (wants : List (Nat × Nat) := []) (held : List K) : Pushed :=
  match w.sheets.find? (·.name == name) with
  | none => ⟨0,[],1,1⟩
  | some s => Id.run do
    let v : World K := make [alone s]
    let at_ (p : Nat × Nat) : Nat := p.2*s.w+p.1
    let ways := (r.boulders ++ r.rolls).map at_
    let ends := (w.goals name ++ wants).eraseDups
    let full := (v.reach [at_ start] held false).cells
    let ends := ends.filter fun g => v.beside full (at_ g)
    let exits := ((w.entries name) ++ s.links.map fun k => (k.x,k.y)).map at_
    -- A position: the step of the hero after the push, the boulders in order and the open hollows.
    let mut known : Std.HashMap (Nat × List Nat × List Nat) Nat := {}
    let first := (at_ start,(r.boulders.map at_).mergeSort (· ≤ ·),r.hollows.map at_)
    known := known.insert first 0
    let mut list := #[first]
    let mut out : Array (List Nat) := #[]
    let mut free : Array Bool := #[]
    let mut got : Array (List (Nat × Nat)) := #[]
    let mut i := 0
    while i < list.size do
      let (c,bs,hs) := list[i]!
      let cells := (v.reach [c] held false fun d => bs.contains d || hs.contains d).cells
      let mut next := []
      for b in bs do
        for t in Side.all do
          if (v.next? b t.back).any (cells[·]!) then
            if let some n := v.next? b t then
              let after := if hs.contains n then some (b,bs.erase b,hs.erase n) else if ways.contains n && !bs.contains n then some (b,(n :: bs.erase b).mergeSort (· ≤ ·),hs) else none
              if let some p := after then
                match known[p]? with
                | some k => next := k :: next
                | none =>
                  next := list.size :: next
                  known := known.insert p list.size
                  list := list.push p
      out := out.push next
      free := free.push (exits.any (v.beside cells ·))
      got := got.push (ends.filter fun g => v.beside cells (at_ g))
      i := i+1
    let close (a : Array Bool) : Array Bool := Id.run do
      let mut a := a
      for _ in [0:list.size] do
        let mut change := false
        for j in [0:list.size] do
          if !a[j]! && out[j]!.any (a[·]!) then
            a := a.set! j true
            change := true
        if !change then return a
      return a
    let safe := close free
    let whole := ends.foldl (fun l g => (l.zip (close (got.map (·.contains g)))).map fun (a,b) => a && b) (Array.replicate list.size true)
    let all := got.toList.flatten.eraseDups
    return ⟨list.size,ends.filter (!all.contains ·),safe.toList.countP (!·),whole.toList.countP (!·)⟩
end World
end Gamelib.Tiles
