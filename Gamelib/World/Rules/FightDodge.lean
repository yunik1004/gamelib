import Gamelib.World.Check.Reach
import Gamelib.World.Rules.FightFrames
import Gamelib.World.Rules.FightWay

/-! Can a body get away unhurt? These searches play the real rules, so shots, blows, areas, guards and dodges of any rule count, and the body has its real speed, size and land.

* `Trial.flee` looks for a way on foot. It films the run, asks the rules for each place and moment whether they would hurt the body there, and searches a way through this record. Then it plays
  the way with the real rules. If a shot aimed at the body still hits, it films again along this way and searches once more. `pass_sound` proves that the way is free in the record, and
  `flee_sound` that the played run hurts nobody.
* `Trial.weave` tries any choices, such as a dodge, a jump or a parry, one after the other. `dodges_sound` proves the same for the answer of `Trial.dodges`.
* `Trial.chances` lists the moments at which one answer saves the body.

Limits: the ways need perfect knowledge of the future, so they do not say that a person finds them. `shut` holds for harm that does not follow the body, and for one floor at each place of the grid.
It rests on an argument and not on a proof. `missed` holds for the
grid only, and `unsure` says nothing. On a planet or a moving ship use `weave`. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- A body in a world with its rules, and the time that it must get through. Orders of computer players for this body do not count. -/
structure Trial (σ : Type) where
  rules : Rule σ
  world : World
  who : Id
  seconds : Float := 3
  /-- The memory of the rules, if the trial begins in the middle of a run. -/
  memory : Option σ := none

variable {σ : Type}
namespace Trial
variable (t : Trial σ)

def first : Moment σ := let w := if t.world.steps == 0 then t.world.ready else t.world; (w,t.memory.getD (t.rules.start w))
def ticks : Nat := t.world.ticks t.seconds
/-- One tick with these orders for the body. -/
def tick (m : Moment σ) (l : Array Order) : Moment σ :=
  step t.rules {m.1 with orders := m.1.orders.filter (·.who != t.who) ++ l.map ({· with who := t.who})} m.2
/-- The body has lost something in this tick, or it is gone. -/
def hurt (w : World) : Bool := (w.thing? t.who).isNone || w.hits.any fun h => h.target == t.who && 0 < h.amount
/-- Play these orders for the whole time. The answer is the first tick with a loss. -/
def harmed (orders : Array (Array Order)) : Option Nat := Id.run do
  let mut m := t.first
  for k in [0:t.ticks] do
    m := t.tick m (orders.getD k #[])
    if t.hurt m.1 then return some k
  return none

/-! ## A search through places and time -/

end Trial

/-- Each place of the way follows from the one before and is free at its moment. -/
def holds (free : Nat → Nat → Bool) (next : Nat → List Nat) : Nat → List Nat → Bool
  | k,a :: b :: l => (next a).contains b && free (k+1) b && holds free next (k+1) (b :: l)
  | _,_ => true

/-- The places that a body can hold after one more step: free places with a neighbor among the present ones. -/
def layer (near : Nat → List Nat) (free : Nat → Bool) (now : Nat → Bool) (c : Nat) : Bool := (near c).any now && free c

/-- The search misses no way: if each place is free and follows from the place before, then each layer holds the place of its moment. -/
theorem layer_complete (near : Nat → List Nat) (free : Nat → Nat → Bool) (start : Nat → Bool) (way : Nat → Nat) (first : start (way 0) = true)
    (clear : ∀ t, free t (way (t+1)) = true) (steps : ∀ t, way t ∈ near (way (t+1))) (t : Nat) :
    Nat.rec (motive := fun _ => Nat → Bool) start (fun t now => layer near (free t) now) t (way t) = true := by
  induction t with
  | zero => exact first
  | succ t ih => simp only [layer,Bool.and_eq_true]; exact ⟨List.any_eq_true.mpr ⟨_,steps t,ih⟩,clear t⟩

/-- All layers up to the last one that is not empty. `next` must go both ways. -/
private def layers (n : Nat) (free : Nat → Nat → Bool) (next : Nat → List Nat) (start beats : Nat) : Array (Array Bool) := Id.run do
  let mut now := (Array.replicate n false).set! start true
  let mut out := #[now]
  for k in [0:beats] do
    let old := now
    now := (Array.range n).map fun c => layer next (free (k+1)) (old.getD · false) c
    if !now.any id then return out
    out := out.push now
  return out

/-- Go back through the layers from the place of the last one that is nearest to the start. -/
private def back (n : Nat) (l : Array (Array Bool)) (next : Nat → List Nat) (beats : Nat) (far : Nat → Float) : List Nat :=
  let last := ((List.range n).filter ((l.getD beats #[]).getD · false)).foldl (fun b c => match b with | some d => if far c < far d then some c else b | none => some c) none
  match last with
  | none => []
  | some c => (List.range beats).foldl (init := [c]) fun way i =>
    match (next (way.headD 0)).find? fun a => (l.getD (beats-1-i) #[]).getD a false with | some a => a :: way | none => way

/-- A way of `beats` steps through places that are free at their moments. It stands still and stays near the start where it can. The number of an answer without a way is the last moment that
somebody can reach. -/
def pass (n : Nat) (free : Nat → Nat → Bool) (next : Nat → List Nat) (start beats : Nat) (far : Nat → Float := fun _ => 0) : Except Nat (List Nat) :=
  let l := layers n free next start beats
  let way := back n l next beats far
  if way.length = beats+1 ∧ holds free next 0 way = true then .ok way else .error (min beats (l.size-1))

/-- The way of an answer is free in the record. -/
theorem pass_sound {n : Nat} {free : Nat → Nat → Bool} {next : Nat → List Nat} {start beats : Nat} {far : Nat → Float} {way : List Nat}
    (h : pass n free next start beats far = .ok way) : holds free next 0 way = true := by
  unfold pass at h
  dsimp only at h
  split at h
  · rename_i ok; cases h; exact ok.2
  · cases h

/-! ## Ways on foot -/

/-- The places of a grid that the body can reach on foot, as places of its feet, and the steps of one beat between them, the shortest first. -/
private structure Lattice where
  places : Array Vec := #[]
  next : Array (List Nat) := #[]

private def lattice (w : World) (who : Id) (cell far reach : Float) (most : Nat) : Lattice := Id.run do
  let some t := w.thing? who | return {}
  let l := legs w who
  let home := t.foot
  let mut places := #[home]
  let mut keys : Std.HashMap (Int × Int) Nat := {((0,0),0)}
  let mut row := #[((0,0) : Int × Int)]
  let mut k := 0
  while k < row.size && places.size < most do
    let (x,y) := row.getD k (0,0)
    for (a,b) in ([(1,0),(-1,0),(0,1),(0,-1)] : List (Int × Int)) do
      let c := (x+a,y+b)
      let (px,py) := (home.x + c.1.real*cell,home.y + c.2.real*cell)
      if keys.contains c || far < (⟨px - home.x,py - home.y,0⟩ : Vec).length then continue
      if let some (q,_) := l.step? w (places.getD k home) px py then
        keys := keys.insert c places.size
        places := places.push q
        row := row.push c
    k := k+1
  let n := (reach/cell).floor.toUInt64.toNat
  let line : List Int := (List.range (2*n+1)).map fun (k : Nat) => (k : Int) - (n : Int)
  let offsets := (line.flatMap fun a => line.map fun b => (a,b)).filter fun ((a,b) : Int × Int) =>
    (a*a + b*b).real*cell*cell ≤ reach*reach + 1e-6
  let offsets := offsets.mergeSort fun a b => a.1*a.1 + a.2*a.2 ≤ b.1*b.1 + b.2*b.2
  let next := row.zipIdx.map fun ((x,y),i) => offsets.filterMap fun (a,b) => do
    let j ← keys[(x+a,y+b)]?
    guard (i == j || l.straight w (places.getD i home) (places.getD j home) cell)
    return j
  -- The search goes back over the same steps, so keep only steps that work in both directions.
  let next := next.mapIdx fun i l => l.filter fun j => (next.getD j []).contains i
  return ⟨places,next⟩

/-- The same body with its parts wider or thinner by some meters. -/
private def wider (t : Thing) (by_ : Float) : Thing :=
  let less (x : Float) : Float := max 0.01 (x + by_)
  {t with size := 0,parts := t.parts.map fun p => {p with shape := match p.shape with
    | .capsule r h => .capsule (less r) (max (2*less r) (h + 2*by_)) | .cylinder r h => .cylinder (less r) (max 0.01 (h + 2*by_)) | .ball r => .ball (less r)
    | .box s => .box ⟨max 0.01 (s.x + 2*by_),max 0.01 (s.y + 2*by_),max 0.01 (s.z + 2*by_)⟩ | x => x}}

/-- The rules would hurt this body at this place now. -/
def danger (r : Rule σ) (m : Moment σ) (who : Id) (body : Thing) : Bool :=
  let w := {m.1 with things := m.1.things.modify who fun _ => body,touches := m.1.touches.filter fun c => c.a != who && c.b != who}
  let rec bad : Nat → Change → Bool
    | 0,_ => false
    | n+1,c => match c with
      | .hit h => h.target == who && 0 < h.amount && !(w.defense h matches .misses)
      | .later _ c => bad n c
      | _ => false
  (r.act w m.2).1.any fun (_,l) => l.any (bad 4)

/-- The answer of `Trial.escape`. A way holds the orders for each tick and the places of the feet after each beat. `shut` tells the time in seconds that nobody of this speed and size can outlive.
`missed` is weaker: no way on this grid gets behind this time, so a finer grid or a less round way could. It is the usual answer to a wall of fast shots, because they pass a body between two beats. -/
inductive Escape where
  | way (orders : Array (Array Order)) (places : Array Vec)
  | shut (seconds : Float)
  | missed (seconds : Float)
  | unsure
  deriving Repr, Inhabited
def Escape.passes : Escape → Bool | .way .. => true | _ => false
def Escape.shuts : Escape → Bool | .shut _ => true | _ => false

/-- How closely `escape` looks. `cell` is the grid in meters and `beat` the time of one step. `far` limits the distance from the start and `most` the number of places. `margin` is the distance that
the way keeps from harm. `tries` limits the films. The answer `shut` looks at up to four times `most` places on a grid as fine as the body is thin, because
the whole ground that the body can reach must lie in it. -/
structure Sieve where
  cell : Float := 0.3
  beat : Float := 0.15
  far : Float := 5
  most : Nat := 600
  margin : Float := 0.1
  tries : Nat := 4
  deriving Repr, Inhabited

namespace Trial
variable (t : Trial σ)

/-- Play these orders with a body that lets all harm pass, and keep each moment. -/
private def film (orders : Array (Array Order)) : Array (Moment σ) := Id.run do
  let (w,s) := t.first
  let mut m := (w.set t.who fun b => {b with stats := ("immune",1) :: b.stats,meters := b.meters.map fun (n,x) => (n,{x with value := x.value + 1e9,most := x.most + 1e9})},s)
  let mut out := #[]
  for k in [0:t.ticks] do
    out := out.push m
    m := t.tick m (orders.getD k #[])
  return out

/-- Walk along places with the real rules, one place for each beat. The result holds the orders and the first tick with a loss. -/
private def walked (places : Array Vec) (beat : Nat) : Array (Array Order) × Option Nat := Id.run do
  let mut m := t.first
  let mut out := #[]
  let mut bad := none
  let goal (k : Nat) : Vec :=
    let i := k/beat
    let a := places.getD (min i (places.size-1)) {}
    a + ((places.getD (min (i+1) (places.size-1)) {}) - a).scale ((k%beat).real/beat.real)
  for k in [0:t.ticks] do
    let orders : Array Order := match m.1.thing? t.who with
      | none => #[]
      | some b =>
        let d := (goal (k+3) - b.foot).flat.scale (1/max 1e-6 (3*m.1.tick*m.1.stat t.who "walk"))
        if d.length < 0.02 then #[] else #[{who := t.who,verb := "go",aim := if 1 < d.length then d.unit else d}]
    out := out.push orders
    m := t.tick m orders
    if bad.isNone && t.hurt m.1 then bad := some k
  return (out,bad)

/-- Search for a way on foot through everything that hurts. -/
def escape (s : Sieve := {}) : Escape := Id.run do
  let (w,_) := t.first
  let some body := w.thing? t.who | return .unsure
  if !w.wells.isEmpty then return .unsure
  let speed := w.stat t.who "walk"
  let beat := w.ticks s.beat
  let beats := (t.ticks + beat - 1)/beat
  let time := beat.real*w.tick
  let g := lattice w t.who s.cell (min s.far (speed*t.seconds + s.cell)) (speed*time) s.most
  if g.places.isEmpty then return .unsure
  let far (c : Nat) : Float := (g.places.getD c {} - body.foot).length
  let at_ (b : Thing) (now : World) (c : Nat) : Thing :=
    -- It keeps what it is now, apart from the place, the parts and the meters.
    let n := now.things.getD t.who b
    {b with frame := {b.frame with at_ := g.places.getD c {} + Vec.up.scale body.stand},facts := n.facts,ties := n.ties,support := n.support}
  let wide := wider body s.margin
  let mut last : Escape := .unsure
  let mut films : List (Array (Moment σ)) := [t.film #[]]
  let none_ := films
  for _ in [0:s.tries] do
    let now := films
    let free (k c : Nat) : Bool := now.all fun f => (List.range beat).all fun j =>
      -- The moments nearest to the end of this beat.
      match f[k*beat + j - beat/2]? with | some m => !danger t.rules m t.who (at_ wide m.1 c) | none => true
    match pass g.places.size free (fun c => g.next.getD c []) 0 beats far with
    | .ok way =>
      let places := (way.map fun c => g.places.getD c {}).toArray
      let (orders,bad) := t.walked places beat
      if bad.isNone && (t.harmed orders).isNone then return .way orders places
      films := t.film orders :: films
    | .error k =>
      last := .missed ((min t.ticks ((k+1)*beat)).real*w.tick)
      break
  -- Nobody passes: give the body every benefit of the doubt, a smaller size and longer steps, both by the error of the grid, and ask only once in each beat.
  let thin := body.parts.foldl (fun m p => min m (match p.shape with | .capsule r _ | .cylinder r _ | .ball r => r | .box v => min v.x v.y/2 | .hills .. => 0)) 1e9
  let cell := min s.cell thin
  let e := cell*0.7072
  if thin ≤ e then return last
  let g' := lattice w t.who cell (speed*t.seconds + 2*e) (speed*time + 2*e) (s.most*4)
  if s.most*4 ≤ g'.places.size then return last
  let small := wider body (-e)
  -- A short blow can fall between two beats, so try every shift of the beats. Each one alone is enough.
  for shift in [1:beat+1] do
    let free (k c : Nat) : Bool := none_.all fun f => match f[(k-1)*beat + shift]? with
      | some m => !danger t.rules m t.who {at_ small m.1 0 with frame := {body.frame with at_ := g'.places.getD c {} + Vec.up.scale body.stand}}
      | none => true
    if let .error k := pass g'.places.size free (fun c => g'.next.getD c []) 0 beats then
      if k < beats then return .shut ((k*beat + shift).real*w.tick)
  return last

end Trial

/-! ## Any answers -/

/-- The answer of `Trial.weave`: the names of the choices and the orders of each tick, or nothing. `all` tells that the search has tried every row of these choices, apart from situations that are
nearly the same. -/
structure Weave where
  way : Option (List String × Array (Array Order)) := none
  all : Bool := true
  deriving Repr, Inhabited

namespace Trial
variable (t : Trial σ)

/-- Try rows of choices, the first choice first, so put the most natural one there, for example to stand still. A choice runs for its time. Before `late` seconds only the first choice counts, for
a player with this time of reaction. Two situations at the same time within `grain` meters count as the same one if the body is as free to act in both. -/
def weave (choices : List Check.Choice) (late : Float := 0) (nodes : Nat := 400) (grain : Float := 0.25) : Weave := Id.run do
  let begin_ := t.first
  let start := begin_.1.steps
  let mut stack : List (Moment σ × List String × Array (Array Order)) := [(begin_,[],#[])]
  let mut seen : Std.HashSet (Nat × Int × Int × Int × Bool × Nat) := {}
  for _ in [0:nodes] do
    let (m,names,orders) :: rest := stack | return {all := true}
    stack := rest
    if t.ticks ≤ orders.size then
      if (t.harmed orders).isNone then return {way := some (names.reverse,orders)}
      continue
    let mut next := []
    for c in if m.1.time - begin_.1.time < late - 1e-9 then choices.take 1 else choices do
      let from_ := m.1.time
      let mut x := m
      let mut l := orders
      let mut ok := true
      for _ in [0:min (m.1.ticks c.seconds) (t.ticks - orders.size)] do
        let o := c.orders (x.1.time - from_) x.1
        x := t.tick x o
        l := l.push o
        if t.hurt x.1 then ok := false; break
      if !ok then continue
      let some b := x.1.thing? t.who | continue
      let n (v : Float) : Int := (v/grain).round.toInt64.toInt
      let level := (b.meters.foldl (fun s (x : String × Meter) => s + x.2.value) 0).round.toUInt64.toNat
      let key := (x.1.steps - start,n b.at_.x,n b.at_.y,n b.at_.z,free x.1 t.who,level)
      if seen.contains key then continue
      seen := seen.insert key
      next := (x,c.name :: names,l) :: next
    stack := next.reverse ++ stack
  return {all := stack.isEmpty}

/-- The orders of an answer, tested as a whole. -/
def dodges (choices : List Check.Choice) (late : Float := 0) (nodes : Nat := 400) (grain : Float := 0.25) : Option (List String × Array (Array Order)) :=
  (t.weave choices late nodes grain).way.filter fun x => (t.harmed x.2).isNone

/-- The moments in ticks from the start at which one answer saves the body. Everything else is the order of nobody. -/
def chances (answer : Check.Choice) : List Nat := (List.range t.ticks).filter fun k => Id.run do
  let mut m := t.first
  let n := m.1.ticks answer.seconds
  let begin_ := m.1.time + k.real*m.1.tick
  for i in [0:t.ticks] do
    m := t.tick m (if k ≤ i && i < k+n then answer.orders (max 0 (m.1.time - begin_)) m.1 else #[])
    if t.hurt m.1 then return false
  return true

end Trial

/-- The played run of an answer hurts nobody. -/
theorem dodges_sound {t : Trial σ} {choices : List Check.Choice} {late grain : Float} {nodes : Nat} {x : List String × Array (Array Order)}
    (h : t.dodges choices late nodes grain = some x) : t.harmed x.2 = none :=
  Option.isNone_iff_eq_none.mp (Option.filter_eq_some_iff.mp h).2

/-- The longest row of numbers that follow each other. It is the window of time for an answer. -/
def window (l : List Nat) : Nat := (l.foldl (init := (0,0,(none : Option Nat))) fun (best,n,last) k => let n := if last.any (· + 1 == k) then n+1 else 1; (max best n,n,some k)).1

/-- Choices for the eight directions of a walk and for standing still, each for some seconds. -/
def strolls (seconds : Float := 0.2) : List Check.Choice := .hold "stand" seconds #[] :: (List.range 8).map fun k =>
  .hold s!"go {45*k}" seconds #[{who := 0,verb := "go",aim := Vec.heading (45*k.real)}]

/-- A search that finds a way has tested it: nothing hurts a body that gives these orders. -/
def Escape.tested (t : Trial σ) : Escape → Escape
  | .way orders places => if (t.harmed orders).isNone then .way orders places else .unsure
  | x => x
/-- The way on foot, see `Trial.escape`, tested once more as a whole. If the record is not enough, for example against a gun that aims, `nodes` further steps try the eight directions in the real
run. Such a way has no places. -/
def Trial.flee (t : Trial σ) (s : Sieve := {}) (nodes : Nat := 400) : Escape := Escape.tested t <| match t.escape s with
  | .way a b => .way a b
  | .shut a => .shut a
  | x => match (t.weave (strolls s.beat) 0 nodes s.cell).way with | some (_,orders) => .way orders #[] | none => x

/-- The played run of an answer hurts nobody. -/
theorem flee_sound {t : Trial σ} {s : Sieve} {nodes : Nat} {orders : Array (Array Order)} {places : Array Vec} (h : t.flee s nodes = .way orders places) : t.harmed orders = none := by
  unfold Trial.flee at h
  generalize (match t.escape s with
    | .way a b => Escape.way a b
    | .shut a => .shut a
    | x => match (t.weave (strolls s.beat) 0 nodes s.cell).way with | some (_,orders) => .way orders #[] | none => x) = e at h
  cases e with
  | way a b =>
    simp only [Escape.tested] at h
    split at h
    · rename_i ok; cases h; exact Option.isNone_iff_eq_none.mp ok
    · cases h
  | shut _ => cases h
  | missed _ => cases h
  | unsure => cases h

end Gamelib.World.Rules.Fight
