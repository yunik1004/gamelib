import Gamelib.Simulation.Horde.Tick

/-! Ask whether a hero can pass a pattern of shots at all, without a computer player and its mistakes.

`Pattern.dodge` searches places on a lattice and time. It is for patterns that do not look at the hero: no volley to the nearest hero and no shot that follows. It has three answers.
* `path` gives a place for each tick. `dodge_sound` proves that this way touches nothing in the model of `Pattern.survives`, and that no step is longer than the speed. The way needs perfect knowledge of the future, so it does not say that a person finds it.
* `closed` says that nobody with this speed and radius can pass. The search then gives the hero more than it has: a smaller radius and a longer step, both by the greatest error of the lattice. `layer_complete` proves that the search
  misses no way on the lattice. The step from a real way to the nearest points of the lattice is an argument in the text of `Pattern.closed` and no Lean proof.
* `unknown` says nothing. Use a finer lattice.

`Pattern.weave` searches with volleys that follow the hero. It keeps a limited number of states, so a missing answer proves nothing.

The model holds the shots, blasts, walls and bodies of the pattern. It has no dash, no bomb, no safe time and no change of the phase by damage. A pattern with chance is one fixed pattern for each number of the dice. -/

namespace Gamelib.Horde

/-- A source of shots that starts at tick zero. A hero who touches its `body` counts as hit. -/
structure Nozzle where
  weapons : List Weapon
  at_ : Nat → Point
  body : Nat := 0
  deriving Inhabited

/-- Shots from some sources for `ticks` ticks in an arena. The hero has the radius `radius` and moves at most `speed` units in a tick. -/
structure Pattern where
  nozzles : List Nozzle
  arena : Box
  walls : Array Box := #[]
  ticks : Nat
  radius : Nat
  speed : Nat
  dice : Lab.Dice := .ofSeed 0
  deriving Inhabited

/-- The attacks of an enemy that stays at a place, in its first form or in a later phase. -/
def Foe.nozzle (f : Foe) (at_ : Point) (phase : Nat := 0) : Nozzle :=
  let l := if phase = 0 then f.weapons else ((f.phases[phase-1]?).map (·.weapons)).getD #[]
  {weapons := l.toList, at_ := fun _ => at_, body := if f.touch = 0 then 0 else f.radius}

namespace Pattern
def stage (p : Pattern) : Stage := {arena := some p.arena, walls := p.walls, spawns := [], goal := .clear}

/-- The shots in flight and the dice. -/
structure Air where
  balls : Array Ball := #[]
  dice : Lab.Dice
  deriving Inhabited

/-- One tick, with the hero at the place `hero`: the shots that fly on, and everything that can hurt in this tick. The order is the same as in `step`. -/
def tick (p : Pattern) (s : @& Stage) (t : Nat) (hero : Point) (a : Air) : Air × Array Ball := Id.run do
  let mut balls := a.balls
  let mut dice := a.dice
  let mut hurts := #[]
  for n in p.nozzles do
    let (x,y) := n.at_ t
    if 0 < n.body then hurts := hurts.push {shot := {motion := .carried}, x, y, life := 1, radius := n.body, damage := 1}
    for w in n.weapons do
      let some k := w.due t | continue
      let mut base := 0
      match w.aim with
      | .fixed a => base := a
      | .random =>
        let (a,d) := dice.roll 3600
        dice := d
        base := a
      | .ahead => let q := n.at_ (t-1); base := angle (x-q.1) (y-q.2)
      | _ =>
        if w.range != 0 && w.range*w.range < square (hero.1-x) (hero.2-y) then continue
        base := angle (hero.1-x) (hero.2-y)
      let (l,d) := w.volley {} w.count (x,y) base hero k balls dice
      balls := l
      dice := d
  let mut out := Array.emptyWithCapacity balls.size
  for b in balls do
    let b := if (b.shot.motion matches .homing _) && b.age%5 = 0 then {b with want := some (angle (hero.1-b.x) (hero.2-b.y))} else b
    let b := b.pass s.toFlatGround
    if !b.ended && b.live then hurts := hurts.push b
    if !b.ended && b.age < b.life then out := out.push b else
      if 0 < b.shot.blast then hurts := hurts.push {b with shot := {motion := .carried}, radius := b.shot.blast}
      out := b.children out
  return ({balls := out, dice},hurts)

/-- The way `path` holds the place of the hero at each tick from tick one on. No place touches a shot, all places are free, and no step from one place to the next one is longer than the speed. -/
def survives (p : Pattern) (path : Array Point) : Bool := Id.run do
  let s := p.stage
  let mut air : Air := {dice := p.dice}
  let mut last := path.getD 0 (0,0)
  if path.size < p.ticks then return false
  for t in [0:p.ticks] do
    let q := path[t]!
    if p.speed*p.speed < square (q.1-last.1) (q.2-last.2) || !s.free q.1 q.2 p.radius then return false
    let (next,hurts) := p.tick s (t+1) q air
    air := next
    if hurts.any (·.meets q.1 q.2 p.radius) then return false
    last := q
  return true

inductive Answer where
  /-- A place for each tick, and the least percent of the places on the lattice that a hero can hold at some moment. This number counts from the tick at which the hero could have crossed the arena, and it is 100 in a
  shorter pattern. -/
  | path (places : Array Point) (narrow : Nat)
  /-- Nobody lives up to this tick. -/
  | closed (tick : Nat)
  | unknown
  deriving Repr, DecidableEq, Inhabited
def Answer.passes : Answer → Bool | .path .. => true | _ => false
def Answer.shuts : Answer → Bool | .closed _ => true | _ => false

/-- The pattern does not look at the hero. -/
def blind (p : Pattern) : Bool := p.nozzles.all fun n => n.weapons.all fun w =>
  (match w.aim with | .fixed _ | .random | .ahead => true | _ => false) && !w.drops && !(w.shot.motion matches .homing _) && !(w.shot.splits.any (·.shard.motion matches .homing _))

/-! ## The lattice -/

/-- The cells that a hero can hold after a step: free cells with a neighbor in the last layer. `near c` lists the cells from which a step can lead to `c`. -/
def layer {n : Nat} (near : Fin n → List (Fin n)) (free : Fin n → Bool) (now : Fin n → Bool) (c : Fin n) : Bool := free c && (near c).any now

/-- The search misses no way: if each place of a way is free and follows from the place before, then the last layer holds its last place. -/
theorem layer_complete {n : Nat} (near : Fin n → List (Fin n)) (free : Nat → Fin n → Bool) (start : Fin n → Bool) (way : Nat → Fin n) (first : start (way 0) = true)
    (clear : ∀ t, free t (way (t+1)) = true) (steps : ∀ t, way t ∈ near (way (t+1))) (t : Nat) :
    Nat.rec (motive := fun _ => Fin n → Bool) start (fun t now => layer near (free t) now) t (way t) = true := by
  induction t with
  | zero => exact first
  | succ t ih => simp only [layer,Bool.and_eq_true]; exact ⟨clear t,List.any_eq_true.mpr ⟨_,steps t,ih⟩⟩

private structure Lattice where
  step : Nat
  wide : Nat
  high : Nat
  x0 : Int
  y0 : Int
private def lattice (p : Pattern) (step : Nat) : Lattice :=
  let step := max 1 step
  let w := (p.arena.high.1-p.arena.low.1).toNat-2*p.radius
  let h := (p.arena.high.2-p.arena.low.2).toNat-2*p.radius
  {step, wide := (w+step-1)/step+1, high := (h+step-1)/step+1, x0 := p.arena.low.1+p.radius, y0 := p.arena.low.2+p.radius}
private def Lattice.place (l : Lattice) (c : Nat) : Point := (l.x0+(c%l.wide*l.step : Nat),l.y0+(c/l.wide*l.step : Nat))
/-- The nearest cell. -/
private def Lattice.cell (l : Lattice) (q : Point) : Nat :=
  let i := min (l.wide-1) (((q.1-l.x0).toNat+l.step/2)/l.step)
  let j := min (l.high-1) (((q.2-l.y0).toNat+l.step/2)/l.step)
  j*l.wide+i
/-- The greatest distance of a place from its nearest cell: half of the diagonal of a square, rounded up. -/
private def Lattice.error (l : Lattice) : Nat := l.step*7072/10000+1

/-- Mark the cells that a shot touches. `radius b` is the distance from the shot at which a cell counts as touched, or nothing to leave the shot out. -/
private def Lattice.paint (l : Lattice) (hurts : Array Ball) (radius : Ball → Option Nat) (marks : Array Bool) : Array Bool := Id.run do
  let mut marks := marks
  for b in hurts do
    let some r := radius b | continue
    let b := {b with radius := r}
    let beam := if b.shot.length = 0 then (0,0) else heading b.angle b.shot.length
    let xs := [b.x,b.x-b.vx,b.x+beam.1]
    let ys := [b.y,b.y-b.vy,b.y+beam.2]
    let low := fun (l' : List Int) (o : Int) => ((l'.foldl min l'.head!-r-o)/(l.step : Int)).toNat
    let high := fun (l' : List Int) (o : Int) => ((l'.foldl max l'.head!+r-o)/(l.step : Int)+1).toNat
    for j in [low ys l.y0:min l.high (high ys l.y0+1)] do
      for i in [low xs l.x0:min l.wide (high xs l.x0+1)] do
        let c := j*l.wide+i
        let q := l.place c
        if !marks[c]! && b.meets q.1 q.2 0 then marks := marks.set! c true
  return marks

/-- The offsets of cells within a distance, the nearest first. -/
private def Lattice.reach (l : Lattice) (far : Nat) : List (Int × Int) :=
  let k := far/l.step
  let r := (List.range (2*k+1)).map fun (i : Nat) => (i : Int)-k
  ((r.flatMap fun a => r.map (a,·)).filter fun (a,b) => square a b*l.step*l.step ≤ far*far).mergeSort fun a b => square a.1 a.2 ≤ square b.1 b.2
private def Lattice.shift (l : Lattice) (c : Nat) (o : Int × Int) : Option Nat :=
  let i := (c%l.wide : Nat)+o.1
  let j := (c/l.wide : Nat)+o.2
  if 0 ≤ i && i < l.wide && 0 ≤ j && j < l.high then some (j.toNat*l.wide+i.toNat) else none

/-- All that can hurt at each tick from tick one on, for a pattern that does not look at the hero. -/
def frames (p : Pattern) : Array (Array Ball) := Id.run do
  let s := p.stage
  let mut air : Air := {dice := p.dice}
  let mut out := #[]
  for t in [0:p.ticks] do
    let (next,hurts) := p.tick s (t+1) (0,0) air
    air := next
    out := out.push hurts
  return out

/-- Nobody passes: the first beat at which no cell is left for a hero who gets every benefit of the doubt.

Take any way of a real hero, and put it at the end of each beat on its nearest cell. This moves it by at most the error of the lattice. A shot that does not touch the hero stays farther away than both radii, so it does not touch
the cell if the radius of the hero is smaller by this error. Two cells in a row are at most as far apart as the hero walks in one beat, plus two errors. The search allows just these steps and tests just these distances, so
it finds a way of cells for each real way. Shots with an arc do not count. The times inside of a beat do not count either. -/
def closed (p : Pattern) (frames : Array (Array Ball)) (step beat : Nat) (start : Option Point) : Option Nat := Id.run do
  let l := p.lattice step
  let e := l.error
  let n := l.wide*l.high
  let beat := max 1 beat
  let moves := l.reach (p.speed*beat+2*e)
  let near := fun (c : Nat) (now : Array Bool) => moves.any fun o => (l.shift c o).any (now[·]!)
  let mut now := match start with
    | none => Array.replicate n true
    | some q => (Array.range n).map fun c => let r := l.place c; square (r.1-q.1) (r.2-q.2) ≤ e*e
  for k in [1:p.ticks/beat+1] do
    let marks := l.paint (frames.getD (k*beat-1) #[]) (fun b => if b.shot.arc < 3600 || b.radius+p.radius < e then none else some (b.radius+p.radius-e)) (Array.replicate n false)
    let old := now
    now := (Array.range n).map fun c => !marks[c]! && near c old
    if !now.any id then return some (k*beat)
  return none

/-- A way over the cells of the lattice, with a place for each tick, and the narrowest moment. Each cell must stay free for a hero whose radius is greater by the error of the lattice. -/
private def cross (p : Pattern) (frames : Array (Array Ball)) (step beat : Nat) (start : Option Point) : Option (Array Point × Nat) := Id.run do
  let l := p.lattice step
  let e := l.error
  let n := l.wide*l.high
  let beat := max 1 beat
  let s := p.stage
  let blocked := (Array.range n).map fun c => let q := l.place c; !s.free q.1 q.2 p.radius
  let room := blocked.countP (!·)
  let moves := l.reach ((p.speed-2)*beat)
  let between := fun (a b : Point) (j : Nat) => (a.1+((b.1-a.1)*j).tdiv beat,a.2+((b.2-a.2)*j).tdiv beat)
  let beats := (p.ticks+beat-1)/beat
  let mut now := match start with | none => blocked.map (!·) | some q => (Array.replicate n false).set! (l.cell q) true
  let mut layers := #[now]
  let mut masks : Array (Array (Array Bool)) := #[]
  let mut least := 100
  let open_ := fun (mask : Array (Array Bool)) (a b : Nat) => (List.range beat).all fun j => !(mask[j]!)[l.cell (between (l.place a) (l.place b) (j+1))]!
  for k in [0:beats] do
    let mask := (Array.range beat).map fun j => l.paint (frames.getD (k*beat+j) #[]) (fun b => some (b.radius+p.radius+e)) blocked
    let old := now
    now := (Array.range n).map fun c => !(mask[beat-1]!)[c]! && moves.any fun o => (l.shift c o).any fun a => old[a]! && open_ mask a c
    layers := layers.push now
    masks := masks.push mask
    -- Before this moment the start limits the places, and not the shots.
    if max l.wide l.high*l.step ≤ p.speed*beat*(k+1) then least := min least (now.countP id*100/max 1 room)
    if !now.any id then return none
  let some last := now.findIdx? id | return none
  let mut cells := [last]
  for i in [0:beats] do
    let k := beats-1-i
    let c := cells.headD 0
    let some a := moves.findSome? fun o => (l.shift c o).bind fun a => if (layers[k]!)[a]! && open_ masks[k]! a c then some a else none | return none
    cells := a :: cells
  let places := (cells.zip (cells.drop 1)).foldl (init := #[]) fun (out : Array Point) (a,b) => (List.range beat).foldl (init := out) fun out j => out.push (between (l.place a) (l.place b) (j+1))
  return some (places,least)

/-- Search for a way through a pattern that does not look at the hero, on a lattice with `step` units between two places and with a new direction each `beat` ticks. Without `start` the hero can start anywhere.
With a start, the way begins at the nearest place of the lattice. The test for `closed` looks at each tick. It needs a step below about a half of the speed, because a hero with every benefit of the doubt walks two errors of
the lattice more than the speed. -/
def dodge (p : Pattern) (step beat : Nat) (start : Option Point := none) : Answer :=
  if !p.blind then .unknown else
  let frames := p.frames
  match p.cross frames step beat start with
  | some (places,narrow) => if p.survives places then .path places narrow else .unknown
  | none => match p.closed frames step 1 start with
    | some t => .closed t
    | none => .unknown

/-- A way of the answer touches nothing. -/
theorem dodge_sound {p : Pattern} {step beat : Nat} {start : Option Point} {places : Array Point} {narrow : Nat} (h : p.dodge step beat start = .path places narrow) : p.survives places = true := by
  unfold dodge at h
  split at h
  · cases h
  · simp only [] at h
    split at h
    · split at h
      · rename_i ok; cases h; exact ok
      · cases h
    · split at h <;> cases h

/-! ## Volleys that follow the hero -/

private structure Thread where
  at_ : Point
  air : Air
  path : Array Point
  /-- The distance to the nearest shot. -/
  room : Nat
  deriving Inhabited

/-- Search for a way through any pattern, also with volleys to the hero. The search keeps up to `width` heroes at different places and tries 16 directions with the whole and with the half speed for `beat` ticks. `none` proves nothing. -/
def weave (p : Pattern) (start : Point) (beat : Nat := 4) (width : Nat := 40) : Option (Array Point) := Id.run do
  let s := p.stage
  let beat := max 1 beat
  let mut now : Array Thread := #[{at_ := start, air := {dice := p.dice}, path := #[], room := 0}]
  for k in [0:(p.ticks+beat-1)/beat] do
    let mut next : Array Thread := #[]
    for x in now do
      for m in [0:33] do
        let v := if m = 0 then (0,0) else heading (225*((m-1)%16 : Nat)) (if m ≤ 16 then p.speed else p.speed/2)
        let mut q := x
        let mut ok := true
        for j in [0:beat] do
          let (a,b) := (q.at_.1+v.1,q.at_.2+v.2)
          if !s.free a b p.radius then
            ok := false
            break
          let (air,hurts) := p.tick s (k*beat+j+1) (a,b) q.air
          if hurts.any (·.meets a b p.radius) then
            ok := false
            break
          q := {q with at_ := (a,b), air, path := q.path.push (a,b)}
        if ok then
          let room := q.air.balls.foldl (fun n b => min n (length (b.x+b.vx*4-q.at_.1) (b.y+b.vy*4-q.at_.2))) 100000
          next := next.push {q with room}
    -- One hero for each small square, the one with the most room first.
    let cell := max 1 (p.speed*beat/2)
    let mut kept : Array Thread := #[]
    for x in next.qsort (fun a b => b.room < a.room) do
      if width ≤ kept.size then break
      if !kept.any fun y => y.at_.1/(cell : Int) = x.at_.1/(cell : Int) && y.at_.2/(cell : Int) = x.at_.2/(cell : Int) then kept := kept.push x
    now := kept
    if now.isEmpty then return none
  return now[0]?.bind fun x => if p.survives x.path then some x.path else none

end Pattern
end Gamelib.Horde
