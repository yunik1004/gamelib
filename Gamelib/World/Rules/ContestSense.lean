import Gamelib.World.Rules.ContestPlan

/-! What the computer players of a contest see, remember and tell each other. `ContestMind` decides with it.

* `looks` keeps for each player when and where it has last seen each other one, and `believed` joins this for the players who talk. A place that is too old is unknown.
* `markers` gives each enemy a marker, `chosen` picks the set play of a side, and `study` learns to which side an enemy plays and with which verb.
* `riding` changes to the frame of the ground that carries the players, so that a moving deck is like land.

Limits: partners tell at once and without errors. Nobody hears an enemy. -/

namespace Gamelib.World.Rules.Contest
open Blockout (Vec)

/-- What the players of one coach remember: the forecast of each ball with the time of the look, when each player has last seen each other one and where (one row for each player in `ids`), the
places of the start, where each one wants to stand, whom each one marks, the play of each side with its key and its start, the sides to which enemies play, the verbs of their last throws, and the last
player of each side at the ball. `roll` holds for each own ball how far it goes as a part of the forecast, with the start and the forecast of the stroke that runs. -/
structure Notes where
  ways : List (Id × Float × Array Ball) := []
  balls : List (Id × Float × Vec) := []
  ids : Array Id := #[]
  seen : Array (Float × Vec × Vec) := #[]
  homes : List (Id × Pin) := []
  spots : List (Id × Vec) := []
  marks : List (Id × Id) := []
  plays : List (String × String × Nat × Float) := []
  habits : List (Id × Float) := []
  throws : List (Id × List String) := []
  last : List (String × Id) := []
  roll : List (Id × Float × Option (Vec × Float)) := []
  deriving Inhabited

/-- Somebody as a player knows them: the place and the velocity may be old. -/
structure Man where
  i : Id
  side : String
  at_ : Vec
  vel : Vec
  keeper : Bool
  leg : Option Nat
  deriving Inhabited

/-- The world as somebody sees it who rides on ground with the velocity `u`. -/
def riding (w : World) (u : Vec) : World := if u.length < 1e-6 then w else
  {w with things := w.things.map fun t => {t with velocity := t.velocity - u,support := t.support.map fun s => {s with velocity := s.velocity - u}}
          areas := w.areas.map fun a => if 0 < a.density then {a with flow := a.flow - u} else a}

/-- Look around: each player looks at all others after each reaction time, but not all in the same tick. -/
def looks (w : World) (c : Coach) (men : Array (Id × Thing)) (ball : Option Vec) (u : Vec) (notes : Notes) : Notes := Id.run do
  let n := men.size
  let ids := men.map (·.1)
  let mut seen := notes.seen
  if ids != notes.ids then
    seen := Array.ofFn fun (k : Fin (n*n)) => match notes.ids.idxOf? ids[k/n]!,notes.ids.idxOf? ids[k%n]! with
      | some a,some b => notes.seen[a*notes.ids.size + b]!
      | _,_ => (-1e9,{},{})
  let every := max 1 (w.ticks c.react)
  let half := (Angle.radians (min 180 (c.view/2))).cos
  for h : a in [0:n] do
    let (i,t) := men[a]
    let first := seen[a*n + a]!.1 < -1e8
    if !first && (w.steps + a) % every != 0 then continue
    let eye := t.at_ + ⟨0,0,0.5⟩
    let front := match ball with | some b => (b - t.at_).flat.unitOr t.frame.ex | none => t.frame.ex
    for hb : b in [0:n] do
      let (j,o) := men[b]
      let way := o.at_ - eye
      let far := way.length
      -- Before the start all players have looked around.
      let sees := i == j || first || far < 1.5 || (far ≤ c.sight && half ≤ front.dot way.flat.unit &&
        (w.ray eye way.unit (max 0 (far - 0.5)) fun k => k == i || k == j || (w.thing? k).any fun x => 0 < x.legs || 0 < x.base "ball" || 0 < x.base "sheer").isNone)
      if sees then seen := seen.set! (a*n + b) (w.time,o.at_ - u.scale w.time,o.velocity)
  return {notes with ids,seen}

/-- The places of all others as the players in the rows `rows` know them together. -/
def believed (w : World) (c : Coach) (men : Array (Id × Thing)) (u : Vec) (notes : Notes) (rows : List Nat) : Array Man :=
  let n := men.size
  men.zipIdx.filterMap fun ((j,o),b) =>
    let man (at_ vel : Vec) : Man := {i := j,side := o.side,at_,vel,keeper := 0 < o.base "keeper",leg := (o.fact? "leg").bind (·.toNat?)}
    if c.knows then some (man o.at_ o.velocity) else
    let (t,p,vel) := rows.foldl (init := ((-1e9,{},{}) : Float × Vec × Vec)) fun m a => let x := notes.seen[a*n + b]!; if m.1 < x.1 then x else m
    let old := w.time - t
    if c.memory < old then none else some (man (p + u.scale w.time + vel.scale (min old 0.4)) vel)

/-- Give each enemy one marker: the most dangerous enemy gets the nearest free player. -/
def markers (own : Vec) (team : Array (Id × Thing)) (foes : Array Man) : List (Id × Id) := Id.run do
  let mut free := team
  let mut out := []
  for m in foes.qsort fun a b => (a.at_ - own).flat.length < (b.at_ - own).flat.length do
    let some best := (free.foldl (init := none) fun (b : Option (Id × Float)) (i,t) => let d := (t.at_ - m.at_).flat.length; if b.all (d < ·.2) then some (i,d) else b) | break
    out := (best.1,m.i) :: out
    free := free.filter (·.1 != best.1)
  return out

/-- Learn from the strokes of others: the side to which they go, and the verb. -/
def study (w : World) (learn : Float) (notes : Notes) : Notes := w.events.foldl (init := notes) fun n e =>
  if e.kind != "played" && e.kind != "caught" then n else match e.who with
  | none => n
  | some i =>
    let side := ((w.thing? i).map (·.side)).getD ""
    let n := {n with last := (side,i) :: n.last.filter (·.1 != side)}
    if learn ≤ 0 || e.kind != "played" then n else
    let v := ((e.whom.bind w.thing?).map (·.velocity.flat.unit)).getD {}
    -- Left and right as the enemy who waits for the ball sees the field: along the line between both.
    let foe := w.things.foldl (init := (none : Option Vec)) fun m t => if t.gone || t.legs ≤ 0 || t.side == side || t.side == "" then m else
      if m.all fun p => (t.at_ - e.at_).length < (p - e.at_).length then some t.at_ else m
    let way := ((foe.getD e.at_) - e.at_).flat.unit
    let lean := within (-1) 1 (-5*(Vec.up.cross way).dot v)
    let old := ((n.habits.find? (·.1 == i)).map (·.2)).getD 0
    let said := ((n.throws.find? (·.1 == i)).map (·.2)).getD []
    {n with habits := (i,0.8*old + 0.2*lean) :: n.habits.filter (·.1 != i),throws := (i,(e.what :: said).take 8) :: n.throws.filter (·.1 != i)}

/-- Learn from the own strokes, as in golf: compare the whole way of a ball with its forecast, when it rests. So a player gets to know soft and hard ground. -/
def practise (w : World) (notes : Notes) : Notes := (balls w).foldl (init := notes) fun n b => match w.thing? b with
  | none => n
  | some t =>
    let (gain,now) := ((n.roll.find? (·.1 == b)).map (·.2)).getD (1,none)
    let put (x : Float × Option (Vec × Float)) : Notes := {n with roll := (b,x) :: n.roll.filter (·.1 != b)}
    if (w.events.any fun e => e.kind == "played" && e.whom == some b) && 1 < t.velocity.z then
      let l := forecast w t (.of t) 20 (2*w.tick)
      put (gain,some (t.at_,((l.back?.getD (.of t)).at_ - t.at_).flat.length))
    else match now with
      | some (from_,far) => if t.support.isNone || 0.1 < t.velocity.length then n else
          let real := (t.at_ - from_).flat.length
          put (if far < 5 || real < 0.3*far then gain else gain + 0.6*(within 0.5 1.5 (real/far) - gain),none)
      | none => n

/-- The play of each side. A side that gets the ball, and a restart, choose a new one. -/
def chosen (w : World) (tactic : String → Tactic) (sides : List String) (key : String → String) (notes : Notes) : Notes := Id.run do
  let mut out := []
  let mut dice := w.dice "set plays"
  for s in sides do
    let k := key s
    match notes.plays.find? (·.1 == s) with
    | some (x,y,z) => if y == k then out := (x,y,z) :: out; continue
    | none => pure ()
    let fits := (tactic s).plays.zipIdx.filter fun (p,_) => p.on == k.takeWhile (· != '/')
    let all := fits.foldl (fun n (p,_) => n + p.weight) 0
    let (n,d) := dice.roll (max 1 all)
    dice := d
    let (pick,_) := fits.foldl (init := ((1000000 : Nat),n)) fun (b,n) (p,j) => if b < 1000000 then (b,n) else if n < p.weight then (j,0) else (b,n - p.weight)
    out := (s,k,pick,w.time) :: out
  return {notes with plays := out}

end Gamelib.World.Rules.Contest
