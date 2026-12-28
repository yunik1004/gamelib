import Gamelib.Simulation.Masquerade.Talk

/-! A reduced form of a real-time game with a crew and hidden killers. The crew walks through rooms on a graph, one step per tick, and works. A killer waits for its cooldown and strikes a seat in the same
room. A player sees who is in its room and nothing else. A body ends the walk, and the players meet.

This is a model of who saw whom. It has no walls, no light, no speed, no sound and no hands on a control. After each tick, each player remembers where it last saw each other seat. When a body is found, the
player turns this memory into notes: a strike that it saw, a seat near the body, or an alibi. The usual talk then tells the notes. -/

namespace Gamelib.Masquerade
open Lab

/-- The rules of one walk. -/
structure CrewRule where
  /-- The neighbors of each room. -/
  rooms : Array (List Nat)
  /-- More ways for killers only. -/
  secret : Array (List Nat) := #[]
  /-- The room where each walk begins. -/
  meet : Nat := 0
  /-- Rooms with work, and the ticks for one task. -/
  sites : List Nat
  labor : Nat := 4
  /-- Ticks after a strike and at the start of each walk. -/
  cool : Nat
  /-- The walk ends after this number of ticks also without a body. -/
  ticks : Nat := 60
  /-- Seconds for one tick. -/
  pace : Nat := 3
  /-- A killer strikes although others watch, in percent of the chances to strike. -/
  rash : Nat := 5
  /-- Seats that left still work. -/
  ghosts : Bool := true
  reveal : Reveal := .nothing

/-- The first room on a shortest way. `limit` rooms are the longest way that counts. -/
def CrewRule.toward (r : CrewRule) (from_ to : Nat) : Nat :=
  if from_ = to then from_ else Id.run do
  let mut seen := Array.replicate r.rooms.size false
  let mut front := [to]
  for _ in [0:r.rooms.size] do
    for x in front do seen := seen.setIfInBounds x true
    if let some x := front.find? fun x => (r.rooms.getD from_ []).contains x then return x
    let old := seen
    front := (front.flatMap fun x => (r.rooms.getD x []).filter fun y => !old.getD y false).eraseDups
  return from_

/-- One walk until a body is found or the time is over. `State.work` holds the open tasks of each seat, and `score` 2 counts finished tasks. -/
def CrewRule.play (r : CrewRule) (b : Book) (s : State) : State := Id.run do
  let n := s.seats
  let killers := b.hunters ||| b.cast.groupOf fun i _ => b.spoils.testBit i && !b.isHonest i
  let kills (i : Nat) := killers.testBit (s.card i)
  let pals := (Array.range n).map fun i => if kills i then (s.view i).pals b else []
  let mut s := s
  let mut place := Array.replicate n r.meet
  let mut goal : Array (Option Nat) := Array.replicate n none
  let mut busy := Array.replicate n 0
  let mut cool := Array.replicate n r.cool
  -- `last[i][j]` is the room and the tick at which the seat `i` last saw the seat `j`.
  let mut last : Array (Array (Nat × Nat)) := Array.replicate n (Array.replicate n (r.meet,0))
  let mut bodies : List (Nat × Nat × Nat) := []
  let mut saw : List (Nat × Nat) := []
  let mut found : Option (Nat × Nat × Nat × Nat) := none
  let mut time := r.ticks
  for t in [1:r.ticks+1] do
    -- Walk and work.
    for i in [0:n] do
      if !s.here i && !r.ghosts then continue
      let at_ := place.getD i 0
      if 0 < busy.getD i 0 then
        busy := busy.modify i (·-1)
        if busy.getD i 0 = 0 then
          goal := goal.setIfInBounds i none
          if !kills i && 0 < s.work.getD i 0 then s := ({s with work := s.work.modify i (·-1)}.gain 2).note (.task i)
        continue
      match goal.getD i none with
      | none =>
        let (k,s') := s.roll r.sites.length
        s := s'
        goal := goal.setIfInBounds i r.sites[k]?
      | some g =>
        if at_ = g then busy := busy.setIfInBounds i r.labor else
        let hidden := if kills i then r.secret.getD at_ [] else []
        place := place.setIfInBounds i (if hidden.contains g then g else r.toward at_ g)
    -- Strike.
    for i in [0:n] do
      if !kills i || !s.here i then continue
      if 0 < cool.getD i 0 then cool := cool.modify i (·-1) else
      let at_ := place.getD i 0
      let near := s.living.filter fun j => j != i && place.getD j 0 == at_
      -- A killer spares only the partners that it knows.
      let prey := near.filter fun j => !(pals.getD i []).contains j
      if prey.isEmpty then continue
      let (rash,dice) := s.dice.chance r.rash
      s := {s with dice}
      if prey.length = 1 || rash then
        let (l,dice) := some_ prey 1 s.dice
        s := {s with dice}
        for j in l do
          s := s.leave j .crew
          bodies := (j,at_,t) :: bodies
          cool := cool.setIfInBounds i r.cool
          saw := (prey.filter (· != j)).map (·,i) ++ saw
          -- Leave the room of the body at once.
          goal := goal.setIfInBounds i (r.sites.find? (· != at_))
          busy := busy.setIfInBounds i 0
    -- See.
    for i in s.living do
      for j in s.living do
        if i != j && place.getD i 0 == place.getD j 0 then last := last.modify i (·.setIfInBounds j (place.getD i 0,t))
    if found.isNone then
      for (body,room,at_) in bodies do
        if at_ < t || !saw.isEmpty then
          if let some i := s.living.find? fun i => place.getD i 0 == room && !kills i then found := some (body,i,room,t)
    if found.isSome then
      time := t
      break
  s := {s with clock := s.clock+time*r.pace}
  -- The public learns of all bodies. A killer does not strike a partner that it knows.
  for (body,_,_) in bodies do s := s.expose b body r.reveal true
  match found with
  | none => return s
  | some (body,finder,room,t) =>
    s := s.note (.found body finder)
    for i in s.living do
      for j in s.living do
        if i == j then continue
        if saw.contains (i,j) then s := s.tell i {fact := .one j killers} else
        let (where_,when_) := (last.getD i #[]).getD j (r.meet,0)
        let (_,met) := (last.getD i #[]).getD body (r.meet,0)
        -- A meeting after the last sight of the victim that lasted until now is an alibi. A seat near the body is suspicious.
        if when_ = t && where_ != room && t ≤ met+r.labor then s := s.tell i {fact := .one j killers false, sure := 700}
        else if t ≤ when_+3 && (where_ = room || (r.rooms.getD room []).contains where_) && where_ != r.meet then s := s.tell i {fact := .one j killers, sure := 450}
    return s

/-- Give each honest seat the same number of tasks. Use it for `Masquerade.prepare`. -/
def CrewRule.tasks (each : Nat) (b : Book) (s : State) : State := {s with work := (Array.range s.seats).map fun i => if b.isHonest (s.card i) then each else 0}

/-- All tasks are finished. -/
def worked (s : State) : Bool := s.work.all (· = 0)

def CrewRule.phase (r : CrewRule) (name : String := "walk") : Phase := {
  name, run := r.play, seconds := fun _ => 0, ghosts := r.ghosts
  faults := fun _ _ =>
    let n := r.rooms.size
    let bad := (r.rooms.toList.flatten ++ r.secret.toList.flatten ++ r.sites ++ [r.meet]).filter (n ≤ ·)
    let far := if bad.isEmpty then r.sites.filter fun g => ((List.range n).foldl (init := r.meet) fun x _ => r.toward x g) != g else []
    (if bad.isEmpty then [] else [.phase name s!"no room {bad.eraseDups}"]) ++ (if far.isEmpty then [] else [.phase name s!"no way to the rooms {far.eraseDups}"]) ++
    (if r.sites.isEmpty then [.phase name "no work"] else []) ++ if r.ticks ≤ r.cool then [.phase name "the cooldown is longer than a walk"] else []}

end Gamelib.Masquerade
