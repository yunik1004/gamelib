import Gamelib.Physics.Airframe.Panel

/-! Computer pilots that fly whole flights: start, climb, a route, approach, landing, a second try and a way to another field.

A pilot looks at the panel once per `beat` and then holds the stick still. A slow or rough pilot differs from a good one only by the numbers of `Pilot`. The pilot reads the panel with its faults
and not the state. Three things are taken from the state: the place, as if the pilot could read a map,
the way over the ground while the ground is visible, and the height above the strip near the end of the landing.

Limits: these pilots do not talk, do not read a forecast and do not learn. They follow one plan for each phase. A person has other faults, so a rate of a trial is not the rate of people. -/

namespace Gamelib.Airframe
open Blockout (Vec Frame)

/-- The skill of a pilot. -/
structure Pilot where
  name : String
  /-- Seconds between two looks at the panel. -/
  beat : Float := 0.2
  /-- The strength of the answers of the hand, and the size of its random errors. -/
  hands : Float := 1
  shake : Float := 0.02
  /-- The part of the needed rudder that the feet give. -/
  feet : Float := 1
  /-- The random error of the height at which the pilot begins to flare, in meters. -/
  eye : Float := 0.5
  /-- The approach speed as a multiple of the stall speed. -/
  margin : Float := 1.3
  /-- The pilot turns to the nearest field if less than these minutes of fuel would remain, or if the ice is thicker than this in millimeters. -/
  reserve : Float := 20
  ice : Float := 5
  /-- Bad approaches that the pilot breaks off before the last one. -/
  tries : Nat := 3
  /-- The pilot lowers the nose and stops the rotation after a stall. -/
  recovers : Bool := true
  /-- The pilot looks at the ground ahead and climbs. -/
  looks : Bool := true
  /-- The pilot notices a dead needle of the airspeed and then flies by pitch and engine, with an error of a tenth. -/
  doubts : Bool := true
  /-- The pilot uses the heat in a cloud. -/
  heats : Bool := true
  /-- From 0 to 1: how well the pilot lands in gusts and in cross wind. This pilot adds speed for gusts, lowers the wing into the wind in the flare and stops a fast sinking with the engine. -/
  tact : Float := 0
  deriving Repr, BEq, Inhabited

/-- One flight as an order: from a strip to a strip. `via` holds places with their heights. -/
structure Mission where
  from_ : Nat
  /-- The course of the start and of the landing. -/
  out : Float
  goal : Nat
  into : Float
  via : Array Vec := #[]
  /-- The airspeed of the route in m/s as indicated. -/
  speed : Float := 45
  fuel : Float := 60
  /-- The flight ends after these seconds. -/
  limit : Float := 3600
  deriving Repr, BEq, Inhabited

/-- How a flight ended. -/
inductive Ending where
  | landed (field : Nat)
  /-- The aircraft stopped beside the strip. -/
  | beside
  | lost (why : Loss)
  | late
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What happened in a flight. -/
structure Log where
  ending : Ending := .late
  seconds : Float := 0
  /-- The way over the ground in meters, and the fuel at the end. -/
  way : Float := 0
  fuel : Float := 0
  /-- The sinking speed at the touch and the distance from the middle line there. -/
  touch : Float := 0
  aside : Float := 0
  /-- The strip that was left in front of the aircraft when it stopped. -/
  spare : Float := 0
  ice : Float := 0
  /-- The least height over the ground on the route, more than three kilometers away from both strips. -/
  clear : Float := 1e6
  gees : Float := 1
  /-- Seconds with a stalled wing in the air. -/
  stalled : Float := 0
  broken : Nat := 0
  diverted : Bool := false
  /-- Each sign with the seconds at which it began and ended, in the order of the beginnings. The pilot looks once per second. -/
  signs : List (Sign × Float × Float) := []
  /-- The seconds with each phase: start, climb and route, approach, landing roll. -/
  phases : Array Float := #[0,0,0,0]
  /-- States of the flight, if the caller asks for them. -/
  trace : Array State := #[]
  deriving Repr, Inhabited

namespace Log
/-- The flight ended on a strip, on the goal or on another field. -/
def safe (l : Log) : Bool := l.ending matches .landed _
/-- The flight ended on the goal. -/
def reached (l : Log) (goal : Nat) : Bool := l.ending == .landed goal
end Log

/-- The phases of a flight. -/
private inductive Phase where
  | start | climb | route | final | flare | stop
  deriving BEq, Repr, Inhabited

/-- What a pilot keeps in mind. -/
private structure Mind where
  phase : Phase := .start
  goal : Nat := 0
  into : Float := 0
  points : List Vec := []
  panel : Panel := {}
  /-- The learned error of the pitch, and the learned setting of the engine. -/
  nose : Float := 0
  gas : Float := 0
  drift : Float := 0
  /-- The pull that lifts the nose wheel. -/
  pull : Float := 0
  /-- The path of the last look. Nobody changes a path at once. -/
  path : Float := 0
  /-- The course of a climb after a broken approach. -/
  away : Float := 0
  stick : Stick := {}
  tries : Nat := 0
  flareAt : Float := 6
  diverted : Bool := false
  deriving Inhabited

/-- Numbers of the aircraft that a pilot knows from its book. -/
structure Book where
  clean : Float
  dirty : Float
  start : Float
  peak : Float
  /-- Fuel in kilograms for each second on the route. -/
  burning : Float
  /-- The angle of attack at the speed `v` is `carry/v²+rest`, and flaps add `flapped`. -/
  carry : Float
  rest : Float
  flapped : Float
  /-- `Airframe.handling` at 1.3 times the stall speed. -/
  pitches : Float
  rolls : Float
  deriving Repr, Inhabited
/-- The book of an aircraft for one mission. -/
def Flight.book (f : Flight) (m : Mission) : Book :=
  let whole := f.craft.massWith m.fuel f.load
  let mass := whole.mass
  let (pitches,rolls) := f.craft.handling whole (1.3*f.craft.stallSpeed mass)
  {pitches,rolls,clean := f.craft.stallSpeed mass,dirty := f.craft.stallSpeed mass seaDensity 1
   start := f.craft.stallSpeed mass seaDensity 0.4,peak := f.craft.peak,burning := 1.15*f.craft.burning mass m.speed
   carry := (f.craft.attackFor mass 10-f.craft.attackFor mass 20)*400/3,rest := f.craft.attackFor mass 1e6,flapped := f.craft.attackFor mass 1e6 1-f.craft.attackFor mass 1e6}

/-- The points of the approach: the start of the last straight part and, if the aircraft comes from ahead or from the side, a point beside it. -/
def Land.gate (l : Land) (goal : Nat) (into : Float) (p : Vec) : List Vec :=
  let f := l.fields[goal]!
  let d := course into
  let side : Vec := ⟨d.y,-d.x,0⟩
  let gate := f.at_-d.scale (f.length/2+3300)+⟨0,0,200⟩
  let r := p-gate
  let behind := -(r.dot d)
  if r.flat.length*0.75 < behind then [gate] else
  let s := if r.dot side < 0 then -1 else 1
  let early := gate-d.scale 900
  if behind < -1500 then [gate+side.scale (1900*s)+d.scale 1500+⟨0,0,80⟩,early+side.scale (1500*s)+⟨0,0,40⟩,gate] else [early+side.scale (1500*s)+⟨0,0,60⟩,gate]

/-- The heights of the ground on a straight way, every 200 meters. -/
def Land.profile (l : Land) (a b : Vec) : Array (Float × Float) :=
  let far := (b-a).flat.length
  let d := (b-a).flat.unitOr {}
  (Array.range ((far/200).toUInt64.toNat+1)).map fun k => let s := 200*k.real; let p := a+d.scale s; (s,l.height p.x p.y)

/-- A route over the hills on the straight way, `spare` meters above the highest ground. The first place lies in front of the first high ground, so a pilot who is still too low climbs there in
circles. -/
def Land.over (l : Land) (a b : Vec) (spare : Float := 350) : Array Vec :=
  let far := (b-a).flat.length
  let d := (b-a).flat.unitOr {}
  let ground := l.profile a b
  let (s,top) := ground.foldl (init := (far/2,max a.z b.z)) fun best x => if best.2 < x.2 then x else best
  let first := match ground.find? fun x => a.z+250 < x.2 with | some x => min s x.1 | none => s
  let h := top+spare
  let at_ (s : Float) : Vec := let p := a+d.scale s; ⟨p.x,p.y,h⟩
  #[at_ (max 2500 (first-2500)),at_ (min (far-1500) (max 2500 (s+2500)))]

/-- The course of a strip with the wind from the front. -/
def Land.upwind (l : Land) (w : Weather) (k : Nat) : Float :=
  let f := l.fields[k]!
  if 0 ≤ (w.across f.heading f.at_.z).2 then f.heading else if f.heading < 180 then f.heading+180 else f.heading-180

variable (f : Flight)

/-- The nearest field, with the wind and the way over the ground in mind. -/
private def nearest (p : Vec) (but : Option Nat := none) : Nat :=
  let w := f.weather.wind p.z
  ((f.land.fields.toList.zipIdx).foldl (init := (0,1e12)) fun best (x,i) =>
    let d := (x.at_-p).flat
    let time := d.length/max 10 (45+d.unit.dot w)
    if time < best.2 && but != some i then (i,time) else best).1

/-- Fly one mission. `every` keeps the state each time this number of seconds has gone by. -/
def Pilot.fly (p : Pilot) (f : Flight) (m : Mission) (seed : Nat := 1) (help : Assist := {}) (gauges : Gauges := {}) (every : Float := 0) : Log := Id.run do
  let book := f.book m
  let tick := f.rules.tick
  let inner := max 1 (p.beat/tick).round.toUInt64.toNat
  let beat := inner.real*tick
  let some home := f.land.fields[m.from_]? | return {}
  let some _ := f.land.fields[m.goal]? | return {}
  let mut s := f.parked home m.out (-home.length/2+10) m.fuel seed
  let mut dice := Lab.scramble (seed.toUInt64+77)
  let (e,_,_,_,d) := noise dice
  dice := d
  let mut k : Mind := {goal := m.goal,into := m.into,points := m.via.toList,panel := gauges.read f s,flareAt := 0.12*book.dirty*1.3+2+p.eye*e}
  let mut log : Log := {}
  let mut looked := 0
  for step_ in [0:(m.limit/beat).toUInt64.toNat] do
    if s.loss.isSome then break
    let now := f.seconds s
    let (n1,n2,n3,n4,d) := noise dice
    dice := d
    let q := gauges.read f s k.panel beat
    let q := if p.doubts && s.held.isSome then {q with speed := s.even*(1+0.1*n4)} else q
    let place := s.frame.at_
    let v := max 10 q.speed
    let field := f.land.fields[k.goal]!
    let dir := course k.into
    -- The way over the ground differs from the nose by the drift. In a cloud the pilot keeps the last known drift.
    if q.sees then k := {k with drift := turnTo q.course s.track}
    let (along,aside) := let r := place-field.at_; (r.x*dir.x+r.y*dir.y,r.x*dir.y-r.y*dir.x)
    let toStrip := -field.length/2-along
    let gusts := 1.5*p.tact*f.weather.low*s.slow.wind.length
    let over := place.z-field.at_.z
    -- Plans change once per second.
    if looked ≤ now then
      looked := now+1
      let far := (place-home.at_).flat.length
      if 3000 < far && 3000 < (place-field.at_).flat.length then log := {log with clear := min log.clear s.over}
      for x in signs f s book.peak (book.burning*600) do
        let on (y : Sign) (b : Float) : Bool := y == x && now < b+2.5
        log := {log with signs := if log.signs.any fun (y,_,b) => on y b then log.signs.map fun (y,a,b) => if on y b then (y,a,now) else (y,a,b) else (x,now,now) :: log.signs}
      if k.phase == .route && !k.diverted then
        let left := ((k.points ++ [field.at_]).foldl (init := (0,place)) fun (d,a) b => (d+(b-a).flat.length,b)).1
        let speed := max 15 s.velocity.flat.length
        let short := s.fuel < book.burning*(left/speed+60*p.reserve)
        if short || p.ice < s.ice || (s.dead.isSome && f.craft.motors.size == 1) then
          let g := nearest f place
          k := {k with diverted := true}
          if g != m.goal then
            let into := f.land.upwind f.weather g
            k := {k with goal := g,into,points := (f.land.over place f.land.fields[g]!.at_ 250).toList}
            log := {log with diverted := true}
      if k.phase == .climb && 60 < s.over then k := {k with phase := .route}
      if k.phase == .route then
        -- Leave a point behind when it is near or no longer in front. A point that is still too high stays, so the pilot climbs in circles around it.
        match k.points with
        | x :: rest =>
          let r := (x-place).flat
          if (r.length < 500 || (r.length < 1500 && r.dot s.velocity.flat < 0)) && x.z-150 < q.height then k := {k with points := rest}
        | [] => k := {k with points := f.land.gate k.goal k.into place,phase := .final}
      if k.phase == .final then
        match k.points with
        | x :: rest =>
          let r := (x-place).flat
          -- A pilot who is still too high sinks in circles.
          if (r.length < 450 || (r.length < 1200 && r.dot s.velocity.flat < 0)) && q.height < x.z+(if rest.isEmpty then 90 else 250) then k := {k with points := rest}
        | [] =>
          -- Without a beam nobody lands in a cloud.
          let hidden := over < 60 && 15 < over && !q.sees && !field.beam
          let bad := hidden || (over < 45 && 15 < over && (field.width*0.9 < aside.abs || 1.2*p.margin*book.dirty+f.weather.rough+gusts < q.speed || 25 < q.bank.abs)) || toStrip < -field.length*0.35
          if bad && k.tries < p.tries && (!hidden || k.diverted) then
            k := {k with phase := .climb,away := k.into,tries := k.tries+1,points := [],stick := {k.stick with throttle := 1}}
            log := {log with broken := log.broken+1}
          else if hidden && !k.diverted then
            let g := nearest f place (some k.goal)
            k := {k with phase := .climb,diverted := true,goal := g,into := f.land.upwind f.weather g,points := (f.land.over place f.land.fields[g]!.at_ 250).toList,away := k.into}
            log := {log with diverted := true}
    -- The wishes of the phase: the course over the ground, the path up or down in degrees and the speed.
    let mut wish := k.into
    let mut path : Float := 0
    let mut speed := m.speed
    let mut flaps : Float := 0
    let mut wheels := true
    let mut brake : Float := 0
    let mut most : Float := 28
    let aim (x : Vec) (steep : Float) : Float :=
      let far := (x-place).flat.length
      let up := x.z-q.height
      -- Climb at once and sink late.
      if 0 < up then min 12 (up*0.06) else if -up < far*(steep*rad).tan-150 then 0 else max (-1.7*steep) (up/max 300 far/rad)
    match k.phase with
    | .start =>
      wish := m.out
      speed := 1.3*book.start
      flaps := 0.4
      if 1.1*book.start < q.speed && 4 < s.over then k := {k with phase := .climb}
    | .climb =>
      wish := if k.tries == 0 && !k.diverted then m.out else k.away
      path := 12
      flaps := if q.speed < 1.4*book.start then 0.4 else 0
      wheels := s.over < 20
      speed := 1.4*book.clean
      most := 10
    | .route =>
      wheels := false
      if let x :: _ := k.points then
        wish := courseOf (x-place)
        path := aim x 4
    | .final =>
      match k.points with
      | x :: rest =>
        wish := courseOf (x-place)
        path := aim x 5
        speed := if rest.isEmpty then 1.55*book.dirty else 1.7*book.dirty
        flaps := if q.speed < 1.5*book.clean then 0.4 else 0
      | [] =>
        let mid := aside+turnTo k.into (q.course+k.drift)*rad*v*2
        wish := k.into-clamp (-35) 35 (mid.atan2 350/rad*1.3)
        let line := 3.6
        path := (-line-clamp (-3) 4 ((over-1-max 0 (toStrip+0.13*field.length)*(line*rad).tan)*0.15))*clamp 0.4 1.5 (s.velocity.flat.length/max 10 s.speed)
        speed := p.margin*book.dirty+0.5*f.weather.rough+gusts
        flaps := if q.speed < 1.6*book.clean then 1 else 0.4
        most := 20
        if over < k.flareAt then k := {k with phase := .flare}
    | .flare =>
      flaps := 1
      path := -(0.35+0.13*max 0 (s.over-1))/v/rad
      speed := 0
      if s.rolls && s.velocity.z.abs < 0.7 then
        k := {k with phase := .stop}
        log := {log with aside := aside.abs}
    | .stop =>
      flaps := 0
      speed := 0
      brake := if q.speed < book.dirty*1.25 then 0.7 else 0.2
    -- Look at the ground ahead.
    if p.looks && q.sees && k.phase == .route && !s.rolls then
      let u := s.velocity.flat
      for t in [15,35] do
        let x := place+u.scale t
        if q.height < f.land.height x.x x.y+150 then path := max path 12
    let air := !s.rolls
    -- The path needs speed. Without speed the nose goes down.
    let least := (if k.phase == .start || k.phase == .climb then 1.12*book.start else if flaps == 1 then 1.12*book.dirty else 1.25*book.clean)/(max 0.6 (q.bank*rad).cos).sqrt
    if air && 0 < speed then path := max path (min 0 ((q.speed-1.15*speed)*1.6-6))
    if air && k.phase != .flare then path := min path ((q.speed-least)*1.6)
    if k.phase == .start then path := 8
    -- Near the ground the pilot does not sink again to win speed.
    if (k.phase == .start || k.phase == .climb) && s.over < 20 then path := max 1.5 path
    path := clamp (k.path-6*beat) (k.path+(if k.phase == .flare then 15 else 6)*beat) path
    -- The nose stands above the path by the angle of attack. The needle of the climb corrects the rest slowly.
    let truly := max 10 s.speed
    let slope := (clamp (-1) 1 ((if k.phase == .final || k.phase == .flare then s.velocity.z else q.climb)/truly)).asin/rad
    let bias := if s.rolls || k.phase == .start || k.phase == .climb then 0 else clamp (-6) 6 (k.nose+(if k.phase == .flare then 0.5 else 0.15)*(path-slope)*beat)
    let lean := max 0.6 (q.bank*rad).cos
    let nose := match k.phase with
      | .start => if 0.93*book.start < q.speed then min (if s.rolls then 8 else 11) (book.carry/(v*v)+book.rest+0.4*book.flapped+clamp 1 6 (1.3*(q.speed-book.start))) else -1.5
      | .stop => 0
      | _ => clamp (-18) 20 (path+bias+min (book.peak-2) (book.carry/(v*v*lean)+book.rest+book.flapped*s.flaps))
    -- The engine keeps the speed.
    let slow := speed-q.speed
    let gas := clamp 0 1 (k.gas+0.05*slow*beat)
    let throttle := match k.phase with
      | .start | .climb => 1
      | .stop => 0
      | .flare => if s.rolls then 0 else p.tact*clamp 0 0.6 (0.6*(-s.velocity.z-0.6-0.3*max 0 (s.over-1)))
      | _ => if 5 < path then 1 else clamp 0 1 (gas+0.08*slow+0.06*path)
    -- The hand.
    let soft := clamp 0.25 2 ((1.3*book.clean/v)*(1.3*book.clean/v))
    let bend := turnTo (q.course+k.drift) wish
    let bank := match k.phase with
      | .start | .stop => 0
      | .flare => clamp (-7-8*p.tact) (7+8*p.tact) (-0.25*(1+p.tact)*aside-2.5*(s.velocity.x*dir.y-s.velocity.y*dir.x))
      | _ => if s.over < 40 && k.phase == .climb then clamp (-5) 5 bend else clamp (-most) most (1.1*bend)
    let error := p.shake*(1+2*(if q.sees then 0 else 1))
    -- Without a horizon the pilot feels the turn too late and too weakly.
    let felt := if q.level then 1 else 0.25
    -- Nobody pulls more than about twice the weight on purpose.
    let pull := 1.2*gravity/truly
    let roll := p.hands*soft.sqrt/book.rolls*((bank-q.bank)*rad*1.3-0.35*s.spin.x)*felt+error*n1*3
    let pitch := p.hands*soft/book.pitches*(2*clamp (-pull) pull ((nose-q.pitch)*rad*2)+2*s.spin.y)*felt+error*n2*2
    -- The wheels hold the nose down until the hand pulls firmly.
    let lift := if k.phase == .start && s.rolls && 0 < nose then clamp 0 0.8 (k.pull+5*beat*(clamp (-0.08) 0.08 ((nose-q.pitch)*rad)+s.spin.y)) else max 0 (k.pull-beat)
    let pitch := if k.phase == .start && s.rolls then lift+(min 5 (0.8/beat)-2)*p.hands*soft/book.pitches*s.spin.y+(if nose < 0 then pitch else 0) else pitch+(if k.phase == .start then lift else 0)
    let trim := if k.phase == .start then 0 else clamp (-0.9) 0.9 (k.stick.trim+0.05*(nose-q.pitch)*beat*soft)
    -- A light pull answers each fast sinking just above the ground.
    let pitch := if k.phase == .flare && !s.rolls && 0 < p.tact then max pitch (p.tact*min 0.7 (0.45*(-s.velocity.z-0.45-0.3*max 0 (s.over-1))+1.5*s.spin.y)) else pitch
    -- The feet keep the ball in the middle, or the nose on the strip.
    let straight := turnTo q.course (match k.phase with | .start => m.out-clamp (-12) 12 (let r := place-home.at_; let d := course m.out; 1.5*(r.x*d.y-r.y*d.x)) | _ => k.into-clamp (-8) 8 aside)
    let yaw := match k.phase with
      | .start | .stop => p.feet*(0.12*straight+1.4*s.spin.z)
      | .flare => p.feet*soft*(0.07*turnTo q.course k.into+1.1*s.spin.z)
      | _ => p.feet*soft*(-0.05*q.ball+0.9*(s.spin.z+gravity*(q.bank*rad).sin/v))
    let mut stick : Stick := {roll,pitch,yaw := yaw+error*n3*2,trim,throttle,flaps,brake,gear := wheels,heat := p.heats && !q.sees}
    -- After a stall the nose must go down first.
    if air && 0.5 < max s.left s.right && 8 < s.over then
      if p.recovers then stick := {stick with roll := 0,pitch := -0.7,trim := min 0 trim,yaw := clamp (-1) 1 (1.5*s.spin.z),throttle := if q.pitch < -20 then 0 else 1}
    stick := {stick with roll := clamp (-1) 1 stick.roll,pitch := clamp (-1) 1 stick.pitch,yaw := clamp (-1) 1 stick.yaw}
    k := {k with path,pull := lift,nose := bias,gas,stick,panel := q}
    if every > 0 && step_ % (max 1 (every/beat).toUInt64.toNat) == 0 then log := {log with trace := log.trace.push s}
    let mut last := stick
    for _ in [0:inner] do
      last := help.apply f s last stick
      s := f.step last s
    if help.trim then k := {k with stick := {stick with trim := last.trim}}
    log := {log with
      way := log.way+s.velocity.flat.length*beat,ice := max log.ice s.ice,gees := if s.rolls then log.gees else max log.gees s.gees
      stalled := log.stalled+(if air && 0.5 < max s.left s.right then beat else 0)
      phases := log.phases.modify (match k.phase with | .start => 0 | .climb | .route => 1 | .final | .flare => 2 | .stop => 3) (·+beat)}
    if k.phase == .stop && s.velocity.length < 2 then
      let on := f.land.fields.findIdx? (·.holds s.frame.at_)
      log := {log with ending := match on with | some i => .landed i | none => .beside,spare := field.length/2-along}
      break
  if let some x := s.loss then log := {log with ending := .lost x}
  return {log with seconds := f.seconds s,fuel := s.fuel,touch := s.touch,signs := log.signs.reverse}

end Gamelib.Airframe
