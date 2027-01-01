import Gamelib.Interaction.BodyPlay.Basic

/-! Charts of movements for a body, and a simulated player who plays them tick by tick.

A chart says when a hand must be where. The hands obey speed, push and reach, so a call can fail because the body is too slow, too short or too tired, and not only by chance. The strike decides
with the place, the speed,
the way and the travel of the hand.

**Limits.** An arm is a straight line without an elbow, and two arms can go through each other. The body stands on one place. The head moves the shoulders with it. The player always knows the
chart from the
moment when a call becomes visible, looks at everything and does not learn. A thing in the hand has no weight. -/

namespace Gamelib.BodyPlay
open FlatGround (root)

/-! ## Charts -/

/-- What a call asks for. -/
inductive Act where
  /-- Strike through a thing that flies to the player. `way` is the direction in the plane before the player, in any length. -/
  | strike (way : Int × Int)
  /-- Take a thing with an empty hand and throw it `later` milliseconds after that into a bowl. The bowl is a place in shares of the arm, like the place of the call. -/
  | toss (bowl : Place) (later : Nat)
  /-- Hold a handle with all hands of the call while it moves by `pull`, a part of the arm. -/
  | hold (pull : Place) (long : Nat)
  /-- Keep the head lower by this share of the greatest depth. -/
  | under (share long : Nat)
  /-- Keep the head to the right by this share of the greatest way, or to the left if the number is negative. -/
  | aside (share : Int) (long : Nat)
  deriving Repr, DecidableEq, Inhabited

structure Call where
  at_ : Nat
  hand : Which := .both
  place : Place := {}
  act : Act
  deriving Repr, DecidableEq, Inhabited

def Call.head (c : Call) : Bool := match c.act with | .under .. | .aside .. => true | _ => false
/-- The end of the call. -/
def Call.ends (c : Call) : Nat := c.at_+match c.act with | .strike _ => 0 | .toss _ n | .hold _ n | .under _ n | .aside _ n => n

/-- Calls in the order of their times, and the length of the whole piece. -/
structure Chart where
  name : String
  long : Nat
  calls : Array Call
  deriving Repr, DecidableEq, Inhabited

/-- The rules of a strike, a throw and the light. The piece ends when the light is out. -/
structure Rules where
  /-- The size of a thing and how fast it flies to the player. -/
  radius : Nat := 120
  flight : Nat := 4000
  /-- A call is visible for this time before it arrives. -/
  shows : Nat := 1400
  /-- The time before and after a call in which the strike counts. -/
  window : Nat := 150
  /-- The least speed of the tool at the place of contact. -/
  speed : Nat := 1500
  /-- The least way of the hand itself in this strike, as a share of the arm. The game looks at the way `settle` milliseconds after the contact, because the hand goes on. Zero counts a turn of
  the wrist too. -/
  travel : Nat := 0
  settle : Nat := 80
  /-- The cosine of the greatest angle between the strike and its way. -/
  angle : Int := 600
  /-- How near a hand must be to take or to hold a thing, and the share of the time that counts as held. -/
  grip : Nat := 130
  held : Nat := 700
  /-- The radius of a bowl, and the speed that the game gives to a throw as a share. -/
  bowl : Nat := 350
  boost : Nat := 1300
  life : Nat := 1000
  gain : Nat := 12
  loss : Nat := 60
  /-- What a miss of the head costs, as a share of `loss`. -/
  knock : Nat := 1000
  /-- What a thing to throw costs if the player never takes it or never throws it, as a share of `loss`. A throw beside the bowl costs `loss`. -/
  spill : Nat := 1000
  /-- A thing that is still in the hand so many milliseconds after its throw falls down and is a miss. -/
  keep : Nat := 500
  /-- A call that the headset lost costs no light. -/
  mercy : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- How a call ended. `lost` is a miss while the headset did not see the hand. -/
inductive Mark where | open_ | good | weak | askew | tiny | short | missed | lost deriving Repr, DecidableEq, Inhabited

/-- Everything of one play. The game lays the chart out for the body `fit`. If it is not the body of the player, the measure was wrong. -/
structure Setup where
  body : Body
  fit : Body := body
  skill : Skill
  tool : Tool
  rules : Rules := {}
  rig : Rig := {}
  room : Room := {ground := {}}
  toil : Toil := {}
  deriving Repr, DecidableEq, Inhabited

/-- What happened. The arrays for hands begin with the left one. -/
structure Run where
  marks : Array Mark
  light : Nat
  /-- The time in the chart at which the light went out. -/
  out : Option Nat := none
  /-- The real time, with the time in which the game waited. -/
  time : Nat := 0
  tired : Array Nat := #[0,0]
  /-- The most points of an arm at any moment. -/
  peak : Array Nat := #[0,0]
  /-- The longest time with the hand above the shoulder. -/
  raised : Array Nat := #[0,0]
  /-- The way of each hand. -/
  path : Array Nat := #[0,0]
  /-- How many times a hand or a tool met a wall or a guest. A new touch counts after one second without a touch. -/
  bumps : Nat := 0
  /-- For each strike that touched its thing, the time from the call to the touch as the game saw it. A calibrated player has a mean near zero. -/
  errors : Array Int := #[]
  /-- The farthest place of the feet from their mark. -/
  strays : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Run.won (r : Run) : Bool := r.out.isNone
def Run.good (r : Run) : Nat := r.marks.count .good
/-- Good calls of 1000. -/
def Run.share (r : Run) : Nat := 1000*r.good/max 1 r.marks.size

/-! ## The state of a play -/

private structure Arm where
  at_ : Vec3 := ⟨0,0,0⟩
  vel : Vec3 := ⟨0,0,0⟩
  bend : Vec3 := ⟨0,0,0⟩
  turn : Vec3 := ⟨0,0,0⟩
  /-- The place in the list of the calls of this hand, and whether the player has seen the call. -/
  next : Nat := 0
  ready : Bool := false
  err : Vec3 := ⟨0,0,0⟩
  late : Int := 0
  shake : Int := 0
  way : Vec3 := ⟨0,0,0⟩
  stage : Nat := 0
  /-- Millipoints. -/
  toil : Nat := 0
  peak : Nat := 0
  up : Nat := 0
  most : Nat := 0
  path : Nat := 0
  run : Nat := 0
  /-- The longest run since the contact. -/
  farthest : Nat := 0
  gone : Nat := 0
  touch : Option Int := none
  /-- A strike that the game still reads: the call, the time of its end, the verdict so far. -/
  struck : Option (Nat × Nat × Mark) := none
  deriving Inhabited

/-- The slowest throw from `a` that falls into the bowl at `b`. It compares 14 times of flight, from 300 to 1080 milliseconds. -/
def launch (a b : Vec3) : Vec3 := Id.run do
  let d := b-a
  let mut best : Vec3 := ⟨0,0,0⟩
  let mut least := 0
  for k in [0:14] do
    let t : Int := 300+60*k
    let v : Vec3 := ⟨d.x*1000/t,d.y*1000/t+4905*t/1000,d.z*1000/t⟩
    let n := size v
    if least = 0 || n < least then
      best := v
      least := n
  return best
/-- How far from the middle of the bowl at `b` a thing falls that starts at `a` with the speed `v`. Nothing means that it never comes down to the bowl. -/
def lands (a v b : Vec3) : Option Nat :=
  let (h,u) := ((a.y-b.y).toInt64.toFloat,v.y.toInt64.toFloat)
  let k := u*u+2*9810*h
  if k < 0 then none else
  let t := ((u+k.sqrt)/9810*1000).toInt64.toInt
  let p : Vec3 := ⟨a.x+v.x*t/1000,0,a.z+v.z*t/1000⟩
  some (size ⟨p.x-b.x,0,p.z-b.z⟩)

private def judge (r : Rules) (vel way : Vec3) : Mark := if size vel < r.speed then .weak else if !along vel way r.angle then .askew else .good

/-- The light after one call with this result. -/
def Rules.burn (r : Rules) (light : Nat) (c : Call) (m : Mark) : Nat :=
  let price := if c.head then r.knock else if m == .missed && c.act matches .toss .. then r.spill else 1000
  if m == .good then min r.life (light+r.gain) else if m == .lost && r.mercy then light else light-r.loss*price/1000
/-- Whether the light lasts to the end with these results. The light changes no movement. So one play with `loss := 0` tells for each other `life`, `gain`, `loss`, `knock` and `spill` whether
`play` wins with the same dice, as long as no call stays open. -/
def Rules.lasts (r : Rules) (c : Chart) (marks : Array Mark) : Bool := Id.run do
  let mut light := r.life
  for (x,m) in c.calls.zip marks do
    light := r.burn light x m
    if light = 0 then return false
  return true

/-- Play a chart. `tired` gives the points of both arms at the start. The same dice give the same play. If the game waits for a guest for more than ten minutes, the play stops, and some calls stay
open. -/
def play (s : Setup) (c : Chart) (dice : Lab.Dice) (tired : Array Nat := #[0,0]) : Run := Id.run do
  let (b,k,w,r,rig) := (s.body,s.skill,s.tool,s.rules,s.rig)
  let ms := max 1 rig.tick
  let zero : Vec3 := ⟨0,0,0⟩
  let spots := c.calls.map fun x => s.fit.spot x.place
  let heads := (Array.range c.calls.size).filter fun i => c.calls[i]!.head
  let lists := #[Side.left,.right].map fun h => (Array.range c.calls.size).filter fun i => !c.calls[i]!.head && c.calls[i]!.hand.uses h
  let sides := #[Side.left,.right]
  let rests := sides.map fun h => let j := b.joint h; (⟨j.x,j.y-b.arm*8/10,b.arm*3/10⟩ : Vec3)
  let mut dice := dice
  let mut marks := Array.replicate c.calls.size Mark.open_
  let mut kept := Array.replicate c.calls.size 0
  let mut arms : Array Arm := (Array.range 2).map fun h => {at_ := rests[h]!,toil := 1000*(tired.getD h 0)}
  let mut head := zero
  let mut nod := zero
  let mut dodge := 0
  let mut blur : Int := 0
  let mut feet := zero
  let mut back := false
  let mut light := r.life
  let mut done := 0
  let mut now := 0
  let mut real := 0
  let mut bumps := 0
  let mut touched : Option Nat := none
  let mut strays := 0
  let mut errors : Array Int := #[]
  let mut out : Option Nat := none
  let speed := b.speed*k.vigor/1000
  -- A wide tool touches sooner. The player draws back farther in the same ratio, so the hand is as fast at the touch.
  let draw := b.arm*k.stroke/1000*(r.radius+w.radius)/(r.radius+20)
  let acts := k.style = .plays || k.style = .keeps
  for _ in [0:(c.long+600000)/ms+1] do
    if c.long ≤ now || out.isSome then break
    real := real+ms
    -- The game waits as long as somebody stands near the player.
    if s.room.watch != 0 && s.room.guests.any (fun g => g.from_ ≤ real && real ≤ g.to && FlatGround.Point.far g.at_ s.room.spot < s.room.watch+g.radius) then
      arms := arms.map fun a => {a with toil := a.toil-s.toil.rest*ms}
      continue
    now := now+ms
    -- The feet.
    if back then
      feet := feet-capped feet (600*ms/1000)
      if size feet < 20 then back := false
    -- The head.
    let mut wish := zero
    if h : dodge < heads.size then
      let i := heads[dodge]
      let x := c.calls[i]!
      if acts then
        let depth (n : Nat) (fit own : Nat) (more : Int := 0) : Int := max 0 (min (own : Int) ((n*fit/1000 : Nat)+more+70+blur.natAbs/4))
        let (to,need) : Vec3 × Int := match x.act with
          | .under n _ => let d := depth n s.fit.duck b.duck ((b.eye : Int)-s.fit.eye); (⟨0,-d,0⟩,d)
          | .aside n _ => let d := depth n.natAbs s.fit.lean b.lean; (⟨n.sign*d,0,0⟩,d)
          | _ => (zero,0)
        if (x.at_ : Int) ≤ now+needs b.headSpeed b.headPush need.toNat+120+blur then wish := to
      if x.at_ ≤ now then
        let ok := match x.act with
          | .under n _ => (b.eye : Int)+head.y ≤ (s.fit.eye : Int)-(n*s.fit.duck/1000 : Nat)
          | .aside n _ => (n.natAbs*s.fit.lean/1000 : Nat) ≤ n.sign*(feet.x+head.x)
          | _ => true
        if !ok then marks := marks.set! i .missed
        if x.ends ≤ now || !ok then
          if ok then marks := marks.set! i .good
          let (e,d) := bell dice (2*k.beat)
          blur := e
          dice := d
          dodge := dodge+1
    (head,nod) := glide b.headSpeed b.headPush ms head nod wish
    -- The hands.
    for h in [0:2] do
      let side := sides[h]!
      if !b.hands.contains side then continue
      let mut a := arms[h]!
      let list := lists[h]!
      let weak := 1000-min 500 (a.toil/2000)
      let push := b.push*k.vigor/1000*weak/w.heavy
      let shoulder := b.joint side+head+feet
      let mut goal := rests[h]!+feet
      let mut bend := zero
      if k.style = .flails then
        -- Wave through the whole space before the body, up and down and to both sides.
        let turn := now/160
        let x : Int := if (turn/2)%2 = 0 then -1 else 1
        goal := shoulder+⟨side.sign*x*(b.arm : Int)*35/100,(if turn%2 = 0 then 1 else -1)*(b.arm : Int)*45/100,(b.arm : Int)*6/10⟩
      else if k.style = .still then goal := shoulder+⟨0,0,b.arm⟩
      -- Leave the calls that are over.
      if h1 : a.next < list.size then
        let i := list[a.next]
        let x := c.calls[i]!
        let stroke := draw
        let rise := half speed push stroke
        let tail : Int := match x.act with
          | .strike _ => rise
          | .toss .. => 200
          | _ => 0
        let read := max (r.window+r.settle) (if x.act matches .toss .. then r.keep else 0)+ms+(-a.shake).toNat
        if (x.ends : Int)+max (if marks[i]! == .open_ then (read : Int) else 0) (tail+a.late) < (now : Int) then
          a := {a with next := a.next+1,ready := false,stage := 0}
      if h1 : a.next < list.size then
        let i := list[a.next]
        let x := c.calls[i]!
        let spot := spots[i]!
        let stroke := draw
        let deep := match x.act with | .strike _ => w.long*6/10 | _ => 0
        let place := spot-⟨0,0,deep⟩
        let way : Vec3 := match x.act with | .strike (u,v) => sized ⟨u,v,0⟩ 1000 | _ => zero
        let rise := half speed push stroke
        -- A tick moves the hand up to `now`, so a movement of this tick has begun one tick earlier.
        if !a.ready && x.at_+k.wait ≤ now+r.shows then
          let start := place-part way (stroke/2) 1000
          let left : Nat := ((x.at_ : Int)-now-rise).toNat
          let spread := k.spread (far a.at_ start) left
          let (e1,d1) := bell dice spread
          let (e2,d2) := bell d1 spread
          let (e3,d3) := bell d2 spread
          let (e4,d4) := bell d3 k.beat
          let (e5,d4) := bell d4 rig.jitter
          let (slip,d5) := d4.roll 1000
          let (loss,d6) := d5.roll 1000
          dice := d6
          let late := k.offset+e4-(rig.lag*k.adapts/1000 : Nat)
          a := {a with ready := true,stage := 0,err := ⟨e1,e2,e3/2⟩,late,shake := e5,way := if slip < k.slips then ⟨way.y,way.x,0⟩ else way,gone := if loss < rig.drops then rig.gone else 0}
        if a.ready && acts then
          let place := place+a.err
          match x.act with
          | .strike _ =>
            let far_ := part a.way (stroke/2) 1000
            let tip := part a.way (w.long*k.wrist/1000) 1000
            -- The tool touches the thing on the beat, before the hand is in the middle of its way. The wrist turns later than the arm and is straight at the touch.
            let reach := stroke/2-min (stroke/2) (r.radius+w.radius)
            let first := (root (2000000*reach/max 1 push) : Nat)
            let beat := (x.at_ : Int)+a.late
            goal := if beat+ms < now+first then place+far_ else place-far_
            bend := if beat+ms < now+half (13*w.long) (200*w.long) (2*w.long*k.wrist/1000) then tip else zero-tip
          | .hold pull long =>
            let t := min long (now+ms-x.at_)
            goal := place+part (s.fit.spot pull-s.fit.spot {side := 0,up := 0,ahead := 0}) t (max 1 long)
          | .toss bowl later =>
            if a.stage = 0 then goal := place
            else
              let throw := launch place (s.fit.spot bowl)
              let need := size throw*1000/r.boost
              let long := min (b.arm*9/10) (need*need/max 1 push+20)
              let mid := shoulder+⟨0,-(b.arm : Int)/10,(b.arm : Int)*45/100⟩
              let far_ := part (sized throw 1000) (long/2) 1000
              if a.stage = 1 then goal := if k.style = .keeps then mid else if (x.at_+later : Int)+a.late ≤ now+half speed push long then mid+far_ else mid-far_
          | _ => pure ()
      -- Move. The reach of the arm ends the way.
      let old := a
      let (p,v) := glide speed push ms a.at_ a.vel goal
      let q := b.hold side (p-feet) head+feet
      let v := if q == p then v else part (q-a.at_) 1000 ms
      let (curl,turn) := glide (13*w.long) (200*w.long) ms a.bend a.turn bend
      let step := far q a.at_
      let swift := size v
      a := {a with at_ := q,vel := v,bend := curl,turn,path := a.path+step,run := if 300 ≤ swift && 0 ≤ dot v old.vel then a.run+step else 0}
      -- Get tired and rest.
      let d := q-shoulder
      let gain := s.toil.gain b w d swift
      let toil := a.toil+gain*ms-s.toil.rest*ms
      let up := if 0 < d.y then a.up+ms else 0
      a := {a with toil := min 1000000 toil,up,most := max a.most up,peak := max a.peak toil,gone := if a.ready && a.gone != 0 then a.gone else 0}
      -- The game sees the hand.
      let lost := (match list[a.next]? with | some i => a.gone != 0 && c.calls[i]!.at_ ≤ now+a.gone/2 && now ≤ c.calls[i]!.at_+a.gone/2 | none => false) || a.at_.z < head.z-rig.behind
      let mut far_ := a.farthest
      far_ := max far_ a.run
      if let some (i,time,verdict) := a.struck then
        if time ≤ now then
          marks := marks.set! i (if verdict == .good && far_*1000 < r.travel*s.fit.arm then .tiny else verdict)
          a := {a with struck := none}
      a := {a with farthest := if a.struck.isSome then far_ else a.run}
      for m in [a.next:min list.size (a.next+2)] do
        let i := list[m]!
        if marks[i]! != .open_ || a.struck.any (·.1 = i) then continue
        let x := c.calls[i]!
        let t : Int := (now+rig.lag : Nat)+a.shake
        let from_ : Int := (x.at_ : Int)-r.window
        if t < from_ then continue
        match x.act with
        | .strike way =>
          if (x.at_+r.window : Nat) < t then marks := marks.set! i (if lost then .lost else .missed)
          else if !lost && a.struck.isNone then
            let reach (y : Arm) : Vec3 := y.at_+y.bend+⟨0,0,w.long⟩
            let (t0,t1) := (reach old,reach a)
            let n := 1+(far t0 t1+r.flight*ms/1000)/60
            for j in [1:n+1] do
              let mix (p q : Vec3) := p+part (q-p) j n
              let thing := spots[i]!+⟨0,0,(r.flight : Int)*((x.at_ : Int)-(t-ms+ms*j/n))/1000⟩
              if near thing (mix old.at_ a.at_) (mix t0 t1) (r.radius+w.radius) then
                -- The speed counts at the point of contact, and not at the tip.
                let part_ := max 0 (min 1000 ((thing.z-a.at_.z)*1000/max 1 (w.long : Int)))
                a := {a with touch := some (t-ms+ms*j/n-x.at_),struck := some (i,now+r.settle,judge r (a.vel+part a.turn part_ 1000) ⟨way.1,way.2,0⟩)}
                break
        | .toss bowl later =>
          if a.stage = 0 then
            if !lost && far a.at_ spots[i]! ≤ r.grip && acts then a := {a with stage := 1}
            else if (x.at_+r.window : Nat) < t then marks := marks.set! i (if lost then .lost else .missed)
          else if k.style = .keeps then
            if x.at_+later+r.keep ≤ now then marks := marks.set! i .missed
          else if (x.at_+later : Int)+a.late ≤ now then
            -- The hand lets go in the middle of the throw, where it is fastest.
            let (e1,d1) := bell dice k.throws
            let (e2,d2) := bell d1 k.throws
            dice := d2
            let v := part a.vel r.boost 1000
            let v : Vec3 := ⟨v.x+v.z*e1/1000,v.y+v.y*e2/1000,v.z+v.z*e2/1000⟩
            a := {a with stage := 2}
            let bowl := s.fit.spot bowl
            marks := marks.set! i (match lands a.at_ v bowl with
              | some n => if n ≤ r.bowl then .good else if v.z*1000 < 850*(launch a.at_ bowl).z then .short else .askew
              | none => .short)
        | .hold pull long =>
          if x.at_ ≤ now then
            let handle := spots[i]!+part (s.fit.spot pull-s.fit.spot {side := 0,up := 0,ahead := 0}) (min long (now-x.at_)) (max 1 long)
            if !lost && far a.at_ handle ≤ r.grip then kept := kept.modify i (·+1)
          if h = 1 || x.hand != .both then
            if x.ends ≤ now then
              let hands := if x.hand = .both then 2 else 1
              marks := marks.set! i (if r.held*(hands*long/ms) ≤ 1000*kept[i]! then .good else if lost then .lost else .missed)
        | _ => pure ()
      if let some e := a.touch then
        errors := errors.push e
        a := {a with touch := none}
      -- The room.
      if !(s.room.clear a.at_ 40 (some real) && s.room.clear (a.at_+a.bend+⟨0,0,w.long⟩) w.radius (some real)) then
        if touched.all (·+1000 < real) then bumps := bumps+1
        touched := some real
      arms := arms.set! h a
    -- Light and feet.
    let mut m := done
    while h : m < marks.size do
      if marks[m] == .open_ then break
      light := r.burn light c.calls[m]! marks[m]
      if k.drift != 0 then
        let (e1,d1) := dice.roll (2*k.drift+1)
        let (e2,d2) := d1.roll (2*k.drift+1)
        dice := d2
        -- People creep forward while they strike.
        if !back then feet := feet+⟨(e1 : Int)-k.drift,0,(e2 : Int)-k.drift+(k.drift+2)/3⟩
      strays := max strays (size feet)
      if s.room.mat.any (· < size feet) then back := true
      m := m+1
      -- A good call after this one in the same tick cannot light the lamp again.
      if light = 0 then
        out := some now
        break
    done := m
  return {marks,light,out,time := real,tired := arms.map (·.toil/1000),peak := arms.map (·.peak/1000),raised := arms.map (·.most),path := arms.map (·.path),bumps,strays,errors}

end Gamelib.BodyPlay
