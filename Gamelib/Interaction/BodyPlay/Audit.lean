import Gamelib.Interaction.BodyPlay.Play

/-! Find calls that a body cannot do, before anybody plays. The checks use no dice. They compare each call with the reach, the speed and the ranges of one body, and each pair of calls with the
time between them.

**Limits.** A chart without an issue can still be hard, dull or painful. The checks know no elbow, so they miss a twisted arm. `Limits` holds estimates. -/

namespace Gamelib.BodyPlay

/-- Where an audit draws the line. `vigor` is the share of the speed and the push of the body that a chart may ask for. `margin` is the way that the feet may slip in the room. -/
structure Limits where
  vigor : Nat := 700
  stroke : Nat := 700
  /-- How far the left hand may be to the right of the right hand if both act within `pair` milliseconds. -/
  cross : Nat := 120
  pair : Nat := 150
  /-- Two hands closer than this at one time hit each other. -/
  apart : Nat := 130
  margin : Nat := 250
  tired : Nat := 700
  raised : Nat := 6000
  deriving Repr, DecidableEq, Inhabited

inductive Issue where
  /-- The calls are not in the order of their times, or a call ends after the piece. -/
  | order (call : Nat)
  /-- The hand does not reach the place. -/
  | reach (call : Nat) (hand : Side)
  /-- The two hands must cross or meet. -/
  | crossed (first second : Nat)
  /-- The hand needs more time from one call to the next one than it has. -/
  | rushed (first second : Nat) (needed has_ : Nat)
  /-- The head cannot go so far, or not in time. -/
  | deep (call : Nat)
  | throw_ (call : Nat)
  /-- The hand or the tool can touch a wall, or a guest stands there at any time. -/
  | wall (call : Nat)
  /-- A player without errors reaches so many points. -/
  | tiring (hand : Side) (points : Nat)
  | raised (hand : Side) (ms : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The kind of an issue without its numbers. -/
def Issue.kind : Issue → String
  | .order _ => "order" | .reach .. => "reach" | .crossed .. => "crossed" | .rushed .. => "rushed" | .deep _ => "deep" | .throw_ _ => "throw" | .wall _ => "wall" | .tiring .. =>
    "tiring" | .raised .. => "raised"

/-- A player without errors, for an audit and not for a person. -/
def Skill.exact (vigor : Nat := 700) (stroke : Nat := 700) : Skill := {name := "exact",beat := 0,slope := 1,base := 0,steady := 0,vigor,stroke,wait := 150,throws := 0,drift := 0}

/-- The issues of a chart for one player, in the order of the checks. `s.skill` does not count. -/
def issues (s : Setup) (c : Chart) (l : Limits := {}) : List Issue := Id.run do
  let (b,w) := (s.body,s.tool)
  let mut out := #[]
  let (speed,push) := (b.speed*l.vigor/1000,b.push*l.vigor/w.heavy)
  let stroke := b.arm*l.stroke/1000
  let rise := half speed push stroke
  let n := c.calls.size
  let grip (x : Call) : Vec3 := s.fit.spot x.place-⟨0,0,match x.act with | .strike _ => w.long*6/10 | _ => 0⟩
  let way (x : Call) : Vec3 := match x.act with | .strike (u,v) => sized ⟨u,v,0⟩ 1000 | _ => ⟨0,0,0⟩
  -- The first and the last place of a hand in a call, and the times for them.
  let from_ (x : Call) : Vec3 := grip x-part (way x) (stroke/2) 1000
  let to (x : Call) : Vec3 := grip x+match x.act with
    | .strike _ => part (way x) (stroke/2) 1000
    | .hold p _ => s.fit.spot p-s.fit.spot {side := 0,up := 0,ahead := 0}
    | _ => ⟨0,0,0⟩
  for i in [0:n] do
    let x := c.calls[i]!
    if c.long < x.ends || (0 < i && x.at_ < c.calls[i-1]!.at_) then out := out.push (.order i)
    match x.act with
    | .under share _ => if b.duck+(s.fit.eye-b.eye) < share*s.fit.duck/1000+(b.eye-s.fit.eye) then out := out.push (.deep i)
    | .aside share _ => if b.lean < share.natAbs*s.fit.lean/1000 then out := out.push (.deep i)
    | _ =>
      for h in [Side.left,.right] do
        if x.hand.uses h then
          if b.zone h (grip x) == .out || ((x.act matches .hold ..) && b.zone h (to x) == .out) then out := out.push (.reach i h)
      if let .toss bowl _ := x.act then
        let need := size (launch (grip x) (s.fit.spot bowl))*1000/s.rules.boost
        if speed < need || push*(b.arm*9/10) < need*need then out := out.push (.throw_ i)
      let tip : Vec3 := ⟨0,0,w.long⟩
      let room (p : Vec3) (r : Nat) := s.room.clear p (r+l.margin)
      if [from_ x,grip x,to x].any fun p => !room p 0 || !room (p+tip) w.radius then out := out.push (.wall i)
  -- Pairs.
  for h in [Side.left,.right] do
    let list := (Array.range n).filter fun i => !c.calls[i]!.head && c.calls[i]!.hand.uses h
    for k in [1:list.size] do
      let (i,j) := (list[k-1]!,list[k]!)
      let (x,y) := (c.calls[i]!,c.calls[j]!)
      let go := needs speed push (far (to x) (from_ y))
      let needed := (if x.act matches .strike _ then rise else 0)+go+(if y.act matches .strike _ then rise else 0)
      let has := (y.at_ : Int)-x.ends
      if has < needed then out := out.push (.rushed i j needed has.toNat)
  let heads := (Array.range n).filter fun i => c.calls[i]!.head
  for k in [1:heads.size] do
    let (i,j) := (heads[k-1]!,heads[k]!)
    let (x,y) := (c.calls[i]!,c.calls[j]!)
    let at_ (x : Call) : Vec3 := match x.act with | .under n _ => ⟨0,-(n*s.fit.duck/1000 : Nat),0⟩ | .aside n _ => ⟨n*s.fit.lean/1000,0,0⟩ | _ => ⟨0,0,0⟩
    let needed := needs b.headSpeed b.headPush (far (at_ x) (at_ y))
    let has := (y.at_ : Int)-x.ends
    if has < needed then out := out.push (.rushed i j needed has.toNat)
  for i in [0:n] do
    let x := c.calls[i]!
    if x.head then continue
    for j in [i+1:n] do
      let y := c.calls[j]!
      if x.ends+l.pair < y.at_ then break
      if y.head || x.hand == y.hand || x.hand == .both || y.hand == .both then continue
      let (left,right) := if x.hand == .left then (grip x,grip y) else (grip y,grip x)
      if right.x+(l.cross : Nat) < left.x || far left right < l.apart then out := out.push (.crossed i j)
  -- One play without errors shows what the arms must do.
  let r := play {s with skill := .exact l.vigor l.stroke,rules := {s.rules with loss := 0}} c (.ofSeed 0)
  for (h,i) in [(Side.left,0),(.right,1)] do
    if l.tired < r.peak[i]! then out := out.push (.tiring h r.peak[i]!)
    if l.raised < r.raised[i]! then out := out.push (.raised h r.raised[i]!)
  return out.toList

/-! ## A chart for this player -/

/-- How a game changes a chart for a player. A player with one hand gets the calls of both hands. Their places come nearer to this hand by `squeeze`. The game leaves out a call that comes less
than `gap` after the end of the last call that stays, or two times `gap` for a thing to throw or to hold.
A player who goes down by less than `duck` or to the side by less than `lean` gets no such calls. -/
structure Suit where
  gap : Nat := 650
  squeeze : Nat := 500
  duck : Nat := 150
  lean : Nat := 120
  deriving Repr, DecidableEq, Inhabited

/-- The chart for one player. A player with two hands and full ranges gets the same chart. -/
def Chart.suited (c : Chart) (b : Body) (s : Suit := {}) : Chart := Id.run do
  let mut out := #[]
  let mut last : Option Nat := none
  for x in c.calls do
    match x.act with
    | .under .. => if s.duck ≤ b.duck then out := out.push x
    | .aside .. => if s.lean ≤ b.lean then out := out.push x
    | _ => match b.hands with
      | [h] =>
        let gap := if x.act matches .strike _ then s.gap else 2*s.gap
        if last.all (fun t => t+gap ≤ x.at_) then
          out := out.push {x with hand := h.which,place := {x.place with side := x.place.side*s.squeeze/1000+h.sign*150}}
          last := some x.ends
      | _ => out := out.push x
  return {c with calls := out}

end Gamelib.BodyPlay
