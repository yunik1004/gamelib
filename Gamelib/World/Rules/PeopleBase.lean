import Gamelib.World.Rule

/-! Small tools for the rules about people: bills of goods, conditions, the time of day, groups, steps toward a place, and a search for phrases in words.

This file holds no rule. A condition is an `Ask`: a question about one thing in the world. Combine the questions of the namespace `Ask`, or write a function.

A group, a guild, a town hall or a nation is a thing without parts. A member has a tie on the axis `member` to it, and its value is the rank: 1 for a member, 2 for an officer and 3 for the leader.
The calendar is a thing without parts that has the stat `day`, the seconds of a day. Put it before other things without a body, because each reader looks for it. -/

namespace Gamelib.World.Rules.People
open Blockout (Vec)

/-- Counted goods. -/
abbrev Bill := List (String × Nat)

/-- A question about one thing. -/
abbrev Ask := World → Id → Bool

/-! ## Time and chance -/

/-- True in one tick of each period. The first time is at the end of the first period. -/
def due (w : World) (seconds : Float) : Bool := (w.steps+1) % max 1 (seconds/w.tick).round.toUInt64.toNat == 0

/-- A number from zero to one. -/
def luck (d : Lab.Dice) : Float × Lab.Dice := let (n,d) := d.roll 1000000; (n.real/1000000,d)
/-- True with the chance `p`. -/
def odds (d : Lab.Dice) (p : Float) : Bool × Lab.Dice := if p ≤ 0 then (false,d) else if 1 ≤ p then (true,d) else let (x,d) := luck d; (x < p,d)
/-- One of the entries. -/
def pick (d : Lab.Dice) (l : Array α) : Option α × Lab.Dice := let (n,d) := d.roll l.size; (l[n]?,d)
/-- Round up or down by chance, so the mean stays right. -/
def whole (d : Lab.Dice) (x : Float) : Nat × Lab.Dice := let (up,d) := odds d (x - x.floor); ((max 0 x).floor.toUInt64.toNat + (if up then 1 else 0),d)

/-- The thing that holds the calendar. -/
def calendar? (w : World) : Option Id := w.heads.find? fun i => (w.thing? i).any (0 < ·.base "day")
/-- What the calendar says, for example about `season` or `phase`. -/
def today (w : World) (key : String) : String := (((calendar? w).bind w.thing?).bind (·.fact? key)).getD ""
/-- The hour of the day, from 0 to 24. -/
def hour (w : World) : Float := (((calendar? w).bind w.thing?).map (·.level "hour")).getD 0

/-! ## Goods -/

/-- The gifts for a bill. Without a source the goods are new, and without a target they are used up. -/
def gifts (source target : Option Id) (b : Bill) (times : Nat := 1) : List Gift := b.filterMap fun (g,n) => if n*times == 0 then none else some ⟨source,target,g,n*times⟩
def holds (t : Thing) (b : Bill) (times : Nat := 1) : Bool := b.all fun (g,n) => n*times ≤ t.count g
/-- Read `3 rope, 1 map`. -/
def bill? (s : String) : Option Bill := ((s.splitOn ",").map (·.trimAscii.toString)).filter (· != "") |>.mapM fun item => match item.splitOn " " with
  | n :: rest => if rest.isEmpty then none else n.toNat?.map (" ".intercalate rest,·)
  | [] => none
/-- Two things can deal with each other: they are near, or one of them has no body. -/
def close (w : World) (i j : Id) (reach : Float) : Bool := match w.thing? i,w.thing? j with
  | some a,some b => a.parts.isEmpty || b.parts.isEmpty || (a.at_ - b.at_).length ≤ reach + a.reach + b.reach
  | _,_ => false

/-- The things within `far` meters that fit. -/
def around (w : World) (p : Vec) (far : Float) (keep : Id → Thing → Bool) : Array Id := (w.near p far keep).map (·.1)

/-! ## Groups -/

def named (w : World) (i : Id) : String := ((w.thing? i).map (·.name)).getD ""
/-- The rank of somebody in a group, zero for a stranger. -/
def rank (w : World) (i group : Id) : Float := ((w.thing? i).map (·.tie group "member")).getD 0
/-- The members of a group with their ranks. -/
def members (w : World) (group : Id) : Array (Id × Float) := w.things.zipIdx.filterMap fun (t,i) => if t.gone then none else
  (t.ties.find? fun (j,a,x) => j == group && a == "member" && 0 < x).map (i,·.2.2)
/-- Somebody may decide for a group: the group itself, or a member of the rank that its stat asks for, 2 without it. -/
def leads (w : World) (i group : Id) (right : String := "rank") : Bool := i == group || w.stat group right 2 ≤ rank w i group
/-- The state for which somebody decides: the thing itself if it has no body, or the one that stands for its side. -/
def stateOf (w : World) (i : Id) : Option Id := do
  let t ← w.thing? i
  if t.parts.isEmpty && t.side == "" then some i else
  let h ← w.head? t.side
  if leads w i h then some h else none
/-- Somebody may decide for a group, or for a town or another thing of the state that it leads. -/
def decides (w : World) (i j : Id) : Bool := leads w i j || (w.thing? j).any fun t => t.side != "" && (match w.head? t.side with | some h => stateOf w i == some h | none => false)
/-- Give a tie a value, whatever it was. -/
def setTie (w : World) (i j : Id) (axis : String) (x : Float) : Change := .tie i j axis (x - ((w.thing? i).map (·.tie j axis)).getD 0)
/-- The first thing to which somebody has a tie on an axis. -/
def tied? (t : Thing) (axis : String) : Option Id := (t.ties.find? fun (_,a,x) => a == axis && 0 < x).map (·.1)

/-! ## Questions -/

namespace Ask
def any : Ask := fun _ _ => true
def both (a b : Ask) : Ask := fun w i => a w i && b w i
def either (a b : Ask) : Ask := fun w i => a w i || b w i
def no (a : Ask) : Ask := fun w i => !a w i
def has (good : String) (n : Nat := 1) : Ask := fun w i => (w.thing? i).any (n ≤ ·.count good)
/-- The thing holds a fact with this value. -/
def knows (fact value : String) : Ask := fun w i => (w.thing? i).any (·.fact? fact == some value)
/-- A meter has at least this value. A thing without the meter fails. -/
def level (meter : String) (least : Float) : Ask := fun w i => (w.thing? i).any fun t => (t.meter? meter).any (least ≤ ·.value)
def below (meter : String) (x : Float) : Ask := fun w i => (w.thing? i).any fun t => (t.meter? meter).any (·.value < x)
def stat (name : String) (least : Float := 1e-9) : Ask := fun w i => least ≤ w.stat i name
/-- The calendar says this now. -/
def day (key value : String) : Ask := fun w _ => today w key == value
/-- The time of day. The hours can pass over midnight. -/
def hours (from_ to : Float) : Ask := fun w _ => let h := hour w; if from_ ≤ to then from_ ≤ h && h < to else from_ ≤ h || h < to
/-- Ask the thing that stands for the side. -/
def state (a : Ask) : Ask := fun w i => (((w.thing? i).bind (w.head? ·.side)).map (a w)).getD false
def tied (axis : String) : Ask := fun w i => (w.thing? i).any fun t => (tied? t axis).isSome
end Ask

/-! ## Steps -/

/-- The direction to a place. It turns aside by up to 90 degrees if a body stands in the next two meters, so it passes a corner but finds no way out of a maze. -/
def steer (w : World) (i : Id) (p : Vec) (goal : Option Id := none) : Vec := match w.thing? i with
  | none => {}
  | some t =>
    let up := w.up t.at_
    let way := World.level up (p - t.at_)
    let n := way.length
    if n < 1e-6 then {} else
      let d := way.unit
      let veer (a : Float) : Vec := if a == 0 then d else d.scale (Angle.radians a).cos + (up.cross d).scale (Angle.radians a).sin
      let free (v : Vec) : Bool := (w.ray t.at_ v (min n (2 + t.reach)) fun k => k == i || some k == goal || root w.things k == i).isNone
      match ([0,30,-30,60,-60,90,-90] : List Float).find? fun a => free (veer a) with
      | some a => veer a
      | none => d
/-- An order to go to a thing or a place, or nothing if it is nearer than `reach` meters. -/
def approach (w : World) (i : Id) (p : Vec) (reach : Float) (goal : Option Id := none) : Option Order := do
  let t ← w.thing? i
  guard (reach < (World.level (w.up t.at_) (p - t.at_)).length)
  return {who := i,verb := "go",aim := steer w i p goal}

/-! ## Words -/

/-- The words in lower case with one space between them. Marks become spaces. Apostrophes and invisible signs disappear. -/
def tidy (s : String) : String :=
  let l := s.toList.filterMap fun c => if c.isAlphanum then some c.toLower else
    let n := c.toNat
    if n == 0x27 || n == 0x2019 || n == 0xad || (0x200b ≤ n && n ≤ 0x200f) || n == 0x2060 || n == 0xfeff then none
    else if n < 128 || (0x2010 ≤ n && n ≤ 0x205e) || (0x3000 ≤ n && n ≤ 0x303f) then some ' ' else some c
  " ".intercalate (((String.ofList l).splitOn " ").filter (!·.isEmpty))
/-- A phrase stands in tidy words. A phrase of ASCII letters must match whole words, so `art` is not in `heart`. The search sees no meaning, no hint and no `not`. -/
def phrase (tidied p : String) : Bool :=
  let p := tidy p
  if p.isEmpty then false else if p.toList.all (·.toNat < 128) then s!" {tidied} ".contains s!" {p} " else tidied.contains p


/-- A role: how many get it, its team, and the teams or roles whose members it knows from the start. A count of zero means the rest. -/
structure Role where
  name : String
  team : String
  count : Nat := 0
  sees : List String := []
  stats : List (String × Float) := []
  deriving Repr, Inhabited

end Gamelib.World.Rules.People
