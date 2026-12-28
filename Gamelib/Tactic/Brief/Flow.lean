import Gamelib.Core.Decimal
import Gamelib.Tactic.Brief.Aims

/-! Write the flow of play as data. Find skills without a lesson, long stretches without a reward or
a rest, sudden strain, and missing story or art. -/

namespace Gamelib.DesignDoc
open Lean

/-- What a part of the game does. `teach` shows a skill in a safe place, `test` asks for it and
`twist` changes it. `rest` and `story` ask for no skill. -/
inductive Flow.Role where
  | teach
  | test
  | twist
  | rest
  | story
  deriving Repr, DecidableEq

/-- One part of the way that most players take. `seconds` is the time of a new player and `strain`
runs from zero to ten. Both are estimates until a person plays. `Flow.clashes` compares them with a
simulation. `reward` names what the player gains at
the end. `story` tells what the player learns about the world. `art` lists the pictures and sounds that
this part needs. -/
structure Flow.Beat where
  name : String
  seconds : Nat
  role : Role
  skill : String := ""
  strain : Nat := 0
  reward : String := ""
  story : String := ""
  art : List String := []
  deriving Repr, DecidableEq

/-- The beats in the order of play. In an open world, give the order that you expect. The limits are
choices of the designer. `quiet` is the longest time without a reward and `push` the longest time
without a rest, in seconds. `rise` is the greatest step of strain above the highest strain before. `slack`
limits the time of a beat to a multiple of the time in a simulation. -/
structure Flow where
  beats : List Flow.Beat
  quiet : Nat := 60
  push : Nat := 90
  rise : Nat := 3
  slack : Nat := 5
  deriving Repr, DecidableEq

namespace Flow

inductive Issue where
  | empty
  /-- A beat needs a name, a time and a strain up to ten. A lesson, a test and a twist need a skill. -/
  | malformed (beat : String)
  /-- Two beats have one name, so a measure cannot tell them apart. -/
  | repeated (beat : String)
  /-- The beat asks for a skill that no earlier beat teaches. -/
  | untaught (beat skill : String)
  /-- No later beat asks for the skill. -/
  | untested (skill : String)
  | steep (beat : String) (before now : Nat)
  /-- The time without a reward or a rest passes its limit in this beat. -/
  | unrewarded (beat : String) (seconds : Nat)
  | tiring (beat : String) (seconds : Nat)
  | noStory
  | noArt (beat : String)
  deriving Repr, DecidableEq

def Issue.describe : Issue → String
  | .empty => "The flow has no beats."
  | .malformed b => s!"The beat '{b}' is incomplete."
  | .repeated b => s!"Two beats have the name '{b}'."
  | .untaught b s => s!"'{b}' asks for '{s}' before a lesson."
  | .untested s => s!"Nothing asks for '{s}' after its lesson."
  | .steep b x y => s!"The strain jumps from {x} to {y} at '{b}'."
  | .unrewarded b n => s!"The player gets no reward for {n} seconds up to '{b}'."
  | .tiring b n => s!"The player gets no rest for {n} seconds up to '{b}'."
  | .noStory => "No beat tells the player about the world."
  | .noArt b => s!"'{b}' lists no pictures or sounds."

/-- List the problems in the order of the beats. A long stretch gives one problem, at the first beat
that passes the limit. The check cannot tell whether a reward is worth its effort. -/
def issues (f : Flow) : List Issue := Id.run do
  if f.beats.isEmpty then return [.empty]
  let asks (b : Beat) : Bool := b.role == .test || b.role == .twist
  let mut out := #[]
  let mut taught : List String := []
  let mut peak := 0
  let mut dry := 0
  let mut busy := 0
  for b in f.beats do
    if Text.isBlank b.name || b.seconds = 0 || 10 < b.strain || ((asks b || b.role == .teach) && Text.isBlank b.skill) then
      out := out.push (.malformed b.name)
    if b.role == .teach then taught := b.skill :: taught
    if asks b && !taught.contains b.skill then out := out.push (.untaught b.name b.skill)
    if peak + f.rise < b.strain then out := out.push (.steep b.name peak b.strain)
    peak := max peak b.strain
    let before := dry
    dry := dry + b.seconds
    if before ≤ f.quiet && f.quiet < dry then out := out.push (.unrewarded b.name dry)
    unless Text.isBlank b.reward do dry := 0
    if b.role == .rest || b.role == .story then busy := 0
    else
      let before := busy
      busy := busy + b.seconds
      if before ≤ f.push && f.push < busy then out := out.push (.tiring b.name busy)
    if b.art.all Text.isBlank then out := out.push (.noArt b.name)
  let names := f.beats.map (·.name)
  for name in names.eraseDups do
    if 1 < names.count name then out := out.push (.repeated name)
  for s in taught.reverse.eraseDups do
    let later := (f.beats.dropWhile fun b => !(b.role == .teach && b.skill == s)).drop 1
    unless later.any fun b => asks b && b.skill == s do out := out.push (.untested s)
  if f.beats.all fun b => Text.isBlank b.story then out := out.push .noStory
  return out.toList

/-- Every beat has the data that the checks need and its own name. -/
def complete (f : Flow) : Bool := f.issues.all fun | .empty | .malformed _ | .repeated _ => false | _ => true

/-- Pass this list to `Brief.Aim.gaps`. -/
def gaps (f : Flow) : List String := f.issues.map Issue.describe

/-- Numbers of a simulation for one beat. `best` is the time of the fastest known way in seconds. `usual` is the
mean time of weak computer players with their falls, and `trouble` counts the falls and hits of one of them. Give
`trouble` only to beats that the same kind of player tests. `stuck` means that no weak player finishes.
If some weak player does not finish, `limit` gives the time after which the simulation stopped. -/
structure Measure where
  beat : String
  best : Option Float := none
  usual : Option Float := none
  trouble : Option Float := none
  stuck : Bool := false
  limit : Option Float := none
  deriving Repr, Inhabited

/-- A difference between a flow and its measures. -/
inductive Clash where
  | unknown (beat : String)
  /-- Only the first of these measures counts. -/
  | repeated (beat : String)
  /-- A beat that teaches or asks for a skill has no measured time. -/
  | unmeasured (beat : String)
  /-- The fastest known way takes longer than the time in the flow. -/
  | short (beat : String)
  /-- The flow gives more than `slack` times the usual time. A beat that no weak player finishes can take any time. -/
  | long (beat : String)
  /-- Weak computer players need more than twice the time in the flow. -/
  | slow (beat : String)
  /-- Some weak players did not finish, and the simulation stopped too early to show that the beat is slow. -/
  | cut (beat : String)
  | stuck (beat : String)
  /-- `easy` has less strain than `hard`, but it causes much more trouble. -/
  | swapped (easy hard : String)
  deriving Repr, DecidableEq

def Clash.describe : Clash → String
  | .unknown b => s!"A measure names the unknown beat '{b}'."
  | .repeated b => s!"Two measures name the beat '{b}'."
  | .unmeasured b => s!"No simulation measures '{b}'."
  | .short b => s!"Nobody can play '{b}' in the time of the flow."
  | .long b => s!"The time of '{b}' is much longer than in the simulation."
  | .slow b => s!"Weak computer players need more than twice the time of '{b}'."
  | .cut b => s!"The simulation of '{b}' stops before twice the time of the flow."
  | .stuck b => s!"No weak computer player finishes '{b}'."
  | .swapped a b => s!"'{a}' has less strain than '{b}' but causes more trouble in the simulation."

/-- Compare the flow with a simulation. Trouble contradicts the strain if one beat has more than twice the trouble
of the other plus one. A value that is not a number counts as missing. Computer players do not read, look around or learn. A flow without a clash
is not confirmed, so test it with people. -/
def clashes (f : Flow) (measures : List Measure) : List Clash :=
  -- The mean of no players is not a number. Such a value measures nothing, and no comparison would report it.
  let real (x : Option Float) := x.filter (!·.isNaN)
  let measures : List Measure := measures.map fun m => {m with best := real m.best, usual := real m.usual, trouble := real m.trouble, limit := real m.limit}
  let find (b : Beat) := measures.find? (·.beat == b.name)
  let trouble (b : Beat) : Option Float := (find b).bind (·.trouble)
  (measures.filterMap fun m => if f.beats.any (·.name == m.beat) then none else some (.unknown m.beat)) ++
  ((measures.map (·.beat)).eraseDups.filter fun name => 1 < measures.countP (·.beat == name)).map .repeated ++
  (f.beats.flatMap fun b =>
    let m := (find b).getD {beat := b.name}
    let time := b.seconds.real
    let usual := match m.usual,m.best with | some a,some b => some (max a b) | a,b => a.or b
    (if (b.role == .teach || b.role == .test || b.role == .twist) && usual.isNone && !m.stuck then [.unmeasured b.name] else []) ++
    (if m.stuck then [.stuck b.name] else []) ++
    (if m.best.any (time < ·) then [.short b.name] else []) ++
    (if m.usual.any (2*time < ·) then [.slow b.name] else if m.limit.any (· ≤ 2*time) then [.cut b.name] else []) ++
    if !m.stuck && usual.any fun u => f.slack.real*u < time then [.long b.name] else []) ++
  f.beats.flatMap fun a => f.beats.filterMap fun b => match trouble a,trouble b with
    | some x,some y => if a.strain < b.strain && 2*y + 1 < x then some (.swapped a.name b.name) else none
    | _,_ => none

def seconds (f : Flow) : Nat := (f.beats.map (·.seconds)).sum

/-- All pictures and sounds once, in the order of play. -/
def art (f : Flow) : List String := (f.beats.flatMap (·.art)).eraseDups

end Flow

/-- Require a complete flow and one aim for its row. The aim must list each problem of the flow as a
gap, so the brief cannot hide it. With `measures` it must list each clash with the simulation too. -/
def guardBriefFlow {K : Type} [DecidableEq K] [ToString K] (aims : List (Brief.Aim K)) (key : K)
    (flow : Flow) (measures : List Flow.Measure := []) : Elab.Command.CommandElabM Unit := do
  let some aim := aims.find? (·.key == key) | throwError "row '{key}' has no aim"
  let mut issues := #[]
  for i in flow.issues do
    if i matches .empty || i matches .malformed _ || i matches .repeated _ then issues := issues.push i.describe
    else unless aim.gaps.contains i.describe do issues := issues.push s!"row '{key}' hides a gap: {i.describe}"
  unless measures.isEmpty do
    for i in flow.clashes measures do
      unless aim.gaps.contains i.describe do issues := issues.push s!"row '{key}' hides a clash: {i.describe}"
  throwIssues issues.toList

end Gamelib.DesignDoc
