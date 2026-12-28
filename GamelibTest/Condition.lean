import Gamelib.Simulation.Condition
import Gamelib.Simulation.Turns
import Gamelib.Simulation.Warfront
import Gamelib.Verification.Balance.Party

/-! `Condition`: stacks, limits, pulses, givers and ends. A small game without an engine uses it, and `Warfront` names the giver of a poison that kills. -/

namespace GamelibTest.Condition
open Gamelib

def poison : Condition := {name := "poison",ticks := 12,most := 3,pulse := -2,every := 4}
def haste : Condition := {name := "haste",ticks := 5,speed := 150,pace := 200}
def ice : Condition := {name := "ice",ticks := 2,speed := 50,holds := true}
/-- The health that a list of conditions changes in `n` ticks. `again` adds the poison in each tick. -/
def total (l : List (Condition.Active Nat)) (n : Nat) (again := false) : Int := Id.run do
  let mut l := l
  let mut sum := 0
  for _ in [0:n] do
    sum := sum+((Condition.pulses l).map (·.2)).sum
    l := Condition.next l
    if again then l := Condition.add l poison 7
  return sum

-- One pulse comes after each `every` ticks, and twelve ticks have three pulses.
#guard (List.range 14).map (total (Condition.add [] poison 7)) == [0,0,0,0,-2,-2,-2,-2,-4,-4,-4,-4,-6,-6]
-- A poison that comes again in each tick gets more stacks up to its limit, and it does not pulse faster.
#guard total (Condition.add [] poison 7) 12 (again := true) == -3*6
-- A pulse names the last giver.
#guard ((Condition.pulses ((Condition.add (Condition.add [] poison 7) poison 8).map ({· with age := 3}))) == [(8,-4)])
-- Percents multiply for each stack and each condition.
#guard let l := Condition.add (Condition.add [] haste 0) ice 0; Condition.over l (·.speed) 100 = 75 && Condition.over l (·.pace) 100 = 200 && Condition.held l && !Condition.held (Condition.next (Condition.next l))

#guard let l := Condition.add (Condition.add [] poison 7) poison 7; Condition.stacks l "poison" = 2 && Condition.has l "poison" && !Condition.has (Condition.cure l (·.pulse < 0)) "poison" && Condition.stacks l "haste" = 0

/-! ## A duel with turns, without an engine

A tick is one turn of the owner. Venom stacks, a guard halves one blow, a stun takes one turn, and a tonic ends the venom. -/
namespace Duel
open Lab

inductive Move where | cut | spit | guard | stun | tonic deriving Repr, DecidableEq, Inhabited
def venom : Condition := {name := "venom",ticks := 4,most := 3,pulse := -3,every := 1}
def shield : Condition := {name := "shield",ticks := 1,takes := 50}
def dazed : Condition := {name := "dazed",ticks := 1,holds := true}
structure Body where
  health : Nat := 40
  states : List (Condition.Active Nat) := []
  tonics : Nat := 1
  rest : Nat := 0
  deriving Repr, Inhabited
/-- One turn of the owner passes. -/
def Body.wait (b : Body) : Body :=
  let change : Int := ((Condition.pulses b.states).map (·.2)).sum
  {b with health := (b.health+change).toNat,states := Condition.next b.states,rest := b.rest-1}
structure State where
  at_ : Turns.Moment
  bodies : Array Body := #[{},{}]
  deriving Inhabited
def table : Turns.Table := {seats := 2,phases := #[{name := "act"}],rotates := false}
def both (_ : Turns.Moment) (_ : Nat) : Bool := true
def start : State := {at_ := table.first both}
def act (s : State) (i : Nat) (m : Move) : State :=
  let give (j : Nat) (c : Condition) (s : State) : State := {s with bodies := s.bodies.modify j fun b => {b with states := Condition.add b.states c i}}
  match m with
  | .cut => {s with bodies := s.bodies.modify (1-i) fun b => {b with health := b.health-Condition.over b.states (·.takes) 8}}
  | .spit => give (1-i) venom s
  | .guard => give i shield s
  | .stun => if 0 < s.bodies[i]!.rest then s else give (1-i) dazed {s with bodies := s.bodies.modify i ({· with rest := 3})}
  | .tonic => {s with bodies := s.bodies.modify i fun b => if b.tonics = 0 then b else {b with tonics := b.tonics-1,states := Condition.cure b.states (·.name == "venom")}}
/-- The turn of one seat: the pulses, the end of old conditions and then the move, unless a stun takes it. -/
def turn (s : State) (moves : Array (Option Move)) : State :=
  let i := s.at_.seat
  let held := Condition.held s.bodies[i]!.states
  let s := {s with bodies := s.bodies.modify i Body.wait}
  let s := match (moves[i]?).join with | some m => if held || s.bodies[i]!.health = 0 then s else act s i m | none => s
  {s with at_ := table.next both s.at_}
def game : Party State Move State where
  asks s i := table.asks both s.at_ i
  view _ s := s
  step := turn
  over s := let l := (List.range 2).filter fun i => 0 < s.bodies[i]!.health; if l.length < 2 then some l else none
def says (name : String) (f : Body → Body → Move) (i : Nat) : Player State Move := .rule name fun s => some (f s.bodies[i]! s.bodies[1-i]!)
def cuts := says "cuts" fun _ _ => .cut
def spits := says "spits" fun _ foe => if Condition.stacks foe.states "venom" < 3 then .spit else .cut
/-- Spits until the venom is strong, and cleans itself at the right time. -/
def thinks := says "thinks" fun me foe => if Condition.stacks me.states "venom" = 3 && 0 < me.tonics then .tonic else if Condition.stacks foe.states "venom" < 3 then .spit else if me.rest = 0 then .stun else .cut
/-- The winners with each player first. -/
def pair (a b : Nat → Player State Move) : List (Option (List Nat)) := [(game.play #[a 0,b 1] start (.ofSeed 1) 200).won,(game.play #[b 0,a 1] start (.ofSeed 1) 200).won]
-- Between two simple plans the first turn decides. The player who combines the conditions wins from both seats.
#guard pair spits cuts == [some [0],some [0]] && [cuts,spits].all fun p => pair thinks p == [some [0],some [1]]
-- A stun takes exactly one turn, a guard halves one blow, and a tonic ends the venom.
#guard let s := [Move.stun,.cut,.cut,.cut].foldl (fun s m => turn s #[some m,some m]) start; s.bodies.map (·.health) == #[32,32]
#guard let s := [Move.guard,.cut,.cut,.cut].foldl (fun s m => turn s #[some m,some m]) start; s.bodies.map (·.health) == #[28,32]
#guard let s := [Move.spit,.tonic,.cut,.cut].foldl (fun s m => turn s #[some m,some m]) start; s.bodies[1]!.health = 29 && !Condition.has s.bodies[1]!.states "venom"
end Duel

/-! ## In a battle -/
open Warfront in
/-- A witch poisons a man who has 10 health and cannot reach her. -/
def swamp : World :=
  let rules : Rules := {
    kinds := #[{name := "witch",health := 50,attacks := [{damage := 0,every := 100,range := 500,gives := [("poison",40)]}]},{name := "man",health := 10}]
    moods := #[{poison with most := 1}]}
  let w := rules.on {wide := 1000,deep := 1000}
  let x := (w.add (w.empty 2) 0 0 (100,500) .hold).1
  w.run 60 (w.add x 1 1 (400,500) .hold).1
#guard swamp.bodies.size = 1 && swamp.falls.map (·.by_.map (·.kind)) == #[some 0]
-- The report counts exactly the health of the man for the witch.
#guard swamp.dealt.sum = 10 && swamp.first.getD 0 none != none
end GamelibTest.Condition
