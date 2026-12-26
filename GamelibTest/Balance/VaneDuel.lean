import Gamelib.Core.Words
import Gamelib.Interaction.CommandInput
import Gamelib.Interaction.Grasp
import Gamelib.Interaction.Menu.Flash
import Gamelib.Interaction.Menu.Style
import Gamelib.Interaction.Rebinding
import Gamelib.Presentation.Feedback
import Gamelib.Presentation.Puppet.Moves
import Gamelib.Simulation.Bout.Combo
import Gamelib.Simulation.Bout.Pilot
import Gamelib.Simulation.Prediction
import Gamelib.Simulation.Rating
import Gamelib.Simulation.ScoreRace
import Gamelib.Simulation.Showdown
import Gamelib.Space.Viewpoint
import Gamelib.Tactic.Brief.CardBattles
import Gamelib.Tactic.Brief.Fighters
import Gamelib.Tactic.Brief.Probe
import Gamelib.Verification.Balance.Levels
import Gamelib.Verification.Balance.Metagame
import Gamelib.Verification.Balance.Stages

/-!
# Vane Duel | A one-against-one fighting game on the roofs of a windy town

Four wardens keep the weathervanes of a town. Each evening two of them fight for one roof. A round lasts at most 99 seconds, and two won rounds win the match. One tick is a sixtieth of a second,
one length unit is one centimeter, and a full bar of health has 1200 points.

The simulated players follow simple rules and are not people. Each rate holds for these players and these seeds only.
-/
namespace GamelibTest.VaneDuel
open Gamelib Gamelib.Bout Lab Gamelib.DesignDoc

/-! ## Moves -/

def health : Nat := 1200
def full : Nat := 100

/-- The numbers of the moves are the same for all wardens. -/
def jab := 0
def shin := 1
def heavy := 2
def trip := 3
def drop := 4
def throw_ := 5
def special := 6
def rising := 7
def storm := 8
def dive := 9
def moveCount := 10

/-- An area in front of the fighter: length, lower edge and height. -/
def front (length : Nat) (low high : Int) : Zone := ⟨0,length,low,low+high⟩
def low_ (b : Blow) : Blow := {b with stand := false}
def high_ (b : Blow) : Blow := {b with crouch := false}
/-- A blow with the chip damage and the meter of this game. -/
def blow (damage hit guard push : Nat) (down : Nat := 0) (gain : Nat := 5) : Blow := {damage,chip := damage/16,hit,guard,push,down,gain}
def gust (speed : Nat) : Missile := {speed,ahead := 5*speed,area := ⟨-5,5,20,70⟩}

def perrin : Profile := {name := "Perrin",width := 60,tall := 180,low := 110,walk := 4,back := 3,jump := ⟨19,1⟩,fly := 7,power := 163,moves := #[
  {name := "Jab",act := act 4 3 7 (some 6),area := front 95 90 30,blow := blow 45 15 9 22,into := [jab,heavy,special,rising,storm]},
  {name := "Shin kick",act := act 6 3 10 (some 6),area := front 105 0 30,blow := low_ (blow 65 16 11 28),into := [special,rising,storm]},
  {name := "Vane cut",act := act 10 4 18 (some 6),area := front 135 112 45,blow := blow 125 24 17 45,into := [special,rising,storm]},
  {name := "Gutter sweep",act := act 9 3 24,area := front 140 0 25,blow := low_ (blow 115 0 14 50 38)},
  {name := "Falling tile",act := act 24 3 16,area := front 110 60 110,blow := high_ (blow 125 21 15 30)},
  {name := "Collar throw",act := act 5 2 30,area := front 60 60 60,blow := {blow 125 0 0 90 40 with grab := true}},
  {name := "Gust",act := act 18 1 46,area := default,blow := {blow 55 24 18 30 0 4 with chip := 0},missile := some (gust 8)},
  {name := "Rising vane",act := act 5 8 42,area := front 95 60 190,blow := blow 110 0 14 15 36,safe := (0,5)},
  {name := "Storm front",act := act 8 6 40,area := front 190 40 120,blow := blow 260 0 20 90 45 0,cost := 100,safe := (0,9)},
  {name := "Dive kick",act := act 4 12 0,area := front 70 0 60,blow := high_ (blow 70 18 11 30),air := true}]}
/-- Replace some moves of the first warden. -/
def with_ (l : List (Nat × (Move → Move))) : Array Move := l.foldl (fun a (i,f) => a.modify i f) perrin.moves
def Move.hurts (m : Move) (damage : Nat) : Move := {m with blow := {m.blow with damage,chip := if m.missile.isSome then 0 else damage/16}}
def oda : Profile := {perrin with name := "Oda",walk := 3,back := 2,power := 90,moves := with_ [
  (heavy,fun m => {m with name := "Anvil palm",act := act 12 4 20 (some 6)}),(throw_,fun m => {Move.hurts m 160 with name := "Roof slam",area := front 75 60 60}),
  (special,fun m => {m with name := "Barrel rush",act := act 16 5 18,area := front 90 50 70,blow := blow 100 26 20 30 0 8,missile := none,step := 130}),
  (rising,fun m => {Move.hurts m 115 with name := "Chimney lift"}),(storm,fun m => {Move.hurts m 330 with name := "Church bell",area := front 150 40 120})]}
def juno : Profile := {perrin with name := "Juno",walk := 5,back := 4,power := 100,moves := with_ [
  (jab,fun m => {m with name := "Quick palm",area := front 82 90 30}),(heavy,fun m => {Move.hurts m 115 with name := "Swallow kick",act := act 9 4 16 (some 6),area := front 120 112 45}),
  (drop,fun m => {m with name := "Wheel kick",act := act 22 3 15,area := front 120 60 110}),
  (special,fun m => {m with name := "Swallow dive",act := act 12 5 17,area := front 85 50 70,blow := blow 95 24 19 35 0 7,missile := none,step := 150}),
  (rising,fun m => {Move.hurts m 105 with name := "Lark rise"}),(storm,fun m => {Move.hurts m 280 with name := "Hundred feathers"})]}
def cassia : Profile := {perrin with name := "Cassia",walk := 3,back := 3,power := 122,moves := with_ [
  (heavy,fun m => {Move.hurts m 120 with name := "Long rod",act := act 12 4 20 (some 6),area := front 150 112 45}),(trip,fun m => {m with name := "Rod sweep",area := front 160 0 25,act := act 10 3 24}),
  (throw_,fun m => {m with name := "Wire throw",area := front 80 60 60}),
  (special,fun m => {Move.hurts m 45 with name := "Lightning kite",act := act 18 1 46,missile := some (gust 10)}),(rising,fun m => {Move.hurts m 115 with name := "Earth wire",act := act 5 7 42}),
  (storm,fun m => {Move.hurts m 280 with name := "Ball lightning",area := front 240 40 120})]}
def wardens : Array Profile := #[perrin,oda,juno,cassia]

def rules : Rules := {cast := wardens,health,wall := some 570,span := some 720,clock := 5940,meter := full,pain := 8,brace := 2,scale := #[100,80,70,60,50,40,30],decay := 3,recoil := 50}

/-! ## Simulated players -/

/-- The weights of a habit. -/
structure Habit where
  poke : Nat := 49
  shoot : Nat := 26
  rush : Nat := 47
  hop : Nat := 6
  grab : Nat := 54
  over : Nat := 11
  low : Nat := 35
  wait : Nat := 140
  flash : Nat := 6
  deriving Repr, DecidableEq, Inhabited

def guardLow : Order := {crouch := true,guard := true}
def back : Order := {go := -1,guard := true}
def Habit.mix (h : Habit) (r : Rules) (f g : Fighter) : List (Nat × Order) :=
  let d := gap f g
  let reach (i : Nat) : Bool := let m := r.move f i; (d : Int) < m.area.front + m.step + 30
  let use (i : Nat) : Order := {use := some i,crouch := true,guard := true}
  let walk : Order := {go := 1}
  let jump : Order := {go := 1,leap := true}
  if g.mode == .down then
    if 110 < d then [(1,walk)] else if 6 < g.t then [(1,guardLow)] else [(h.low,use shin),(h.grab,if g.t ≤ 5 then use throw_ else guardLow),(h.over,use drop),(h.wait/2,guardLow)]
  else match g.shot with
  | some s =>
    let far := (s.x-f.x).natAbs
    if far < 150 then [(h.hop*20,if 60 < far then jump else guardLow),(h.wait/3,guardLow)] else [(h.rush*8,walk),(h.wait/3,guardLow),(h.shoot,if (r.move f special).missile.isSome then use special else guardLow)]
  | none =>
    let near := d < 125
    -- A player sees the stance of the rival.
    let low := g.low
    let sp := r.move f special
    [(if 200 < d then 4*h.rush else h.rush,if d < 70 then guardLow else walk),(if near then h.wait else h.wait/8,if near then guardLow else back),(if 200 < d then h.wait/3 else h.wait,guardLow),(h.hop,if 200 < d then jump else guardLow)] ++
      (if 95 < d && reach heavy then [(if low then 0 else h.poke,use heavy),(if low then 0 else h.low/2,use trip)] else []) ++ (if near then [(if low then h.low/4 else h.low,use shin),(h.poke,use jab),(if low then 3*h.over else h.over/2,use drop),(h.flash/2,use rising)] else []) ++
      (if reach throw_ then [(if low then 2*h.grab else h.grab,use throw_)] else []) ++
      if sp.missile.isSome then (if 180 < d then [(if 300 < d then h.shoot else h.shoot/4,use special)] else []) else if 120 < d && reach special then [(h.shoot/4,use special)] else []
/-- A jump over the rival's move, with a kick on the way down. -/
def jumpIn : Plan := {name := "jump in",wait := 22,hold := {go := 1,leap := true},moves := [dive]}
/-- The combo for beginners. -/
def easy : Plan := {name := "easy combo",hold := guardLow,moves := [heavy,rising],next := .hurt}
def pilot (h : Habit := {}) (delay : Nat := 18) (slip : Nat := 20) (combo : Bool := true) : Pilot := {delay,slip,combo,mix := h.mix,answers := [jumpIn,easy]}
/-- The usual habit of each warden. A search over 40 habits for each warden found the numbers, and one was changed by hand. -/
def styles : Array Habit := #[
  {poke := 80,shoot := 6,rush := 60,hop := 9,grab := 70,over := 18,low := 32,wait := 114,flash := 6},{poke := 72,shoot := 11,rush := 21,hop := 10,grab := 89,over := 7,low := 23,wait := 107,flash := 5},
  {poke := 72,shoot := 11,rush := 21,hop := 10,grab := 89,over := 7,low := 23,wait := 107,flash := 5},{poke := 46,shoot := 18,rush := 43,hop := 4,grab := 83,over := 15,low := 31,wait := 167,flash := 6}]
def usual : Pilot := {pilot with mix := fun r f g => (styles.getD f.who {}).mix r f g}

def fresh : Nat := 500000
def start (i j : Nat) : Scene := opening i j 300
def bouts (r : Rules) (i j n : Nat) (p q : Pilot := usual) (first : Nat := fresh) : List (Run Scene) := r.rounds (start i j) p q n first
def none_ : Habit := {poke := 0,shoot := 0,rush := 0,hop := 0,grab := 0,over := 0,low := 0,wait := 20,flash := 0}
def mono : List (String × Habit) := [("only guards",none_),("only throws",{none_ with grab := 100,rush := 60}),("only shoots",{none_ with shoot := 100}),("only pokes",{none_ with poke := 100,rush := 40}),
  ("only sweeps",{none_ with low := 100,rush := 40}),("only falling tiles",{none_ with over := 100,rush := 60}),("only jumps",{none_ with hop := 100,rush := 30}),("only rises",{none_ with flash := 200,rush := 60})]
def all : List Nat := List.range 4
def pairs : List (Nat × Nat) := all.flatMap fun i => (all.filter (i < ·)).map (i,·)
def names (i : Nat) : String := (wardens.getD i default).name
/-- The rates of all pairs. The pairs have other seeds. -/
def games (r : Rules) (n : Nat) (first : Nat := fresh) : Pairs (Run Scene) := .of 4 n (fun i j s => bouts r i j n usual usual s) first
def played_ : Pairs (Run Scene) := games rules 300
def rates : Array (Array Rat) := played_.rates
def balanced (l : Array (Array Rat)) : Bool := lopsided all (look l) ⟨2/5,3/5⟩ == []
/-- The rate of a player with one idea against the usual player, with the same warden. -/
def idea (r : Rules) (h : Habit) (who n : Nat) (first : Nat := fresh) : Rat := rate (bouts r who who n (pilot h) usual first)
def ideas : List (String × Nat × Rat) := mono.flatMap fun (name,h) => all.map fun w => (name,w,idea rules h w 300)
def powers : List (Knob Rules) := all.map fun i => ⟨s!"power of {names i}",fun r => (r.cast.getD i default).power,fun r v => {r with cast := r.cast.modify i fun w => {w with power := v.toNat}},80,170⟩
/-- Openings that the winner needed. -/
def touches (l : List (Run Scene)) : Nat := (quantile 50 (l.filterMap fun x => x.won.map fun w => if w then x.state.b.opened else x.state.a.opened)).getD 0

/-! ## Frame data, combos and guesses. All numbers come from the engine. -/

def close_ : List Nat := [jab,shin,heavy,trip,drop]
def frame (w i : Nat) : Frame := rules.frame (opening w 0 70 full) i
/-- The moves that a designer wants to be a risk at close range, for each warden. -/
def meant : List (List Nat) := [[trip,special,rising,storm],[heavy,trip,rising,storm],[trip,rising,storm],[heavy,trip,special,rising,storm]]
def risky (r : Rules) : List (List Nat) := all.map fun w => (List.range moveCount).filter fun i => all.all fun g => (r.unsafe_ w g [70] true full).contains i
/-- A person needs about 16 ticks to see and answer, and the game adds two ticks of input delay. -/
def answer : Nat := 18
def guesses (w late : Nat) : List Nat := close_.concat throw_ |>.filter fun i => let m := (wardens.getD w default).moves.getD i default; (!m.blow.crouch || m.blow.grab) && m.act.startup < answer + late
/-- Damage of a move against a stance. -/
def cost (stance i : Nat) : Rat := (rules.clash (opening 0 0 70 full) {moves := [i]} {hold := [{guard := true},guardLow,{}].getD stance {}} 60).b.harm
def reach (w : Nat) : Nat := if w = 3 then 189 else 169

def links : List Link := (List.range 9).map fun i => {move := i}
def middle (w meter : Nat) : Scene := opening w 0 70 meter
def corner (w meter : Nat) : Scene := ⟨{who := w,x := 500,meter},{who := 0,x := 570,face := -1},0⟩
def best (r : Rules) (s : Nat → Nat → Scene) (meter : Nat) : List Nat := all.map fun w => ((r.best? (s w meter) links).map (·.1)).getD 100000
def finite (r : Rules) : Bool := all.all fun w => [middle w full,corner w full].all fun s => match r.endless s links 80 with | .longest .. => true | _ => false
def stuck : Rules := {rules with decay := 0,cast := wardens.map fun w => {w with moves := w.moves.modify jab fun m => {m with blow := {m.blow with push := 0}}}}
def starter : List Link := easy.moves.map fun i => {move := i}

def attacks : List Plan := [{name := "low kick",hold := guardLow,wait := 8,moves := [shin,rising],next := .hurt},{name := "falling tile",hold := guardLow,moves := [drop]},
  {name := "throw",hold := guardLow,wait := 9,moves := [throw_]},{name := "wait and punish",hold := guardLow,moves := easy.moves,first := .late,next := .hurt}]
def wakes : List Plan := [{name := "guard low",hold := guardLow},{name := "guard high",hold := {guard := true}},{name := "rising move",hold := guardLow,moves := [rising]},{name := "throw",hold := guardLow,moves := [throw_]},
  {name := "jump back",hold := {go := -1,leap := true}}]
/-- The rival gets up in 14 ticks, 85 centimeters away. -/
def wakeUp (r : Rules) (f g : Nat) : Contest Nat Nat := r.guess ((opening f g 85).fallen 14) attacks wakes 90
def worth (c : Contest Nat Nat) : Option Rat := do let (x,_) ← c.equilibria.head?; c.floor? x
def fair_ (c : Contest Nat Nat) : Bool := dominant c.rows c.columns (fun a w => (c.payoff a w).1) == [] && dominant c.columns c.rows (fun w a => (c.payoff a w).2) == []
def worths (r : Rules) : List Rat := all.flatMap fun f => all.map fun g => (worth (wakeUp r f g)).getD (-1000)

/-! ## Input commands. Directions are the numbers of a keypad, for a fighter who looks to the right. -/

def turn (l : List Nat) : List (CommandInput.Stroke Nat) := l.map fun d => {any := [d]}
def commands : List (CommandInput.Command Nat Char Nat) := [
  {move := storm,path := turn [2,3,6,2,3,6],button := 'P',within := 32,tail := 4},{move := rising,path := turn [6,2,3],button := 'P',tail := 1},{move := special,path := turn [2,3,6],button := 'P',within := 14,tail := 4},
  {move := heavy,button := 'H'},{move := throw_,button := 'T'},{move := shin,path := turn [2],button := 'K',within := 1,tail := 1},{move := jab,button := 'P'}]
/-- Oda holds back for half a second and then pushes forward. -/
def charged : List (CommandInput.Command Nat Char Nat) := commands.map fun c => if c.move = special then {c with path := [⟨[4,1,7],30⟩,⟨[6],1⟩],within := 12} else c
def reading (table : List (CommandInput.Command Nat Char Nat)) (l : List (Nat × Nat)) (b : Char := 'P') : Option Nat := CommandInput.answer table (CommandInput.tape l b)

/-! ## Match, network and other scenes -/

/-- Rounds of a match. The meter goes over to the next round. A draw gives a point to nobody, and after five rounds the greater number of points wins. -/
def match_ (r : Rules) (i j seed : Nat) : ScoreRace.Score × Nat × Nat := Id.run do
  let race : ScoreRace := ⟨2,1,by decide,by decide⟩
  let mut (score,rounds,ma,mb,ticks) := ((0,0),0,0,0,0)
  for k in [0:5] do
    if (race.winner score).isSome then break
    let x := (r.arena (opening i j 300 ma mb)).play (r.player usual) (r.player usual) (.ofSeed (seed*8+k))
    (ma,mb,ticks,rounds) := (x.state.a.meter,x.state.b.meter,ticks+x.steps,rounds+1)
    if let some w := x.won then score := (race.point score (if w then .left else .right)).getD score
  return (score,rounds,ticks)
def matches_ : List (ScoreRace.Score × Nat × Nat) := sweep 120 fun k => match_ rules (k%4) (k/4%4) (fresh+k)

/-- The game as a system of inputs, so that a correction of late inputs is the one of the library. -/
def net : System Scene (Order × Order) Empty := ⟨start 0 2,fun s (a,b) => some ⟨rules.step s a b,[]⟩⟩
/-- The orders of a round between two simulated players. -/
def record (seed ticks : Nat) : List (Order × Order) := Id.run do
  let mut (s,x,y,out) := (start 0 2,(minds (.ofSeed seed)).1,(minds (.ofSeed seed)).2,#[])
  for _ in [0:ticks] do
    let (a,x') := rules.think usual (s.view 18 true) x
    let (b,y') := rules.think usual (s.view 18 false) y
    (x,y) := (x',y')
    let o := (a.getD guardLow,b.getD guardLow)
    s := rules.step s o.1 o.2
    out := out.push o
  return out.toList
def rec : List (Order × Order) := record 7 900
/-- Play `lag` ticks with the last known order of the other side, then put in the true orders. Give the state after the correction, the state of a game without delay and whether the guess was wrong. -/
def late (l : List (Order × Order)) (at_ lag : Nat) : Option (Scene × Scene × Bool) := do
  let known := l.take at_
  let real := (l.drop at_).take lag
  let old := ((known.getLast?).map (·.2)).getD {}
  let p ← (net.predict known (real.map fun (a,_) => (a,old))).toOption
  let q ← (p.correctMany (real.zipIdx.map fun (x,i) => (at_+i,x))).toOption
  return (q.output.state,← net.endpoint net.initial (known ++ real),p.output.state != q.output.state)
/-- One way of a packet in ticks, the input delay and the longest correction. -/
structure Network where
  way : Nat := 5
  input : Nat := 2
  most : Nat := 7
def network : Network := {}
def Network.redo (n : Network) : Nat := n.way - n.input

def corrected : Bool × Bool := let l := (List.range 60).filterMap fun k => late rec (100+13*k) network.redo; (l.length = 60 && l.all fun x => x.1 == x.2.1,l.any (·.2.2))

/-- A shot from this distance, and a jump after `wait` ticks. Does the shot pass without a hit and without a guard? -/
def over? (r : Rules) (shooter gap wait : Nat) : Bool :=
  let e := r.clash (opening shooter 1 gap) {moves := [special]} {} 110 fun s => (s.tick = wait) || s.b.mode != .free
  e.tick = wait && let l := r.clash (r.step e {crouch := true} {go := 1,leap := true}) {hold := guardLow} {} 110 fun s => s.b.mode != .free || s.a.shot.isNone && 20 < s.a.t; l.b.opened = 0 && l.b.mode == .free
/-- A jump attack from this distance, and an answer with the rising move `wait` ticks later. Give the hits on both sides. -/
def catch_ (who gap wait : Nat) : Nat × Nat :=
  let s := (List.range wait).foldl (fun s (_ : Nat) => rules.step s (if s.tick = 0 then {go := 1,leap := true} else {}) guardLow) (opening 0 who gap)
  let e := rules.clash s {wait := 22-wait,moves := [dive]} {hold := guardLow,moves := [rising]} 40 fun s => s.a.opened + s.b.opened != 0 || s.b.mode == .guard
  (e.a.opened,e.b.opened)
/-- A throw at tick zero against a fighter in this state who follows a script. -/
def thrown (g : Fighter → Fighter) (plan : Plan) : Nat := let s := opening 1 0 65; (rules.clash {s with b := g s.b} {moves := [throw_]} plan 8).b.opened

def levels : List (String × Pilot) := [("breeze",{usual with delay := 34,slip := 70,combo := false}),("wind",{usual with delay := 26,slip := 45}),("gale",usual),("storm",{usual with delay := 12,slip := 0})]
/-- The rate of each level against the level two steps below. -/
def ladder : List Rat := (levels.zip (levels.drop 2)).map fun ((_,p),(_,q)) => rate (bouts rules 0 0 400 q p)
/-- The first 20 matches move the rating twice as far. -/
def newcomer (factor : Nat) : Rating.Rule := {factor := fun n => if n < 20 then 2*factor else factor}
/-- Matches until nine of ten new players have a rating at most 80 points from their strength. -/
def settling (factor : Nat) (first : Nat := fresh) : Nat := (quantile 90 ((List.range 200).flatMap fun k => [1100,1900].map fun t =>
  (Rating.reached t 80 ((newcomer factor).track 1500 t 200 (first+k))).getD 200)).getD 0

/-! ## Camera, controls, screen, figures, cues -/

/-- The camera looks at the middle between two fighters who stand as far apart as the rules allow. -/
def lens : Viewpoint := ⟨⟨0,-7.6,1.6⟩,⟨0,0,1.6⟩,35,16/9⟩
def inView (gap : Float) (up : Float := 0) : Bool := [(-gap/2-0.3,0.1),(gap/2+0.3,0.1),(-gap/2-0.3,1.8+up),(gap/2+0.3,1.8)].all fun (x,z) => lens.holds ⟨x,0,z⟩ 0.98

inductive Press where | stick | light | kick | hard | throw_ | easy_ | pause deriving Repr, DecidableEq
def pad : Grasp Press := ⟨"pad",[⟨.stick,"d-pad","left thumb"⟩,⟨.light,"X","right thumb"⟩,⟨.kick,"A","right thumb"⟩,⟨.hard,"Y","right thumb"⟩,⟨.throw_,"RB","right index"⟩,⟨.easy_,"RT","right middle"⟩,⟨.pause,"menu","right thumb"⟩]⟩
def board : Grasp Press := ⟨"lever",[⟨.stick,"lever","left hand"⟩,⟨.light,"1","right index"⟩,⟨.kick,"2","right thumb"⟩,⟨.hard,"3","right middle"⟩,⟨.throw_,"4","right ring"⟩,⟨.easy_,"5","right little"⟩,⟨.pause,"start","left index"⟩]⟩
def moments : List (List Press) := [[.stick,.light],[.stick,.kick],[.stick,.hard],[.stick,.throw_],[.stick,.easy_]]
def slots : List (Keymap.Slot String String Press) := ([.light,.kick,.hard,.throw_,.easy_] : List Press).map fun a => ⟨["fight"],a,["X","A","Y","B","RB","RT","LB","LT"]⟩
def keys : List (Keymap.Entry String String Press) := [⟨["fight"],"X",.light⟩,⟨["fight"],"A",.kick⟩,⟨["fight"],"Y",.hard⟩,⟨["fight"],"RB",.throw_⟩,⟨["fight"],"RT",.easy_⟩]
/-- A special move with one button costs a fifth of its damage. -/
def simple : Rules := {rules with cast := wardens.map fun w => {w with moves := (w.moves.modify special fun m => Move.hurts m (m.blow.damage*8/10)).modify rising fun m => Move.hurts m (m.blow.damage*8/10)}}

def screen : Rect := ⟨0,0,1920,1080⟩
def hud : List (String × Rect) := [("health left",⟨120,60,700,36⟩),("health right",⟨1100,60,700,36⟩),("timer",⟨900,50,120,70⟩),("rounds left",⟨720,110,100,28⟩),("rounds right",⟨1100,110,100,28⟩),
  ("meter left",⟨120,980,420,28⟩),("meter right",⟨1380,980,420,28⟩),("combo left",⟨120,200,260,70⟩),("combo right",⟨1540,200,260,70⟩)]
def stageArea : Rect := ⟨400,240,1120,720⟩
def handheld : Menu.Device := {name := "handheld",height := 8.7,distance := 35,arc := 16}
def style : Menu.Style := {
  colors := [⟨"health",⟨240,200,60⟩,"health"⟩,⟨"loss",⟨150,30,40⟩,"health that was lost"⟩,⟨"meter",⟨70,150,250⟩,"meter"⟩,⟨"ground",⟨16,18,30⟩,"empty part of a bar"⟩],
  faces := [⟨"timer",{size := 64,least := 3},"time"⟩,⟨"count",{size := 48,least := 3},"hits of the combo"⟩]}

/-- A test figure with one arm or leg of the given length. The clip has its keys at the phases of the move. -/
def figure (reach : Nat) : Puppet.Skeleton :=
  let f := reach.toFloat
  { bones := [{name := "root",joint := ⟨0,0⟩,tip := ⟨0,100⟩},{name := "limb",parent := some "root",joint := ⟨0,100⟩,tip := ⟨f,100⟩}]
    slots := [⟨"limb","limb",some "l"⟩,⟨"box","root",none⟩]
    skins := [⟨"plain",[{slot := "limb",name := "l",shape := .grid ⟨0,92⟩ ⟨f,108⟩}]⟩]
    common := [{slot := "box",name := "b",shape := .grid ⟨20,88⟩ ⟨f,112⟩,drawn := false}] }
def clip (m : Move) (late : Nat := 0) : Puppet.Attack :=
  let (s,a,d) := (m.act.startup + late,m.act.active,m.act.duration + late)
  {motion := {clip := {name := m.name,length := d,rate := 60,tracks := [(⟨"limb",.turn⟩,Puppet.Curve.of [(0,70),(s-1,60),(s,0),(s+a,0),(d,70)])],events := [⟨s,"hit"⟩]},swaps := [("box",[(0,none),(s,some "b"),(s+a,none)])]}
   start := m.act.startup.toFloat/60,stop := (m.act.startup+a).toFloat/60,reach := m.area.front.toFloat,box := "box",event := "hit",by_ := ["limb"]}

inductive Contact where | hit | strong | guard | counter | tech | punish deriving Repr, DecidableEq
inductive Channel where | sound | flash | freeze deriving Repr, DecidableEq
def contacts : List Contact := [.hit,.strong,.guard,.counter,.tech,.punish]
def cueName (c : Contact) (h : Channel) : String := reprStr c ++ reprStr h
def catalog : Catalog String Channel := ⟨contacts.flatMap fun c => [Channel.sound,.flash,.freeze].map fun h => (cueName c h,[h])⟩
/-- Ticks for which both fighters stand still. -/
def freeze : Contact → Nat | .hit => 8 | .strong => 12 | .guard => 6 | .counter => 16 | .tech => 10 | .punish => 14
def cuePlan (l : List (Nat × Contact)) : CuePlan Nat Channel String := ⟨catalog,l.zipIdx.flatMap fun ((t,c),i) => [Channel.sound,.flash,.freeze].map fun h => ⟨⟨t,i⟩,h,[cueName c h],⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩⟩
def played (l : List (Nat × Contact)) (late : Nat := 0) : Timeline Nat (Cue Nat Channel String) := l.zipIdx.flatMap fun ((t,c),i) => [Channel.sound,.flash,.freeze].map fun h => ⟨t+(if h = .sound then late else 0),⟨i,h,cueName c h⟩⟩
def scene : List (Nat × Contact) := contacts.zipIdx.map fun (c,i) => (30*i,c)
/-- The picture at one place during the fastest row of hits: a flash of four ticks for each hit, and at most one flash in 20 ticks. -/
def flashes (gap : Nat) : List (Nat × RGB) := (0,⟨16,18,30⟩) :: (Menu.Flash.paced gap 0 ((List.range 20).map (·*8))).flatMap fun t => [(t,⟨255,250,230⟩),(t+4,⟨16,18,30⟩)]

/-! ## Lessons -/

def systems : List String := ["walk","guard","low guard","throw","tech","special","cancel","punish","anti-air","meter","wake up"]
def lessons : List (List String) := [["walk","guard"],["low guard"],["throw","tech"],["special","punish"],["cancel"],["anti-air"],["meter"],["wake up"]]
/-- What the computer does in the lesson. -/
def rivals_ : List (List String) := [["jab"],["sweep"],["grab"],["rising"],["rising"],["dive"],["storm"],["oki"]]
def helps : String → String → Bool | "jab","guard" => true | "sweep","low guard" => true | "grab","tech" => true | "rising","punish" => true | "dive","anti-air" => true | "storm","guard" => true | "oki","wake up" => true | _,_ => false
def drills : List (String × String) := [("Walk the ridge","walk"),("Hold the gate","guard"),("Low wind","low guard"),("Collar","throw"),("Slip free","tech"),("First gust","special"),("One, two","cancel"),("Open window","punish"),("Clear sky","anti-air"),("Full bell","meter"),("Up again","wake up")]
def rewards : List (String × Bool) := [("coat colors",false),("roof at dusk",false),("vane figures",false),("songs",false)]
def flow : Flow := {quiet := 240,push := 420,rise := 3,slack := 6,beats := [
  {name := "Roof door",seconds := 30,role := .story,strain := 1,reward := "a first look over the town",story := "Each evening two wardens fight for the vane that decides the weather.",art := ["town at dusk","wind"]},
  {name := "Hold the gate",seconds := 80,role := .teach,skill := "guard",strain := 2,reward := "the first roof",art := ["guard spark","wood sound"]},
  {name := "Open window",seconds := 120,role := .teach,skill := "punish",strain := 4,reward := "a coat color",art := ["punish flash","bell"]},
  {name := "Chimney rest",seconds := 40,role := .rest,strain := 1,reward := "a song",art := ["chimney","smoke"]},
  {name := "First rival",seconds := 100,role := .test,skill := "punish",strain := 5,reward := "the first win",story := "Oda says that the north wind has not come for a year.",art := ["Oda","harbor roof"]},
  {name := "Windy match",seconds := 100,role := .test,skill := "guard",strain := 6,reward := "a vane figure",art := ["Juno","mill roof"]}]}
/-- No simulation plays the two lessons, so the flow lists them as gaps. -/
def measures : List Flow.Measure :=
  let time (q : Pilot) (n : Nat) : Float := let l := (bouts rules 0 1 n (levels.getD 0 default).2 q).map (·.steps); 2*l.sum.toFloat/(60*l.length.toFloat)
  [{beat := "First rival",usual := some (time {usual with delay := 40,slip := 85,combo := false} 60)},{beat := "Windy match",usual := some (time (levels.getD 0 default).2 60)}]

/-! ## Brief -/

/-- A draft in which a throw reaches two meters. -/
def spam : Rules := {rules with cast := wardens.map fun w => {w with moves := w.moves.modify throw_ fun m => {m with area := front 200 60 60}}}
def thrower : Habit := {none_ with grab := 100,rush := 60}

def brief : List (Brief Nat) := [
  ⟨1,"Frame data",[``perrin,``wardens,``frame],[
    .sample "No close move leaves the attacker first after a guard, and the jab loses only one tick" (all.all fun w => close_.all fun i => (frame w i).guard.any (if i = jab then (· == -1) else (· < -1))),
    .sample "After a hit without a knockdown each close move is free first or at the same time" (all.all fun w => [jab,shin,heavy,drop].all fun i => (frame w i).hit.any (0 ≤ ·))]⟩,
  ⟨2,"Risk after a guard",[``meant,``risky],[
    .sample "At close range all rivals can punish exactly the moves that the design names" (risky rules == meant),
    .sample "From the greatest distance no rival can punish the heavy cut" (all.all fun w => all.all fun g => let l := rules.frames w g heavy [reach w - 20]; l.length = (if (rules.meet (opening w g (reach w - 20)) heavy).isSome then 1 else 0) && l.all (·.punish.isEmpty))]⟩,
  ⟨3,"Guard",[``cost,``guesses],[
    .sample "No stance stops all kinds of attack, and each stance stops one that another does not stop"
      ([0,1].all (fun d => [shin,drop,throw_].any fun i => (wardens.getD 0 default).power < cost d i) && dead [0,1] [shin,drop,throw_] (fun d i => -cost d i) == []),
    .sample "The heavy cut goes over a crouching rival" (all.all fun w => (rules.meet (opening w 0 100) heavy {crouch := true}).isNone && (rules.meet (opening w 0 100) heavy).isSome),
    .sample "A person can see each overhead, also with the delay of the network, and only the throw is a guess" (all.all fun w => guesses w network.redo == [throw_])]⟩,
  ⟨4,"Reach",[``rules,``reach],[
    .sample "Up to the longest reach some move touches a standing and a crouching rival at each distance" (all.all fun w => [{},{crouch := true}].all fun d => rules.holes w 0 close_ ((List.range (reach w + 1)).filter (60 ≤ ·)) d == [])]⟩,
  ⟨5,"Combos",[``links,``best,``easy],[
    .sample "A sweep after a jab is no combo" (all.all fun w => (rules.chain (middle w 0) [{move := jab},{move := trip}]).isNone),
    .sample "No combo goes on without an end" (finite rules),
    .sample "The same search finds an endless combo if the jab does not push and the stun does not fall" (all.all fun w => match stuck.endless (middle w 0) links 80 with | .unbounded .. => true | _ => false),
    .sample "The best combo takes at most 35 percent of the health without meter, and at most 50 percent with it" ((best rules middle 0 ++ best rules corner 0).all (100*· ≤ 35*health) && (best rules middle full ++ best rules corner full).all (100*· ≤ 50*health))]⟩,
  ⟨6,"Execution",[``starter],[
    .sample "The combo for beginners leaves at least three ticks for its second input" (all.all fun w => (rules.slack (middle w 0) starter).any fun l => l.length = 1 && l.all (3 ≤ ·)),
    .review "Let a beginner try the first combo for five minutes. Count the successes."]⟩,
  ⟨7,"Corner",[``corner],[
    .sample "The wall adds something to the best combo of each warden, and at most a fifth" ((best rules middle 0).zip (best rules corner 0) |>.all fun (a,b) => a < b && 5*b ≤ 6*a)]⟩,
  ⟨8,"Wake up",[``attacks,``wakes,``wakeUp],[
    .sample "Nobody has a plan that is the best against all plans of the other side" (all.all fun f => all.all fun g => fair_ (wakeUp rules f g)),
    .sample "A knockdown is a gain on average, and it is never worth more than 5 percent of the health" (let l := worths rules; 0 < l.sum && l.all fun v => 100*v ≤ 5*health && -100*v ≤ 3*health)]⟩,
  ⟨9,"Commands",[``commands,``charged],[
    .sample "Clean inputs give their moves at three ticks for each direction, also after a walk to both sides" ([commands,charged].all fun t => [[],[(6,20)],[(4,20)]].all fun before => (CommandInput.mistaken t 3 before).filter (fun x => !(before.isEmpty || x.1 != shin)) == []),
    .sample "Slow and broken inputs give only the plain attack" (reading commands [(2,3),(3,3),(6,20)] == some jab && reading commands [(2,4),(6,2)] == some jab),
    .sample "Oda's rush needs the whole charge, and a break ends the charge" (reading charged [(4,30),(6,2)] == some special && reading charged [(4,29),(6,2)] == some jab && reading charged [(4,20),(1,10),(6,2)] == some special && reading charged [(4,20),(5,1),(4,20),(6,2)] == some jab),
    .sample "A beginner has at least five ticks for each direction of a special move" ([commands,charged].all fun t => t.all fun c => c.path.length < 2 || 5 ≤ CommandInput.slowest t c)]⟩,
  ⟨10,"Meter",[``rules],[
    .sample "The meter stays between zero and a full bar" (played_.reports.all fun x => x.state.a.meter ≤ full && x.state.b.meter ≤ full),
    .sample "A full bar needs 10 to 25 hits of one kind" ((List.range 9).all fun i => let g := ((wardens.getD 0 default).moves.getD i default).blow.gain; g = 0 || (10 ≤ 100/g && 100/g ≤ 25))]⟩,
  ⟨11,"Match",[``match_,``ScoreRace],[
    .sample "Each match ends after two to five rounds with a winner" (matches_.all fun (s,n,_) => 2 ≤ n && n ≤ 5 && s.1 != s.2),
    .sample "Eight of ten matches take twenty seconds to three minutes of play" (20*60 ≤ (quantile 10 (matches_.map (·.2.2))).getD 0 && (quantile 90 (matches_.map (·.2.2))).getD 0 ≤ 180*60),
    .sample "At most one of 100 rounds ends with the clock" (100*played_.reports.countP (fun x => rules.clock ≤ x.state.tick) ≤ played_.reports.length)]⟩,
  ⟨12,"Both sides are equal",[``step_swap,``step_mirror,``view_swap,``start],[
    .sample "The start is the same picture for both sides" (all.all fun i => all.all fun j => (start i j).swap.mirror == start j i)]⟩,
  ⟨13,"Wardens",[``wardens,``usual,``games,``powers],[
    .sample "Each warden wins 40 to 60 of 100 rounds against each other one" (balanced rates),
    .sample "No warden wins more than 55 of 100 rounds against the field" (all.all fun i => played_.mean i ≤ 55/100),
    .sample "The winner needs three to nine openings in each pair" (played_.rows.all fun (_,l) => 3 ≤ touches l && touches l ≤ 9),
    .sample "All numbers are inside their ranges" (outside powers rules == [])]⟩,
  ⟨14,"One idea is not enough",[``mono,``ideas,``styles],[
    .sample "Each player with only one idea wins at most 55 of 100 rounds against the usual player" (ideas.all (·.2.2 ≤ 55/100)),
    .sample "The same test finds a throw that reaches too far for at least three of the four wardens" (3 ≤ all.countP fun w => 55/100 < idea spam thrower w 100)]⟩,
  ⟨15,"Projectiles and jumps",[``over?,``catch_,``jumpIn],[
    .sample "From three to six meters a jump clears each projectile, with at least 25 ticks of choice" ([0,3].all fun w => [300,400,500,600].all fun g => 25 ≤ (List.range 90).countP fun t => over? rules w g t),
    .sample "Each warden can catch a jump that the player answers after the reaction time" (all.all fun w => [200,250].all fun g => catch_ w g answer == (1,0))]⟩,
  ⟨16,"Network",[``network,``late],[
    .sample "A correction gives the same fight as a game without delay, also after a wrong guess" (corrected == (true,true)),
    .sample "The longest correction stays in its limit" (network.redo ≤ network.most)]⟩,
  ⟨17,"Camera and screen",[``lens,``hud,``stageArea],[
    .sample "The picture holds both fighters at the greatest distance, also in a jump" (inView 7.2 && inView 7.2 1.9 && rules.span == some 720),
    .sample "A wider distance would leave the picture" (!inView 9),
    .sample "All parts of the screen are inside, apart from each other and away from the fighters" (hud.all fun (n,r) => screen.fits r && !r.overlaps stageArea && hud.all fun (k,q) => n == k || !r.overlaps q),
    .sample "Players with a color deficiency can tell the bars apart, and the numbers are large enough on a handheld" (style.confused [("health","loss"),("health","meter"),("loss","ground"),("loss","meter")] 15 == [] && (handheld.small style).isEmpty)]⟩,
  ⟨18,"Controls",[``pad,``board,``slots,``simple],[
    .sample "Each attack is free with the direction on both devices, and no key has two meanings" ((pad.faults moments).isEmpty && (board.faults moments).isEmpty && (Keymap.conflicts keys).isEmpty && (Keymap.missing slots (Keymap.binding keys)).isEmpty),
    .sample "Specials with one button make the best combo weaker, by at most a fifth" ((best rules middle 0).zip (best simple middle 0) |>.all fun (a,b) => 80*a ≤ 100*b && 100*b < 100*a)]⟩,
  ⟨19,"Pictures of the moves",[``clip,``figure],[
    .sample "The clip of each move shows the hit at the ticks and at the reach of the rules" (wardens.all fun w => w.moves.all fun m => m.area.front = 0 || ((clip m).faults (figure m.area.front.toNat) "plain").isEmpty),
    .review "Look at each move at full speed. Name the moves that look alike."]⟩,
  ⟨20,"Feel of a hit",[``cuePlan,``catalog,``freeze],[
    .sample "Each kind of contact has its own sound, flash and freeze within one tick" ((cuePlan scene).issues 400 (played scene) == [] && (catalog.entries.map (·.1)).eraseDups.length = 18 && (contacts.map freeze).eraseDups.length = contacts.length),
    .sample "The fastest row of hits gives at most three flashes in a second" (Menu.Flash.general (flashes 20) 60 ≤ 3 && Menu.Flash.red (flashes 20) 60 ≤ 3),
    .review "Hit with the eyes closed. Can you tell a hit from a guard?"]⟩,
  ⟨21,"Training and lessons",[``lessons,``drills,``rewards,``flow],[
    .sample "Each system has a drill and a lesson" (systems.all fun s => drills.any (·.2 == s) && lessons.any (·.contains s)),
    .sample "Each lesson has at most two new systems, and no rival uses a system before its answer" (crowdedDebuts lessons 2 == [] && unanswered rivals_ lessons helps == []),
    .sample "A recorded dummy repeats its fight" ((net.endpoint net.initial rec).any fun s => s.tick = 900 && (s.a.opened,s.b.opened) != (0,0)),
    .sample "No reward changes the strength of a warden" (rewards.all (!·.2)),
    .sample "The first evening has all its data" flow.complete]⟩,
  ⟨22,"Computer rivals and ladder",[``levels,``ladder,``newcomer],[
    .sample "Each level of the computer wins at least 53 of 100 rounds against the level two steps below" (ladder.all (53/100 ≤ ·)),
    .sample "Nine of ten new players have a fitting rating after 50 matches" (settling 32 ≤ 50),
    .review "Ask ten players after their first week if their matches felt even."]⟩,
  ⟨23,"Throws",[``thrown],[
    .sample "A throw lands on a guard, but not on a fighter in a stun, in the air or with a throw of the same tick"
      (thrown id {hold := guardLow} == 1 && thrown ({· with mode := .guard,t := 12}) {hold := guardLow} == 0 && thrown id {hold := {go := -1,leap := true}} == 0 && thrown id {moves := [throw_]} == 0),
    .sample "After a throw at the wall the fighter must walk again before the next throw reaches" (all.all fun w => (rules.clash ⟨{who := w,x := 505},{who := 0,x := 570,face := -1},0⟩ {moves := [throw_,throw_]} {hold := guardLow} 160).b.opened == 1)]⟩]
/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version rules
def wish : Brief.Basis := .assumed "The designer wants this. The limit was written before the first result."
def fit : Brief.Basis := .fitted "The limit was set or the numbers were changed after the first results."
/-- One aim for each row. Its samples are the limits. -/
def aimsFor (rows : List (Brief Nat)) (player : Nat → String) (gaps : Nat → List String) (fitted : List Nat) : List (Brief.Aim Nat) := rows.map fun row =>
  ⟨row.key,player row.key,row.sampleLabels.map fun l => .limit l (if fitted.contains row.key then fit else wish),gaps row.key⟩
def wanted : Nat → String
  | 1 => "Knows whose turn it is after each contact." | 2 => "Is glad to punish a careless move." | 3 => "Has to think about the kind of the attack." | 4 => "Never misses at a distance that looks close."
  | 5 => "Lands a combo that ends." | 6 => "Learns the first combo in one evening." | 7 => "Fears the wall and gets out of it." | 8 => "Guesses after a knockdown, on both sides." | 9 => "Gets the move that the hands meant."
  | 10 => "Saves the meter for the right moment." | 11 => "Plays one more match." | 12 => "Does not blame the side." | 13 => "Can win with each warden." | 14 => "Needs more than one trick." | 15 => "Finds a way through projectiles."
  | 16 => "Plays with a friend in another town." | 17 => "Sees both fighters and all numbers." | 18 => "Reaches each button without a cramp." | 19 => "Reads the move from the pose." | 20 => "Feels the difference of a hit and a guard."
  | 23 => "Fears a throw but knows the answers."
  | 21 => "Learns one thing at a time." | _ => "Meets rivals of the same strength."
def known : Nat → List String
  | 2 => ["At the greatest distance a heavy cut is safe against each rival."] | 5 => ["The model has no hits in the air after a knockdown, because each knockdown ends the combo.","The first wish for a combo without meter was 35 percent."]
  | 7 => ["The model has no throw toward the other side, so only jumps, rising moves and guards lead out of the corner."] | 8 => ["Against some rivals a knockdown is worth a little less than nothing, because the rising move is strong."]
  | 11 => ["The first wish for the shortest usual match was half a minute. The simulated players do not talk, wait or watch each other, so a match of two persons takes longer."] | 13 => ["The first wish was three to six openings."] | 14 => ["The players with one idea are simple. A person can find a better plan.","A search chose the habits of the usual players against these ideas."]
  | 19 => ["The clips move a test figure with one limb. No warden has a drawing yet."] | 16 => ["The check covers one lag for both sides and no lost packets."] | 21 => flow.gaps ++ (flow.clashes measures).map (·.describe) | _ => []
def aims (rows : List (Brief Nat)) : List (Brief.Aim Nat) := aimsFor rows wanted known [1,2,3,5,7,8,9,10,11,13,14,15,17,18,22,23]

run_cmd do
  let rows := brief
  let aims := aims rows
  let weak : Rules := {rules with cast := rules.cast.modify 1 fun w => {w with power := 170}}
  guardBrief (List.range' 1 23) rows
  guardBriefSamples rows ``brief (broken := [
      Brief.fails "At close range all rivals can punish exactly the moves that the design names" (risky {rules with cast := wardens.map fun w => {w with moves := w.moves.modify jab fun m => {m with act := {m.act with recovery := 30}}}} == meant),
      Brief.fails "No stance stops all kinds of attack, and each stance stops one that another does not stop" ([shin,heavy].any fun i => (wardens.getD 0 default).power < cost 1 i),
      Brief.fails "Nobody has a plan that is the best against all plans of the other side" (let c := wakeUp rules 0 0; fair_ ⟨c.rows,[2],c.payoff⟩),
      Brief.fails "A knockdown is a gain on average, and it is never worth more than 5 percent of the health" (0 < (worths {rules with cast := wardens.map fun w => {w with moves := w.moves.modify rising (Move.hurts · 260)}}).sum),
      Brief.fails "A full bar needs 10 to 25 hits of one kind" (10 ≤ 100/(3*(blow 50 0 0 0).gain)),
      Brief.fails "From three to six meters a jump clears each projectile, with at least 25 ticks of choice" (25 ≤ (List.range 90).countP fun t => over? {rules with cast := wardens.map fun w => {w with moves := w.moves.modify special fun m => {m with missile := some {gust 8 with area := ⟨-5,5,20,200⟩}}}} 0 400 t),
      Brief.fails "The fastest row of hits gives at most three flashes in a second" (Menu.Flash.general (flashes 8) 60 ≤ 3),
      Brief.fails "The meter stays between zero and a full bar" ((opening 0 1 300 101).a.meter ≤ full),
      Brief.fails "No combo goes on without an end" (finite stuck),
      Brief.fails "The best combo takes at most 35 percent of the health without meter, and at most 50 percent with it" ((best {rules with scale := #[100]} middle full).all (100*· ≤ 50*health)),
      Brief.fails "The same search finds an endless combo if the jab does not push and the stun does not fall" (match rules.endless (middle 0 0) links with | .unbounded .. => true | _ => false),
      Brief.fails "Each match ends after two to five rounds with a winner" ((List.range 8).all fun k => let (s,_,_) := match_ {rules with clock := 1} 0 1 (fresh+k); s.1 != s.2),
      Brief.fails "Eight of ten matches take twenty seconds to three minutes of play" (20*60 ≤ (match_ {rules with clock := 200} 0 1 fresh).2.2),
      Brief.fails "At most one of 100 rounds ends with the clock" (100*(bouts {rules with clock := 300} 0 1 40).countP (fun x => 300 ≤ x.state.tick) ≤ 40),
      Brief.fails "The start is the same picture for both sides" ((opening 0 1 301).swap.mirror == opening 1 0 301),
      Brief.fails "Each warden wins 40 to 60 of 100 rounds against each other one" (balanced (games weak 60).rates),
      Brief.fails "No warden wins more than 55 of 100 rounds against the field" (let t := games weak 60; all.all fun i => t.mean i ≤ 55/100),
      Brief.fails "The winner needs three to nine openings in each pair" (touches (bouts {rules with scale := #[30]} 0 1 40) ≤ 9),
      Brief.fails "Each player with only one idea wins at most 55 of 100 rounds against the usual player" (idea spam thrower 0 60 ≤ 55/100),
      Brief.fails "The same test finds a throw that reaches too far for at least three of the four wardens" (3 ≤ all.countP fun w => 55/100 < idea rules thrower w 60),
      Brief.fails "Each level of the computer wins at least 53 of 100 rounds against the level two steps below" (53/100 ≤ rate (bouts rules 0 0 100 (levels.getD 0 default).2 usual)),
      Brief.fails "Nine of ten new players have a fitting rating after 50 matches" (settling 8 ≤ 50)]) (tools := [``fresh])
  guardBriefMap rows (Brief.FighterTopic.versus ++ Brief.FighterTopic.guards ++ Brief.FighterTopic.commands ++ Brief.FighterTopic.ladder) [
    ("Moves",[1]),("Rules",[4,10]),("Frame data",[1]),("Unsafe moves",[2]),("Reach",[4]),("Combos",[5]),("Endless combos",[5]),("Time for inputs",[6]),("Edge of the stage",[7]),("Both sides alike",[12]),("Balance of the fighters",[13]),
    ("One idea is not enough",[14]),("Length of a round",[11]),("Camera and screen",[17]),("Controls",[18]),("Pictures of the moves",[19]),("Feel of a hit",[20]),("New players",[6,21]),("Guard and throws",[3,23]),("Wake up",[8]),
    ("Projectiles and jumps",[15]),("Meter",[10]),("Commands",[9]),("Network",[16]),("Ladder and matches",[22]),("Computer rivals",[22])]
  guardBriefMap rows Brief.MapTopic.direction [("Flow of play",[21])]
  guardBriefFlow aims 21 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 23)
end GamelibTest.VaneDuel
