import Gamelib.Simulation.Bout.Combo
import Gamelib.Simulation.Bout.Pilot

/-! Two small games on the engine of `Bout`: a platform fighter without health, and a duel with one button. A third pair of fighters tests guards, throws, walls and combos. -/

namespace GamelibTest.Bout
open Gamelib Gamelib.Bout

/-! ## A platform fighter: damage grows the flight, and only a fall ends the round -/

private def otter : Profile := {name := "Otter",width := 40,tall := 60,low := 40,walk := 4,back := 4,jump := ⟨14,1⟩,fly := 5,steers := true,leaps := 2,moves := #[
  {name := "Tap",act := act 3 2 8,area := ⟨0,50,10,50⟩,blow := {damage := 30,hit := 14,send := (3,5)}},
  {name := "Log",act := act 14 3 25,area := ⟨0,70,0,60⟩,blow := {damage := 120,hit := 25,send := (9,13)}},
  {name := "Splash",act := act 5 20 1,area := ⟨-20,40,-30,20⟩,blow := {damage := 60,hit := 16,send := (4,8)},air := true}]}
private def pond : Rules := {cast := #[otter,{otter with name := "Goose",light := 130}],ground := some 300,pit := 250,growth := 60,clock := 3600}
/-- The rival at the right edge has this damage and takes one hit. Then it moves to the middle and uses its second jump when it falls. Does it fall out of the picture? -/
private def out (who harm i : Nat) (back : Bool := true) : Bool :=
  let s : Scene := ⟨{who := 0,x := 200},{who,x := 250,face := -1,harm},0⟩
  let t := (List.range 400).foldl (init := s) fun (s : Scene) _ =>
    let g : Fighter := s.b
    let home := back && g.mode == .free && g.flies
    pond.step s {use := if s.tick = 0 then some i else none} {go := if home then (if g.x*g.face < 0 then (1 : Int) else -1) else 0,leap := decide (home ∧ g.vy < -6)}
  pond.fallen t.b
-- A strong hit ends the round only with enough damage, and later if the rival can jump back. A light goose falls sooner.
#guard !out 0 0 1 && out 0 400 1 && !out 0 400 0
private def limit (who : Nat) (back : Bool) : Nat := ((List.range 100).find? fun k => out who (10*k) 1 back).getD 100
#guard limit 0 false < limit 0 true && limit 1 true < limit 0 true
-- Without growth no damage is enough.
#guard !(({pond with growth := 0}.clash ⟨{who := 0,x := 0},{who := 0,x := 50,face := -1,harm := 990},0⟩ {moves := [1]} {} 400) |> fun s => pond.fallen s.b)
-- Two jumps, and no third one before the landing.
#guard ((List.range 60).foldl (fun s _ => pond.step s {leap := true} {}) (opening 0 0 200)).a.leaps ≤ 2
#guard ((List.range 13).foldl (fun s _ => pond.step s {leap := true} {}) (opening 0 0 200)).a.leaps == 2
-- The move of the air ends with the landing, and it does not start on the ground.
#guard !pond.ready (opening 0 0 100).a 2 && (pond.clash (opening 0 0 400) {hold := {leap := true},moves := [2]} {} 10).a.mode == .act

/-! ## A duel with one button: one hit wins -/

private def ronin : Profile := {name := "Reed",width := 30,tall := 170,low := 170,walk := 3,back := 4,moves := #[{name := "Cut",act := act 6 2 22,area := ⟨0,90,60,120⟩,step := 30,blow := {stand := false,crouch := false,damage := 1,down := 60}}]}
private def reeds : Rules := {cast := #[ronin],health := 1,clock := 1800}
private def cut : Plan := {name := "cut",moves := [0]}
private def bait : Plan := {name := "step back, then cut",wait := 6,hold := {go := -1},moves := [0],first := .late}
private def rest_ : Plan := {name := "wait"}
private def reedGame (gap : Nat) := reeds.guess (opening 0 0 gap) [cut,bait,rest_] [cut,bait,rest_] 60
-- Two cuts at the same time are a draw, a cut beats a player who waits, and a step back beats the cut.
#guard ((reedGame 130).payoff 0 0,(reedGame 130).payoff 0 2,(reedGame 130).payoff 1 0,(reedGame 130).payoff 0 1) == ((0,0),(1,-1),(1,-1),(-1,1))
#guard reeds.winner (reeds.clash (opening 0 0 130) cut cut 20) == none && reeds.winner (reeds.clash (opening 0 0 130) cut rest_ 20) == some true
#guard reeds.over (reeds.clash (opening 0 0 130) cut rest_ 20) && !reeds.over (reeds.clash (opening 0 0 400) cut rest_ 20)

/-! ## Guards, throws, trades, walls and combos -/

private def cook : Profile := {name := "Cook",width := 60,tall := 180,low := 110,walk := 4,back := 3,jump := ⟨19,1⟩,fly := 7,moves := #[
  {name := "Ladle",act := act 4 3 7 (some 4),area := ⟨0,95,90,120⟩,blow := {damage := 50,chip := 3,hit := 15,guard := 11,push := 20,gain := 10},into := [1,4]},
  {name := "Pan",act := act 10 4 18,area := ⟨0,135,70,120⟩,blow := {damage := 100,hit := 24,guard := 14,push := 45}},
  {name := "Mop",act := act 9 3 24,area := ⟨0,140,0,25⟩,blow := {stand := false,damage := 90,guard := 14,push := 50,down := 38}},
  {name := "Collar",act := act 5 2 30,area := ⟨0,60,60,120⟩,blow := {grab := true,damage := 120,push := 90,down := 40}},
  {name := "Plate",act := act 14 1 30,area := ⟨0,0,0,0⟩,blow := {damage := 60,hit := 24,guard := 18,push := 30},missile := some ⟨8,40,⟨-30,30,60,120⟩,200⟩},
  {name := "Lid",act := act 5 6 30,area := ⟨0,90,60,240⟩,blow := {damage := 110,down := 36},safe := (0,6)}]}
private def diner : Rules := {cast := #[cook],health := 800,wall := some 500,span := some 700,meter := 100,scale := #[100,80,60,40],decay := 3,recoil := 50}
private def near : Scene := opening 0 0 70
private def high : Order := {guard := true}
private def low_ : Order := {guard := true,crouch := true}
private def harmed (i : Nat) (d : Order) : Nat := (diner.clash near {moves := [i]} {hold := d} 60).b.harm
-- A guard stops the hit and leaves the chip damage. The low move goes through a standing guard, and the throw through each guard.
#guard harmed 0 {} == 50 && harmed 0 high == 3 && harmed 2 high == 90 && harmed 2 low_ == 0 && harmed 3 high == 120 && harmed 3 low_ == 120
-- A blow that puts down a rival over the ground does not lift one who falls beside or below it.
private def edge (x y : Int) : Fighter := ({diner with wall := none,ground := some 200,pit := 300} : Rules).suffer {who := 0,x,y,face := -1} {who := 0,x := x-60} 2 1
#guard ((edge 0 0).mode,(edge 0 0).y) == (.down,0) && ((edge 0 90).mode,(edge 0 90).y) == (.down,0) && ((edge 300 (-80)).mode,(edge 300 (-80)).y) == (.stun,-80) && ((edge 300 90).mode,(edge 300 90).y) == (.stun,90)
-- The high move goes over a crouch.
#guard (diner.meet near 5 {crouch := true}).isSome && ({diner with cast := #[{cook with low := 80}]}.meet near 0 {crouch := true}).isNone
-- Chip damage does not take the last point, but a hit does.
#guard let s : Scene := {near with b := {near.b with harm := 799}}; (diner.clash s {moves := [0]} {hold := high} 20).b.harm == 799 && diner.over (diner.clash s {moves := [0]} {} 20)
-- Equal moves trade. A strike beats a throw of the same tick, and two throws cancel each other.
#guard let e := diner.clash near {moves := [0]} {moves := [0]} 6; e.a.harm == 50 && e.b.harm == 50
#guard let e := diner.clash near {wait := 1,moves := [0]} {moves := [3]} 12; e.a.harm == 0 && e.b.harm == 50
#guard let e := diner.clash near {moves := [3]} {moves := [3]} 40; e.a.harm == 0 && e.b.harm == 0
-- The safe ticks of the last move beat a strike.
#guard let e := diner.clash near {moves := [5]} {moves := [0]} 12; e.a.harm == 0 && e.b.harm == 110
-- Two plates meet and disappear. One plate flies on, and a second one must wait for its end.
#guard let e := diner.clash (opening 0 0 500) {moves := [4]} {moves := [4]} 80; e.a.shot.isNone && e.b.shot.isNone && e.a.harm == 0 && e.b.harm == 0
#guard let e := diner.clash (opening 0 0 500) {moves := [4,4]} {} 50; e.a.shot.isSome && !diner.ready {e.a with mode := .free} 4
-- Nobody walks through the wall, through the other fighter or out of the picture.
#guard let e := diner.clash near {hold := {go := 1}} {hold := {go := -1}} 400; e.b.x == 500 && e.a.x < e.b.x && 60 ≤ gap e.a e.b
#guard let e := diner.clash (opening 0 0 690) {hold := {go := -1}} {hold := {go := -1}} 100; gap e.a e.b ≤ 700
-- At the wall the attacker takes a half of the push.
#guard let s : Scene := ⟨{who := 0,x := 430},{who := 0,x := 500,face := -1},0⟩; let e := diner.clash s {moves := [0]} {} 6; e.a.x == 420 && e.b.x == 500
-- Orders for moves that do not exist or are not paid have no effect.
#guard diner.step near {use := some 9} {} == diner.step near {} {}
#guard !({diner with cast := #[{cook with moves := cook.moves.modify 1 fun m => {m with cost := 50}}]} : Rules).ready near.a 1

/-! ## Frame data -/

-- The advantage is the stun minus the active ticks and the recovery. A later contact of the active ticks gives more.
#guard diner.advantage near 0 == some 5 && diner.advantage near 0 high == some 1 && diner.advantage near 1 low_ == some (-8)
#guard diner.advantage (opening 0 0 400) 0 == none
#guard (diner.frame near 1) == ⟨70,some 11,some 2,some (-8),[0,5]⟩
-- The collar is fast enough, but too short after the push. From farther away no move reaches.
#guard (diner.frames 0 0 1 [70,110,164,170]).map (fun f => (f.gap,f.punish)) == [(70,[0,5]),(110,[]),(164,[])]
#guard diner.unsafe_ 0 0 [70] == [1,2,4] && diner.holes 0 0 [0,1] [70,120,160,170] == [170]
-- A move that touches nobody has no punishers, so ask for the touch first.
#guard diner.punishers (opening 0 0 400) 1 high == [] && (diner.meet (opening 0 0 400) 1 high).isNone
-- The view of a slow player hides young moves and shows older ones.
#guard let e := diner.clash near {moves := [2]} {} 5; (e.a.known 6).mode == .free && (e.a.known 5).mode == .act && e.a.known 6 == ({e.a with move := 1} : Fighter).known 6

/-! ## Combos -/

private def links : List Link := (List.range 6).map fun i => {move := i}
#guard (diner.best? near links).any fun (d,l) => (diner.chain near l).any (·.b.harm == d)
#guard (diner.endless near links) matches .longest ..
-- Without a push and without stun decay the same search finds an endless combo.
private def endless_ : Rules := {diner with decay := 0,cast := #[{cook with moves := cook.moves.modify 0 fun m => {m with blow := {m.blow with push := 0}}}]}
#guard (endless_.endless near links) matches .unbounded ..
-- A cancel makes the combo. Without the cancel list the pan comes too late.
#guard (diner.chain near [{move := 0},{move := 1}]).isSome && (diner.chain near [{move := 1},{move := 1}]).isNone
#guard (diner.slack near [{move := 0},{move := 1}]) == some [3] && (diner.slack near [{move := 1},{move := 1}]) == none && diner.slack near [] == some []
-- The stage has two alike sides.
example (s : Scene) (a b : Order) : diner.step s.swap b a = (diner.step s a b).swap := step_swap ..
example (s : Scene) (a b : Order) : pond.step s.mirror a b = (pond.step s a b).mirror := step_mirror ..

/-! ## The same player in each of the three games -/

/-- Walk to the rival and use a move in reach. On a stage with an edge, jump back to the middle. -/
private def simple (r : Rules) (f g : Fighter) : List (Nat × Order) :=
  if f.flies && r.ground.isSome then [(1,{go := if f.x*f.face < 0 then 1 else -1,leap := decide (f.vy < -6)})] else
  (3,{go := 1}) :: (3,{guard := true}) :: ((List.range (r.profile f).moves.size).filter fun i => ahead f g < (r.move f i).area.front + (r.profile g).width/2).map fun i => (2,{use := some i,guard := true})
private def quickly : Pilot := {mix := simple,delay := 8,slip := 0}
private def slowly : Pilot := {mix := simple,delay := 40,slip := 80,combo := false}
private def played (r : Rules) (gap : Nat) (p q : Pilot) : List (Lab.Run Scene) := r.rounds (opening 0 0 gap) p q 100 5000
-- A quick player without mistakes beats a slow one, and rounds end before the clock in most cases.
#guard [(diner,300),(pond,200)].all fun (r,gap) => 70 ≤ 100*Lab.rate (played r gap quickly slowly)
-- In the duel the cut takes six ticks. Nobody can see it in time, so a quick reaction does not help.
#guard let x := 100*Lab.rate (played reeds 300 quickly slowly); 35 ≤ x && x ≤ 65
#guard [(diner,300),(reeds,300),(pond,200)].all fun (r,gap) => (played r gap quickly slowly).countP (fun x => r.clock ≤ x.state.tick) ≤ 10

end GamelibTest.Bout
