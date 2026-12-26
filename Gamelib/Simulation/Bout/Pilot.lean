import Gamelib.Simulation.Bout.Frames
import Gamelib.Verification.Balance.Players

/-! A computer player for each game of `Bout`, with a reaction time and mistakes. It is a `Lab.Player`, so all tools for players and rates work with it.

The player sees the rival through `Fighter.known`. It guards a move that it can see, answers a rival who cannot act, and goes on after a hit. For the last two it tries the moves in the engine, so it
needs no list of roles for the moves. In all other moments it draws an order from `mix`, a list of weights that belongs to your game. A result says how these players do, not how persons do. -/

namespace Gamelib.Bout
open Lab
variable (r : Rules)

structure Pilot where
  /-- Ticks from the start of a move, a jump or a projectile to the first answer. -/
  delay : Nat := 18
  /-- Percent for each chance to miss it, and for the wrong guard. -/
  slip : Nat := 20
  /-- Continue after a hit. -/
  combo : Bool := true
  /-- Ticks between two draws, and between two tries to answer. -/
  every : Nat := 5
  /-- Weights of the orders for this player and the known rival. -/
  mix : Rules → Fighter → Fighter → List (Nat × Order) := fun _ _ _ => []
  /-- Plans against a rival who cannot act, next to all moves alone. Plans with a jump and combos belong here. -/
  answers : List Plan := []
instance : Inhabited Pilot := ⟨{}⟩

/-- The order that keeps the present walk and stance. -/
def Fighter.same (f : Fighter) : Order := {go := if 0 < f.vx*f.face then 1 else if f.vx*f.face < 0 then -1 else 0,crouch := f.low,guard := f.guards || f.mode == .guard}
/-- The plan with the greatest result against a rival who cannot act, from now to the first contact. A plan of several moves goes on after it, so the damage of its combo counts. `none` means that no
plan of the list hits in `ticks` ticks before the rival can act again. -/
def Rules.answer (me rival : Fighter) (l : List Plan) (ticks : Nat := 50) : Option Plan :=
  let s : Scene := ⟨me,rival,0⟩
  (l.foldl (init := (none,0)) fun (best : Option Plan × Int) p =>
    let leaps := p.hold.leap || p.wait != 0
    let m := p.moves.head?.map (r.move me)
    -- A close move that ends before the rival is no try.
    let short := match m with | some m => !leaps && m.missile.isNone && m.area.front + m.step + (r.profile rival).width + (r.move rival rival.move).step < gap me rival | none => true
    let ok := !short && match p.moves with | i :: _ => leaps || r.ready me i | [] => false
    let most := match m with | some m => if leaps || 1 < p.moves.length || m.missile.isSome then ticks else min ticks (m.act.startup+m.act.active+1) | none => 0
    if !ok then best else
    let e := r.clash s p {} most fun t => t.b.idle || me.opened < t.a.opened || (p.moves.length ≤ 1 && rival.opened < t.b.opened)
    let v := ((e.b.harm : Int) - rival.harm) - ((e.a.harm : Int) - me.harm)
    if best.2 < v then (some p,v) else best).1
def Rules.single (f : Fighter) : List Plan := (List.range (r.profile f).moves.size).map fun i => {moves := [i]}

/-- What a player sees: the own fighter now, the rival with the delay of the player, and the clock. -/
structure View where
  me : Fighter
  rival : Fighter
  tick : Nat
  delay : Nat := 0
  deriving Repr, Inhabited
def Scene.view (s : Scene) (late : Nat) (first : Bool) : View := let (f,g) := if first then (s.a,s.b) else (s.b,s.a); ⟨f,g.known late,s.tick,late⟩

/-- The next order of this player. -/
def Rules.think (p : Pilot) (v : View) (m : Mind) : Option Order × Mind :=
  let (me,rival) := (v.me,v.rival)
  -- A fighter who just got free decides at once.
  let attempt := v.tick % p.every = 0 || (me.mode == .free && me.t = 0)
  let low (i : Nat) : Bool := !(r.move rival i).blow.stand
  let miss : Unit → Bool × Mind := fun _ => let (n,m) := m.roll 100; (n < p.slip,m)
  let draw (m : Mind) : Option Order × Mind := (Player.weighted fun _ : Unit => p.mix r me rival).choose () m
  if me.mode == .act then
    if p.combo && attempt && (me.touched || (r.move me me.move).early) && rival.mode == .stun && (r.move me me.move).act.canCancel me.t then
      let (miss,m) := miss ()
      ((if miss then none else r.answer me rival ((r.move me me.move).into.map fun i => {moves := [i]}) 30).map fun q => {use := q.moves.head?},m)
    else (none,m)
  else if me.mode != .free then (some me.same,m)
  else if me.flies then (if me.vy < 0 && attempt then (r.answer me rival (r.single me) 25).map fun q => {use := q.moves.head?} else none,m)
  else
    let coming := rival.mode == .act && rival.t < (r.move rival rival.move).act.startup + (r.move rival rival.move).act.active
    if attempt && (r.cued rival .late || (rival.flies && v.delay ≤ rival.t)) then
      let (miss,m) := miss ()
      match (if miss then none else r.answer me rival (r.single me ++ p.answers)) with
      | some q => (some (if q.wait = 0 && !q.hold.leap then {q.hold with use := q.moves.head?} else q.hold),m)
      | none => draw m
    else if coming && (r.move rival rival.move).missile.isNone && ahead rival me < (r.move rival rival.move).area.front + (r.move rival rival.move).step + (r.profile me).width then
      if attempt || !me.guards then let (miss,m) := miss (); (some {guard := true,crouch := low rival.move != miss},m) else (some me.same,m)
    else if attempt then draw m
    else (some me.same,m)

/-- The pilot as a player of `Lab.Game`. Use its tools to compare players, such as `Lab.Arena.ideas`. -/
def Rules.player (p : Pilot) (name : String := "") : Player View Order := {name,choose := r.think p,late := p.delay}
/-- The rules as a game of both players at the same time. A player who gives no order guards low. -/
def Rules.game : Game Scene Order View where
  turn _ := .both
  view first s := s.view 0 first
  step s x y d := let rest : Order := {crouch := true,guard := true}; (r.step s (x.getD rest) (y.getD rest),d)
  over s := if r.over s then some (match r.winner s with | some b => .won b | none => .draw) else none
  lead s := (s.b.harm : Int) - s.a.harm
  past := some fun late first s => s.view late first
/-- Rounds from one scene. `every` is the distance of the entries of the lead in ticks. Both seats are alike by `step_swap`, so one seat is enough. -/
def Rules.arena (s : Scene) (every : Nat := 180) : Arena Scene Order View := {game := r.game,start := fun d => (s,d),limit := r.clock+1,every}
/-- Rounds with their last scenes, for the seeds from `first` on. -/
def Rules.rounds (s : Scene) (p q : Pilot) (n first : Nat) : List (Run Scene) := let g := r.arena s; plays n (g.play (r.player p) (r.player q)) first

/-- The view of the second player is the one of the first player in the exchanged scene, so no player can know its seat. -/
theorem view_swap (s : Scene) (late : Nat) (first : Bool) : s.swap.view late first = s.view late !first := by cases first <;> rfl

end Gamelib.Bout
