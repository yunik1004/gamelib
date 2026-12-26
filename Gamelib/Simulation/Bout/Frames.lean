import Gamelib.Simulation.Bout.Basic
import Gamelib.Simulation.Strategy

/-! Frame data of a fighting game, read from the engine: advantage on hit and on guard, unsafe moves, who can punish at which distance, and the payoff table of a wake up or of another guess.

Nobody types these numbers. Each one is the result of a short scripted fight with `Rules.step`, so it follows the move data. A result holds for the scene of the script. Ask for all distances that
matter. -/

namespace Gamelib.Bout
variable (r : Rules)

/-- When a script may start a move. `hurt` waits for a stun of the rival, and `late` also for the recovery of a move or a landing. -/
inductive Cue where | now | hurt | late deriving Repr, DecidableEq, Inhabited
def Rules.cued (g : Fighter) : Cue → Bool
  | .now => true
  | .hurt => g.mode == .stun
  | .late => g.mode == .stun || g.mode == .land || (g.mode == .act && (r.move g g.move).act.startup + (r.move g g.move).act.active ≤ g.t)

/-- A script for one side: `hold` an order for `wait` ticks, then use the moves in turn, each as soon as the rules and the cue allow it. The order `hold` stays between the moves and after them. -/
structure Plan where
  name : String := ""
  wait : Nat := 0
  hold : Order := {}
  moves : List Nat := []
  first : Cue := .now
  next : Cue := .now
  deriving Repr, Inhabited

/-- The order of the script and the number of its used moves. `n` moves are used, and `t` ticks have passed. -/
def Rules.follow (p : Plan) (f g : Fighter) (t n : Nat) : Order × Nat := match p.moves[n]? with
  | some i => if p.wait ≤ t && r.ready f i && r.cued g (if n = 0 then p.first else p.next) then ({p.hold with use := some i},n+1) else (p.hold,n)
  | none => (p.hold,n)

/-- Two scripts against each other, until `stop` holds or `ticks` have passed. -/
def Rules.clash (s : Scene) (p q : Plan) (ticks : Nat) (stop : Scene → Bool := fun _ => false) : Scene := go ticks 0 s 0 0
where go : Nat → Nat → Scene → Nat → Nat → Scene
  | 0,_,s,_,_ => s
  | k+1,t,s,n,m => if stop s then s else
    let (oa,n) := r.follow p s.a s.b t n
    let (ob,m) := r.follow q s.b s.a t m
    go k (t+1) (r.step s oa ob) n m

/-! ## One contact -/

/-- The first tick after the start in which the move touches the rival, who holds the order `d`. The scene is the one after that tick. `none` means that the move does not touch within `most` ticks. -/
def Rules.meet (s : Scene) (i : Nat) (d : Order := {}) (most : Nat := 400) : Option Scene :=
  let e := r.clash s {moves := [i]} {hold := d} most fun t => s.b.opened < t.b.opened || t.b.mode == .guard
  if s.b.opened < e.b.opened || e.b.mode == .guard then some e else none

/-- The fighter can start a move of the ground. -/
def Fighter.idle (f : Fighter) : Bool := f.mode == .free && !f.flies
/-- Ticks until each fighter can act again, up to `most`. -/
def Rules.rest (s : Scene) (d : Order := {}) (most : Nat := 400) : Nat × Nat := go most 0 s none none
where go : Nat → Nat → Scene → Option Nat → Option Nat → Nat × Nat
  | 0,_,_,a,b => (a.getD most,b.getD most)
  | k+1,t,s,a,b =>
    let a := a.or (if s.a.idle then some t else none)
    let b := b.or (if s.b.idle then some t else none)
    match a,b with | some x,some y => (x,y) | _,_ => go k (t+1) (r.step s {} d) a b
/-- The ticks by which the attacker is free before the rival after a contact. A negative number belongs to the rival. With the order `d` the rival can guard. -/
def Rules.advantage (s : Scene) (i : Nat) (d : Order := {}) : Option Int := (r.meet s i d).map fun e => let (a,b) := r.rest e d; (b : Int) - a

/-- Does the move `j` of the rival hit, before the attacker can act again? The rival acts as soon as possible. The scene is the one after the contact. -/
def Rules.answers (e : Scene) (j : Nat) (most : Nat := 120) : Bool := go most e 0
where go : Nat → Scene → Nat → Bool
  | 0,_,_ => false
  | k+1,s,n => !s.a.idle && (let (o,n) := r.follow {moves := [j]} s.b s.a 0 n; let t := r.step s {} o; s.a.opened < t.a.opened || go k t n)
/-- The moves with which the rival can punish this move after a guard. The list is empty if the move does not touch. -/
def Rules.punishers (s : Scene) (i : Nat) (d : Order) : List Nat := match r.meet s i d with
  | some e => (List.range (r.profile e.b).moves.size).filter (r.answers e)
  | none => []

/-- A line of the frame data at one distance: the tick of the contact, the advantage on a hit and on a guard, and the punishers after the guard. The guard is the first one of `stands` that stops the
move. -/
structure Frame where
  gap : Nat
  touch : Option Nat
  hit : Option Int
  guard : Option Int
  punish : List Nat
  deriving Repr, DecidableEq, Inhabited
def stands : List Order := [{guard := true},{guard := true,crouch := true}]
/-- The first guard that stops the move in this scene. -/
def Rules.guarded (s : Scene) (i : Nat) : Option Order := stands.find? fun d => (r.meet s i d).any (·.b.mode == .guard)
/-- The scene `s` gives the fighters, their meters and their distance. -/
def Rules.frame (s : Scene) (i : Nat) : Frame :=
  let d := r.guarded s i
  ⟨gap s.a s.b,(r.meet s i).map fun e => e.tick - s.tick,r.advantage s i,d.bind fun d => r.advantage s i d,(d.map (r.punishers s i)).getD []⟩
/-- The frame data of the move `i` of `who` against `rival`, for each distance at which the move touches a standing rival. -/
def Rules.frames (who rival i : Nat) (gaps : List Nat) (meter : Nat := 0) : List Frame :=
  (gaps.map fun g => r.frame (opening who rival g meter meter) i).filter (·.touch.isSome)

/-- Moves that the rival can punish at each distance (`all := true`), or at one or more of them. -/
def Rules.unsafe_ (who rival : Nat) (gaps : List Nat) (all : Bool := false) (meter : Nat := 0) : List Nat :=
  (List.range (r.cast.getD who default).moves.size).filter fun i => let l := r.frames who rival i gaps meter
    !l.isEmpty && if all then l.all (!·.punish.isEmpty) else l.any (!·.punish.isEmpty)
/-- Distances at which none of the moves touches the rival. -/
def Rules.holes (who rival : Nat) (moves gaps : List Nat) (d : Order := {}) : List Nat := gaps.filter fun g => moves.all fun i => (r.meet (opening who rival g) i d).isNone

/-! ## Guesses: a wake up, a corner, two fighters at close range -/

/-- The result of two scripts for the first side: damage given minus damage taken. -/
def Rules.worth (s : Scene) (p q : Plan) (ticks : Nat) : Int := let e := r.clash s p q ticks; ((e.b.harm : Int) - s.b.harm) - ((e.a.harm : Int) - s.a.harm)
/-- The payoff table of a guess. The engine plays each script against each other one. -/
def Rules.guess (s : Scene) (mine theirs : List Plan) (ticks : Nat) : Contest Nat Nat :=
  let t := (mine.map fun p => (theirs.map fun q => r.worth s p q ticks).toArray).toArray
  ⟨List.range mine.length,List.range theirs.length,fun i j => let v : Rat := (t.getD i #[]).getD j 0; (v,-v)⟩
/-- The scene in which the rival lies at this distance and gets up after `left` ticks. -/
def Scene.fallen (s : Scene) (left : Nat) : Scene := {s with b := {s.b with mode := .down,t := left}}

/-! ## The view of a player with a slow reaction -/

/-- What a rival knows of this fighter with a reaction of `delay` ticks. A younger move looks like a free fighter, and a younger projectile is not there. -/
def Fighter.known (f : Fighter) (delay : Nat) : Fighter :=
  let f := if f.mode == .act && f.t < delay then {f with mode := .free,t := 0,move := 0,touched := false} else f
  {f with shot := f.shot.filter fun s => delay ≤ s.t}

theorem known_zero (f : Fighter) : f.known 0 = f := by
  cases f; rename_i shot _ _ _ _; cases shot <;> simp [Fighter.known]
/-- The view does not tell which young move it is. -/
theorem known_young {f : Fighter} {delay : Nat} (i j : Nat) (act : f.mode = .act) (young : f.t < delay) :
    ({f with move := i} : Fighter).known delay = ({f with move := j} : Fighter).known delay := by simp [Fighter.known,act,young]

end Gamelib.Bout
