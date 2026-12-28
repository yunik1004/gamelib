import Gamelib.Simulation.Pitch.Basic

/-! The ball and the players in one tick: friction, fall, bounce, walls, kicks to a place, and runs with a limited speed and a limited change of speed. -/

namespace Gamelib.Pitch

/-- The part of the end line that is open, because a goal is there. -/
def Field.gap (f : Field) (at_ : Spot) (z : Int) (first : Bool) : Bool := f.goals.any fun g => match g.frame with
  | .mouth half height => g.inside = 0 && ((at_.seen first).y-g.y).natAbs ≤ half && z ≤ height
  | _ => false

/-- One tick of a free ball. The end wall does not stop a ball between the posts. -/
def Rules.roll (r : Rules) (b : Ball) : Ball := r.motion.roll r.field.toCourt (fun at_ z => r.field.gap at_ z (0 ≤ at_.x)) b
/-- The next `n` places of a free ball. The list ends when the ball rests or leaves the field. -/
def Rules.course (r : Rules) (b : Ball) (n : Nat) : Array Ball := r.motion.course r.field.toCourt (fun at_ z => r.field.gap at_ z (0 ≤ at_.x)) b n
/-- The speed of a ball that rolls to a place and arrives there with this speed. -/
def Rules.rollTo (r : Rules) (a b : Spot) (arrive : Nat) : Spot := r.motion.rollTo a b arrive
/-- The speed, also the vertical one, of a ball that flies from height `z` to a place at height `to` in `time` ticks. -/
def Rules.flyTo (r : Rules) (a : Spot) (z : Int) (b : Spot) (to : Int) (time : Nat) : Spot × Int := r.motion.flyTo a z b to time

/-- The greatest way of a player in one tick. -/
def Rules.pace (r : Rules) (m : Man) : Nat :=
  let p := m.pro.pace*m.legs/1000*m.swift/1000
  p*(if m.fast then r.stamina.boost else r.stamina.calm)/1000

/-- The nearest place where a player can stand. A net stops the players. -/
def Rules.inside (r : Rules) (first : Bool) (p : Spot) : Spot :=
  let p := r.field.clamp p
  if r.field.net.isNone then p else if first then ⟨min (-300) p.x,p.y⟩ else ⟨max 300 p.x,p.y⟩

theorem Rules.inside_holds (r : Rules) (first : Bool) (p : Spot) (h : r.field.net = none) : r.field.holds (r.inside first p) = true := by
  simp [inside,h,Momentum.Court.clamp_holds]

/-- One tick of a player: turn toward the aim and keep the limits. With `pay`, the player pays the energy of five ticks. A lame player slides to a stop. -/
def Rules.walk (r : Rules) (m : Man) (pay : Bool := true) : Man :=
  let pace := r.pace m
  let vel := Momentum.steer m.at_ m.vel (if m.lame = 0 then some m.aim else none) pace m.pro.burst
  let at_ := r.inside m.first (m.at_.add vel)
  let full := max 1 m.pro.pace
  let energy := if pay then min 100000 (m.energy+5*r.stamina.gain m.pro) - 5*r.stamina.cost m.pro (1000*vel.size/full) else min 100000 m.energy
  {m with at_,vel,energy,legs := if pay then r.stamina.speed (energy/100) else m.legs,shy := m.shy-1,lame := m.lame-1,moods := if m.moods.isEmpty then [] else m.moods.filterMap fun (x,n) => if n ≤ 1 then none else some (x,n-1),cool := if m.cool.isEmpty then m.cool else m.cool.map (·-1)}

/-- A player stays on the field without a net. -/
theorem Rules.walk_holds (r : Rules) (m : Man) (pay : Bool) (h : r.field.net = none) : r.field.holds (r.walk m pay).at_ = true := by
  simp [walk,Rules.inside_holds,h]

/-- A player never has more than a full store of energy. -/
theorem Rules.walk_energy (r : Rules) (m : Man) (pay : Bool) : (r.walk m pay).energy ≤ 100000 := by
  simp only [walk]; split <;> omega

/-- Two players who meet on their ways from `a0` and `b0` to their present places. The answer holds both players after the push and the change of speed of each one. -/
def Rules.push (r : Rules) (c : Contact) (a0 b0 : Spot) (a b : Man) : Option (Man × Man × Nat × Nat) :=
  (Momentum.collide c.bounce a0 b0 ⟨a.at_,a.vel,a.pro.mass,a.pro.girth⟩ ⟨b.at_,b.vel,b.pro.mass,b.pro.girth⟩ a.first).map fun (x,y,da,db) =>
    ({a with at_ := r.inside a.first x.at_,vel := x.vel},{b with at_ := r.inside b.first y.at_,vel := y.vel},da,db)

/-- The place and the height at which a ball crosses the net on its way from `a` at height `z` to `b` on the ground in `time` ticks. -/
def Rules.crossing (r : Rules) (a : Spot) (z : Int) (b : Spot) (time : Nat) : Int × Int := r.motion.crossing a z b time

/-- A player at the net reaches a ball that crosses it at `y` and at this height. -/
def Block.reaches (b : Block) (m : Man) (y z : Int) : Bool := m.able && m.at_.x.natAbs ≤ b.near && (m.at_.y-y).natAbs ≤ m.pro.reach && z ≤ m.pro.tall+b.jump

/-- The first moment, in ticks from now, at which a player can meet the ball on its course, and the place. Without a meeting, the end of the course counts. -/
def Rules.meet (r : Rules) (m : Man) (path : Array Ball) (now : Nat) : Nat × Spot := Id.run do
  let pace := max 1 (r.pace {m with fast := true}*9/10)
  let mut k := now
  for _ in [0:path.size] do
    if h : k < path.size then
      let b := path[k]
      if b.z ≤ m.pro.tall then
        let d := m.at_.far b.at_
        if d ≤ m.pro.reach/2+pace*(k-now) then return (k-now,b.at_)
      k := k+2
    else break
  let b := (path.back?).getD {}
  return (path.size-now+(m.at_.far b.at_)/pace+1,b.at_)

end Gamelib.Pitch
