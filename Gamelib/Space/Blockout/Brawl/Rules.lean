import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Solid

/-! The rules of a fight of one hero against waves of enemies: attacks with an area, curses, dashes, enemies, waves, traps, the room and the result. -/

namespace Gamelib.Blockout

/-- The places that an attack hits. `arc` covers `degrees` in front of the fighter, and `ring` covers all sides. `blast` hits around the
place of the target, up to `range` away. `line` runs from the fighter through the aim. With `moves` the fighter runs along the line.
`shot` sends `count` missiles, which lie `spread` degrees apart. A missile hits the first opponent on its way. -/
inductive Brawl.Area where
  | arc (reach degrees : Float)
  | ring (radius : Float)
  | blast (range radius : Float)
  | line (length width : Float) (moves : Bool := false)
  | shot (range speed : Float) (count : Nat := 1) (spread : Float := 0)
  deriving Repr, BEq, Inhabited

/-- A state that a hit leaves on its target for `lasts` seconds. A new hit adds a stack, up to `most`, and starts the time again. Each stack burns
`burn` health per second, takes the share `slow` of the speed and the share `weak` of the damage that the target deals, and
adds the share `soft` to the damage that the target takes. Speed and dealt damage never fall below a fifth. -/
structure Brawl.Curse where
  name : String
  lasts : Float := 4
  most : Nat := 1
  burn : Float := 0
  slow : Float := 0
  weak : Float := 0
  soft : Float := 0
  deriving Repr, BEq, Inhabited

/-- One attack. It hits `windup` seconds after its start, and the fighter rests for `recover` seconds afterwards. It is ready again `every`
seconds after its start and first ready at `first`. An enemy turns its aim after the target until `locks` seconds before the hit. A player can leave the area in
the rest of the time.
`push` moves the target away. `stagger` stops the target and breaks its attack. `against` multiplies the damage for a target with a
curse of that name. `crit` of 100 hits deal three times the damage. A hit jumps to `chain` more enemies within five meters and deals half the damage there. -/
structure Brawl.Strike where
  name : String
  area : Area
  damage : Float
  windup : Float := 0.5
  recover : Float := 0.5
  every : Float := 0
  first : Float := 0
  locks : Float := 0.3
  push : Float := 0
  stagger : Float := 0
  curses : List Curse := []
  against : List (String × Float) := []
  crit : Nat := 0
  chain : Nat := 0
  deriving Repr, BEq, Inhabited

/-- A dash crosses pits but no walls. If it would end over a pit, it ends at the last floor before. Nothing hurts the hero during the first `safe` seconds.
Each of the `charges` returns `refill` seconds after the last one. `strike` hits at the start of the dash, without a windup. -/
structure Brawl.Dash where
  length : Float := 4
  time : Float := 0.2
  safe : Float := 0.3
  charges : Nat := 1
  refill : Float := 1
  strike : Option Strike := none
  deriving Repr, BEq, Inhabited

/-- The hero prefers the first ready strike of the list that reaches an enemy. `armor` is the share of damage that it absorbs.
`leech` is the share of dealt damage that returns as health, and `feast` is the health for each kill. An enemy that a push throws against a wall takes `slam` damage. Each entry of `revive`
is the health after one defeat. -/
structure Brawl.Hero where
  health : Float := 100
  speed : Float := 6
  strikes : List Strike
  dash : Dash := {}
  armor : Float := 0
  leech : Float := 0
  feast : Float := 0
  slam : Float := 0
  revive : List Float := []
  deriving Repr, BEq, Inhabited

/-- An enemy. While it has `shell` or if it is `steady`, nothing pushes it or stops it. Damage breaks the shell first. With `keep` it walks away from a player who
comes nearer. Below a share of its health it uses the strikes of the last matching entry of `phases`. -/
structure Brawl.Enemy where
  name : String
  health : Float
  speed : Float := 4
  strikes : List Strike
  radius : Float := 0.5
  shell : Float := 0
  steady : Bool := false
  keep : Float := 0
  phases : List (Float × List Strike) := []
  deriving Repr, BEq, Inhabited

/-- Enemies that come together. The wave starts `pause` seconds after at most `after` enemies are left of the waves before. -/
structure Brawl.Wave where
  foes : List (Brawl.Enemy × Vec)
  after : Nat := 0
  pause : Float := 0.5
  deriving Repr, Inhabited

/-- A trap in the floor. It hits everybody in its zone at `first` and then each `every` seconds, also enemies. The player sees it for `warn` seconds before. -/
structure Brawl.Trap where
  name : String
  zone : Zone
  damage : Float
  every : Float := 4
  warn : Float := 1
  first : Float := 2
  deriving Repr, BEq, Inhabited

/-- A room with its fights. At most `together` enemies prepare an attack at the same time. New enemies stand still for `arrive` seconds and nobody can hit them.
An enemy that a push throws into a pit takes `fall` damage and climbs back. Each enemy starts at a random place up to `scatter` steps of one meter from its place. A fight ends after `time`
as a defeat. The room reaches `radius` meters from the start. -/
structure Brawl where
  name : String
  level : Blockout
  start : Vec
  waves : List Brawl.Wave
  traps : List Brawl.Trap := []
  together : Nat := 3
  arrive : Float := 0.8
  fall : Float := 30
  scatter : Nat := 1
  time : Float := 120
  radius : Float := 40
  deriving Repr, Inhabited

/-- A player. The player sees `notice` of 100 attacks coming and answers `react` seconds after their start. `pause` is a wait after each own strike.
This is a rule for choices and not a model of a real person. -/
structure Brawl.Pilot where
  react : Float := 0.3
  notice : Nat := 70
  pause : Float := 0
  deriving Repr, BEq, Inhabited

/-- The result of a fight. `lost` holds the damage from each kind of attack or trap, and `dealt` the damage of each own strike. `dodged` counts the hits
during a safe time, and `falls` counts the enemies in pits. -/
structure Brawl.Fight where
  won : Bool := false
  health : Float := 0
  time : Float := 0
  kills : Nat := 0
  lost : List (String × Float) := []
  dealt : List (String × Float) := []
  dashes : Nat := 0
  dodged : Nat := 0
  falls : Nat := 0
  /-- The entries of `Hero.revive` that are left. -/
  revive : List Float := []
  deriving Repr, Inhabited

namespace Brawl

/-- The greatest distance at which the area can hit. -/
def Area.range : Area → Float
  | .arc r _ => r
  | .ring r => r
  | .blast r _ => r
  | .line l _ _ => l
  | .shot r _ _ _ => r

/-- An attack from `from_` with its aim at `aim` hits a body of this radius at `p`. Missiles are not part of this test. -/
def Area.covers (a : Area) (from_ aim p : Vec) (radius : Float := 0.35) : Bool :=
  let d := (p - from_).flat
  match a with
  | .arc reach degrees => d.struck (aim - from_).flat.unit reach degrees radius
  | .ring r => d.length ≤ r + radius
  | .blast _ r => (p - aim).flat.length ≤ r + radius
  | .line length width _ =>
    let e := (aim - from_).flat.unitOr ⟨1,0,0⟩ 1e-6
    let along := d.dot e
    0 ≤ along + radius && along ≤ length + radius && (d - e.scale along).length ≤ width/2 + radius
  | .shot .. => false

/-- The same enemy with more or less health and damage, also in its later phases. The shell counts as health. -/
def Enemy.scale (f : Enemy) (health damage : Float) : Enemy :=
  let strikes (l : List Strike) := l.map fun s => {s with damage := s.damage*damage}
  {f with health := f.health*health,shell := f.shell*health,strikes := strikes f.strikes,phases := f.phases.map fun (share,l) => (share,strikes l)}

/-- The same room with stronger or weaker enemies. The traps keep their damage. -/
def scale (b : Brawl) (health damage : Float) : Brawl :=
  {b with waves := b.waves.map fun w => {w with foes := w.foes.map fun (f,p) => (f.scale health damage,p)}}

end Gamelib.Blockout.Brawl
