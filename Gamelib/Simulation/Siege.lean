import Gamelib.Space.Road
import Gamelib.Time.Spacetime.Basic

/-! Towers against waves of enemies, one tick at a time in whole numbers.

A designer writes enemies, towers, skills, waves and maps as data. `Rules` holds the few parts that need a function: where an enemy walks, what damage passes and which enemy a tower takes.
So one engine plays fixed roads, walls that change the way, towers that help their neighbors and enemies without any road. `Gamelib.Simulation.Siege.Ways` has rules for these cases.

`Siege.step` plays one tick. `run_append` and `run_frames` prove that pauses and double speed change nothing. `account` explains each coin, and `pace_pos` proves that no slow stops an enemy.
All results are exact and repeat on each machine. Lengths are centimeters, and the designer chooses the length of a tick.

Limits: damage arrives in the tick of the shot. Enemies do not push each other. A skill stands for a hero, because no unit of the player walks. -/

namespace Gamelib.Siege

/-- A place on the ground in centimeters. -/
abbrev Cell := Int × Int

def Cell.within (a b : Cell) (r : Nat) : Bool := (a.1-b.1)*(a.1-b.1)+(a.2-b.2)*(a.2-b.2) ≤ ((r*r : Nat) : Int)
def Cell.far (a b : Cell) : Nat := ((a.1-b.1)*(a.1-b.1)+(a.2-b.2)*(a.2-b.2)).toNat.sqrt

/-- A way as places with `grain` centimeters between them. -/
structure Way where
  points : Array Cell
  grain : Nat := 50
  deriving Repr, DecidableEq, Inhabited

def Way.length (w : Way) : Nat := w.points.size*w.grain
/-- The place after `gone` centimeters. After the end it is the last place. -/
def Way.at_ (w : Way) (gone : Nat) : Cell := (w.points[min (gone/w.grain) (w.points.size-1)]?).getD (0,0)
/-- Join corners with lines. A line can lose one centimeter, because its length is a whole number. -/
def Way.through (corners : List Cell) (grain : Nat := 50) : Way := Id.run do
  let mut out := #[]
  let mut carry := 0
  if grain = 0 then return ⟨#[],1⟩
  for (a,b) in corners.zip (corners.drop 1) do
    let n := a.far b
    let mut s := carry
    for _ in [0:n/grain+1] do
      if n ≤ s then break
      out := out.push (a.1+(b.1-a.1)*s/n,a.2+(b.2-a.2)*s/n)
      s := s+grain
    carry := s-n
  return ⟨out,grain⟩
/-- The middle line of a road. The height does not count. -/
def Way.ofRoad (l : Road.Lane) (grain : Nat := 50) : Way := ⟨(l.grid (grain.toFloat/100)).map fun p => (p.1,p.2.1),max 1 grain⟩

/-! ## Data of a game -/

/-- An enemy that strikes stands still while a tower with health is in range, and hits the nearest one. -/
structure Strike where
  damage : Nat
  every : Nat
  range : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `speed` counts centimeters for each tick. `cost` is the number of lives that a leak takes. `layer` is a free word such as "air". `taken` gives the percent of damage that passes for each kind, and 100 for a kind without an entry.
`moods` holds pairs: below this percent of its health the enemy walks with this percent of its speed. The last fitting pair counts. -/
structure Foe where
  name : String
  health : Nat
  speed : Nat
  bounty : Nat
  cost : Nat := 1
  layer : String := "ground"
  taken : List (String × Nat) := []
  moods : List (Nat × Nat) := []
  strike : Option Strike := none
  deriving Repr, DecidableEq, Inhabited
def Foe.takes (f : Foe) (harm : String) : Nat := (f.taken.lookup harm).getD 100

/-- `slow` is a percent of the speed for `hold` ticks. -/
structure Effect where
  damage : Nat := 0
  harm : String := ""
  slow : Nat := 0
  hold : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Which enemies one shot hits. `ball` adds all enemies near the target. `all` takes all enemies in range. `chain` jumps up to `count` times to the nearest enemy that it has not hit, at most `jump` centimeters far, and each jump keeps `keep` percent of the damage. -/
inductive Spread where
  | one
  | ball (radius : Nat)
  | all
  | chain (count jump keep : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The enemy that a tower takes: the least way to the goal, the longest one, the greatest or the least health, or the least distance to the tower. -/
inductive Aim where | first | last | strong | weak | near deriving Repr, DecidableEq, Inhabited

/-- What a tower gives to other towers in its range, in percent of their numbers. `pace` over 100 makes them shoot more often. Of several auras the best one counts for each number, so they do not add up. -/
structure Aura where
  damage : Nat := 100
  range : Nat := 100
  pace : Nat := 100
  deriving Repr, DecidableEq, Inhabited

/-- One stage of a tower. It shoots each `every` ticks. Zero means that it never shoots, as a wall or a drum does. `income` is gold at the end of each wave. A stage without `health` cannot be hit. -/
structure Stage where
  name : String
  price : Nat
  every : Nat := 0
  range : Nat := 0
  effect : Effect := {}
  spread : Spread := .one
  aim : Aim := .first
  layers : List String := ["ground"]
  aura : Option Aura := none
  income : Nat := 0
  health : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- `next` lists for each stage the stages that an upgrade can reach, so upgrades can form any tree. A tower starts with stage zero. A tower that `blocks` stands in the way of enemies, if the rules look at it. -/
structure Tower where
  name : String
  stages : Array Stage
  next : List (List Nat) := []
  blocks : Bool := false
  deriving Repr, DecidableEq, Inhabited
def Tower.stage (t : Tower) (k : Nat) : Stage := (t.stages[k]?).getD default

/-- A skill of the player works at any place and rests for `wait` ticks after a use. -/
structure Skill where
  name : String
  effect : Effect
  spread : Spread := .ball 200
  wait : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `count` enemies with `gap` ticks between them, `delay` ticks after the start of the wave. `foe` and `way` are positions in the lists of the game and of the map. Each pack has its own clock, so packs can overlap. -/
structure Pack where
  foe : Nat
  way : Nat := 0
  count : Nat := 1
  gap : Nat := 1
  delay : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A map. `pads` are the places for towers. `growth` is the percent of health that each wave adds to the wave before, and `power` is the percent of the listed health. `offer` limits the towers, and an empty list allows all of them.
`stars` lists the lives that a player must keep for each star. -/
structure Field where
  name : String := ""
  ways : List Way := []
  pads : Array Cell
  waves : List (List Pack)
  gold : Nat
  lives : Nat := 20
  growth : Nat := 0
  power : Nat := 100
  offer : List Nat := []
  stars : List Nat := [1]
  deriving Repr, DecidableEq, Inhabited

end Siege

/-- The rules of all maps. A sale returns `refund` percent of all prices of a tower. The player gets `clear` gold after each wave. The next wave comes `rest` ticks after the last enemy. A player who calls it before that gets `early` gold, and it comes after `ready` ticks.
No slow takes more than `slowest` percent of the speed. -/
structure Siege where
  foes : List Siege.Foe
  towers : List Siege.Tower
  skills : List Siege.Skill := []
  refund : Nat := 60
  clear : Nat := 0
  rest : Nat := 50
  early : Nat := 0
  ready : Nat := 10
  slowest : Nat := 80
  deriving Repr, DecidableEq, Inhabited

namespace Siege
def tower (g : Siege) (k : Nat) : Tower := (g.towers[k]?).getD default

/-! ## The state of a game -/

/-- `long` is the length of the first way of this enemy. `gone` counts from the start of the present way. -/
structure Walker where
  foe : Foe
  way : Way
  at_ : Cell
  gone : Nat := 0
  long : Nat := 0
  health : Nat
  full : Nat
  slow : Nat := 0
  until_ : Nat := 0
  ready : Nat := 0
  deriving Repr, Inhabited
/-- Centimeters to the goal. -/
def Walker.rest (w : Walker) : Nat := w.way.length-w.gone

/-- A tower on a pad. `boost` holds what auras give, and `reach` is the range with it. -/
structure Post where
  pad : Nat
  at_ : Cell
  tower : Nat
  level : Nat := 0
  stage : Stage
  spent : Nat
  ready : Nat := 0
  hurt : Nat := 0
  boost : Aura := {}
  reach : Nat := 0
  deriving Repr, Inhabited

inductive Act where
  | build (tower : Nat)
  /-- Change to this stage of the tree. -/
  | up (stage : Nat)
  | sell
  deriving Repr, DecidableEq, Inhabited
structure Order where
  pad : Nat
  act : Act
  deriving Repr, DecidableEq, Inhabited
/-- What a player can do in one tick. `call` asks for the next wave after the last enemy of this wave has entered. -/
inductive Command where
  | order (o : Order)
  | cast (skill : Nat) (at_ : Cell)
  | call
  deriving Repr, DecidableEq, Inhabited

/-- Orders of the player with their money. -/
inductive Deal where
  | built (pad tower price : Nat)
  | raised (pad stage price : Nat)
  | sold (pad back : Nat)
  /-- Not enough gold, no such pad or stage, or a tower that would close the last way. -/
  | refused (o : Order)
  deriving Repr, DecidableEq, Inhabited
def Deal.gold : Deal → Int | .built _ _ p | .raised _ _ p => -(p : Int) | .sold _ b => b | .refused _ => 0

inductive Event where
  | began (wave : Nat)
  | entered (foe : String)
  /-- `hits` counts the enemies, and `dealt` is the health that they lost. -/
  | shot (pad tower stage hits dealt : Nat)
  | cast (skill hits dealt : Nat)
  | slain (foe : String) (bounty : Nat)
  | leaked (foe : String) (cost : Nat)
  | struck (pad damage : Nat)
  | fell (pad : Nat)
  /-- The end of a wave. `gold` is the money before the reward. -/
  | cleared (wave gold reward : Nat)
  | won
  | lost
  deriving Repr, DecidableEq, Inhabited
/-- The gold that an event brings. -/
def Event.gain : Event → Nat | .slain _ b => b | .cleared _ _ r => r | _ => 0

/-- `land` is what the rules know about the ground, for example the distances in a maze. `begins` is the tick in which the present wave starts. `over` tells whether a finished game was won. -/
structure World (S : Type) where
  time : Nat := 0
  gold : Nat
  lives : Nat
  wave : Nat := 0
  begins : Nat
  queue : List (Nat × Foe × Nat)
  /-- The waves that come later. -/
  later : List (List (Nat × Foe × Nat))
  walkers : Array Walker := #[]
  posts : Array Post := #[]
  /-- The tick from which each skill can be used. -/
  skills : Array Nat
  casts : List (Nat × Cell) := []
  called : Bool := false
  land : S
  over : Option Bool := none
  deriving Repr, Inhabited

/-- The parts of a game that a designer writes as functions. `S` is the type of the knowledge about the ground.
* `survey` reads the ground from the pads and the towers on them. With `live` it runs again after each change of the towers, and enemies then take a new way with `again`.
* `enter` gives the way of a new enemy from a gate. An enemy without a way does not enter.
* `fits` and `again` protect the game from a closed way: an order is refused if `fits` is false or if an enemy on the ground has no way.
* `hurt` is the health that an effect takes. `merge` joins a running slow with a new one, in this order.
* `rank` compares enemies for a tower. The greatest number is the target, and the oldest enemy wins a tie. -/
structure Rules (S : Type) where
  survey : List (Nat × Tower) → S
  enter : S → Nat → Foe → Option Way
  live : Bool := false
  fits : S → Bool := fun _ => true
  again : S → Foe → Cell → Option Way := fun _ _ _ => none
  hurt : Foe → Effect → Nat := fun f e => if e.damage = 0 then 0 else max 1 (e.damage*f.takes e.harm/100)
  merge : Nat → Nat → Nat := max
  rank : Post → Walker → Int := fun p w => match p.stage.aim with
    | .first => -(w.rest : Int)
    | .last => w.rest
    | .strong => w.health
    | .weak => -(w.health : Int)
    | .near => -(p.at_.far w.at_ : Int)

/-- Centimeters in one tick. A slow never stops an enemy that can walk. -/
def pace (speed slow slowest : Nat) : Nat := if speed = 0 then 0 else max 1 (speed*(100-min slow slowest)/100)
theorem pace_pos {speed slow slowest : Nat} (h : 0 < speed) : 0 < pace speed slow slowest := by unfold pace; split <;> omega
/-- No slow takes more than the limit of the rules. -/
theorem pace_least {speed slow slowest : Nat} : speed*(100-slowest)/100 ≤ pace speed slow slowest := by
  unfold pace
  split
  · simp_all
  · exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) (Nat.le_max_right ..)

/-! Parallel games share the data of the designer. Lean counts the users of each value, and eight tasks that count the same value wait for each other. So each game makes its own copy of the values that it reads in every tick. The copies equal their originals. -/
@[noinline] private def same {A : Type} (a : A) : A := a
private def Way.copy (w : Way) : Way := ⟨w.points.map fun p => (same p.1,same p.2),same w.grain⟩
private theorem Way.copy_eq (w : Way) : w.copy = w := by simp [copy,same]
private def Foe.copy (f : Foe) : Foe := {f with health := same f.health, taken := f.taken.map fun p => (p.1,same p.2), moods := f.moods.map fun p => (same p.1,same p.2)}
private theorem Foe.copy_eq (f : Foe) : f.copy = f := by simp [copy,same]
private def Stage.copy (s : Stage) : Stage :=
  {s with price := same s.price, effect := {s.effect with damage := same s.effect.damage}, layers := s.layers.map same}
private theorem Stage.copy_eq (s : Stage) : s.copy = s := by
  have : s.layers.map same = s.layers := List.map_id _
  simp [copy,this,same]

variable {S : Type}

/-- The enemies of a wave with their ticks, in the order of the ticks. -/
def spawns (g : Siege) (f : Field) (k : Nat) (wave : List Pack) : List (Nat × Foe × Nat) :=
  (wave.flatMap fun p => match g.foes[p.foe]? with
    | none => []
    | some foe => (List.range p.count).map fun i => (p.delay+i*p.gap,{foe with health := foe.health*f.power*(100+f.growth)^k/100^(k+1)},p.way)).mergeSort fun a b => a.1 ≤ b.1

def start (g : Siege) (r : Rules S) (f : Field) : World S :=
  let waves := f.waves.zipIdx.map fun (w,k) => g.spawns f k w
  {gold := f.gold, lives := f.lives, begins := g.rest, queue := waves.headD [], later := waves.drop 1, skills := (g.skills.map fun _ => 0).toArray, land := r.survey []
   over := if f.waves.isEmpty then some true else none}

/-! ## Orders -/

/-- Give each tower the best aura in whose range it stands. A tower does not help itself. -/
def settle (posts : Array Post) : Array Post :=
  if posts.all (·.stage.aura.isNone) then posts.map fun p => {p with boost := {}, reach := p.stage.range} else posts.map fun p =>
    let boost := posts.foldl (init := ({} : Aura)) fun b q => match q.stage.aura with
      | some a => if q.pad != p.pad && q.at_.within p.at_ q.stage.range then ⟨max b.damage a.damage,max b.range a.range,max b.pace a.pace⟩ else b
      | none => b
    {p with boost, reach := p.stage.range*boost.range/100}

/-- The ground after a change of the towers, or none if an enemy has no way any more. -/
def survey (g : Siege) (r : Rules S) (w : World S) (posts : Array Post) : Option (S × Array Walker) :=
  if !r.live then some (w.land,w.walkers) else
  let land := r.survey (posts.toList.map fun p => (p.pad,g.tower p.tower))
  if !r.fits land then none else
  (w.walkers.mapM fun e => (r.again land e.foe e.at_).map fun way => {e with way, gone := 0}).map (land,·)

/-- Pay for one order, or refuse it. -/
def deal (g : Siege) (r : Rules S) (f : Field) (w : World S) (o : Order) : World S × Deal :=
  let old := w.posts.findIdx? (·.pad == o.pad)
  let put (posts : Array Post) (gold : Nat) (d : Deal) : World S × Deal :=
    let posts := settle posts
    match g.survey r w posts with
    | none => (w,.refused o)
    | some (land,walkers) => ({w with gold, posts, land, walkers},d)
  match o.act,old,f.pads[o.pad]? with
  | .build k,none,some at_ =>
    let s := ((g.tower k).stage 0).copy
    if (g.towers[k]?).isNone || (!f.offer.isEmpty && !f.offer.contains k) then (w,.refused o)
    else if s.price ≤ w.gold then put (w.posts.push {pad := o.pad, at_, tower := k, stage := s, spent := s.price, ready := w.time+3}) (w.gold-s.price) (.built o.pad k s.price) else (w,.refused o)
  | .up n,some i,_ =>
    let p := (w.posts[i]?).getD default
    let s := ((g.tower p.tower).stage n).copy
    if !(((g.tower p.tower).next[p.level]?).getD []).contains n then (w,.refused o)
    else if s.price ≤ w.gold then put (w.posts.set! i {p with level := n, stage := s, spent := p.spent+s.price}) (w.gold-s.price) (.raised o.pad n s.price) else (w,.refused o)
  | .sell,some i,_ =>
    let back := ((w.posts[i]?).getD default).spent*g.refund/100
    put (w.posts.eraseIdxIfInBounds i) (w.gold+back) (.sold o.pad back)
  | _,_,_ => (w,.refused o)

theorem deal_gold (g : Siege) (r : Rules S) (f : Field) (w : World S) (o : Order) : ((g.deal r f w o).1.gold : Int) = w.gold+(g.deal r f w o).2.gold := by
  unfold deal
  dsimp only
  repeat' split
  all_goals simp_all [Deal.gold]
  all_goals omega

def command (g : Siege) (r : Rules S) (f : Field) (x : World S × Array Deal) : Command → World S × Array Deal
  | .order o => let y := g.deal r f x.1 o; (y.1,x.2.push y.2)
  | .cast k at_ => ({x.1 with casts := (k,at_) :: x.1.casts},x.2)
  | .call => ({x.1 with called := true},x.2)

/-! ## One tick -/

/-- All enemies that a hit on `target` reaches, with the percent of the damage. `sees` tells which enemies the hit can touch, and `inRange` which ones the tower can see. -/
def reached (l : Array Walker) (spread : Spread) (target : Nat) (sees inRange : Walker → Bool) : List (Nat × Nat) :=
  let all := (List.range l.size).filterMap fun i => l[i]?.bind fun w => if 0 < w.health && sees w then some (i,w) else none
  match l[target]?,spread with
  | none,.all => (all.filter (inRange ·.2)).map fun x => (x.1,100)
  | none,_ => []
  | some _,.one => [(target,100)]
  | some t,.ball r => (all.filter fun x => x.1 = target || x.2.at_.within t.at_ r).map fun x => (x.1,100)
  | some _,.all => (all.filter (inRange ·.2)).map fun x => (x.1,100)
  | some t,.chain count jump keep => ((List.range count).foldl (init := ([(target,100)],t.at_)) fun (out,at_) _ =>
      let near := all.filter fun x => !(out.any (·.1 = x.1)) && x.2.at_.within at_ jump
      match near with
      | [] => (out,at_)
      | x :: rest =>
        let b := rest.foldl (fun b y => if y.2.at_.far at_ < b.2.at_.far at_ then y else b) x
        ((b.1,((out.headD (0,100)).2)*keep/100) :: out,b.2.at_)).1

/-- Apply an effect and return the health that all enemies lost. -/
def apply (g : Siege) (r : Rules S) (t : Nat) (e : Effect) (l : Array Walker) (hits : List (Nat × Nat)) : Array Walker × Nat :=
  hits.foldl (init := (l,0)) fun (l,n) (i,part) => match l[i]? with
    | none => (l,n)
    | some w =>
      let hit := min w.health (r.hurt w.foe {e with damage := e.damage*part/100})
      let w := {w with health := w.health-hit}
      let w := if e.slow = 0 then w else if w.until_ ≤ t then {w with slow := min e.slow g.slowest, until_ := t+e.hold}
        else {w with slow := min (r.merge w.slow e.slow) g.slowest, until_ := if w.slow ≤ e.slow then t+e.hold else w.until_}
      (l.set! i w,n+hit)

/-- Play the enemies, the towers and the skills for one tick. The gold is the business of `step`, which counts the events. -/
def advance (g : Siege) (r : Rules S) (w : World S) : World S × List Event := Id.run do
  let t := w.time
  let mut w := w
  let mut log : List Event := []
  let mut foes := w.walkers
  if t = w.begins then log := .began w.wave :: log
  -- Enemies enter.
  if w.begins ≤ t then
    let (now,rest) := w.queue.span fun e => w.begins+e.1 ≤ t
    w := {w with queue := rest}
    for (_,foe,gate) in now do
      if let some way := r.enter w.land gate foe then
        let (way,foe) := (way.copy,foe.copy)
        foes := foes.push {foe, way, at_ := way.at_ 0, long := way.length, health := foe.health, full := foe.health}
        log := .entered foe.name :: log
  -- Skills.
  for (k,at_) in w.casts.reverse do
    if let some s := g.skills[k]? then
      if (w.skills[k]?).any (· ≤ t) then
        let first := (List.range foes.size).foldl (init := (none : Option (Nat × Nat))) fun b i => match foes[i]? with
          | some e => let d := e.at_.far at_; if b.all (d < ·.2) then some (i,d) else b
          | none => b
        let hits := match s.spread with
          | .ball n => (List.range foes.size).filterMap fun i => (foes[i]?).bind fun e => if e.at_.within at_ n then some (i,100) else none
          | s => reached foes s ((first.map (·.1)).getD foes.size) (fun _ => true) fun _ => true
        let (l,n) := g.apply r t s.effect foes hits
        foes := l
        w := {w with skills := w.skills.set! k (t+s.wait)}
        log := .cast k hits.length n :: log
  w := {w with casts := []}
  -- Enemies strike or walk.
  let targets := w.posts.any (0 < ·.stage.health)
  for i in [0:foes.size] do
    let some e := foes[i]? | continue
    if e.health = 0 then continue
    let prey := if !targets then none else e.foe.strike.bind fun s =>
      ((List.range w.posts.size).filterMap fun j => (w.posts[j]?).bind fun p => if 0 < p.stage.health && p.hurt < p.stage.health && p.at_.within e.at_ s.range then some (j,p.at_.far e.at_,s) else none).foldl
        (fun b x => match b with | some (y : Nat × Nat × Strike) => if x.2.1 < y.2.1 then some x else b | none => some x) none
    match prey with
    | some (j,_,s) =>
      if e.ready ≤ t then
        let p := (w.posts[j]?).getD default
        w := {w with posts := w.posts.set! j {p with hurt := p.hurt+s.damage}}
        foes := foes.set! i {e with ready := t+s.every}
        log := .struck p.pad s.damage :: log
    | none =>
      let mood := e.foe.moods.foldl (fun m x => if e.health*100 < x.1*e.full then x.2 else m) 100
      let gone := e.gone+pace (e.foe.speed*mood/100) (if t < e.until_ then e.slow else 0) g.slowest
      if e.way.length ≤ gone then
        log := .leaked e.foe.name e.foe.cost :: log
        w := {w with lives := w.lives-e.foe.cost}
        foes := foes.set! i {e with gone, health := 0, full := 0}
      else foes := foes.set! i {e with gone, at_ := e.way.at_ gone}
  foes := foes.filter (0 < ·.full)
  -- Towers without health fall, and the enemies look for a new way.
  if w.posts.any fun p => 0 < p.stage.health && p.stage.health ≤ p.hurt then
    let (gone,posts) := w.posts.partition fun p => 0 < p.stage.health && p.stage.health ≤ p.hurt
    for p in gone do log := .fell p.pad :: log
    let posts := settle posts
    let (land,l) := (g.survey r {w with walkers := foes} posts).getD (w.land,foes)
    foes := l
    w := {w with posts, land}
  -- Towers shoot.
  if !foes.isEmpty then
    for i in [0:w.posts.size] do
      let some p := w.posts[i]? | continue
      if p.stage.every = 0 || t < p.ready then continue
      let layer (e : Walker) := p.stage.layers.contains e.foe.layer
      let mut best : Option (Nat × Int) := none
      for j in [0:foes.size] do
        if let some e := foes[j]? then
          if 0 < e.health && p.at_.within e.at_ p.reach && layer e then
            let n := r.rank p e
            if best.all (·.2 < n) then best := some (j,n)
      if let some (j,_) := best then
        let hits := reached foes p.stage.spread j layer fun e => p.at_.within e.at_ p.reach
        let (l,n) := g.apply r t {p.stage.effect with damage := p.stage.effect.damage*p.boost.damage/100} foes hits
        foes := l
        w := {w with posts := w.posts.set! i {p with ready := t+max 1 (p.stage.every*100/max 1 p.boost.pace)}}
        log := .shot p.pad p.tower p.level hits.length n :: log
  for e in foes do
    if e.health = 0 then log := .slain e.foe.name e.foe.bounty :: log
  w := {w with walkers := foes.filter (0 < ·.health), time := t+1}
  -- The end of a wave and of the game.
  if w.lives = 0 then return ({w with over := some false},.lost :: log)
  let empty := w.walkers.isEmpty
  if w.begins ≤ t && w.queue.isEmpty && (empty || (w.called && !w.later.isEmpty)) then
    let reward := g.clear+(w.posts.map (·.stage.income)).sum+(if empty then 0 else g.early)
    log := .cleared w.wave (w.gold+(foes.map fun e => if e.health = 0 then e.foe.bounty else 0).sum) reward :: log
    w := match w.later with
      | [] => {w with over := some true}
      | next :: later => {w with queue := next, later, wave := w.wave+1, begins := t+1+(if empty then g.rest else g.ready)}
    if w.over.isSome then log := .won :: log
  return ({w with called := false},log)

/-! ## Players and runs -/

/-- A player sees the world and has a memory of the type `M`. -/
abbrev Player (S M : Type) := World S → M → List Command × M

/-- A game with everything that has happened. -/
structure Run (S M : Type) where
  world : World S
  mind : M
  deals : Array (Timed Nat Deal) := #[]
  log : Array (Timed Nat Event) := #[]
  deriving Inhabited

variable {M : Type}

/-- One tick: the player acts, and then the world moves. A finished game does not change. -/
def step (g : Siege) (r : Rules S) (f : Field) (player : Player S M) (x : Run S M) : Run S M :=
  if x.world.over.isSome then x else
  let t := x.world.time
  let (commands,mind) := player x.world x.mind
  let y := commands.foldl (g.command r f) (x.world,#[])
  let z := g.advance r y.1
  let log := z.2.reverse
  {world := {z.1 with gold := y.1.gold+(log.map fun e => e.gain).sum}, mind, deals := x.deals ++ y.2.map fun d => ⟨t,d⟩, log := x.log ++ (log.map fun e => (⟨t,e⟩ : Timed Nat Event)).toArray}

def begin_ (g : Siege) (r : Rules S) (f : Field) (mind : M) : Run S M := {world := g.start r f, mind}

/-- Play `n` ticks. The loop ends with the game. -/
def run (g : Siege) (r : Rules S) (f : Field) (player : Player S M) : Nat → Run S M → Run S M
  | 0,x => x
  | n+1,x => if x.world.over.isSome then x else run g r f player n (g.step r f player x)

theorem run_over {g : Siege} {r : Rules S} {f : Field} {player : Player S M} {x : Run S M} (h : x.world.over.isSome) (n : Nat) : g.run r f player n x = x := by
  cases n <;> simp [run,h]

/-- A pause at any tick changes nothing. -/
theorem run_append (g : Siege) (r : Rules S) (f : Field) (player : Player S M) (a b : Nat) (x : Run S M) :
    g.run r f player (a+b) x = g.run r f player b (g.run r f player a x) := by
  induction a generalizing x with
  | zero => simp [run]
  | succ a ih =>
    by_cases h : x.world.over.isSome
    · rw [run_over h,run_over h,run_over h]
    · rw [Nat.succ_add]; simp only [run,h]; exact ih _

/-- A picture can play any number of ticks: none in a pause, one at usual speed and two at double speed. Only the sum counts, if the player gives the same commands in the same ticks. -/
theorem run_frames (g : Siege) (r : Rules S) (f : Field) (player : Player S M) (frames : List Nat) (x : Run S M) :
    frames.foldl (fun x n => g.run r f player n x) x = g.run r f player frames.sum x := by
  induction frames generalizing x with
  | nil => simp [run]
  | cons n l ih => simp only [List.foldl_cons,List.sum_cons,ih,run_append]

/-- The gold of a run that its events explain. -/
def Run.flow (x : Run S M) : Int := (x.deals.toList.map fun d => d.event.gold).sum+(((x.log.toList.map fun e => e.event.gain).sum : Nat) : Int)

private theorem commands_gold (g : Siege) (r : Rules S) (f : Field) (l : List Command) (x : World S × Array Deal) :
    ((l.foldl (g.command r f) x).1.gold : Int)-((l.foldl (g.command r f) x).2.toList.map fun d => d.gold).sum = x.1.gold-(x.2.toList.map fun d => d.gold).sum := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons,ih]
    cases c with
    | order o => have := g.deal_gold r f x.1 o; simp only [command,Array.toList_push,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil]; omega
    | cast => rfl
    | call => rfl

theorem step_account (g : Siege) (r : Rules S) (f : Field) (player : Player S M) (x : Run S M) :
    ((g.step r f player x).world.gold : Int)-(g.step r f player x).flow = x.world.gold-x.flow := by
  unfold step
  split
  · rfl
  · have := commands_gold g r f (player x.world x.mind).1 (x.world,#[])
    simp only [Run.flow,Array.toList_append,Array.toList_map,List.map_append,List.sum_append,List.map_map,Function.comp_def] at this ⊢
    simp only [Int.natCast_add,List.map_nil,List.sum_nil] at this ⊢
    omega

/-- No coin appears or vanishes: the gold is the gold of the start, plus all sales and rewards, minus all prices. -/
theorem account (g : Siege) (r : Rules S) (f : Field) (player : Player S M) (n : Nat) (mind : M) :
    ((g.run r f player n (g.begin_ r f mind)).world.gold : Int) = f.gold+(g.run r f player n (g.begin_ r f mind)).flow := by
  have key : ∀ n (x : Run S M), ((g.run r f player n x).world.gold : Int)-(g.run r f player n x).flow = x.world.gold-x.flow := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      by_cases h : x.world.over.isSome
      · rw [run_over h]
      · simp only [run,h]; exact (ih _).trans (step_account g r f player x)
  have := key n (g.begin_ r f mind)
  have zero : (g.begin_ r f mind).flow = 0 := rfl
  have gold : (g.begin_ r f mind).world.gold = f.gold := rfl
  rw [zero,gold] at this
  omega

/-! ## Results -/

/-- `lost` and `gold` hold the lives and the gold before the reward for each wave that ended, and `times` the ticks from its start. The wave of a defeat has no entry in `gold` and `times`, so do not compare them by position with `lost` in a lost game.
`ended` is false if the limit of ticks stopped the game. Such a game counts as not won, but it is no defeat. -/
structure Report where
  won : Bool
  ended : Bool
  lives : Nat
  stars : Nat := 0
  ticks : Nat
  lost : List Nat := []
  gold : List Nat := []
  times : List Nat := []
  /-- The number of all waves. -/
  waves : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Run.report (x : Run S M) (f : Field) : Report :=
  let (lost,gold,times,now,_) := x.log.foldl (init := (([] : List Nat),([] : List Nat),([] : List Nat),0,0)) fun (lost,gold,times,now,from_) e => match e.event with
    | .began _ => (lost,gold,times,now,e.atTime)
    | .leaked _ c => (lost,gold,times,now+c,from_)
    | .cleared _ g _ => (now :: lost,g :: gold,(e.atTime-from_) :: times,0,from_)
    | .lost => (now :: lost,gold,times,0,from_)
    | _ => (lost,gold,times,now,from_)
  let _ := now
  let won := x.world.over == some true
  {won, ended := x.world.over.isSome, lives := x.world.lives, stars := if won then f.stars.countP (· ≤ x.world.lives) else 0, ticks := x.world.time, lost := lost.reverse, gold := gold.reverse, times := times.reverse, waves := f.waves.length}

/-- Lives lost, and a full set of lives for each wave that did not end. A search can make this number smaller, also in games that are lost. -/
def Report.loss (r : Report) (f : Field) : Nat := (f.lives-r.lives)+f.lives*(r.waves-r.gold.length)

/-- The kinds of towers that the player has built, also those that the player has sold, in rising order. -/
def Run.built (x : Run S M) : List Nat := (x.deals.toList.filterMap fun d => match d.event with | .built _ k _ => some k | _ => none).eraseDups.mergeSort

/-- The damage of each kind of tower, in the order of the first shot. Skills do not count. -/
def Run.dealt (x : Run S M) : List (Nat × Nat) := x.log.foldl (init := []) fun l e => match e.event with
  | .shot _ k _ _ n => if l.any (·.1 = k) then l.map fun p => if p.1 = k then (k,p.2+n) else p else l ++ [(k,n)]
  | _ => l

end Gamelib.Siege
