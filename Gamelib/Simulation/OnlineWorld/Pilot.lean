import Gamelib.Simulation.OnlineWorld.Tick

/-! Computer players for group battles, and trials with them. A player with `Habits` leaves bad ground, shares a hit, carries a circle away, heals, takes over an enemy and stops a cast. The habits
decide how late and how often.
It uses the skills of its class in their order, with the advice `below` and `crowd`. It does not plan a battle and does not save a skill for a later phase. -/

namespace Gamelib.OnlineWorld
open FlatGround (Point)

/-- The same number for the same warning and player, from 0 to 99. -/
private def fate (no i salt : Nat) : Nat := (Lab.scramble (.ofNat (no*1009+i*31+salt))>>>17).toNat%100
/-- This player has seen the zone. Everybody sees ground that burns, after twice the usual time. -/
def notices (b : @& Battle) (i : Nat) (h : Habits) (z : Zone) : Bool :=
  if z.burns.isSome then z.start+2*h.react ≤ b.now else z.start+h.react ≤ b.now && h.misses ≤ fate z.no i 1
/-- How bad a place is for this player: the depths in all zones that the player has seen. -/
private def risk (b : @& Battle) (seen : @& Array Zone) (i : Nat) (p : Point) : Nat := seen.foldl (init := 0) fun n z =>
  if z.shape == .carry && z.on == some i then
    n+b.heroes.size.fold (init := 0) fun j _ m => if j != i && (b.heroes[j]!).alive then m+(z.radius+40-Point.far p (b.heroes[j]!).at_) else m
  else n+z.depth (if z.on == some i then some p else b.anchor z) p

/-- A step to a better place, or nothing if the player stands well. -/
private def flee (f : @& Fight) (b : @& Battle) (seen : @& Array Zone) (i step : Nat) : Option Point := Id.run do
  let h := b.heroes[i]!
  let now := risk b seen i h.at_
  if now = 0 then return none
  let mut best := (now,h.at_)
  for long in [step,3*step] do
    for k in [0:12] do
      let (dx,dy) := FlatGround.heading (300*k+(150*i)%300) long
      let p := f.ground.clamp (h.at_.1+dx) (h.at_.2+dy) 40
      let n := risk b seen i p
      if n < best.1 then best := (n,p)
  return some best.2

/-- The enemy that this player attacks: a loose one for a defender, a called one for the others, and then the main one with the least health. -/
private def quarry (b : @& Battle) (i : Nat) (role : Role) : Option Nat := Id.run do
  let mut best : Option (Nat × Nat) := none
  for j in [0:b.foes.size] do
    let e := b.foes[j]!
    if e.alive then
      let n := match role with
        | .defend => match e.target with
          | none => if e.chief then 2 else 0
          | some t => if (b.heroes[t]!).role != .defend then (if e.chief then 0 else 1) else if t = i then 3 else 4
        | .heal => if e.chief then 0 else 1
        | .harm => if e.chief then 1 else 0
      let score := n*100000000+e.health
      if best.all (score < ·.1) then best := some (score,j)
  return best.map (·.2)

/-- A condition that makes the harm of an enemy worse, with two or more stacks. -/
private def sore (h : Hero) (n : Nat := 2) : Bool := h.states.any fun a => 100 < a.status.takes && n ≤ a.stacks

/-- The skill of this moment, with its target. -/
private def choose (r : @& Raid) (b : @& Battle) (seen : @& Array Zone) (i : Nat) (foe : Option Nat) (still : Bool) : Option (Nat × Nat) := Id.run do
  let h := b.heroes[i]!
  let c := r.classes[h.cls]!
  if b.now < h.busy then return none
  let percent (o : Hero) := o.health*100/max 1 o.most
  -- The healers of a group do not all help the same friend.
  let turn := i.fold (init := 0) fun j _ n => if (b.heroes[j]!).role == h.role && (b.heroes[j]!).alive then n+1 else n
  let hurtFriend (below reach : Nat) (free : Hero → Bool) : Option Nat := Id.run do
    let mut low : Array (Nat × Nat) := #[]
    for j in [0:b.heroes.size] do
      let o := b.heroes[j]!
      if o.alive && percent o < below && free o && Point.far h.at_ o.at_ ≤ reach then low := low.push (percent o,j)
    if low.isEmpty then return none
    let l := low.qsort fun a b => a.1 < b.1 || a.1 = b.1 && a.2 < b.2
    return some (if h.role == .heal && turn < l.size && l[0]!.1+10 < 100 && l[turn]!.1 < l[0]!.1+30 then l[turn]!.2 else l[0]!.2)
  let known (z : Zone) := fate z.no i 2 < h.habits.knows
  for k in [0:c.skills.size] do
    let s := c.skills[k]!
    if b.now < h.ready[k]! || h.pool < s.cost || (s.cast != 0 && !still) then continue
    let shield := s.gives.any fun c => c.takes < 100
    if s.stops then
      for z in seen do
        if z.burns.isNone && known z && ((r.kinds[(b.foes[z.foe]!).kind]!).moves[z.move]!).stops && b.allows i s z.foe then return some (k,z.foe)
      continue
    if s.taunts then
      for j in [0:b.foes.size] do
        let e := b.foes[j]!
        if e.alive && b.allows i s j then
          if let some t := e.target then
            let o := b.heroes[t]!
            if t != i && (o.role != .defend || (sore o && !sore h 1)) && fate (b.now/r.second) i 3 < h.habits.knows then return some (k,j)
      continue
    match s.aim with
    | .fallen => if b.raises != 0 then
        if let some t := (Array.range b.heroes.size).find? fun j => b.allows i s j then return some (k,t)
    | .friend =>
      if shield && s.heal = 0 then
        if let some z := seen.find? fun z => z.shape == .blow && z.on.isSome && known z then
          if b.allows i s (z.on.getD 0) then return some (k,z.on.getD 0)
      if s.below < 100 || s.heal != 0 then
        let name := match s.gives with | some c => if c.pulse = 0 then c.name else s!"{c.name} {i}" | none => ""
        if let some t := hurtFriend s.below s.reach fun o => s.gives.isNone || !Condition.has o.states name then return some (k,t)
    | .self =>
      let good := if shield then percent h < 35 || seen.any (fun z => z.shape == .blow && z.on == some i && known z)
        else if s.heal != 0 || s.below < 100 then percent h < s.below else foe.isSome
      if good then return some (k,i)
    | .friends =>
      let good := if shield && s.heal = 0 then seen.any (fun z => z.shape == .all && known z)
        else if s.heal != 0 then min 3 ((b.heroes.size+1)/2) ≤ b.heroes.countP (fun o => o.alive && percent o < s.below && Point.far h.at_ o.at_ ≤ s.splash)
        else foe.isSome
      if good then return some (k,i)
    | .foe =>
      if let some j := foe then
        let e := b.foes[j]!
        if b.allows i s j then
          let fresh := match s.gives with
            | some c => let name := if c.pulse = 0 then c.name else s!"{c.name} {i}"; !(e.states.any fun a => a.status.name == name && c.most ≤ a.stacks && c.ticks/4 < a.left)
            | none => true
          if fresh && (s.crowd ≤ 1 || s.crowd ≤ b.foes.countP fun o => o.alive && Point.far e.at_ o.at_ ≤ s.splash) then return some (k,j)
  return none

/-- The usual computer player. -/
def pilot (r : @& Raid) (f : @& Fight) (b : @& Battle) (i : Nat) (dice : Lab.Dice) : Act × Lab.Dice := Id.run do
  let h := b.heroes[i]!
  let c := r.classes[h.cls]!
  let seen := if b.zones.isEmpty then #[] else b.zones.filter (notices b i h.habits ·)
  let foe := quarry b i h.role
  let away := if seen.isEmpty then none else flee f b seen i c.speed
  let mut go := away
  if away.isSome then
    -- Finish a cast if there is time for both.
    if let some (_,_,done) := h.casting then
      let ends := seen.foldl (init := done+1000) fun n z => if z.burns.isSome then b.now else min n z.ends
      if done+(risk b seen i h.at_)/max 1 c.speed+2 < ends then go := none
  else if h.casting.isNone then
    if let some j := foe then
      let e := b.foes[j]!
      let kind := r.kinds[e.kind]!
      let far := Point.far h.at_ e.at_
      if e.target == some i then
        if c.reach < far && h.role == .defend then go := some e.at_
      else
        let off := (FlatGround.swing e.face (FlatGround.angle (h.at_.1-e.at_.1) (h.at_.2-e.at_.2))).natAbs
        if c.reach < far || (off < 700 && far < 1000 && e.chief) then
          let (dx,dy) := FlatGround.heading (e.face+1800+((i*7919)%1500 : Nat)-750) (max (kind.radius+60) (c.reach*8/10))
          let p := f.ground.clamp (e.at_.1+dx) (e.at_.2+dy) 40
          -- The player does not walk into a zone, neither at the end nor with the next steps.
          let (sx,sy) := FlatGround.scaled (p.1-h.at_.1) (p.2-h.at_.2) (min (2*c.speed) (Point.far p h.at_))
          if risk b seen i p = 0 && risk b seen i (h.at_.1+sx,h.at_.2+sy) = 0 then go := some p
  let use := if h.casting.isSome && go.isNone then none else choose r b seen i foe go.isNone
  if use.isNone then return ({go},dice)
  let (roll,dice) := dice.roll 100
  return ({go, use, late := if roll < h.habits.idles then r.second else 0},dice)

/-! ## Battles from start to end -/

/-- What a battle leaves behind. -/
structure Outcome where
  won : Bool
  ticks : Nat
  /-- Percent of the health of the main enemies that is left. -/
  left : Nat
  alive : Nat
  falls : Array Fall
  dealt : Array Nat
  healed : Array Nat
  deriving Repr, DecidableEq, Inhabited

private def runs (r : @& Raid) (f : @& Fight) : Nat → Battle → Battle
  | 0,b => b
  | n+1,b => if b.won || b.lost then b else runs r f n (b.tick r f (pilot r f))
/-- Play a battle. It ends without a win at twice the time of the rage. -/
def Raid.play (r : @& Raid) (f : @& Fight) (team : Array Seat) (dice : Lab.Dice) : Outcome :=
  -- Each battle has its own copy of the rules, so parallel battles do not wait for each other.
  let r := anew r
  let f := anew f
  let b := runs r f (2*f.limit) (r.begin_ f team dice)
  {won := b.won, ticks := b.now, left := b.left, alive := b.heroes.countP (·.alive), falls := b.falls, dealt := b.heroes.map (·.dealt), healed := b.heroes.map (·.healed)}
/-- Play the seeds from `first` on. -/
def Raid.many (r : Raid) (f : Fight) (team : Array Seat) (n : Nat) (first : Nat := 0) (tasks : Nat := 8) : List Outcome :=
  Lab.sweep n (fun k => r.play f team (.ofSeed (first+k))) tasks
def wins (l : List Outcome) : Rat := 100*(l.countP (·.won) : Nat)/max 1 l.length
/-- The wins of 100 battles. -/
def Raid.rate (r : Raid) (f : Fight) (team : Array Seat) (n : Nat) (first : Nat := 0) (tasks : Nat := 8) : Rat := wins (r.many f team n first tasks)

/-- A group for a battle: the classes of each role in turn, the first one from number `shift` on. -/
def Raid.team (r : Raid) (f : Fight) (gear : Nat) (habits : Habits) (shift : Nat := 0) (allow : Class → Bool := fun _ => true) : Array Seat :=
  (Role.all.map fun role =>
    let l := (Array.range r.classes.size).filter fun k => (r.classes[k]!).role == role && allow r.classes[k]!
    if l.isEmpty then #[] else (Array.range (f.need role)).map fun k => {cls := l[(k+shift)%l.size]!, gear, habits : Seat}).foldl (·++·) #[]

/-! ## The chance to win for the population -/

/-- The chance to win one battle, for some gear levels in rising order and some players from the weakest to the best one. A row of `cells` belongs to one gear level. `OnlineWorld` reads it for each
group. -/
structure Odds where
  gears : Array Nat
  cells : Array (Array Nat)
  deriving Repr, DecidableEq, Inhabited
/-- Play `n` battles for each gear level and player. The groups change their classes from battle to battle. -/
def Raid.odds (r : Raid) (f : Fight) (gears : List Nat) (players : List Habits) (n : Nat) (first : Nat := 0) (tasks : Nat := 8) : Odds :=
  let l := (gears.flatMap fun g => players.map (g,·)).toArray
  let won := (Lab.sweep (l.size*n) (fun k => let (g,h) := l[k/n]!; (r.play f (r.team f g h (k%n)) (.ofSeed (first+k%n))).won) tasks).toArray
  let cell (k : Nat) := (Array.range n).countP (fun q => won[k*n+q]!)*100/max 1 n
  {gears := gears.toArray, cells := gears.toArray.mapIdx fun i _ => (Array.range players.length).map fun j => cell (i*players.length+j)}
/-- The percent for a gear level and a skill. The skill has 100 points from one player of the table to the next one. Between the entries the chance changes in a straight line, and outside of the
table it stays. -/
def Odds.at_ (o : @& Odds) (gear skill : Nat) : Nat :=
  if o.gears.isEmpty then 0 else
  let row (l : Array Nat) := let k := min (skill/100) (l.size-1); let a := l.getD k 0; let b := l.getD (k+1) a; (a*(100-skill%100)+b*(skill%100))/100
  let k := (o.gears.countP (· ≤ gear))-1
  let (a,b) := (o.gears[k]!,o.gears.getD (k+1) o.gears[k]!)
  let x := row o.cells[k]!
  if gear ≤ a || b ≤ a then x else let y := row o.cells[k+1]!; (x*(b-gear)+y*(gear-a))/(b-a)

end Gamelib.OnlineWorld
