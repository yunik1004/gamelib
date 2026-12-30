import Gamelib.Core.Spawn
import Gamelib.Simulation.PartyBattle.Players

/-! A series of battles for one party, such as a dungeon: health, pools, uses, items, ailments, levels and learned elements go on from one battle to the next. The file also holds the checks of the
content, which find names without a skill, skills that nobody can pay, states without an end and other mistakes. -/

namespace Gamelib.PartyBattle
open Lab
variable (r : Rules)

/-- A party between battles. -/
structure Party where
  units : List Fighter
  bag : Array (Nat × Nat) := #[]
  known : List (Nat × String × String) := []
  deriving Inhabited

inductive Stop where
  /-- Enemies with their levels, and further ones with the first round in which they can enter. -/
  | fight (foes : List (String × Nat)) (late : List (Nat × String × Nat) := [])
  /-- Percent of the health and of the pools that come back. `raise` also lifts the fallen. -/
  | rest (health pools : Nat) (raise : Bool := false)
  /-- Items with their numbers. -/
  | find (items : List (String × Nat))
  /-- Your own stop, for example a shop or a shrine. -/
  | event (f : Party → Party)
  deriving Inhabited

structure Journey where
  rules : Rules
  /-- The kinds and levels of the party. -/
  party : List (String × Nat)
  bag : List (String × Nat) := []
  stops : List Stop
  /-- Places on the field for the party and for the enemies. -/
  slots : Nat := 4
  foes : Nat := 6
  /-- Experience from a level to the next one. Zero means that nobody grows. Each living member gets all of it. -/
  need : Nat → Nat := fun _ => 0
  /-- Percent of the health with which a fallen member stands up after a won battle. Zero leaves it on the ground. -/
  rises : Nat := 0
  /-- Between battles, members use skills with `outside` on friends below this percent of health, and items below half of it. -/
  tends : Nat := 70
  /-- After an escape the party goes on to the next stop. Otherwise the journey ends. -/
  passes : Bool := false
  /-- The greatest number of tries. After a defeat the party stands at the last camp again, or at the start if there was none. A camp is a `Stop.rest`. The party has the state of that moment and still
  knows all elements. With one try, a defeat ends the journey. -/
  tries : Nat := 1
  /-- What a defeat changes: the number of defeats so far and the party at the camp. -/
  defeat : Nat → Party → Party := fun _ p => p

instance : Inhabited Journey := ⟨{rules := default,party := [],stops := []}⟩

def Rules.items (l : List (String × Nat)) : Array (Nat × Nat) := (l.filterMap fun (s,n) => (r.skillOf s).map (·,n)).toArray

/-- One level up. The unit gets new values and skills and keeps its lost health and its spent pools. -/
def Rules.levelUp (u : Fighter) : Fighter :=
  let v := r.make (r.kinds.getD u.kind default).name (u.level+1)
  let old := (u.skills.zip u.uses).toList
  {u with
    level := u.level+1,values := v.values,most := v.most,health := if u.health = 0 then 0 else u.health+(v.most-u.most),caps := v.caps,
    pools := (Array.range v.caps.size).map fun p => u.pool p+(v.caps.getD p 0-u.caps.getD p 0),
    skills := v.skills,uses := v.skills.map fun k => (old.lookup k).getD (r.skill k).uses,cool := v.skills.map fun _ => 0}
def Rules.learn (need : Nat → Nat) (u : Fighter) (gain : Nat) : Fighter := Id.run do
  let mut u := {u with exp := u.exp+gain}
  for _ in [0:100] do
    if 0 < need u.level && need u.level ≤ u.exp then u := r.levelUp {u with exp := u.exp-need u.level} else break
  return u
/-- A unit after a battle. -/
def Rules.refresh (rises : Nat) (u : Fighter) : Fighter :=
  let u := u.restore
  let health := if u.health = 0 then u.most*rises/100 else u.health
  {u with
    health,down := health = 0,here := true,arrives := 0,stages := u.stages.map fun _ => 0,busy := none,last := none,streak := 0,turns := 0,stay := 0,extra := 0,phase := 0,clock := 0,came := 1,struck := (0,0,0),took := 0,dealt := 0,taken := 0,mended := 0,gave := (0,0),got := (0,0),
    states := (u.states.filter fun a => a.state.carries || a.innate).map fun a => {a with fresh := false},
    cool := u.cool.map fun _ => 0,uses := if r.lasting then u.uses else u.skills.map fun k => (r.skill k).uses,
    pools := (Array.range u.pools.size).map fun p => let x := r.pools.getD p default; if x.carries then u.pool p else min (u.caps.getD p 0) (x.start.getD (u.caps.getD p 0))}

/-- Members heal and raise each other between battles, the one with the least part of its health first. -/
def Rules.tend (p : Party) (below : Nat) (dice : Dice) : Party := Id.run do
  if below = 0 then return p
  let mut b : Battle := {units := p.units.toArray,sides := #[{bag := p.bag},{}],dice,dream := true}
  for _ in [0:40] do
    let mut done := true
    let low := (List.range b.units.size).filter (fun j => (b.unit j).share < below && !(b.unit j).gone) |>.mergeSort fun i j => (b.unit i).share ≤ (b.unit j).share
    for j in low do
      if done then
        for i in b.active do
          if done then
            let tries := ((b.unit i).skills.toList.map (·,false)) ++ ((b.side 0).bag.toList.map (·.1,true))
            for (k,item) in tries do
              let s := r.skill k
              if done && s.outside && (!item || 2*(b.unit j).share < below) && r.usable b i k item && (r.targets b i s).contains j then
                b := r.settle (r.carry {b with deed := {user := i}} i (if item then .item k j else .use k j))
                done := false
    if done then break
  return {p with units := b.units.toList,bag := (b.side 0).bag}

/-- The course of a journey. -/
structure Trip where
  won : Bool
  /-- Battles that are over with a win or an allowed escape. -/
  cleared : Nat
  /-- Defeats and one more if the journey was won. -/
  tries : Nat := 1
  /-- The number of the battle of each defeat, from zero on. -/
  defeats : List Nat := []
  fights : List Report
  party : Party
  deriving Inhabited
def Trip.rounds (t : Trip) : Nat := (t.fights.map (·.rounds)).sum
def Trip.acts (t : Trip) : Nat := (t.fights.map (·.acts)).sum
/-- What a skill did for the party in all battles. -/
def Rules.countedIn (t : Trip) (name : String) (side : Nat := 0) : Count := t.fights.foldl (init := {}) fun c x =>
  let d := r.counted x name side
  ⟨c.uses+d.uses,c.damage+d.damage,c.healed+d.healed,c.felled+d.felled,c.weak+d.weak,c.missed+d.missed⟩

namespace Journey
variable (j : Journey)
def begin : Party := {units := j.party.map fun (n,l) => j.rules.make n l,bag := j.rules.items j.bag}
/-- The battle at a stop. -/
def battle (p : Party) (foes : List (String × Nat)) (late : List (Nat × String × Nat)) (dice : Dice) (keep : Bool := false) : Battle :=
  let r := j.rules
  let l := foes.map (fun (n,l) => r.make n l 1) ++ late.map fun (t,n,l) => {r.make n l 1 with arrives := t}
  r.start (p.units ++ l) dice #[{slots := j.slots,bag := p.bag},{slots := j.foes}] p.known keep
/-- Play all stops. The enemies use `foe`. -/
def play (hero foe : Brain) (dice : Dice) (from_ : Option Party := none) : Trip := Id.run do
  let r := j.rules
  let mut p := from_.getD j.begin
  let mut dice := dice
  let mut fights := []
  let mut cleared := 0
  let stops := j.stops.toArray
  let mut at_ := 0
  -- The place, the cleared battles and the party of the last camp.
  let mut camp := (0,0,p)
  let mut defeats := []
  for _ in [0:max 1 j.tries*(stops.size+1)] do
    if stops.size ≤ at_ then break
    let s := stops.getD at_ default
    at_ := at_+1
    let (n,d) := dice.roll (2^53)
    dice := d
    match s with
    | .find items =>
      let l := r.items items
      p := {p with bag := l.foldl (fun bag (k,n) => if bag.any (·.1 = k) then bag.map fun (q,m) => if q = k then (q,m+n) else (q,m) else bag.push (k,n)) p.bag}
    | .rest health pools raise =>
      p := {p with units := p.units.map fun u =>
        let u := if u.alive then u.gain (u.most*health/100) else if raise then {u with health := max 1 (u.most*health/100),down := false} else u
        if u.alive then {u with pools := (Array.range u.pools.size).map fun q => min (u.caps.getD q 0) (u.pool q+u.caps.getD q 0*pools/100)} else u}
      camp := (at_,cleared,p)
    | .event f => p := f p
    | .fight foes late =>
      let x := r.play (versus hero foe) (j.battle p foes late (.ofSeed n))
      fights := x :: fights
      let own := (x.units.toList.filter (·.side = 0)).take p.units.length
      let gain := ((x.units.toList.filter fun u => u.side = 1 && u.down).map fun u => (r.kinds.getD u.kind default).prize).sum
      let ok := x.won || (j.passes && x.ending == .fled 0)
      let units := own.map fun u => let u := r.refresh (if ok then j.rises else 0) u; if u.alive then r.learn j.need u gain else u
      p := {units,bag := (x.sides.getD 0 default).bag,known := x.known}
      if !ok then
        defeats := cleared :: defeats
        if j.tries ≤ defeats.length then return ⟨false,cleared,defeats.length,defeats.reverse,fights.reverse,p⟩
        let (place,done,old) := camp
        at_ := place
        cleared := done
        p := j.defeat defeats.length {old with known := p.known}
        continue
      cleared := cleared+1
      p := r.tend p j.tends (.ofSeed (n+1))
  return ⟨true,cleared,defeats.length+1,defeats.reverse,fights.reverse,p⟩
end Journey
/-- Journeys of `n` seeds after `first`. Each worker makes the journey and both players for itself, so the workers do not wait for each other. Write the journey in the call: a variable shares its
texts between the workers. -/
@[macro_inline] def Journey.many (j : Journey) (hero foe : Rules → Brain) (n : Nat) (first : Nat := 0) (tasks : Nat := 16) : List Trip :=
  sweepWith n (fun _ => let j := anew j; (j,hero j.rules,foe j.rules)) (fun (j,hero,foe) k => j.play hero foe (.ofSeed (first+k))) tasks
/-- Journeys that finish with at most `n` tries, in percent. The trials need at least `n` tries. -/
def finishedIn (l : List Trip) (n : Nat) : Rat := 100*(l.countP fun t => t.won && t.tries ≤ n)/(max 1 l.length:Nat)
/-- Finished journeys in percent. -/
def finished (l : List Trip) : Rat := 100*(l.countP (·.won))/(max 1 l.length:Nat)

/-! ## Checks of the content -/

inductive Issue where
  /-- A name without a skill: in a kind, a habit, a counter or a bag. -/
  | noSkill (owner name : String)
  /-- A summon names a kind that does not exist. -/
  | noKind (skill name : String)
  /-- A skill or a kind with this name comes twice. -/
  | twice (name : String)
  /-- No kind learns the skill, and it is no item. -/
  | unused (skill : String)
  /-- No owner of the skill can ever pay for it. -/
  | dear (skill : String)
  /-- The unit has no skill at its first level that it can always use. -/
  | helpless (kind : String)
  /-- The skill has no effect. -/
  | empty (skill : String)
  /-- A number of a value or a pool that the rules do not have. -/
  | noValue (owner : String) (value : Nat)
  | noPool (owner : String) (pool : Nat)
  /-- A kind has too few values. -/
  | short (kind : String)
  /-- The state takes every turn and never ends. -/
  | forever (state : String)
  /-- A state counts at a moment at which states never count. -/
  | uncounted (state : String)
  /-- A resistance or a state names an element that no skill has and that is no tag. -/
  | noElement (owner element : String)
  /-- A hook waits for a state that nothing gives. -/
  | idleHook (state : String)
  /-- A form that nobody can take. -/
  | idle (name : String)
  /-- Phases must fall from the first one to the last one. -/
  | phases (kind : String)
  /-- The enemy kind has no script line for a skill. -/
  | silent (kind skill : String)
  deriving Repr, BEq
def Act.state? : Act → Option State | .give s _ _ | .seal s _ | .imbue s => some s | _ => none
/-- All states of the content. States that your own functions make are not here. -/
def Rules.states : List State :=
  let of (l : List Effect) := l.filterMap (·.act.state?)
  (r.skills.toList.flatMap fun s => of s.effects ++ s.shelter.toList) ++ (r.kinds.toList.flatMap fun k => k.traits ++ k.phases.flatMap fun p => of p.effects) ++ of r.onWeak ++ (r.gauge.map (·.state)).toList ++ of (r.hooks.flatMap (·.does))
/-- Mistakes in the content. `loose` names states that your own functions give, and skills that only a hook uses. An empty list does not say that a battle is fair. -/
def Rules.issues (loose : List String := []) : List Issue :=
  let skills := r.skills.toList
  let kinds := r.kinds.toList
  let states := r.states
  let missing (n : String) := (r.skillOf n).isNone
  let words := skills.flatMap fun s => s.element :: s.tags
  let names := (skills.map (·.name)) ++ kinds.map (·.name)
  let counters := states.filterMap (·.counter)
  let twice := (names.filter fun n => 1 < names.count n).eraseDups.map .twice
  let ofSkills := skills.flatMap fun s =>
    let owners := kinds.filter fun k => k.skills.any (·.2 == s.name)
    (if s.effects.isEmpty && s.calls.isNone then [Issue.empty s.name] else []) ++
    (if owners.isEmpty && !s.item && !counters.contains s.name && r.resort.all (fun k => (r.skill k).name != s.name) && !loose.contains s.name then [.unused s.name] else []) ++
    (s.costs.filterMap fun (p,_) => if r.pools.size ≤ p then some (.noPool s.name p) else none) ++
    (if !owners.isEmpty && !s.costs.isEmpty && !s.item && owners.all fun k => s.costs.any fun (p,n) => k.caps.getD p 0 + k.capGains.getD p 0 < n then [.dear s.name] else []) ++
    s.effects.filterMap fun e => match e.act with
      | .stage v _ => if r.values.size ≤ v then some (.noValue s.name v) else none
      | .pool p _ => if r.pools.size ≤ p then some (.noPool s.name p) else none
      | .summon k _ | .become k => if (r.kindOf k).isNone then some (.noKind s.name k) else none
      | _ => none
  let ofKinds := kinds.flatMap fun k =>
    ((k.skills.map (·.2) ++ k.habits.map (·.skill)).eraseDups.filter missing).map (.noSkill k.name) ++
    (if k.values.size < r.values.size then [.short k.name] else []) ++
    (if k.skills.any fun (n,s) => n ≤ 1 && (r.skillOf s).any fun i => let s := r.skill i; s.costs.isEmpty && s.uses = 0 && s.cool = 0 then [] else [.helpless k.name]) ++
    (k.resists.filterMap fun (e,_) => if words.contains e then none else some (.noElement k.name e)) ++
    (if (k.phases.zip (k.phases.drop 1)).all fun (a,b) => b.below < a.below then [] else [.phases k.name]) ++
    (if k.habits.isEmpty then [] else (k.skills.filter fun (_,s) => !k.habits.any (·.skill == s)).map fun (_,s) => .silent k.name s)
  let ofStates := states.flatMap fun s =>
    (s.values.filterMap fun (v,_) => if r.values.size ≤ v then some (.noValue s.name v) else none) ++
    (s.pools.filterMap fun (p,_) => if r.pools.size ≤ p then some (.noPool s.name p) else none) ++
    ((s.with_ ++ s.against).filterMap fun (e,_) => if words.contains e then none else some (.noElement s.name e)) ++
    (if s.sharp.isEmpty || words.contains s.sharp then [] else [.noElement s.name s.sharp]) ++
    ((s.mirrors.filterMap fun e => if words.contains e then none else some (.noElement s.name e))) ++
    ((s.pulls.filterMap fun e => if words.contains e then none else some (.noElement s.name e))) ++
    (s.firm.filterMap fun v => if r.values.size ≤ v then some (.noValue s.name v) else none) ++
    ((s.counter.toList.filter missing).map (.noSkill s.name)) ++
    (if s.when matches .opens | .closes | .round then [] else [.uncounted s.name])
  let forever := (skills.flatMap (·.effects)).filterMap fun e => match e.act with
    | .give s 0 _ => if 100 ≤ s.skips && s.wears = 0 && !s.wakes then some (.forever s.name) else none
    | _ => none
  let hooks := (r.hooks.map (·.state)).eraseDups.filterMap fun n => if states.any (·.name == n) || loose.contains n then none else some (.idleHook n)
  let likes := r.hooks.filterMap fun h => h.like.bind fun n => if missing n then some (.noSkill h.state n) else none
  let forms := r.forms.filterMap fun f => if f.uses = 0 then some (.idle f.name) else none
  (twice ++ ofSkills ++ ofKinds ++ ofStates ++ forever ++ hooks ++ likes ++ forms).eraseDups

inductive JourneyIssue where
  | noKind (name : String) | noItem (name : String)
  /-- The party has more members than places, so nobody can use the others without `Rules.swaps`. -/
  | crowded
  /-- No attack of the party can hurt the enemy, or the enemy cannot hurt anybody. -/
  | endless (stop : Nat) (enemy : String)
  | noFight
  deriving Repr, BEq
def Journey.issues (j : Journey) : List JourneyIssue :=
  let r := j.rules
  let foes := j.stops.flatMap fun | .fight a b => a ++ b.map (·.2) | _ => []
  let items := j.bag ++ j.stops.flatMap fun | .find l => l | _ => []
  let hurts (u v : Fighter) : Bool := u.skills.any fun k => let s := r.skill k; s.aim.hostile && s.effects.any fun e => match e.act with
    | .harm p _ _ | .flurry p _ => (0 < p || s.exact.isSome || s.force.isSome) && (s.element.isEmpty || 0 < r.factor s.element v) | .part p _ => p < 0 | .give t _ _ => t.pulse < 0 || t.flat < 0 | .run _ | .fall => true | _ => false
  let own := j.party.map fun (n,l) => r.make n l
  ((j.party ++ foes).map (·.1)).eraseDups.filterMap (fun n => if (r.kindOf n).isNone then some (.noKind n) else none) ++
  (items.map (·.1)).eraseDups.filterMap (fun n => if (r.skillOf n).any fun k => (r.skill k).item then none else some (.noItem n)) ++
  (if j.slots < j.party.length && !r.swaps then [.crowded] else []) ++ (if foes.isEmpty then [.noFight] else []) ++
  j.stops.zipIdx.flatMap fun (s,i) => match s with
    | .fight a b => (a ++ b.map (·.2)).eraseDups.filterMap fun (n,l) => let e := r.make n l 1; if own.any (hurts · e) then none else some (.endless i n)
    | _ => []

end Gamelib.PartyBattle
