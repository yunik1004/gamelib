import Gamelib.Simulation.PartyBattle.Parts

/-! What one action does in a `PartyBattle`: values with states and stages, blows, effects, states that begin, count and end, and falls. -/

namespace Gamelib.PartyBattle
open Lab
variable (r : Rules)

/-! ## Values -/

/-- A value of a unit with its stage and all states that work on it. It is never below zero. Without `staged`, the stage does not count. -/
def Rules.value (b : Battle) (i v : Nat) (staged : Bool := true) : Int :=
  let u := b.unit i
  let n := if staged then u.stages.getD v 0 else 0
  let x := u.values.getD v 0
  let x := if n = 0 then x else x*r.stage v n/100
  let p := b.over i (0:Int) fun p a => a.state.values.foldl (fun p (w,c) => if w = v then p+c*a.stacks else p) p
  max 0 (if p = 0 then x else x*(100+p)/100)
def Rules.pace (b : Battle) (i : Nat) : Int := r.value b i r.speed
/-- The percent of an element, as the owner of the view knows it. An element that it does not know counts 100. -/
def Rules.factorOf (u : Fighter) (element : String) : Int :=
  if element.isEmpty then 100 else match u.veil with
  | some l => if l.contains element then r.factor element u else 100
  | none => r.factor element u
def about (s : Skill) (l : List (String × Int)) : Int := l.foldl (fun p (n,c) => if n == s.element || s.tags.contains n then p*c/100 else p) 100
/-- Percent from the states of both units. -/
def bearing (b : Battle) (i j : Nat) (s : Skill) : Int :=
  let p := b.over i (100:Int) fun p a => let p := p*a.state.deals/100; if a.state.with_.isEmpty then p else p*about s a.state.with_/100
  let deaf := (b.unit i).states.flatMap (·.state.ignores)
  b.over j p fun p a => if !deaf.isEmpty && (deaf.contains a.state.name || deaf.contains a.state.group) then p else let p := p*a.state.takes/100; if a.state.against.isEmpty then p else p*about s a.state.against/100
def Rules.blow (b : Battle) (i j : Nat) (s : Skill) (power : Nat) (critical : Bool := false) (wide : Bool := false) : Blow :=
  let unmoved (k : Nat) : Bool := (b.unit k).states.any (·.state.unmoved)
  let (x,y) := (!unmoved j,!unmoved i)
  {battle := b,user := i,target := j,skill := s,power,critical,wide,mine := fun v => r.value b i v x,theirs := fun v => r.value b j v y}
/-- The damage of a blow before luck. A negative number heals. -/
def Rules.size (h : Blow) : Int :=
  let f := r.factorOf (h.battle.unit h.target) h.skill.element
  if f = 0 then 0 else
  if let some e := h.skill.exact then (e h.battle h.user h.target : Int) else
  let h := match h.skill.force with | some p => {h with power := p h.battle h.user h.target} | none => h
  let n := max 0 (r.amount h)*bearing h.battle h.user h.target h.skill/100*f/100
  let n := if h.wide then n*r.spread/100 else n
  -- In a real battle both numbers are 100.
  let n := if h.battle.dream then n*(h.battle.unit h.user).might/100*(h.battle.unit h.target).tough/100 else n
  if h.critical then n*r.criticals/100 else n
/-- The means of the values of a side. -/
def means (b : Battle) (side : Nat) (count : Nat) : Array Int :=
  let own := b.units.filter fun x => x.side = side && !x.gone
  (Array.range count).map fun v => own.foldl (fun n x => n+x.values.getD v 0) 0/max 1 own.size
/-- Both sides learn from the damage `n` of a blow: how hard the user strikes, and how much the target takes. -/
def Rules.note (b : Battle) (h : Blow) (n : Nat) : Battle :=
  if b.dream || r.shown.values || (b.unit h.user).side = (b.unit h.target).side then b else
  let guess (i : Nat) : Nat :=
    let c := b.change i fun u => {u with values := means b (1-u.side) u.values.size}
    (r.size {r.blow c h.user h.target h.skill h.power h.critical h.wide with battle := c}).toNat
  let (x,y) := (guess h.user,guess h.target)
  (b.change h.user fun u => {u with gave := (u.gave.1+n,u.gave.2+x)}).change h.target fun u => {u with got := (u.got.1+n,u.got.2+y)}
/-- An enemy skill goes back to its user. -/
def thrown (b : Battle) (i j : Nat) (s : Skill) : Option String :=
  if s.pierces || (b.unit i).side = (b.unit j).side then none else b.over j none fun o a => if o.isNone && a.state.mirrors.any (fun n => n == s.element || s.tags.contains n) then some a.state.name else o
/-- The chance to hit, as a part of `Rules.parts`. A skill for friends and a skill that cannot miss need no roll. -/
def Rules.chance (b : Battle) (i j : Nat) (s : Skill) : Nat := if (r.stops b i j s).isSome || (thrown b i j s).isSome then 0 else min r.parts (r.sure (r.blow b i j s 0))

/-! ## States -/

/-- The other side learns that the unit has this state. -/
def Battle.reveal (b : Battle) (i : Nat) (name : String) : Battle :=
  if (b.unit i).states.any fun a => !a.state.shown && !a.known && a.state.name == name then
    b.change i fun u => {u with states := u.states.map fun a => if a.state.name == name then {a with known := true} else a} else b
/-- Run the hooks of a state. Their functions work at once, and their effects wait for `Rules.calm`. -/
def Rules.fire (b : Battle) (place : Place) (m : Moment) (a : Active) : Battle :=
  if r.hooks.isEmpty then b else
  (r.hooks.foldl (init := (b,0)) fun (b,n) h => ((if h.on == m && h.state == a.state.name then
    let b := h.run b place a
    if h.does.isEmpty || !h.when_ b place a then b else
    let owner := match place with | .unit i => i | _ => a.by_
    let actor := b.deed.user
    let b := {b with waiting := b.waiting ++ [if h.giver then ⟨n,a.by_,owner⟩ else ⟨n,owner,if actor < b.units.size then actor else owner⟩]}
    let b := match place with | .unit i => b.reveal i a.state.name | _ => b
    if h.spends then
      let b := match place with | .unit i => if a.innate then b.change i fun u => {u with spent := {a with known := true} :: u.spent} else b | _ => b
      b.editAt (·.filter (·.state.name != a.state.name)) place
    else b
  else b),n+1)).1
/-- Run the hooks of all states that work on a unit. A state that counts at this moment is left out, because its hooks run with the count. -/
def Rules.stir (b : Battle) (i : Nat) (m : Moment) : Battle :=
  if r.hooks.isEmpty then b else
  let u := b.unit i
  let l := u.states.filter (·.state.when != m) ++ (b.side u.side).states ++ b.field
  l.foldl (fun b a => r.fire b (.unit i) m a) b
def Battle.blame (b : Battle) (name : String) (n : Nat) : Battle :=
  if n = 0 || b.dream then b else {b with pulses := if b.pulses.any (·.1 == name) then b.pulses.map fun p => if p.1 == name then (name,p.2+n) else p else (name,n) :: b.pulses}
/-- What is left of a healing after `State.heals`. -/
def Battle.balm (b : Battle) (i : Nat) (n : Nat) : Nat := (b.over i (n:Int) fun n a => if a.state.heals = 100 then n else n*a.state.heals/100).toNat
/-- A change of the health by a state. -/
def Battle.sway (b : Battle) (i : Nat) (n : Int) (source : String) : Battle :=
  let u := b.unit i
  if !u.alive || n = 0 then b
  else if 0 < n then let n := b.balm i n.toNat; b.change i (·.gain n)
  else
    let n := min u.health n.natAbs
    let b := (b.change i fun u => {u.lose n with took := u.took+n,taken := u.taken+n}).blame source n
    if n = u.health && !b.dream then {b with falls := (b.round,i,source) :: b.falls} else b
/-- Percent of the full health, or another part of it. A loss is at least one. -/
def part (u : Fighter) (n : Int) (whole : Nat := 100) : Int := if n < 0 then min (-1) (-((u.most*n.natAbs/whole : Nat) : Int)) else (u.most:Int)*n/whole
/-- Take a state away without its end. -/
def Battle.drop (b : Battle) (place : Place) (name : String) : Battle := b.editAt (·.filter (·.state.name != name)) place
/-- End a state: its last damage, its pools and its hooks. -/
def Rules.finish (b : Battle) (place : Place) (a : Active) : Battle :=
  let s := a.state
  let b := b.drop place s.name
  let b := match place with
    | .unit i =>
      let b := if s.last = 0 && s.lastFlat = 0 then b else b.sway i ((if s.last = 0 then 0 else part (b.unit i) s.last s.whole)+s.lastFlat) s.name
      if s.refills.isEmpty then b else b.change i fun u => {u with pools := s.refills.foldl (fun l p => l.setIfInBounds p (u.caps.getD p 0)) u.pools}
    | .side k => if s.last = 0 && s.lastFlat = 0 then b else (b.active (·.side == k)).foldl (fun b i => b.sway i ((if s.last = 0 then 0 else part (b.unit i) s.last s.whole)+s.lastFlat) s.name) b
    | .field => b
  r.fire b place .ends a
/-- The unit cannot get the state: it is immune or, in a group without `replaces`, it has another one. -/
def Rules.bounces (b : Battle) (i : Nat) (s : State) : Bool :=
  let u := b.unit i
  let blocks (l : List Active) := l.any fun a => a.state.immune.any (fun n => n == s.name || (!s.group.isEmpty && n == s.group)) ||
    (!s.group.isEmpty && !s.replaces && a.state.group == s.group && a.state.name != s.name)
  blocks u.states || blocks (b.side u.side).states || blocks b.field || r.refuses u s
/-- Put a state on a place. A state that is there already gets the longer rest and one more stack. -/
def Rules.give (b : Battle) (place : Place) (s : State) (turns : Nat) (giver : Nat) : Battle :=
  let left := if turns = 0 then none else some turns
  let ok := match place with | .unit i => (b.unit i).alive && !r.bounces b i s | _ => true
  if !ok then b else
  let soak := s.soak + match place with | .unit i => (b.unit i).most*s.soakPart/100 | _ => 0
  let fresh := match place with | .unit i => s.when == .closes && b.deed.user = i | _ => false
  let edit (l : List Active) : List Active :=
    match l.find? (·.state.name == s.name) with
    | some a => l.map fun c => if c.state.name == s.name then {a with state := s,left := (match a.left,left with | some m,some n => some (max m n) | _,_ => none),stacks := min (max 1 s.most) (a.stacks+1),soak := max a.soak soak,by_ := giver,fresh} else c
    | none => (if s.group.isEmpty then l else l.filter (·.state.group != s.group)) ++ [{state := s,left,soak,by_ := giver,fresh}]
  let b := b.editAt edit place
  let b := match place with | .unit i => r.stir b i .got | _ => b
  match place with
  | .unit i => if s.breaks then b.change i fun u => {u with busy := none,states := match u.busy with
      | some y => match (r.worked b i y.skill).shelter with | some t => u.states.filter (·.state.name != t.name) | none => u.states
      | none => u.states} else b
  | _ => b
/-- One count of a state: its pulse, its pools, its hooks and its turns. -/
def Rules.count (b : Battle) (place : Place) (name : String) : Battle := Id.run do
  let some a := (b.statesAt place).find? (·.state.name == name) | return b
  let s := a.state
  let mut b := b
  if s.pulse != 0 || s.flat != 0 || !s.pools.isEmpty then
    let who : List Nat := match place with | .unit i => [i] | .side k => b.active (·.side == k) | .field => b.active
    for i in who do
      let u := b.unit i
      if u.alive && !u.kinds.any s.spares.contains then
        let n := ((if s.pulse = 0 then 0 else part u s.pulse s.whole)+s.flat)*a.stacks
        let n := if n < 0 && b.any i (·.unhurt) then 0 else n
        b := b.sway i n name
        if s.feeds && n < 0 && (b.unit a.by_).active then b := b.sway a.by_ (min u.health n.natAbs) name
        if !s.pools.isEmpty then b := b.change i fun u => s.pools.foldl (fun u (p,n) => u.pour p (n*a.stacks)) u
  b := r.fire b place (match place with | .unit _ => s.when | _ => .round) a
  -- A hook can change the rest of the state or end it.
  let some a := (b.statesAt place).find? (·.state.name == name) | return b
  if a.fresh then return b.editAt (·.map fun c => if c.state.name == name then {c with fresh := false} else c) place
  let (gone,c) := b.luck s.wears
  b := c
  if gone || a.left.any (· ≤ 1) then return if (b.statesAt place).any (·.state.name == name) then r.finish b place a else b
  return b.editAt (·.map fun c => if c.state.name == name then {c with left := c.left.map (·-1),stacks := if s.grows then min (max 1 s.most) (c.stacks+1) else c.stacks} else c) place
def Rules.countAll (b : Battle) (place : Place) (m : Moment) : Battle :=
  (b.statesAt place).foldl (fun b a =>
    let now : Bool := match place with | .unit i => a.state.when == m && (b.unit i).alive | _ => m == .round
    if now then r.count b place a.state.name else b) b

/-! ## Falls, phases and places -/

/-- What stays on a unit that leaves the field. -/
def Fighter.rest (u : Fighter) : Fighter :=
  let u := u.restore
  {u with states := u.states.filter fun a => (a.state.sticky || a.innate) && !a.state.remains,stages := u.stages.map fun _ => 0,busy := none,last := none,streak := 0,took := 0}
/-- End the states that the unit gave and that need it on the field. -/
def Battle.unbind (b : Battle) (i : Nat) : Battle :=
  let held (a : Active) : Bool := a.state.bound && a.by_ = i
  let b := if b.units.any (·.states.any held) then {b with units := b.units.map fun u => {u with states := u.states.filter (!held ·)}} else b
  let b := if b.sides.any (·.states.any held) then {b with sides := b.sides.map fun s => {s with states := s.states.filter (!held ·)}} else b
  if b.field.any held then {b with field := b.field.filter (!held ·)} else b
/-- Keep the states that belong to the place of a unit for the next one. -/
def Battle.vacate (b : Battle) (i : Nat) : Battle :=
  let l := (b.unit i).states.filter (·.state.remains)
  if l.isEmpty then b else {b with sides := b.sides.modify (b.unit i).side fun s => {s with left := s.left ++ [l]}}
/-- Handle each unit without health that has not fallen yet. -/
def Rules.settle (b : Battle) : Battle := Id.run do
  if !b.units.any fun u => u.health = 0 && !u.down && !u.gone then return b
  let mut b := b
  for i in [0:b.units.size] do
    let u := b.unit i
    if u.health = 0 && !u.down && !u.gone then
      b := r.stir b i .falls
      match (b.unit i).states.find? (0 < ·.state.raises) with
      | some a => b := (b.drop (.unit i) a.state.name).change i fun u => {u with health := max 1 (u.most*a.state.raises/100)}
      | none => if (b.unit i).health = 0 then b := ((if r.lapses then b else b.unbind i).vacate i).change i fun u => let u := u.rest; {u with down := true,states := u.states.filter (·.innate)}
  return b
/-- What a state of a side or of the field does to the health of a unit that enters, as a number below or above zero. `known` uses the elements that the owner of a view knows. -/
def Rules.toll (u : Fighter) (a : Active) (known : Bool := false) : Int :=
  if a.state.enter = 0 || u.kinds.any a.state.spares.contains || (a.state.enter < 0 && u.states.any (·.state.unhurt)) then 0 else
  let n := if a.stacks ≤ 1 || a.state.layers.isEmpty then a.state.enter else a.state.layers.getD (a.stacks-2) (a.state.layers.getLastD a.state.enter)
  let f := if a.state.sharp.isEmpty then 100 else if known then r.factorOf u a.state.sharp else r.factor a.state.sharp {u with veil := none}
  if 0 < f then part u (n*f) (100*a.state.whole) else 0
/-- The unit makes its first turn since it came onto the field, or chooses for it. Read it in `Skill.needs`. -/
def Battle.debut (b : Battle) (i : Nat) : Bool := (b.unit i).stay ≤ if b.choosing then 0 else 1
/-- A unit comes onto the field. -/
def Rules.enter (b : Battle) (i : Nat) : Battle := Id.run do
  let u := b.unit i
  let wait := 100000/(max 1 (r.pace b i)).toNat
  let mut b := match (b.side u.side).left with
    | [] => b
    | l :: rest => ({b with sides := b.sides.modify u.side fun s => {s with left := rest}}).change i fun u => {u with states := u.states ++ l.filter fun (a : Active) => !u.has a.state.name}
  b := b.change i fun u => {u with here := true,met := true,clock := max u.clock (b.now+wait),extra := 0,stay := 0,came := b.round}
  for a in (b.side u.side).states ++ b.field do
    b := b.sway i (r.toll u a) a.state.name
  return r.settle (r.stir b i .enters)
/-- A unit goes to the bench. -/
def Rules.leave (b : Battle) (i : Nat) : Battle := (((r.stir b i .leaves).unbind i).vacate i).change i fun u => {u.rest with here := false}
/-- Join a side during the battle. Without a free place the unit waits on the bench. -/
def Rules.join (b : Battle) (u : Fighter) : Battle :=
  let free := (b.active (·.side == u.side)).length < (b.side u.side).slots
  let i := b.units.size
  let b := {b with units := b.units.push {u with here := false}}
  if free then r.enter b i else b

/-- Orders that aim at the unit `i` aim at `j` from now on, because `j` stands in its place. -/
def Battle.follow (b : Battle) (i j : Nat) : Battle :=
  let turn (o : Order) : Order := match o with | .use k t n => if t = i then .use k j n else o | .item k t => if t = i then .item k j else o | o => o
  {b with
    queue := b.queue.map fun e => {e with order := e.order.map turn}
    units := if b.units.any (·.busy.any (·.target = i)) then b.units.map fun u => {u with busy := u.busy.map fun y => if y.target = i then {y with target := j} else y} else b.units}
/-- One unit leaves, and another one takes its place. -/
def Rules.replace (b : Battle) (i j : Nat) : Battle := r.enter ((r.leave b i).follow i j) j
/-- Change the kind of a unit. What the unit has beyond its old kind stays: other values, its lost health and its other states. -/
def Rules.become (b : Battle) (i : Nat) (kind : String) : Battle :=
  match r.kindOf kind with
  | none => b
  | some n =>
    let u := b.unit i
    if u.kind = n || !u.alive then b else
    let old := r.make (r.kinds.getD u.kind default).name u.level
    let new := r.make kind u.level
    let kept := u.states.filter fun a => !(a.innate && (old.states ++ new.states).any fun c => c.state.name == a.state.name || !a.state.group.isEmpty && c.state.group == a.state.group)
    let most := max 1 ((u.most:Int)+new.most-old.most).toNat
    let values := (Array.range u.values.size).map fun v => u.values.getD v 0+new.values.getD v 0-old.values.getD v 0
    let b := b.change i fun u => {u with born := none,kind := n,kinds := new.kinds,resists := new.resists,values,most,health := max 1 (most-(u.most-u.health)),states := kept ++ new.states}
    if u.here then new.states.foldl (fun b a => r.fire b (.unit i) .enters a) b else b
/-- The numbers of the forms that a unit can take now. -/
def Rules.formsOf (b : Battle) (i : Nat) : List Nat :=
  if r.forms.isEmpty then [] else
  let s := (b.unit i).side
  (List.range r.forms.length).filter fun n =>
    let f := r.forms.getD n default
    let asked := b.told.countP fun (x,o) => x != i && (b.unit x).side = s && (match o with | .shift m _ _ => m == n | _ => false)
    (b.side s).forms.count n+asked < f.uses && f.able b i
/-- Take a form. -/
def Rules.transform (b : Battle) (i n : Nat) : Battle :=
  if !(r.formsOf b i).contains n then b else
  let f := r.forms.getD n default
  let b := {b with sides := b.sides.modify (b.unit i).side fun s => {s with forms := n :: s.forms},log := if b.keep then (b.round,i,.shift n 0 0) :: b.log else b.log}
  f.run (match f.into (b.unit i) with | some k => r.become b i k | none => b) i

/-! ## Blows -/

def Battle.tally (b : Battle) (skill : Nat) (f : Count → Count) : Battle :=
  let half := b.counts.size/2
  -- Effects of phases and of hooks belong to no skill.
  if b.dream || half ≤ skill then b else
  {b with counts := b.counts.modify (if (b.unit b.deed.user).side = 0 then skill else half+skill) f}
def Battle.deal (b : Battle) (f : Deed → Deed) : Battle := {b with deed := f b.deed}

/-- Damage of a skill to a unit: barriers first, then the health, the pools and the states that a hit ends. -/
def Rules.hurt (b : Battle) (i j k : Nat) (n : Nat) : Battle := Id.run do
  let mut b := b
  let mut n := n
  let u := b.unit j
  if u.states.any (0 < ·.soak) then
    let mut l := []
    for a in u.states do
      if 0 < a.soak then
        let held := min n a.soak
        if a.state.doll then b := b.deal fun d => {d with damage := d.damage+n}
        n := if a.state.doll then 0 else n-held
        if held < a.soak then l := {a with soak := a.soak-held} :: l
      else l := a :: l
    let kept := l.reverse
    b := b.change j fun u => {u with states := kept}
  if u.states.any (·.state.wakes) then for a in u.states do if a.state.wakes then b := r.finish b (.unit j) a
  let u := b.unit j
  let saves (a : Active) : Bool := a.state.endures || a.state.holds && u.health = u.most
  if u.health ≤ n && u.states.any saves then
    n := u.health-1
    -- A state that lasts saves the owner first.
    if !u.states.any fun a => saves a && !a.state.spent then
      if let some a := u.states.find? saves then
        b := (b.reveal j a.state.name).change j fun u => {u with states := u.states.filter (·.state.name != a.state.name),spent := if a.innate then {a with known := true} :: u.spent else u.spent}
  -- The phases of a boss are no secret of the battle, but a dream does not know them.
  if !b.dream then
    if let some p := (r.kinds.getD u.kind default).phases[u.phase]? then
      let border := u.most*p.below/100
      if p.holds && border < u.health then n := min n (u.health-border)
  n := min n u.health
  let lost := n
  let pour (u : Fighter) (f : Pool → Nat) (most : Nat) : Fighter := (List.range r.pools.size).foldl (fun u p => let g := f (r.pools.getD p default); if g = 0 then u else u.pour p ((g*lost/max 1 most : Nat) : Int)) u
  let most := u.most
  b := b.change j fun u => {(pour (u.lose lost) (·.taken) most) with took := u.took+lost,taken := u.taken+lost,struck := if b.deed.user = i && (b.unit i).side != u.side && 0 < lost then (b.round,k,b.deed.damage+lost) else u.struck}
  b := b.change i fun u => {(pour u (·.dealt) most) with dealt := u.dealt+lost}
  b := b.deal fun d => {d with damage := d.damage+lost}
  let fell := lost = u.health && 0 < n
  b := b.tally k fun c => {c with damage := c.damage+lost,felled := c.felled+if fell then 1 else 0}
  if fell && !b.dream then b := {b with falls := (b.round,j,(r.skill k).name) :: b.falls}
  if 0 < n then b := r.stir b j .hurt
  return if fell then r.stir b i .fells else b
def Battle.mendBy (b : Battle) (j k : Nat) (n : Nat) : Battle :=
  let u := b.unit j
  let n := min (b.balm j n) (u.most-u.health)
  if !u.alive || n = 0 then b else
  ((b.change j fun u => {u.gain n with mended := u.mended+n}).deal fun d => {d with healed := d.healed+n}).tally k fun c => {c with healed := c.healed+n}

/-- Give the state of the gauge to a unit whose gauge is empty. -/
def Rules.shatter (b : Battle) (i j : Nat) : Battle :=
  match r.gauge with
  | some g => let u := b.unit j; if u.pool g.pool = 0 && 0 < u.caps.getD g.pool 0 && !u.has g.state.name then r.give b (.unit j) g.state g.turns i else b
  | none => b
/-- The gauge of the target loses points. An empty gauge gives its state. -/
def Rules.press (b : Battle) (h : Blow) (j : Nat) (f : Int) : Battle :=
  match r.gauge with
  | none => b
  | some g =>
    let u := b.unit j
    if u.pool g.pool = 0 || u.has g.state.name || !u.alive then b else
    let n := g.loses h f
    if n = 0 then b else
    r.shatter (b.change j (·.pour g.pool (-(n:Int)))) h.user j

/-- Move a stage of the unit `j`. The unit `i` does it. -/
def Rules.bend (b : Battle) (i j v : Nat) (n : Int) : Battle :=
  if !(b.unit j).alive then b else
  let n := b.over j n fun n a => if a.state.bends = 100 then n else n*a.state.bends/100
  let enemy := (b.unit i).side != (b.unit j).side
  if enemy && n < 0 && b.any j (·.firm.contains v) then (b.unit j).states.foldl (fun b a => if a.state.firm.contains v then b.reveal j a.state.name else b) b else
  let b := b.change j fun u => {u with stages := u.stages.modify v fun x => max (-r.stages) (min r.stages (x+n))}
  if enemy && n < 0 then r.stir b j .lowered else if 0 < n then r.stir b j .raised else b

/-- One blow of a skill, with its element, a critical roll and luck. -/
def Rules.strike (b : Battle) (i j k : Nat) (s : Skill) (power : Nat) : Battle := Id.run do
  let mut b := b
  let h := r.blow b i j s power false b.deed.wide
  let u := b.unit j
  let f := if s.element.isEmpty then 100 else r.factor s.element {u with veil := none}
  -- A dream uses the known factor, and a battle writes the real one down.
  let f := if b.dream then r.factorOf u s.element else f
  let side := (b.unit i).side
  if !b.dream && !s.element.isEmpty && u.side != side && !(b.known.any fun (a,n,e) => a = side && e == s.element && n == u.name) then b := {b with known := (side,u.name,s.element) :: b.known}
  let (critical,c) := b.odds (r.critical h) r.parts
  b := c
  let (low,high) := r.luck
  let (l,c) := if low < high then b.roll (high-low+1) else (0,b)
  b := c
  let n := if s.exact.isSome then r.size h else r.size {h with critical}*((low+l : Nat):Int)/r.luckOf
  if f ≤ 0 then
    b := b.deal fun d => {d with nulled := d.nulled+1}
    if f < 0 then b := b.mendBy j k n.natAbs
    return b
  let n := max 1 n.toNat
  let weak := 100 < f
  let named := r.onWeak.filterMap fun e => match e.act with | .give s _ _ => some s.name | _ => none
  let fresh := (weak || critical) && (named.isEmpty || !named.any u.has)
  b := b.deal fun d => {d with hit := d.hit+1,weak := d.weak+if weak then 1 else 0,critical := d.critical+if critical then 1 else 0,fresh := d.fresh+if fresh then 1 else 0}
  if weak then b := b.tally k fun c => {c with weak := c.weak+1}
  b := r.note b {h with critical} n
  b := r.hurt b i j k n
  if (b.unit j).alive then
    b := r.press b {h with critical} j f
    if fresh then for e in r.onWeak do
      match e.act with
      | .give s turns _ => b := r.give b (match e.on with | .user => .unit i | _ => .unit j) s turns i
      | .stage v n => b := r.bend b i j v n
      | .pool p n => b := b.change (if e.on == .user then i else j) (·.pour p n)
      | .delay p => b := b.change j fun u => {u with clock := (u.clock:Int)+p*1000/max 1 (r.pace b j) |>.toNat}
      | .run f => b := f b i j
      | _ => pure ()
  return b

/-! ## Effects -/

/-- End the states of a place with these names or groups, or all of them. -/
def Battle.raze (b : Battle) (place : Place) (names : List String) : Battle :=
  b.editAt (·.filter fun a => !(names.isEmpty || names.contains a.state.name || names.contains a.state.group)) place
/-- Work one act on one unit. -/
def Rules.apply (b : Battle) (i j k : Nat) (s : Skill) (act : Act) : Battle := Id.run do
  let u := b.unit j
  match act with
  | .harm power blows more =>
    let (m,c) := if more = 0 then (0,b) else b.roll (more+1)
    let mut b := c
    for _ in [0:blows+m] do
      if (b.unit j).alive then b := r.strike b i j k s power
    return b
  | .flurry power l =>
    let (m,c) := b.roll l.length
    let mut b := c
    for _ in [0:l.getD m 1] do
      if (b.unit j).alive then b := r.strike b i j k s power
    return b
  | .heal power => return b.mendBy j k (max 0 (r.mend (r.blow b i j s power))).toNat
  | .part p w => if 0 ≤ p then return b.mendBy j k (part u p w).toNat else
      if (b.unit i).side != u.side then return r.hurt b i j k (part u p w).natAbs else return b.sway j (part u p w) s.name
  | .share p w => let n := (b.deed.damage*p.natAbs)/max 1 w; if 0 ≤ p then return b.mendBy j k n else if b.any j (·.unhurt) then return b else return b.sway j (-(n:Int)) s.name
  | .raise p =>
    if !u.down || u.gone then return b
    let free := (b.active (·.side == u.side)).length < (b.side u.side).slots
    let b := b.change j fun u => {u with down := false,health := max 1 (u.most*p/100),here := free && u.here,clock := max u.clock (b.now+100000/(max 1 (r.pace b j)).toNat)}
    return b.tally k fun c => {c with healed := c.healed+(b.unit j).health}
  | .give t turns more => let (m,b) := if more = 0 then (0,b) else b.roll (more+1); return r.give b (.unit j) t (r.turns b i t (if turns = 0 then 0 else turns+m)) i
  | .cure names => return (u.states.filter fun a => !a.innate && if names.isEmpty then !a.state.good else names.any fun n => n == a.state.name || n == a.state.group).foldl (fun b a => b.drop (.unit j) a.state.name) b
  | .strip => return (u.states.filter fun a => a.state.good && !a.innate).foldl (fun b a => b.drop (.unit j) a.state.name) b
  | .lift names => return b.raze (.side u.side) names
  | .exchange names =>
    let named (a : Active) : Bool := names.isEmpty || names.contains a.state.name || names.contains a.state.group
    let (x,y) := ((b.side 0).states,(b.side 1).states)
    let mix (l other : List Active) := l.filter (!named ·) ++ other.filter named
    return (b.editAt (fun _ => mix x y) (.side 0)).editAt (fun _ => mix y x) (.side 1)
  | .restage how =>
    if !u.alive then return b
    let (x,y) := ((b.unit i).stages,u.stages)
    let put (b : Battle) (i : Nat) (l : Array Int) : Battle := b.change i fun u => {u with stages := l}
    return match how with
      | .clear => put b j (y.map fun _ => 0)
      | .flip => put b j (y.map (-·))
      | .copy => put b i y
      | .swap => put (put b i y) j x
      | .steal => if i = j then b else put (put b i ((x.zip y).map fun (x,y) => min r.stages (x+max 0 y))) j (y.map (min 0))
  | .mimic => match u.last with
    | some q => return if i != j && !b.deed.echo && !b.deed.redone && (b.unit i).active && (b.unit i).busy.isNone then {b with queue := {unit := i,order := some (.use q u.aimed),extra := true,echo := true} :: b.queue} else b
    | none => return b
  | .retype kinds resists => return if !u.alive then b else b.change j fun u => {u with born := u.born.or (some (u.kinds,u.resists)),kinds,resists := resists.getD u.resists}
  | .row n => return b.change j fun u => {u with row := n}
  | .imbue t =>
    if !u.alive || u.has t.name then return b
    let (away,kept) := u.states.partition fun a => a.innate && !t.group.isEmpty && a.state.group == t.group
    let b := b.change j fun u => {u with
      states := kept ++ [{state := t,innate := true}],aside := u.aside ++ away.filter fun a => !u.guests.contains a.state.name
      guests := t.name :: u.guests.filter fun n => !away.any (·.state.name == n)}
    return if u.here then r.fire b (.unit j) .enters {state := t,innate := true} else b
  | .regain group =>
    if !u.alive || u.states.any (fun a => a.innate && a.state.group == group) then return b
    return match u.spent.find? (·.state.group == group) with
      | none => b
      | some a => b.change j fun u => {u with states := u.states ++ [a],spent := u.spent.erase a}
  | .stage v n => return r.bend b i j v n
  | .pool p n =>
    if !u.alive then return b
    let b := b.change j (·.pour p n)
    return if n < 0 && r.gauge.any (·.pool = p) then r.shatter b i j else b
  | .delay p => return b.change j fun u => {u with clock := max b.now ((u.clock:Int)+p*1000/max 1 (r.pace b j)).toNat}
  | .expel =>
    let l := b.bench u.side
    if l.isEmpty || !u.alive || u.states.any (·.state.locks) then return b
    let (n,b) := b.roll l.length
    return r.replace b j (l.getD n 0)
  | .trade keeps =>
    let old := b.unit i
    if u.here || !u.alive || u.side != old.side || old.states.any (·.state.locks) then return b
    let b := r.replace b i j
    if !keeps then return b
    let kept := old.states.filter fun a => !a.innate && !a.state.sticky && a.left.isSome
    return b.change j fun u => {u with stages := old.stages,states := u.states.filter (fun a => !kept.any (·.state.name == a.state.name)) ++ kept}
  | .copy uses =>
    let me := b.unit i
    if i = j || !u.alive || me.self.isSome then return b
    return b.change i fun m => {m with
      born := none,self := some ⟨(m.born.getD (m.kinds,m.resists)).1,(m.born.getD (m.kinds,m.resists)).2,m.values,m.skills,m.uses,m.cool⟩,kinds := u.kinds,resists := u.resists,values := u.values,stages := u.stages,skills := u.skills,
      uses := u.skills.map fun k => min uses (r.skill k).uses,cool := u.skills.map fun _ => 0}
  | .seal t turns => match u.last with
    | some q => return r.give b (.unit j) {t with bars := (r.skill q).name :: t.bars} turns i
    | none => return b
  | .encore turns => match u.last with
    | some q => return if u.alive && u.busy.isNone && 0 < turns then b.change j fun u => {u with busy := some ⟨q,i,0,turns,false⟩} else b
    | none => return b
  | .hurry late => match b.queue.find? (·.unit = j) with
    | none => return b
    | some e =>
      let rest := b.queue.filter (·.unit != j)
      let e := {e with moved := some late}
      return {b with queue := if late then rest ++ [e] else e :: rest}
  | .redo => match u.last with
    | some q => return if u.active && u.busy.isNone && i != j && !b.deed.echo && !b.deed.redone then {b with queue := {unit := j,order := some (.use q u.aimed),extra := true,redone := true} :: b.queue} else b
    | none => return b
  | .summon kind level => match r.kindOf kind with
    | none => return b
    | some _ => return r.join b {r.make kind level (b.unit i).side with vital := false,met := true}
  | .retreat => return if !u.active || (b.bench u.side).isEmpty then b else {r.leave b j with vacant := j :: b.vacant}
  | .become kind => return r.become b j kind
  | .hush names =>
    let (away,kept) := u.states.partition fun a => a.innate && !u.guests.contains a.state.name && (names.contains a.state.name || names.contains a.state.group)
    return b.change j fun u => {u with states := kept,aside := u.aside ++ away}
  | .barter group lasts =>
    if i = j || !u.alive then return b
    let mine (u : Fighter) : List Active := u.states.filter fun a => a.innate && a.state.group == group
    let (x,y) := (mine (b.unit i),mine u)
    if lasts then
      let take (out in_ : List Active) (u : Fighter) : Fighter := {u with states := u.states.filter (!out.contains ·) ++ in_.map ({· with known := true})}
      return (b.change i (take x y)).change j (take y x)
    let take (u : Fighter) (out in_ : List Active) : Fighter := {u with
      states := u.states.filter (fun a => !out.any (·.state.name == a.state.name)) ++ in_.map ({· with known := true})
      aside := u.aside ++ out.filter fun a => !u.guests.contains a.state.name
      guests := u.guests.filter (fun n => !out.any (·.state.name == n)) ++ in_.map (·.state.name)}
    return (b.change i (take · x y)).change j (take · y x)
  | .rob group takes =>
    let goods := u.states.filter fun a => a.innate && a.state.group == group
    if goods.isEmpty then return b
    let b := b.change j fun u => {u with states := u.states.filter fun a => !(a.innate && a.state.group == group)}
    return if takes && !(b.unit i).states.any (fun a => a.innate && a.state.group == group) then b.change i fun u => {u with states := u.states ++ goods.map ({· with known := true})} else b
  | .flee => return if u.side = 0 || (b.active (·.side == u.side)).length ≤ 1 && (b.bench u.side).isEmpty then {b with result := b.result.or (some (.fled u.side))} else b.change j fun u => {u with gone := true,here := false}
  | .fall => return b.sway j (-(u.health:Int)) s.name
  | .run f => return f b i j

def Act.strikes : Act → Bool | .harm .. | .flurry .. => true | _ => false
/-- An effect with its place and its roll. `hit` tells that the skill reached the target `j`. -/
def Rules.effect (b : Battle) (i j k : Nat) (s : Skill) (e : Effect) : Battle :=
  let (ok,b) := b.luck (r.likely b i j s e)
  if !ok then b else
  let own := (b.unit i).side
  let all (side : Nat) := match e.act with
    | .give t turns more => let (m,b) := if more = 0 then (0,b) else b.roll (more+1); r.give b (.side side) t (r.turns b i t (if turns = 0 then 0 else turns+m)) i
    | .lift names => b.raze (.side side) names
    | .exchange _ => r.apply b i i k s e.act
    | a => (b.active (·.side == side)).foldl (fun b j => r.apply b i j k s a) b
  match e.on with
  | .target => r.apply b i j k s e.act
  | .user => r.apply b i i k s e.act
  | .ours => all own
  | .theirs => all (1-own)
  | .field => match e.act with
    | .give t turns _ => r.give b .field t (r.turns b i t turns) i
    | .lift names => b.raze .field names
    | .exchange _ => r.apply b i i k s e.act
    | a => b.active.foldl (fun b j => r.apply b i j k s a) b

/-- Work a skill on its targets. Effects on the target need a hit. The other effects happen once, if one target was hit or if the skill needs none. -/
def Rules.resolve (b : Battle) (i k : Nat) (s : Skill) (targets : List Nat) : Battle := Id.run do
  let mut b := b.deal fun d => {d with wide := 1 < targets.eraseDups.length}
  let mut reached := []
  let mut back := false
  for j in targets do
    let u := b.unit j
    let enemy := u.side != (b.unit i).side
    if u.alive || s.aim == .fallen then
      if enemy && !s.pierces && b.any j (·.wards) then b := b.deal fun d => {d with nulled := d.nulled+1}
      else if let some name := thrown b i j s then
        b := (b.reveal j name).deal fun d => {d with nulled := d.nulled+1}
        back := true
        for e in s.effects do if e.on == .target then b := r.effect b i i k s e
      else if let some name := if i = j then none else r.stops b i j s then b := r.stir ((b.reveal j name).deal fun d => {d with nulled := d.nulled+1}) j .stopped
      else
        let (hit,c) := b.odds (r.chance b i j s) r.parts
        b := c
        if !hit then b := (b.deal fun d => {d with missed := d.missed+1}).tally k fun c => {c with missed := c.missed+1}
        else
          reached := j :: reached
          if enemy && s.near then b := b.deal fun d => {d with near := j :: d.near}
          let nulled := b.deed.nulled
          let doll := enemy && u.states.any fun a => a.state.doll && 0 < a.soak
          for e in s.effects do
            -- A target that takes no damage from the element feels no other effect of the blow.
            if e.on == .target && b.deed.nulled = nulled && !(doll && !e.act.strikes) then b := r.effect b i j k s e
  if !reached.isEmpty then
    for e in s.effects do if e.on != .target then b := r.effect b i (reached.getLastD i) k s e
  else
    if back then for e in s.effects do if e.on == .theirs then b := r.effect b i i k s {e with on := .ours}
    for e in s.effects do if e.anyway && e.on != .target then b := r.effect b i i k s e
  return b

/-- Work the effects that wait, handle the falls and go on until nothing waits. A chain ends after 40 rounds, so two traits cannot answer each other without end. -/
def Rules.calm (b : Battle) : Battle := Id.run do
  let mut b := r.settle b
  for _ in [0:40] do
    if b.waiting.isEmpty then return b
    let l := b.waiting
    b := {b with waiting := []}
    for x in l do
      let h := r.hooks.getD x.hook {state := "",on := .ends}
      if (b.unit x.owner).alive || h.giver || h.on == .falls || h.on == .leaves then
        let s : Skill := match h.like.bind r.skillOf with
          | some k => {r.skill k with effects := h.does,aim := .self}
          | none => {name := h.state,effects := h.does,aim := .self}
        b := h.does.foldl (fun b e => r.effect b x.owner x.target r.skills.size s e) b
    b := r.settle b
  return {b with waiting := []}

end Gamelib.PartyBattle
