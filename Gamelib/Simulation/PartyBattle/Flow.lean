import Gamelib.Simulation.PartyBattle.Acts
import Gamelib.Simulation.Turns

/-! The course of a `PartyBattle`: legal orders, what a side sees, one turn, the order of the turns, a whole battle and its report. -/

namespace Gamelib.PartyBattle
open Lab
variable (r : Rules)

/-! ## Legal orders -/

/-- The units that a skill can take. For a group, these are all units that it hits. A hidden unit counts while the units choose the orders of a round, because it can be back when the order comes. -/
def Rules.targets (_ : Rules) (b : Battle) (i : Nat) (s : Skill) : List Nat :=
  match s.aim with
  | .self => [i]
  | .friend | .friends => b.friends i
  | .other => (b.friends i).filter (· != i)
  | .fallen => let side := (b.unit i).side; (List.range b.units.size).filter fun j => let u := b.unit j; u.side == side && u.down && !u.gone
  | .reserve => b.bench (b.unit i).side
  | .everyone => b.active.filter fun j => j != i && !b.any j (·.far)
  | .foes | .random _ => (b.foes i).filter fun j => b.choosing || !b.any j (·.far)
  | .foe =>
    let l := (b.foes i).filter fun j => b.choosing || !b.any j (·.hides)
    let l := if s.near then let front := l.foldl (fun n j => min n (b.unit j).row) 1000; l.filter fun j => (b.unit j).row = front else l
    let drawn := l.filter fun j => b.any j (·.draws)
    if drawn.isEmpty then l else drawn
/-- The names, tags and elements that the states of a unit close. -/
def barred (b : Battle) (i : Nat) (s : Skill) : Bool := b.any i fun t => !t.bars.isEmpty && t.bars.any fun n => n == s.name || n == s.element || s.tags.contains n
def pays (u : Fighter) (s : Skill) : Bool := s.costs.all fun (p,n) => n ≤ u.pool p
def Rules.ready (b : Battle) (i k : Nat) (item : Bool := false) : Bool :=
  let u := b.unit i
  let s := r.worked b i k
  (if item then s.item && (b.side u.side).bag.any fun (n,stock) => n = k && 0 < stock else
    match u.skills.idxOf? k with
    | none => false
    | some p => (s.uses = 0 || 0 < u.uses.getD p 0) && u.cool.getD p 0 = 0) && pays u s && !barred b i s && !(!r.trainer && b.any i fun t => 100 ≤ t.skips && !t.except.isEmpty && !t.except.any fun n => n == s.name || s.tags.contains n) && s.needs b i
/-- The unit can use the skill now, apart from the target. A skill of the last resort waits until all others are closed. -/
def Rules.usable (b : Battle) (i k : Nat) (item : Bool := false) : Bool :=
  if !item && r.resort = some k && !(b.unit i).skills.contains k then !(b.unit i).skills.any (r.ready b i ·) else r.ready b i k item
def Rules.boosts (u : Fighter) (s : Skill) : Nat := match r.boost with | none => 0 | some x => min x.most (u.pool x.pool - ((s.costs.lookup x.pool).getD 0))
def Rules.canLeave (b : Battle) (i : Nat) : Bool := (!b.any i (·.locks) || r.slips b i) && !(r.trainer && (b.unit i).busy.isSome)
/-- The rules allow the order. A target counts only for skills that take one. -/
def Rules.allows (b : Battle) (i : Nat) (o : Order) : Bool :=
  let aims (k t : Nat) := let s := r.worked b i k; let l := r.targets b i s; if s.aim.single then l.contains t else !l.isEmpty
  (b.unit i).active && match o with
  | .pass => true
  | .use k t n => r.usable b i k && aims k t && n ≤ r.boosts (b.unit i) (r.worked b i k)
  | .item k t => r.usable b i k true && aims k t
  | .shift n k t => (r.formsOf b i).contains n && r.usable b i k && aims k t
  | .swap j => r.swaps && r.canLeave b i && (b.bench (b.unit i).side).contains j && !(b.told.any fun (_,o) => o == .swap j)
  | .flee => (r.flee b i).isSome && r.canLeave b i
/-- All orders of a unit. `pass` is one of them if the rules let units pass or if nothing else is left. -/
def Rules.orders (b : Battle) (i : Nat) : Array Order :=
  let u := b.unit i
  let aims (k : Nat) := let s := r.worked b i k; let l := r.targets b i s; if s.aim.single then l else l.take 1
  let held := r.trainer && u.busy.isSome
  let own := if held then #[] else match r.resort with | some k => if u.skills.any (r.ready b i ·) then u.skills else #[k] | none => u.skills
  let skills := own.flatMap fun k => if !r.usable b i k then #[] else
    ((aims k).flatMap fun t => (List.range (r.boosts u (r.worked b i k)+1)).map fun n => .use k t n).toArray
  let forms := r.formsOf b i
  let shifts := if held then #[] else forms.toArray.flatMap fun n => skills.filterMap fun | .use k t 0 => some (.shift n k t) | _ => none
  let items := (b.side u.side).bag.flatMap fun (k,_) => if r.usable b i k true then ((aims k).map (.item k)).toArray else #[]
  let swaps := if r.swaps then (((b.bench u.side).map .swap).filter (r.allows b i)).toArray else #[]
  let all := skills ++ shifts ++ items ++ swaps ++ (if r.allows b i .flee then #[.flee] else #[])
  if all.isEmpty || r.passes || held then all.push .pass else all

/-! ## What a side sees -/

/-- A unit of the other side as a player knows it. A reserve that nobody has seen looks like the mean of the own side with the usual attack of the own unit `guess`. Only the number of reserves is known. -/
def Rules.mask (b : Battle) (side guess : Nat) (u : Fighter) : Fighter := Id.run do
  let w := r.shown
  let own := b.units.filter fun x => x.side = side && !x.gone
  let mean (f : Fighter → Int) : Int := own.foldl (fun n x => n+f x) 0/max 1 own.size
  let common (u : Fighter) : Array Int := means b side u.values.size
  let most := max 10 (mean fun x => (x.most:Int)).toNat
  if !w.bench && !u.here && !u.met then
    let first := (own.getD (guess % max 1 own.size) default).skills.extract 0 1
    return {u with name := "?",kind := r.kinds.size,kinds := [],resists := [],states := [],values := common u,most,health := if u.alive then most else 0,skills := first,uses := first.map fun k => (r.skill k).uses,cool := first.map fun _ => 0,phase := 1000,veil := some [],arrives := 0,row := 0}
  -- A unit in disguise looks like the last reserve.
  let last := if u.here && u.states.any (·.state.mimics) then ((b.units.toList.filter fun x => x.side = u.side && x.alive && !x.here).getLast?) else none
  let u := match last with | some x => {u with name := x.name,kind := x.kind,kinds := x.kinds,resists := x.resists,states := u.states.filter (!·.state.mimics)} | none => u
  let open_ (l : List Active) := if l.all (·.state.shown) then l else l.filter fun a => a.state.shown || a.known
  let mut u := {u with phase := 1000,states := open_ u.states,aside := open_ u.aside,spent := open_ u.spent}
  if !w.factors then u := {u with veil := some (b.known.filterMap fun (s,n,e) => if s = side && n == u.name then some e else none)}
  if !w.skills then
    let l := (u.skills.toList.zip u.cool.toList).zipIdx.filter fun ((k,_),n) => n = 0 || u.seen.contains k
    u := {u with skills := (l.map (·.1.1)).toArray,cool := (l.map (·.1.2)).toArray,uses := (l.map fun ((k,_),_) => (r.skill k).uses).toArray}
  if !w.pools then u := {u with pools := u.caps}
  if !w.values then
    let part (p : Nat × Nat) : Nat := if p.1 = 0 || p.2 = 0 then 100 else 100*p.1/p.2
    u := {u with values := common u,might := part u.gave,tough := part u.got}
  if !w.health then u := {u with most,health := if u.health = 0 then 0 else most*((10*u.health+u.most-1)/max 1 u.most)/10}
  return u
/-- The battle as one side knows it, with other dice. They also choose which own unit lends its attack to the reserves that nobody has seen.
Elements, values, skills, orders, items, phases and reserves of the other side are hidden unless `Rules.shown` shows them. -/
def Rules.view (b : Battle) (side : Nat) (dice : Dice) : Battle :=
  {b with
    dice,mind := ⟨scramble (dice.state+0x51AFD7ED558CCD)⟩,dream := true,keep := false,log := [],counts := #[],pulses := [],falls := [],
    units := b.units.map fun u => if u.side = side then u else r.mask b side (dice.roll (2^20)).1 u,
    sides := b.sides.modify (1-side) fun s => {s with bag := #[]},
    told := b.told.filter fun (i,_) => (b.unit i).side = side,
    known := b.known.filter (·.1 = side),
    queue := b.queue.map fun e => if (b.unit e.unit).side = side then e else {e with order := none}}
/-- No player can see the dice of the battle. -/
theorem Rules.view_dice (b : Battle) (side : Nat) (dice secret other : Dice) :
    r.view {b with dice := secret,mind := other} side dice = r.view b side dice := rfl

/-- A computer player. It gets the view of its side, the unit and dice. `next` chooses who comes from the bench. -/
structure Brain where
  name : String := ""
  order : Battle → Nat → Dice → Order
  next : Battle → Nat → List Nat → Dice → Nat := fun _ _ l _ => l.headD 0
instance : Inhabited Brain := ⟨{order := fun _ _ _ => .pass}⟩
/-- One player for each side. -/
abbrev Brains := Nat → Brain
def versus (first second : Brain) : Brains := fun s => if s = 0 then first else second

def Battle.think (b : Battle) : Dice × Battle := let (n,mind) := b.mind.roll (2^53); (.ofSeed n,{b with mind})
/-- Ask a player. An order against the rules counts in `refused`, and the unit passes. -/
def Rules.ask (brains : Brains) (b : Battle) (i : Nat) : Order × Battle :=
  let (dice,b) := b.think
  let side := (b.unit i).side
  let o := (brains side).order (if b.dream then b else r.view b side dice) i dice
  if r.allows b i o then (o,b) else (.pass,{b with refused := b.refused+1})

/-! ## The end and new units -/

/-- Sort units by speed. Dice decide between equal speeds. -/
def Rules.bySpeed (b : Battle) (l : List Nat) : List Nat × Battle :=
  let (l,b) := l.foldl (init := (([]:List (Nat × Initiative)),b)) fun (l,b) i => let (t,b) := b.roll 1024; ((i,⟨0,1024*r.haste b i (r.pace b i)+t⟩) :: l,b)
  ((Initiative.schedule (·.2) l.reverse).map (·.1),b)

def Battle.stands (b : Battle) (s : Nat) : Bool := b.units.any fun u => u.side = s && u.vital && u.alive
def Battle.judge (b : Battle) : Battle :=
  if b.result.isSome then b else match b.stands 0,b.stands 1 with
  | true,true => b
  | true,false => {b with result := some (.won 0)}
  | false,true => {b with result := some (.won 1)}
  | false,false => {b with result := some .draw}
/-- `Battle.judge` with the rules for a double fall and for the rest of the round. -/
def Rules.judge (b : Battle) (ends : Bool := false) : Battle :=
  if r.lapses && !ends then b else
  let c := b.judge
  if c.result == some .draw && b.result.isNone then match r.both b with | some s => {c with result := some (.won s)} | none => c else c
/-- Units come onto the field at the same time. The faster one enters first, but all of them stand there before the first trait works. -/
def Rules.arrive (b : Battle) (l : List Nat) : Battle :=
  match l with
  | [] => b
  | [i] => r.calm (r.enter b i)
  | l =>
    let b := {b with units := l.foldl (fun units i => units.modify i fun u => {u with here := true}) b.units}
    let (l,b) := r.bySpeed b l
    r.calm (l.foldl r.enter b)
/-- Ask a side who takes `free` places. The other side does not see the choice. The units of `without` cannot come. -/
def Rules.choose (brains : Brains) (b : Battle) (s free : Nat) (without : List Nat := []) : List Nat × Battle := Id.run do
  let mut b := b
  let mut out := []
  for _ in [0:free] do
    let l := (b.bench s).filter fun j => !out.contains j && !without.contains j
    if !l.isEmpty then
      let (dice,c) := b.think
      b := c
      let j := if l.length = 1 then l.headD 0 else (brains s).next (if b.dream then b else r.view b s dice) s l dice
      out := out ++ [if l.contains j then j else l.headD 0]
  return (out,b)
/-- Fill the free places of both sides from the bench. -/
def Rules.fill (brains : Brains) (b : Battle) : Battle :=
  let free (s : Nat) := (b.side s).slots - (b.active (·.side == s)).length
  let (x,b) := r.choose brains b 0 (free 0)
  let (y,b) := r.choose brains b 1 (free 1)
  r.arrive b (x ++ y)
/-- Fill the places that `Act.retreat` left. -/
def Rules.relieve (brains : Brains) (b : Battle) : Battle :=
  if b.vacant.isEmpty then b else
  b.vacant.reverse.foldl (init := {b with vacant := []}) fun b i =>
    match r.choose brains b (b.unit i).side 1 [i] with
    | ([j],b) => (r.arrive (b.follow i j) [j]).change j fun u => {u with came := b.round+1}
    | (_,b) => b

/-! ## One turn -/

/-- Carry out a skill on its targets now. -/
def Rules.cast (b : Battle) (i k : Nat) (s : Skill) (target : Nat) : Battle :=
  let (q,s,target,b) : Nat × Skill × Nat × Battle := match s.calls with
    | none => (k,s,target,b)
    | some f =>
      let l := (f b i).filter fun q => (r.skill q).calls.isNone
      let (x,b) := b.roll l.length
      match l[x]? with
      | none => (k,s,target,b)
      | some q =>
        let s := r.worked b i q
        let own := r.targets b i s
        let (y,b) := b.roll own.length
        (q,s,if own.contains target then target else own.getD y target,b)
  let l := r.targets b i s
  let any (l : List Nat) (b : Battle) : Nat × Battle := if l.length = 1 then (l.headD 0,b) else let (x,b) := b.roll l.length; (l.getD x 0,b)
  -- A state can pull the skill to its owner. With several such units, a target that is one of them keeps the skill, or the dice choose.
  let catchers := if s.aim != .foe || s.pierces then [] else l.filter fun j => (b.unit j).states.any fun a => a.state.pulls.any fun n => n == s.element || s.tags.contains n
  let (pulled,b) := if catchers.isEmpty || catchers.contains target then (target,b) else any catchers b
  let b := if pulled != target then (b.unit pulled).states.foldl (fun b a => if a.state.pulls.isEmpty then b else b.reveal pulled a.state.name) b else b
  let (l,b) : List Nat × Battle := match s.aim with
    | .random n => if l.isEmpty then ([],b) else n.fold (init := ([],b)) fun _ _ (out,b) => let (x,b) := b.roll l.length; (l.getD x 0 :: out,b)
    | a => if !a.single then (l,b) else if l.contains pulled then ([pulled],b) else if r.retargets && !l.isEmpty then let (x,b) := any l b; ([x],b) else ([],b)
  let b := if r.hooks.isEmpty then b else r.calm (r.stir b i .uses)
  if !(b.unit i).active then b else
  let b := (b.deal fun d => {d with user := i}).tally k fun c => {c with uses := c.uses+1}
  let b := r.resolve b i q s l
  b.change i fun u => {u with
    seen := if u.seen.contains k then u.seen else k :: u.seen,last := some k,aimed := l.headD target,
    streak := if b.deed.hit+b.deed.healed = 0 && 0 < b.deed.missed+b.deed.nulled then 0 else if u.last == some k then u.streak+1 else 1}
/-- Pay for a skill and begin it. A skill that the unit can no longer use does nothing. -/
def Rules.begin (b : Battle) (i k target boost : Nat) : Battle :=
  if !r.usable b i k then b else
  let s := r.worked b i k
  let s := if boost = 0 then s else match r.boost with | some x => x.change s boost | none => s
  let cost := if s.uses = 0 then 1 else r.drain b i target s
  let b := b.change i fun u =>
    let u := s.costs.foldl (fun u (p,n) => u.pour p (-(n:Int))) u
    let u := match r.boost with | some x => if boost = 0 then u else u.pour x.pool (-(boost:Int)) | none => u
    match u.skills.idxOf? k with
    | some p => {u with uses := u.uses.modify p (·-cost),cool := if s.cool = 0 then u.cool else u.cool.setIfInBounds p (s.cool+1)}
    | none => u
  let w := r.windup b i s
  if 0 < w then
    let b := b.change i fun u => {u with busy := some ⟨k,target,boost,w,true⟩,seen := if u.seen.contains k then u.seen else k :: u.seen}
    match s.shelter with | some t => r.give b (.unit i) t 0 i | none => b
  else
    let (n,b) := if s.lasts.2 = 0 then (0,b) else b.roll (s.lasts.2+1)
    let b := if s.lasts.1+n ≤ 1 then b else b.change i fun u => {u with busy := some ⟨k,target,boost,s.lasts.1+n-1,false⟩}
    r.cast b i k s target
/-- Go on with a preparation or with a skill that repeats. -/
def Rules.proceed (b : Battle) (i : Nat) (y : Busy) : Battle :=
  let s := r.worked b i y.skill
  let s := if y.boost = 0 then s else match r.boost with | some x => x.change s y.boost | none => s
  if y.windup && 1 < y.left then b.change i fun u => {u with busy := some {y with left := y.left-1}} else
  let b := b.change i fun u => {u with busy := if y.windup || y.left ≤ 1 then none else some {y with left := y.left-1}}
  let b := match s.shelter with | some t => if y.windup then b.drop (.unit i) t.name else b | none => b
  r.cast b i y.skill s y.target
def Rules.carry (b : Battle) (i : Nat) (o : Order) : Battle :=
  let b := (b.deal fun d => {d with order := o})
  let b := if b.keep then {b with log := (b.round,i,o) :: b.log} else b
  match o with
  | .pass => b
  | .use k t n => r.begin b i k t n
  | .shift n k t => r.begin (r.calm (r.transform b i n)) i k t 0
  | .item k t => if !r.usable b i k true then b else
      let b := {b with sides := b.sides.modify (b.unit i).side fun s => {s with bag := s.bag.map fun (n,stock) => if n = k then (n,stock-1) else (n,stock)}}
      r.cast b i k (r.skill k) t
  | .swap j => if (b.unit j).alive && !(b.unit j).here && r.canLeave b i then (r.calm (r.replace b i j)).change j fun u => {u with came := b.round+1} else b
  | .flee => let (ok,b) := b.luck ((r.flee b i).getD 0); if ok && r.canLeave b i then {b with result := some (.fled (b.unit i).side)} else b
/-- Units that were hit by a near skill answer with the skill of their state. Nobody answers an answer. -/
def Rules.answers (b : Battle) (i : Nat) : Battle :=
  if b.deed.near.isEmpty then b else
  let deed := b.deed
  let b := deed.near.eraseDups.foldl (init := b) fun b j =>
    if !(b.unit j).active || !(b.unit i).active || b.any j (100 ≤ ·.skips) then b else
    match b.over j none fun (o : Option String) a => o.or a.state.counter with
    | none => b
    | some n => match r.skillOf n with
      | none => b
      | some k => let s := r.worked b j k; if !s.needs b j then b else (r.resolve ((b.deal fun _ => {user := j}).tally k fun c => {c with uses := c.uses+1}) j k s [i])
  {b with deed}
/-- The phases of units whose health fell to a border. -/
def Rules.phases (b : Battle) : Battle := Id.run do
  if b.dream then return b
  let mut b := b
  for i in [0:b.units.size] do
    let u := b.unit i
    if u.active then
      let l := (r.kinds.getD u.kind default).phases
      for n in [u.phase:l.length] do
        let p := l.getD n default
        if (b.unit i).active && (b.unit i).phase = n && 100*(b.unit i).health ≤ p.below*u.most then
          b := b.change i fun u => {u with phase := n+1}
          let s : Skill := {name := "phase",effects := p.effects,aim := .self}
          b := p.effects.foldl (fun b e => r.effect b i i r.skills.size s e) b
  return r.calm b
/-- The end of an own turn: states, rests of skills and pools. -/
def Rules.close (b : Battle) (i : Nat) : Battle :=
  if !(b.unit i).active then b else
  let b := r.countAll (r.stir b i .closes) (.unit i) .closes
  b.change i fun u =>
    let u := {u with extra := 0,took := 0,cool := if u.cool.any (0 < ·) then u.cool.map (·-1) else u.cool}
    (List.range r.pools.size).foldl (fun u p => let n := (r.pools.getD p default).turn; if n = 0 then u else u.pour p n) u
/-- The wait after an order on a timeline. -/
def Rules.wait (b : Battle) (i : Nat) (o : Order) : Nat :=
  let percent := match o with
    | .use k _ _ => if (b.unit i).busy.any (·.windup) then (r.worked b i k).charge else (r.worked b i k).delay
    | .item k _ => (r.skill k).delay
    | .pass => 50
    | _ => 100
  percent*1000/(max 1 (r.pace b i)).toNat
/-- What follows an action: answers, falls, phases, a further action or the end of the turn. -/
def Rules.after (brains : Brains) (b : Battle) (i : Nat) (o : Order) (idle : Bool) : Battle :=
  let b := r.calm (r.stir (r.calm (r.answers b i)) i .acts)
  let b := if idle || b.deed.echo || !(o matches .use .. | .shift ..) || !r.hooks.any (·.on == .watches) then b else r.calm (b.active.foldl (fun b j => if j = i then b else r.stir b j .watches) b)
  let b := r.phases b |> r.judge
  let b := if b.result.isSome then b else r.relieve brains b
  if b.result.isSome then b else
  let more := !idle && (b.unit i).active && (b.unit i).extra < r.chain && r.again b b.deed
  let b := if more then {b.change i fun u => {u with extra := u.extra+1} with queue := {unit := i,extra := true} :: b.queue} else
    let b := match r.tempo with | .timeline _ => let w := r.wait b i (if idle then .flee else o); b.change i fun u => {u with clock := max b.now u.clock+w} | _ => b
    r.judge (r.calm (r.close b i))
  let b := match r.tempo with
    | .sides _ => {b with icons := r.spend b.icons (if idle then {b.deed with order := .flee,missed := 0,nulled := 0,weak := 0,critical := 0} else b.deed)}
    | _ => b
  if b.result.isSome || !r.prompt then b else r.fill brains b
/-- The turn of a unit from its order on: lost turns, lost control, and the order itself. -/
def Rules.obey (brains : Brains) (b : Battle) (i : Nat) (o : Order) : Battle := Id.run do
  let (o,b) := match o with | .shift n k t => (Order.use k t,r.calm (r.transform b i n)) | o => (o,b)
  let mut b := b
  if r.trainer then
    match o with
    | .item .. => return r.after brains (r.carry b i o) i o false
    | .swap j =>
      b := r.carry b i o
      return r.after brains (if (b.unit i).here then b else r.calm (r.close b j)) i o false
    | _ => pure ()
  let tags := match o with | .use k _ _ => let s := r.worked b i k; s.name :: s.tags | _ => []
  let mut idle := false
  let mut control := Control.own
  for a in b.over i ([]:List Active) (fun l a => if a.state.skips = 0 && a.state.control == .own then l else a :: l) do
    if 0 < a.state.skips && !idle && !a.state.except.any tags.contains then
      let (lost,c) := b.luck a.state.skips
      b := c
      idle := lost
    if a.state.control != .own && control == .own then
      let (lost,c) := b.luck a.state.strays
      b := c
      if lost then control := a.state.control
  let u := b.unit i
  if idle then
    b := {b with idle := if b.dream then b.idle else b.idle.modify u.side (·+1)}
    return r.after brains b i o true
  if control != .own then
    let l := match control with | .foes => b.foes i | .friends => (b.friends i).filter (· != i) | .self => [i] | _ => b.active.filter (· != i)
    if !l.isEmpty then
      let (n,c) := b.roll l.length
      let k := u.skills.getD 0 r.skills.size
      b := {b with dice := c.dice}
      b := r.resolve (b.tally k fun c => {c with uses := c.uses+1}) i k (r.worked b i k) [l.getD n 0]
    return r.after brains b i o false
  b := match u.busy with
    | some y => r.proceed (b.deal fun d => {d with order := .use y.skill y.target y.boost}) i y
    | none => r.carry b i o
  return r.after brains b i (match u.busy with | some y => .use y.skill y.target | none => o) false
/-- One entry of the queue. -/
def Rules.turn (brains : Brains) (b : Battle) (e : Entry) : Battle :=
  let i := e.unit
  if !(b.unit i).active || r.lapses && (b.foes i).isEmpty then b else
  let b := {b with deed := {user := i,echo := e.echo,redone := e.redone}}
  if e.echo then match e.order with
    | some (.use k t _) => r.after brains (r.cast (b.deal fun d => {d with order := .use k t}) i k (r.worked b i k) t) i (.use k t) false
    | _ => b
  else
  let idle := r.trainer && e.order matches some (.item ..) | some (.swap _)
  let b := if e.extra then b else
    let b := {b.change i fun u => {u with turns := u.turns+1,stay := u.stay+1,extra := 0} with acts := b.acts+1}
    if idle then b else r.judge (r.calm (r.countAll (r.stir b i .opens) (.unit i) .opens))
  if b.result.isSome then b
  else if !(b.unit i).active then (if r.prompt then r.fill brains b else b)
  -- A unit that surely loses its turn or that is busy makes no choice.
  else if !r.trainer && ((b.unit i).busy.isSome || b.any i (fun s => 100 ≤ s.skips && s.except.isEmpty)) then r.obey brains b i .pass
  else match e.order with
    | some o => r.obey brains b i o
    | none => let (o,b) := r.ask brains b i; r.obey brains b i o

/-! ## The order of the turns -/

/-- The place of an order among the others. A lower one comes first. -/
def Rules.rank (b : Battle) (i : Nat) (o : Order) : Nat := (r.phase b i o).getD <| match (b.unit i).busy with
  | some y => (1000-(r.worked b i y.skill).priority).toNat
  | none => match o with | .swap _ => 10 | .flee => 20 | .item .. => 30 | .use k _ _ | .shift _ k _ => (1000-(r.worked b i k).priority).toNat | .pass => 1000
def Rules.rush (b : Battle) (i : Nat) (soon : Bool) : Int := r.haste b i (r.pace b i)+if soon then 1000000 else 0
/-- Units take the forms of their orders, the fastest one first. -/
def Rules.shiftAll (b : Battle) (l : List (Nat × Order)) : List (Nat × Order) × Battle :=
  let shifts := l.filterMap fun (i,o) => match o with | .shift n _ _ => some (i,n) | _ => none
  if shifts.isEmpty then (l,b) else
  let (order,b) := r.bySpeed b (shifts.map (·.1))
  (l.map fun (i,o) => (i,match o with | .shift _ k t => .use k t | o => o),
    r.calm (order.foldl (fun b i => match shifts.lookup i with | some n => r.transform b i n | none => b) {b with told := []}))
/-- Sort chosen orders. A change of places comes first, then an escape, an item and the skills by priority. -/
def Rules.arrange (b : Battle) (l : List (Nat × Order)) : Battle :=
  let (l,b) := r.shiftAll {b with choosing := false} l
  let b := {b with told := l}
  let (l,b) := l.foldl (init := (([]:List (Entry × Initiative)),b)) fun (l,b) (i,o) =>
    let (t,b) := b.roll 1024
    let (soon,b) := match (b.unit i).states.find? (0 < ·.state.first) with | some a => b.odds a.state.first r.parts | none => (false,b)
    (({unit := i,order := some o,soon},⟨r.rank b i o,1024*r.rush b i soon+t⟩) :: l,b)
  let l := (Initiative.schedule (·.2) l.reverse).map (·.1)
  {b with told := l.map fun e => (e.unit,e.order.getD .pass),queue := l}
/-- Sort the turns that wait again. Equal ones keep their order. -/
def Rules.rearrange (b : Battle) : Battle :=
  if b.queue.any (·.extra) || b.queue.length < 2 then b else
  {b with queue := Initiative.schedule (fun e => ⟨match e.moved with | some late => if late then 1000000 else 0 | none => 1+r.rank b e.unit (e.order.getD .pass),r.rush b e.unit e.soon⟩) b.queue}
/-- The orders of all units that have none yet. Each one sees the state at the start of the round and the orders of its friends before it. With more than
one unit on a side the dice of the players choose who thinks first, so the place in the team decides nothing. -/
def Rules.chooseAll (brains : Brains) (b : Battle) : Battle :=
  let b := {b with choosing := true}
  let (l,b) := if b.active.length ≤ 2 then (b.active,b) else let (dice,b) := b.think; ((dice.shuffle b.active.toArray).1.toList,b)
  let b := l.foldl (init := b) fun b i =>
    if b.told.any (·.1 = i) then b else
    if !r.trainer && ((b.unit i).busy.isSome || b.any i (fun s => 100 ≤ s.skips && s.except.isEmpty)) then {b with told := b.told ++ [(i,.pass)]} else
    let (o,b) := r.ask brains b i
    {b with told := b.told ++ [(i,o)]}
  r.arrange b b.told
/-- The end of a round: states, arrivals and the limit. -/
def Rules.endRound (brains : Brains) (b : Battle) : Battle :=
  let b := {b with deed := {user := b.units.size}}
  let b := b.active.foldl (fun b i => if r.hooks.isEmpty then b else r.stir b i .round) b
  let b := b.active.foldl (fun b i => r.countAll b (.unit i) .round) b
  let b := r.countAll (r.countAll (r.countAll b (.side 0) .round) (.side 1) .round) .field .round
  -- States of free places go on too.
  let b := if b.sides.all (·.left.isEmpty) then b else {b with sides := b.sides.map fun s => {s with left := (s.left.map fun l => l.filterMap fun a => if a.left.any (· ≤ 1) then none else some {a with left := a.left.map (·-1)}).filter (!·.isEmpty)}}
  let b := r.phases (r.calm b)
  -- In a round that lapses, a hold of a fallen unit still counts at the end.
  let b := if r.lapses then b.units.size.fold (fun i _ b => if (b.unit i).down then b.unbind i else b) b else b
  let b := r.judge b true
  if b.result.isSome then b else
  let b := {b with told := [],round := b.round+1,leads := if b.dream then b.leads else b.leads.push (b.share 0-b.share 1)}
  let b := r.judge (r.fill brains b) true
  if b.result.isNone && r.limit < b.round then {b with result := some .stopped} else b
/-- Find the next turns when nobody waits. -/
def Rules.deal (brains : Brains) (b : Battle) : Battle :=
  match r.tempo with
  | .together | .inTurn =>
    let b := if b.begun then r.endRound brains b else {b with begun := true}
    if b.result.isSome then b else
    if r.tempo == .together then r.chooseAll brains b else
    let (l,b) := r.bySpeed b b.active
    {b with queue := l.map fun i => {unit := i}}
  | .sides more =>
    let over := b.icons.whole+b.icons.half = 0 || (b.active (·.side == b.phase)).isEmpty
    let b := if over && b.begun && b.phase = 1 then r.endRound brains b else b
    if b.result.isSome then b else
    let b := if over then let phase := 1-b.phase; {b with phase,begun := b.begun || phase = 1,icons := {whole := (b.active (·.side == phase)).length+more},cursor := b.cursor.setIfInBounds phase 1000} else b
    let l := b.active (·.side == b.phase)
    match (l.find? (b.cursor.getD b.phase 1000 < ·)).or l.head? with
    | none => {b with icons := {}}
    | some i => {b with queue := [{unit := i}],cursor := b.cursor.setIfInBounds b.phase i}
  | .timeline length =>
    match (Turns.soonest? (b.unit · |>.clock) b.active).map fun i => (i,(b.unit i).clock) with
    | none => r.endRound brains b
    | some (i,c) => if b.round*max 1 length ≤ c then r.endRound brains {b with now := max b.now (b.round*max 1 length)} else {b with now := max b.now c,queue := [{unit := i}]}
/-- One step: a turn, or the end of a round with the next order of turns. A finished battle stays as it is. -/
def Rules.step (brains : Brains) (b : Battle) : Battle :=
  if b.result.isSome then b else match b.queue with
  | [] => r.deal brains b
  | e :: rest =>
    let b := r.turn brains {b with queue := rest} e
    if r.live && r.tempo == .together && b.result.isNone then r.rearrange b else b
def Rules.steps (brains : Brains) (n : Nat) (b : Battle) : Battle := Turns.run (·.result.isSome) (r.step brains) n b
theorem Rules.steps_done (brains : Brains) (n : Nat) (b : Battle) (h : b.result.isSome = true) : r.steps brains n b = b := Turns.run_over (over := fun b : Battle => b.result.isSome) h n
/-- A battle that the player saves after `m` steps and loads later ends like a battle without a break. -/
theorem Rules.steps_add (brains : Brains) (m n : Nat) (b : Battle) : r.steps brains (m+n) b = r.steps brains n (r.steps brains m b) := Turns.run_add ..

/-- The start of a battle. The first `slots` units of each side stand on the field, and the others wait on the bench. -/
def Rules.start (units : List Fighter) (dice : Dice) (sides : Array Side := #[{},{}]) (known : List (Nat × String × String) := []) (keep : Bool := false) (phase : Nat := 1) : Battle :=
  let place (l : List Fighter) : List Fighter := (l.foldl (init := ([],#[0,0])) fun (out,n) u =>
    let here := u.here && u.alive && u.arrives ≤ 1 && n.getD u.side 0 < (sides.getD u.side default).slots
    ({u with here,met := here} :: out,if here then n.modify u.side (·+1) else n)).1.reverse
  let units := (place units).toArray
  let b : Battle := {units,sides,dice,mind := ⟨scramble (dice.state+0x24B8F1E6D3C5A9)⟩,known,keep,phase,counts := .replicate (2*r.skills.size) {}}
  let b := {b with deed := {user := units.size}}
  let l := (r.bySpeed b b.active)
  let b := r.calm (l.1.foldl r.enter l.2)
  {b with units := b.units.map fun u => {u with clock := 100000/(max 1 (u.values.getD r.speed 0)).toNat}}

/-! ## Reports -/

/-- A finished battle in numbers. Read `counts` with `Rules.counted`. -/
structure Report where
  ending : Ending
  rounds : Nat
  acts : Nat
  /-- The units at the end with their damage, dealt and taken. -/
  units : Array Fighter
  sides : Array Side
  counts : Array Count
  pulses : List (String × Nat)
  falls : List (Nat × Nat × String)
  idle : Array Nat
  refused : Nat
  leads : Array Int
  known : List (Nat × String × String)
  log : List (Nat × Nat × Order)
  deriving Inhabited
def Report.won (x : Report) : Bool := x.ending == .won 0
/-- For the functions about the course of a game. A battle without a winner has none. -/
instance : Match Report := {won := fun x => match x.ending with | .won s => some (s = 0) | _ => none,began := fun _ => true,course := fun x => ⟨x.leads.toList,match x.ending with | .won s => some (s = 0) | _ => none⟩}
def Battle.report (b : Battle) : Report :=
  {ending := b.result.getD .stopped,rounds := b.round,acts := b.acts,units := b.units,sides := b.sides,counts := b.counts,pulses := b.pulses,falls := b.falls.reverse,idle := b.idle,refused := b.refused,leads := b.leads,known := b.known,log := b.log.reverse}
/-- What a skill did for a side. -/
def Rules.counted (x : Report) (name : String) (side : Nat := 0) : Count := match r.skillOf name with
  | some k => x.counts.getD (side*r.skills.size+k) {}
  | none => {}
/-- The health of the first side at the end in percent of its full health. -/
def Report.left (x : Report) (side : Nat := 0) : Nat := let l := x.units.filter (·.side = side); 100*(l.foldl (· + ·.health) 0)/max 1 (l.foldl (· + ·.most) 0)
/-- Play to the end. A battle ends at the latest with the limit of rounds, or after 200 steps for each round. -/
def Rules.play (brains : Brains) (b : Battle) : Report := (r.steps brains (200*(r.limit+1)) b).report

end Gamelib.PartyBattle
