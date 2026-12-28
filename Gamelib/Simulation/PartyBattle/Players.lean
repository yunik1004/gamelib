import Gamelib.Simulation.PartyBattle.Flow

/-! Computer players for a `PartyBattle`. Each one gets the view of its side, so it cannot read a hidden element, a hidden skill, an order of the other side or the dice of the battle.

`chance` takes any legal order. `novice` takes the biggest number and does not think about elements. `fair` compares expected damage, health and states for this one action. `sharp` tries the best
target of each skill in its head and plays some turns on. `script` follows the habits of a kind, as enemies do. -/

namespace Gamelib.PartyBattle
open Lab
variable (r : Rules)

/-- The mean damage of all blows of a skill on one unit, with the chance to hit and the known elements. Luck counts with its mean. -/
def Rules.expect (b : Battle) (i j : Nat) (s : Skill) : Int :=
  let sure := r.chance b i j s
  let blows := match s.aim with | .random n => (n:Int)*100/max 1 (r.targets b i s).length | _ => 100
  let luck : Int := if s.exact.isSome then 2*r.luckOf else (r.luck.1+r.luck.2:Nat)
  -- `twice` is two times the number of blows.
  let hits (power twice : Nat) : Int :=
    let h := r.blow b i j s power
    let c : Int := if s.exact.isSome then 0 else min r.parts (r.critical h)
    r.size h*(100*r.parts+c*(r.criticals-100))/(100*r.parts)*twice/2
  s.effects.foldl (init := 0) fun n e => match e.act with
    | .harm power m more => n+hits power (2*m+more)*blows/100*luck/(2*r.luckOf)*sure/r.parts*e.chance/100
    | .flurry power l => n+hits power (2*l.sum/max 1 l.length)*blows/100*luck/(2*r.luckOf)*sure/r.parts*e.chance/100
    | .part p => if p < 0 && s.aim.hostile && e.on == .target then n - part (b.unit j) p*sure/r.parts*e.chance/100 else n
    | _ => n
/-- A rough worth of a state for its owner, in percent of a usual action. Bad states count below zero. -/
def worth (s : State) (turns : Nat) : Int :=
  let t : Int := if turns = 0 then 5 else min 5 turns
  let values := s.values.foldl (fun n (_,c) => n+c) 0
  let n := values/3 + (s.deals-100)/2 + (100-s.takes)/2 + 2*s.pulse - (s.skips:Int)*2/3 + (if s.soak+s.soakPart = 0 then 0 else 30) + (if s.wards || s.endures then 25 else 0)
    + (if s.hides then 15 else 0) + (if s.raises = 0 then 0 else 40) + (if s.control == .own then 0 else -50) - (if s.bars.isEmpty then 0 else 30) + (if s.counter.isSome then 15 else 0)
    + s.pools.foldl (fun n (_,c) => n+c) 0 - s.with_.foldl (fun n (_,c) => n+(100-c)/6) 0 + s.against.foldl (fun n (_,c) => n+(100-c)/6) 0
  n*t/3
/-- The points of `fair` for an order: about 100 for a fall, and the lost part of the health for everything less. -/
def Rules.points (b : Battle) (i : Nat) (o : Order) : Int :=
  let me := b.unit i
  let usual (k t boost : Nat) (item : Bool) : Int :=
    let s := r.skill k
    let s := if boost = 0 then s else match r.boost with | some x => x.change s boost | none => s
    let l := if s.aim.single then [t] else r.targets b i s
    -- The damage that friends have promised already in this round.
    let promised (j : Nat) : Int := b.told.foldl (init := 0) fun n (x,o) => match o with
      | .use q y _ => if x != i && (r.skill q).aim == .foe && y = j then n+r.expect b x j (r.skill q) else n
      | _ => n
    let state (j : Nat) (t : State) (turns chance : Nat) : Int :=
      let u := b.unit j
      if u.states.any (fun a => a.state.name == t.name && t.most ≤ a.stacks) || r.bounces b j t then 0 else
      let w := worth t turns*chance/100
      if u.side = me.side then w else -w
    let points := l.foldl (init := 0) fun n j =>
      let u := b.unit j
      let friend := u.side = me.side
      let harm := r.expect b i j s
      let n := if harm = 0 then n else
        let left := (u.health:Int) - (if s.aim == .foe && b.choosing then promised j else 0)
        if left ≤ 0 then n+3 else
        let d := min harm left
        let p := 45*d/left + 45*d/(max 1 u.most:Nat) + if left ≤ harm then 30 else 0
        -- A known weakness also gives the states and the gauge points of the rules. An unknown element is worth a try.
        let more : Int := if friend || s.element.isEmpty then 0 else
          if u.veil.any (!·.contains s.element) then 8 else
          if r.factorOf u s.element ≤ 100 then 0 else
            r.onWeak.foldl (fun n e => match e.act with | .give t turns _ => if u.has t.name then n else n-worth t turns | _ => n) 0 + if r.gauge.any (0 < u.pool ·.pool) then 10 else 0
        if friend then n-p else n+p+more
      s.effects.foldl (init := n) fun n e =>
        if e.on != .target then n else match e.act with
        | .heal _ | .part _ =>
          let m : Int := match e.act with | .heal p => max 0 (r.mend (r.blow b i j s p)) | .part p => if 0 < p then part u p else 0 | _ => 0
          let g : Int := min m ((u.most-u.health : Nat):Int)
          let g := 100*g/max 1 u.most
          let g := if friend && b.choosing && b.told.any (fun | (x,.use q y _) => x != i && y = j && q = k && (r.skill q).aim == s.aim | _ => false) then g/4 else g
          let p := if 3*u.health < u.most then 3*g/2 else if 3*u.health < 2*u.most then g else g/3
          if friend then n+p else n-p
        | .trade keeps => if keeps then n+8*me.stages.foldl (· + ·) 0 else n
        | .copy _ => if me.self.isSome then n else n+20+(u.values.foldl (· + ·) 0-me.values.foldl (· + ·) 0)/4
        | .seal t turns => if u.last.isNone || friend then n else n+20-worth t turns
        | .encore _ => if friend || u.last.isNone || u.busy.isSome || u.last.any (fun k => (r.skill k).aim.hostile) then n else n+30
        | .raise _ => if u.vital && !(b.told.any fun | (_,.use q y _) => y = j && q = k | _ => false) then n+90 else n
        | .give t turns _ => n + state j t turns (e.chance*r.chance b i j s/r.parts)
        | .cure names => if u.states.any (fun a => !a.state.good && !a.innate && worth a.state 3 < 0 && (names.isEmpty || names.any fun x => x == a.state.name || x == a.state.group)) then (if friend then n+35 else n-35) else n
        | .pool p m => if r.gauge.any (·.pool = p) && m < 0 && !friend then n+min (u.pool p) m.natAbs*10 else if friend && 0 < m then n+15*(min m ((u.caps.getD p 0-u.pool p:Nat):Int))/max 1 (u.caps.getD p 0) else n
        | .stage _ m => if u.alive then let m := if friend then m else -m; if 6 ≤ m*(u.stages.foldl (· + ·) 0) then n else n+10*m else n
        | _ => n
    let points := s.effects.foldl (init := points) fun n e => match e.on,e.act with
      | .user,.give t turns _ => n+state i t turns e.chance
      | .user,.part p => if p < 0 then n+p*2/3 else n+min p (100-me.share)/2
      | .user,.stage _ m => n+10*m
      | .user,.fall => n-80
      | .ours,.give t turns _ => if (b.side me.side).states.any (·.state.name == t.name) then n else n+worth t turns
      | .theirs,.give t turns _ => if (b.side (1-me.side)).states.any (·.state.name == t.name) then n else n-worth t turns
      | _,_ => n
    -- Prices: a full pool is worth 25 points, and an item 15.
    let points := s.costs.foldl (init := points) fun n (p,c) => n-(25*c/max 1 (me.caps.getD p 0) : Nat)
    let points := if s.windup = 0 then points else points*2/3
    points-7*boost-(if item then 15 else 0)
  match o with
  | .pass => 1
  | .use k t n => match (r.skill k).calls with
    | none => usual k t n false
    | some f =>
      let l := (f b i).filter fun q => (r.skill q).calls.isNone
      l.foldl (fun p q => let own := r.targets b i (r.skill q); p+usual q (if own.contains t then t else own.headD t) 0 false) 0/max 1 l.length
  | .item k t => usual k t 0 true
  | .flee => -1000
  | .swap j =>
    -- The turns that each side needs in an exchange of the best blows.
    let best (x y : Nat) : Int := (b.unit x).skills.foldl (fun n k => max n (r.expect b x y (r.skill k))) 1
    match b.foes i with
    | [] => -1000
    | f :: _ =>
      let lead (x : Nat) (late : Int) : Int := let hurt := best f x; let h := ((b.unit x).health:Int)-late*hurt; 100*(max 0 h)/hurt-100*(b.unit f).health/best x f
      let now := lead i 0
      if me.turns < 1 || -100 ≤ now then -1000 else if now+150 ≤ lead j 1 then 200 else -1000

/-! ## The players -/

namespace Brain
def choose (l : Array Order) (d : Dice) : Order := l.getD (d.roll l.size).1 .pass
/-- Any legal order with the same chance, but no escape. -/
def chance : Brain := {name := "chance",order := fun b i d => choose ((r.orders b i).filter (· != .flee)) d}
/-- The biggest number on the menu against the weakest enemy that it can see. It heals a friend below a third and knows no elements, no states and no boosts. -/
def novice : Brain := {name := "novice",order := fun b i _ =>
  let power (s : Skill) : Int := s.effects.foldl (fun n e => match e.act with | .harm p m _ => n+(p*m*s.sure:Nat) | .flurry p l => n + (p*l.sum/max 1 l.length*s.sure:Nat) | _ => n) 0
  let heals (s : Skill) : Bool := s.effects.any fun e => e.act matches .heal _
  let value (k t : Nat) : Int :=
    let s := r.skill k
    if s.aim.hostile then power s*(if s.aim == .foe then 1 else 2)*100-(b.unit t).health else if heals s && 3*(b.unit t).health < (b.unit t).most then 10^12 else -1
  (best? (r.orders b i) fun | .use k t 0 => value k t | .item k t => value k t-1 | .pass => 0 | _ => -10).getD .pass}
/-- Who comes from the bench: the one with the best exchange of blows. -/
def comes (b : Battle) (side : Nat) (l : List Nat) : Nat :=
  let foes := b.active (·.side != side)
  let best (x y : Nat) : Int := (b.unit x).skills.foldl (fun n k => max n (r.expect b x y (r.skill k))) 1
  (best? l.toArray fun j => foes.foldl (fun n f => n+100*(b.unit j).health/best f j-100*(b.unit f).health/best j f) 0).getD (l.headD 0)
/-- The best single action by `Rules.points`. -/
def fair : Brain := {name := "fair",order := fun b i _ => (best? (r.orders b i) (r.points b i)).getD .pass,next := fun b s l _ => comes r b s l}

/-- The worth of a battle for a side: 1000 for the full health of a side, 330 for its living units, and the rest of the own pools and items with a small weight. Both sides count the same, so one
strong enemy weighs as much as a whole party. -/
def standing (b : Battle) (side : Nat) (thrift : Nat) : Int :=
  let whole (s : Nat) : Int :=
    let (h,m,l,n) := b.units.foldl (init := (0,0,0,0)) fun (h,m,l,n) u => if u.side != s || u.gone || !u.vital then (h,m,l,n) else (h+u.health,m+u.most,l+(if u.alive then 1 else 0),n+1)
    (1000*h/max 1 m+330*l/max 1 n : Nat)
  let pools : Nat := if thrift = 0 then 0 else (List.range r.pools.size).foldl (init := 0) fun n p =>
    if (r.pools.getD p default).carries then b.units.foldl (fun n u => if u.side = side && u.alive then n+thrift*u.pool p/max 1 (u.caps.getD p 0) else n) n else n
  let units := whole side-whole (1-side)+(pools:Int)
  let items := (b.side side).bag.foldl (fun n (_,x) => n+x) 0
  match b.result with
  | some (.won s) => if s = side then 10000-20*(b.round:Int)+units+(thrift*items/4:Nat) else -10000+20*(b.round:Int)
  | _ => units+(thrift*items/4:Nat)

/-- Think ahead: keep the best target of each skill, try each order in `samples` imagined battles, let `fair` play on for `depth` steps and compare the results. `thrift` is the price of a full pool
that lasts for the next battle. It is high for a player who saves strength. The imagined battles have no phases, no hidden reserves and no hidden skills. -/
def sharp (depth : Nat := 8) (samples : Nat := 2) (thrift : Nat := 30) (width : Nat := 8) : Brain := {name := "sharp",next := fun b s l _ => comes r b s l,order := fun b i d => Id.run do
  let l := r.orders b i
  if l.size ≤ 1 then return l.getD 0 .pass
  let mut best : Array (Nat × Order × Int) := #[]
  for o in l do
    if o != .flee then
      let p := r.points b i o
      let key := match o with | .use k _ n => 8*k+n | .item k _ => 100000+k | .swap j => 200000+j | _ => 300000
      match best.findIdx? (·.1 = key) with
      | some n => if (best.getD n default).2.2 < p then best := best.set! n (key,o,p)
      | none => best := best.push (key,o,p)
  let l := ((best.toList.mergeSort fun x y => y.2.2 ≤ x.2.2).take width).map (·.2.1)
  let side := (b.unit i).side
  let inner : Brains := fun _ => fair r
  -- All orders meet the same dice.
  let worlds := (List.range (max 1 samples)).map fun n => ({b with dice := .ofSeed ((d.roll (2^50)).1+n)} : Battle)
  -- An imagined battle cannot show the worth of news, so an element that nobody has tried on the target gets points. A weakness is worth more if the rules reward it.
  let price : Int := if r.onWeak.isEmpty && r.gauge.isNone then 20 else 60
  let news (o : Order) : Int := match o with
    | .use k t _ => let s := r.skill k; if s.aim == .foe && !s.element.isEmpty && (b.unit t).veil.any (!·.contains s.element) then price*worlds.length else 0
    | _ => 0
  let value (o : Order) : Int := worlds.foldl (init := news o) fun n w =>
    let start := if w.choosing then r.chooseAll inner {w with told := w.told ++ [(i,o)]} else r.obey inner w i o
    n+standing r (r.steps inner depth start) side thrift
  return (best? l.toArray value).getD .pass}

def ticket {A : Type} : List (Nat × A) → Nat → Option A
  | [],_ => none
  | (w,x) :: l,n => if n < w then some x else ticket l (n-w)
/-- Follow the habits of the kind. Without a habit that works now, use any skill. Players can learn the habits, because they do not change. -/
def script : Brain := {name := "script",order := fun b i d =>
  let u := b.unit i
  let kind := r.kinds.getD u.kind default
  let l := kind.habits.filterMap fun h => match r.skillOf h.skill with
    | some k => if u.skills.contains k && r.usable b i k && h.when b i && !(r.targets b i (r.skill k)).isEmpty then some (h.weight,h,k) else none
    | none => none
  let (n,d) := d.roll ((l.map (·.1)).sum)
  match (ticket l n) with
  | none => choose ((r.orders b i).filter fun | .use .. | .pass => true | _ => false) d
  | some (h,k) =>
    let l := (r.targets b i (r.skill k)).toArray
    let target := match h.pick with
      | .chance => l.getD (d.roll l.size).1 0
      | .weakest => (best? l fun j => -((b.unit j).health:Int)).getD 0
      | .strongest => (best? l fun j => ((b.unit j).health:Int)).getD 0
      | .best => (best? l fun j => r.points b i (.use k j)).getD 0
    .use k target}

/-- In `percent` of 100 choices, take any order. -/
def slips (p : Brain) (percent : Nat) : Brain := {p with order := fun b i d => let (n,e) := d.roll 100; if n < percent then (chance r).order b i e else p.order b i e}
/-- Try to escape when the health of the own side falls below this percent. -/
def flees (p : Brain) (below : Int) : Brain := {p with order := fun b i d => if r.allows b i .flee && b.share (b.unit i).side < below then .flee else p.order b i d}
end Brain

/-- Reports of `n` battles from the seeds after `first`. Pass definitions and not local values, because workers share local values slowly. -/
@[macro_inline] def Rules.many (r : Rules) (brains : Brains) (start : Dice → Battle) (n : Nat) (first : Nat := 0) : List Report := sweep n (fun k => r.play brains (start (.ofSeed (first+k))))
def won (l : List Report) : Nat := l.countP (·.won)
/-- Wins in percent. -/
def percent (l : List Report) : Rat := 100*won l/(max 1 l.length:Nat)
def mean {A : Type} (l : List A) (f : A → Nat) : Rat := ((l.map f).sum:Nat)/(max 1 l.length:Nat)

end Gamelib.PartyBattle
