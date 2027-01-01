import Gamelib.World.Rules.FightDanger

/-! Blows and shots by orders. Anybody can hit anybody: people, animals, ships and doors. The stat `take` of the target says how much a hit counts.

An attack has a windup, one or more times in which it hits, and a recovery. Links lead from one attack to the next one, so a list of attacks is a graph of combos. While an attack runs, the
memory of the rule holds its age, and the mark `pace` of a hard hit stops both bodies for a moment. Everything that others need is in the world: the marks `busy`, `immune`, `firm` and `frail`
of the attacker, and the events `swing`, `landed`, `guarded`, `parried` and `evaded`. Effects such as a stun are only asked for, by the event `inflict`.

Limits: the area of a blow has its middle at the body of the attacker and not at a hand. A blow that lands counts one tick later for all others. -/

namespace Gamelib.World.Rules.Fight
open Blockout (Vec)

/-- A way from an attack to the next one: the order `verb` starts the attack `to` between the ages `first` and `last`. With `hit` the attack must have met somebody, also a guard. -/
structure Link where
  verb : String
  to : String
  first : Float := 0
  last : Float := 1e9
  hit : Bool := true
  deriving Repr, BEq, Inhabited

/-- One attack. The order has the verb `verb`. It hits all bodies within `reach` meters from the body of the attacker and `arc` degrees. With `shot` it goes along a ray up to `reach` and hits
the first body. `friendly` also hits the own side. Times are seconds. `stop` is the hit stop. `lift` and `knock` are the speeds that a body of 70 kilograms gets, times its stat `light` (1), and a
negative `knock` pulls.
`cost` empties a meter, and `uses` takes goods. `needs` is a stat or a good that the attacker must have, for example of a class or a weapon. -/
structure Attack where
  verb : String
  amount : Float
  kind : String := ""
  reach : Float
  arc : Float := 90
  shot : Bool := false
  windup : Float := 0.1
  active : Float := 0.05
  recovery : Float := 0.2
  knock : Float := 0
  lift : Float := 0
  stop : Float := 0
  friendly : Bool := false
  cost : List (String × Float) := []
  uses : List (String × Nat) := []
  needs : Option String := none
  /-- The name for links and reports. Without it the verb is the name. -/
  name : String := ""
  /-- The attack can start from rest, and not only by a link. -/
  opens : Bool := true
  /-- `some true` needs a body in the air, and `some false` one on a support. -/
  air : Option Bool := none
  into : List Link := []
  /-- Further moments of harm, in seconds after the windup. Each one can hit the same bodies again. -/
  again : List Float := []
  /-- From this age on a dodge, a jump, a guard or a parry ends the attack, and after a hit already from `hop` on. Without them the attack runs to its end. -/
  cut : Option Float := none
  hop : Option Float := none
  /-- A lane of this width instead of the arc. -/
  width : Float := 0
  /-- The least and the greatest height of what it hits, from the middle of the attacker, in meters. A body counts from its feet to its top, so a crouch goes below a high blow. -/
  heights : Option (Float × Float) := none
  /-- It hits only so many bodies, the nearest first. -/
  most : Nat := 1000000
  /-- The way forward during the windup, in meters, and the speed up at the first moment of harm. -/
  step : Float := 0
  rise : Float := 0
  /-- The attacker does not fall. -/
  hang : Bool := false
  /-- The factor on the speed of a walk while it runs. -/
  walk : Float := 1
  /-- For so many seconds the attack still turns to the target of the order. -/
  track : Float := 0
  /-- Nothing hits the attacker between these two ages. -/
  safe : Float × Float := (0,0)
  /-- No blow stuns or pushes the attacker before the recovery. -/
  sturdy : Bool := false
  /-- A blow with `halts` can stop it before its first moment of harm. -/
  frail : Bool := false
  /-- It leaves the target one point, always or only through a guard. -/
  spare : Bool := false
  chips : Bool := false
  /-- The speed that the attacker gets backwards if the target stands at a wall. -/
  corner : Float := 0
  /-- From its first harm to its end, a limb of so many meters reaches out of the body in the direction of the attack, and others can hit it. -/
  limb : Float := 0
  /-- No guard stops it, or only the named ones. -/
  breaks : Bool := false
  stops : List String := []
  /-- Without `parry` a parry does not turn it. -/
  parry : Bool := true
  /-- Effects for the target of a hit, of a guarded hit, and of a frail attack: the name and the seconds, or 0 for the own time of the effect. -/
  gives : List (String × Float) := []
  guarded : List (String × Float) := []
  halts : List (String × Float) := []
  /-- Loss of the meter `poise`. -/
  crush : Float := 0
  /-- The chance of a strong hit and its factor, and factors for a hit in the back or on a target with an effect. -/
  crit : Float × Float := (0,1)
  back : Float := 1
  against : List (String × Float) := []
  /-- Kinds of shots that leave at each moment of harm, by the order `launch`. -/
  sends : List String := []
  deriving Repr, BEq, Inhabited

/-- The name of an attack, or its order when it has no name. -/
def Attack.label (a : Attack) : String := if a.name == "" then a.verb else a.name
/-- The ages at which the harm begins. -/
def Attack.beats (a : Attack) : List Float := a.windup :: a.again.map (a.windup + ·)
/-- Seconds until the attacker is free. -/
def Attack.time (a : Attack) : Float := a.beats.foldl max 0 + a.active + a.recovery

/-- Rules for rows of hits. A row goes on while its target cannot act. The lists give factors for the harm, for the seconds of the effects and for the lift by the number of the hit, and the last
entry holds for all later ones. An order waits `buffer` seconds for its turn. After `escape` hits the target gets an effect, for example to get up. -/
structure Combos where
  harm : Array Float := #[1]
  times : Array Float := #[1]
  lifts : Array Float := #[1]
  buffer : Float := 0
  escape : Option (Nat × String) := none
  deriving Repr, Inhabited

/-- The factor for hit number `n`, counted from one. -/
def Combos.factor (l : Array Float) (n : Nat) : Float := l.getD (min (n-1) (l.size-1)) 1

/-- An attack that runs. `struck` lists whom it has hit in this moment of harm. -/
structure Swing where
  who : Id
  attack : Attack
  aim : Vec
  target : Option Id := none
  age : Float := 0
  struck : List Id := []
  /-- It has met somebody. -/
  met : Bool := false
  deriving Repr, Inhabited

/-- The state of the rule: the attacks that run, who is in a hit stop for how many seconds, orders that wait, and the rows of hits by their target with the time of the last one. -/
structure Strikes where
  swings : Array Swing := #[]
  frozen : List (Id × Float) := []
  saved : List (Float × Order) := []
  rows : List (Id × Nat × Float) := []
  deriving Repr, Inhabited

/-- Where somebody faces if the order gives no direction. -/
private def facing (t : Thing) (aim : Vec) : Vec := if aim.length < 0.01 then t.frame.ex else aim.unit

/-- The attack ends by itself: the attacker cannot act, is in somebody's arms, or has chosen something else. -/
private def ends (w : World) (x : Swing) : Bool :=
  (w.thing? x.who).isNone || w.stat x.who "act" 1 ≤ 0 || w.events.any fun e =>
    e.who == some x.who && (e.kind == "dodge" || e.kind == "jump") && ((x.attack.cut.any (· ≤ x.age)) || x.met && x.attack.hop.any (· ≤ x.age))

private def fits (w : World) (i : Id) (t : Thing) (a : Attack) : Bool :=
  (a.air.all (· == t.support.isNone)) && a.needs.all fun n => 0 < w.stat i n || 0 < t.count n

/-- The attack that this order starts now. -/
private def next (w : World) (attacks : List Attack) (running : Option Swing) (o : Order) (t : Thing) : Option Attack := match running with
  | none => if !able w o.who || busy w o.who then none else attacks.find? fun a => a.opens && a.verb == o.verb && fits w o.who t a
  | some x => x.attack.into.findSome? fun l =>
      if l.verb == o.verb && l.first ≤ x.age && x.age ≤ l.last && (!l.hit || x.met) then attacks.find? fun a => a.label == l.to && fits w o.who t a else none

/-- The bodies that the attack reaches in this moment, and where. -/
private def reached (w : World) (x : Swing) (t : Thing) : Array (Id × Vec) := Id.run do
  let a := x.attack
  -- The ship under the feet is no target either.
  let floor := t.support.map (·.on)
  let skip (i : Id) : Bool := i == x.who || root w.things i == x.who || floor == some i && (w.thing? i).any (·.meters.isEmpty)
  -- Land and walls have nothing to lose and do not move, so a blow does not count them.
  let mark (i : Id) := !skip i && !x.struck.contains i && (w.thing? i).any (fun u => 0 < u.mass || !u.meters.isEmpty) && 0 < w.stat i "take" 1 &&
    (a.friendly || w.hostile x.who i || ((w.thing? i).any (·.side == "")))
  if a.shot then
    if !x.struck.isEmpty then return #[]
    return match w.ray t.at_ x.aim a.reach (fun i => i == x.who || i == root w.things x.who) with
      | some s => if mark s.id then #[(s.id,s.at_)] else #[]
      | none => #[]
  let up := over w t
  let limbs := w.marks.any (·.stat == "stretch")
  let inside (i : Id) (u : Thing) : Bool := (({} : Vec) :: (if limbs then (limb? w i).toList.flatMap fun v => [v.scale 0.5,v] else [])).any fun out =>
    let d := u.at_ + out - t.at_
    (a.heights.all fun (low,high) => let (foot,top) := extent w u t.at_; low ≤ top && foot ≤ high) &&
      if 0 < a.width then
        let e := (level up x.aim).unitOr x.aim
        let along := d.dot e
        0 ≤ along + u.reach && along ≤ a.reach + t.reach + u.reach && (level up d - e.scale along).length ≤ a.width/2 + min u.reach 0.5
      else d.struck x.aim (a.reach + t.reach) a.arc u.reach
  let found := (w.near t.at_ (a.reach + t.reach + if limbs then 3 else 0) fun i _ => mark i).filterMap fun (i,_) => do
    let u ← w.thing? i
    guard (inside i u && w.sees x.who i)
    return (i,u.at_)
  return found.extract 0 (a.most - x.struck.length)

private def ask (who whom : Id) (at_ : Vec) (factor : Float) (l : List (String × Float)) : Array Change :=
  l.toArray.map fun (n,s) => .event {kind := "inflict",who := some who,whom := some whom,at_,what := n,amount := if s ≤ 0 then 0 else s*factor}

/-- A blow meets `i` at `p` as hit number `n` of its row. The law decides what a defence does, and here it only tells which effects follow. The second result tells that it did harm. -/
private def blow (w : World) (c : Combos) (x : Swing) (t : Thing) (i : Id) (p : Vec) (n : Nat) (strong : Bool) : Array Change × Bool := Id.run do
  let a := x.attack
  let some u := w.thing? i | return (#[],false)
  let up := over w u
  let hard := firm w i
  let amount := a.amount*w.stat x.who "power" 1*(if strong then a.crit.2 else 1)*weak w u p t.at_ 1 a.back*shell w i*Combos.factor c.harm n*
    a.against.foldl (fun k (e,x) => if 0 < w.stat i s!"has:{e}" then k*x else k) 1
  let way := (if a.shot then x.aim else (level up (u.at_ - t.at_)).unitOr x.aim)
  let breaks := a.breaks || !a.parry && 0 < w.stat i "parry"
  let hit : Hit := {source := some x.who,target := i,amount,kind := a.kind,at_ := p,origin := some t.at_,breaks,stops := a.stops,spare := a.spare,cause := a.label}
  match w.defense hit with
  | .misses | .turned => return (#[.hit hit],false)
  | .lands stopped =>
    let rise := if stopped ≤ 0 && a.lift != 0 then 70*a.lift*Combos.factor c.lifts n + (if 0 < a.lift then max 0 (-u.velocity.dot up)*u.mass else 0) else 0
    let hit := {hit with push := if hard then {} else (way.scale (70*a.knock) + up.scale rise).scale (w.stat i "light" 1),spare := a.spare || a.chips && 0 < stopped}
    let mut out := #[.hit hit]
    -- A body at a wall gives no way, so the attacker goes back instead.
    if a.corner != 0 && (w.ray u.at_ way (u.reach + 0.3) fun k => k == i || k == x.who || (w.thing? k).any (0 < ·.mass)).isSome then out := out.push (.kick x.who (way.scale (-a.corner)))
    if 0 < stopped then return (out ++ ask x.who i p 1 a.guarded,false)
    out := out.push (.event {kind := "landed",who := some x.who,whom := some i,at_ := p,what := a.label,amount := n.real}) ++ ask x.who i p (Combos.factor c.times n) a.gives
    if 0 < w.stat i "frail" then out := out ++ ask x.who i p 1 a.halts
    if 0 < a.crush && (u.meter? "poise").isSome then out := out.push (.fill i "poise" (-a.crush))
    if let some (k,e) := c.escape then if k ≤ n then out := out ++ ask x.who i p 1 [(e,0)]
    return (out,true)

/-- What others can see of a blow before and while it hurts: a round place that holds most of its reach. -/
private def shown (w : World) (x : Swing) (t : Thing) : Array Change :=
  let a := x.attack
  match a.beats.filter (x.age < · + a.active) with
  | [] => #[]
  | l =>
    let due := max 0 (l.foldl min 1e9 - x.age)
    let y : Threat := {at_ := t.at_,velocity := t.velocity,radius := 0.1,due,source := some x.who,kind := a.label,amount := a.amount*w.stat x.who "power" 1}
    if a.reach ≤ 0 || a.amount ≤ 0 && a.gives.isEmpty then #[] else
    if a.shot then along t.at_ x.aim (min 100 a.reach) {y with velocity := {}} else
    let far := a.reach + t.reach
    if 180 ≤ a.arc && a.width ≤ 0 then #[.threat {y with radius := far}] else
    -- The step of the attack brings it nearer.
    #[.threat {y with at_ := t.at_ + x.aim.scale (far/2),radius := far*(if 0 < a.width then 0.5 else 0.6)}]

/-- The marks and pushes of an attacker while the attack runs from the age `old` to `age`. -/
private def carried (w : World) (x : Swing) (t : Thing) (old age : Float) : Array Change := Id.run do
  let a := x.attack
  let i := x.who
  let up := over w t
  let mut out := #[]
  if !(a.cut.any (· ≤ age) || x.met && a.hop.any (· ≤ age)) then out := out.push (.mark {who := i,stat := "busy",plus := 1})
  if a.safe.1 ≤ age && age < a.safe.2 then out := out.push (.mark {who := i,stat := "immune",plus := 1})
  if a.sturdy && age < a.time - a.recovery then out := out.push (.mark {who := i,stat := "firm",plus := 1})
  if a.frail && age < a.windup then out := out.push (.mark {who := i,stat := "frail",plus := 1})
  if 0 < a.limb && a.windup ≤ age then
    let v := x.aim.scale (t.reach*0.5 + a.limb)
    for (stat,plus) in ([("stretch",1),("stretch:x",v.x),("stretch:y",v.y),("stretch:z",v.z)] : List (String × Float)) do out := out.push (.mark {who := i,stat,plus})
  if a.walk != 1 then out := out.push (.mark {who := i,stat := "walk",times := a.walk})
  if a.step != 0 && old < a.windup then
    -- Nothing brakes the step, and it ends with the windup.
    let way := (level up x.aim).unitOr {}
    if old == 0 then out := out.push (.kick i (way.scale (a.step/max w.tick a.windup) - level up t.velocity))
    if age < a.windup then out := out.push (.mark {who := i,stat := "haste",times := 0}) else out := out.push (.kick i (-(way.scale (way.dot t.velocity))))
  if a.rise != 0 && old ≤ a.windup && a.windup < age then out := out.push (.kick i (up.scale (a.rise - t.velocity.dot up)))
  else if a.hang && t.support.isNone && 0 < t.mass then out := out ++ #[.mark {who := i,stat := "weight",times := 0},.kick i (up.scale (-t.velocity.dot up))]
  return out

end Fight
open Fight

/-- Blows by orders, with their links and rows of hits. -/
def strikes (attacks : List Attack) (c : Combos := {}) : Rule Strikes := .keep "strikes" (fun _ => {}) fun w s => Id.run do
  let mut out : Array Change := #[]
  let mut frozen := s.frozen.filterMap fun (i,t) => if t ≤ w.tick then none else some (i,t - w.tick)
  let mut swings := s.swings.filter (!ends w ·)
  let mut saved := []
  let mut done : List Id := []
  let named (o : Order) : Bool := attacks.any (·.verb == o.verb)
  let fresh := w.orders.filter named
  let old := s.saved.filter fun (t,o) => w.time ≤ t && !fresh.any (·.who == o.who)
  for (until_,o) in fresh.toList.map (w.time + c.buffer,·) ++ old do
    if done.contains o.who then continue
    let some t := w.thing? o.who | continue
    let running := swings.find? (·.who == o.who)
    match next w attacks running o t with
    | none => if w.time < until_ then saved := (until_,o) :: saved
    | some a =>
      done := o.who :: done
      if a.cost.any (fun (m,x) => t.level m < x) || a.uses.any (fun (g,n) => t.count g < n) then
        out := out.push (.event {kind := "dry",who := some o.who,at_ := t.at_,what := a.label})
        continue
      for (m,x) in a.cost do out := out.push (.fill o.who m (-x))
      if !a.uses.isEmpty then out := out.push (.deal (a.uses.map fun (g,n) => ⟨some o.who,none,g,n⟩))
      swings := (swings.filter (·.who != o.who)).push {who := o.who,attack := a,aim := facing t o.aim,target := o.target}
      out := out.push (.event {kind := "swing",who := some o.who,whom := o.target,at_ := t.at_,what := a.label})
  let mut rows := s.rows.filter fun (i,_,t) => w.time < t + 3*w.tick || w.stat i "act" 1 ≤ 0
  let mut dice := w.dice "strikes"
  let mut going := #[]
  for x in swings do
    let some t := w.thing? x.who | continue
    let a := x.attack
    let age := x.age + w.tick*w.pace x.who
    let mut x := x
    if x.age < a.track then
      if let some u := x.target.bind w.thing? then x := {x with aim := (u.at_ - t.at_).unitOr x.aim}
    out := out ++ carried w x t x.age age
    if age < a.time then out := out ++ shown w {x with age} t
    for b in a.beats do
      -- An attack always tests at least one tick, however short it is.
      let begins := b < age + 1e-9 && (x.age == 0 || x.age + 1e-9 ≤ b)
      if begins || b < age + 1e-9 && x.age < b + a.active - 1e-9 then
        if begins then
          x := {x with struck := []}
          for s in a.sends do out := out.push (.order {who := x.who,verb := "launch",what := s,aim := x.aim,target := x.target,amount := w.stat x.who "power" 1})
        let found := if a.reach ≤ 0 then #[] else reached w x t
        for (i,p) in found do
          x := {x with struck := i :: x.struck,met := true}
          let n := ((rows.find? (·.1 == i)).map (·.2.1)).getD 0 + 1
          let (strong,d) := chance a.crit.1 dice
          dice := d
          let (l,hurt) := blow w c x t i p n strong
          out := out ++ l
          if hurt then rows := (i,n,w.time) :: rows.filter (·.1 != i)
          if 0 < a.stop then frozen := (x.who,a.stop) :: (i,a.stop) :: frozen.filter fun (k,t) => (k != x.who && k != i) || a.stop < t
        if a.shot && found.isEmpty && x.struck.isEmpty then x := {x with struck := [x.who]}
    if age < a.time then going := going.push {x with age}
  for (i,_) in frozen do out := out.push (.mark {who := i,stat := "pace",times := 0})
  return (out,{swings := going,frozen,saved,rows})

/-- A thing whose meter is empty leaves the world. Its goods stay with nobody, unless another rule takes them at the event `empty` before. -/
def mortal (meter : String := "health") (after : Float := 0) : Rule Unit := .of s!"mortal {meter}" fun w =>
  w.events.filterMap fun e => if e.kind == "empty" && e.what == meter then e.who.map fun i => .later after (.remove i) else none

end Gamelib.World.Rules
