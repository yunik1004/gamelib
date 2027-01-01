import Gamelib.Simulation.Siege.Basic

/-! One tick of `Siege`: the orders of the player, then enemies, skills and towers. `Run` puts the ticks together and proves what they keep. -/

namespace Gamelib.Siege
variable {S : Type}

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

/-! ## Orders -/

/-- Give each tower the best aura in whose range it stands. A tower does not help itself. -/
def settle (posts : Array Post) : Array Post :=
  if posts.all (·.stage.aura.isNone) then posts.map fun p => {p with boost := {}, reach := p.stage.range} else posts.map fun p =>
    let boost := posts.foldl (init := ({} : Aura)) fun b q => match q.stage.aura with
      | some a => if q.pad != p.pad && q.at_.within p.at_ q.stage.range then ⟨max b.damage a.damage,max b.range a.range,max b.pace a.pace⟩ else b
      | none => b
    {p with boost, reach := p.stage.range*boost.range/100}

/-- The ground after a change of the towers, or none if an enemy has no way any more. -/
def survey (g : @& Siege) (r : @& Rules S) (w : World S) (posts : Array Post) : Option (S × Array Walker) :=
  if !r.live then some (w.land,w.walkers) else
  let land := r.survey (posts.toList.map fun p => (p.pad,g.tower p.tower))
  if !r.fits land then none else
  (w.walkers.mapM fun e => (r.again land e.foe e.at_).map fun way => {e with way, gone := 0}).map (land,·)

/-- Pay for one order, or refuse it. -/
def deal (g : @& Siege) (r : @& Rules S) (f : Field) (w : World S) (o : Order) : World S × Deal :=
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

def command (g : @& Siege) (r : @& Rules S) (f : Field) (x : World S × Array Deal) : Command → World S × Array Deal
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
def apply (g : @& Siege) (r : @& Rules S) (t : Nat) (e : Effect) (l : Array Walker) (hits : List (Nat × Nat)) : Array Walker × Nat :=
  hits.foldl (init := (l,0)) fun (l,n) (i,part) => match l[i]? with
    | none => (l,n)
    | some w =>
      let hit := min w.health (r.hurt w.foe {e with damage := e.damage*part/100})
      let w := {w with health := w.health-hit}
      let w := if e.slow = 0 then w else if w.until_ ≤ t then {w with slow := min e.slow g.slowest, until_ := t+e.hold}
        else {w with slow := min (r.merge w.slow e.slow) g.slowest, until_ := if w.slow ≤ e.slow then t+e.hold else w.until_}
      (l.set! i w,n+hit)

/-- A tick while it runs. The newest event comes first. The dead enemies stay until its end. -/
private structure Tick (S : Type) where
  world : World S
  log : List Event := []

private def Tick.say (x : Tick S) (e : Event) : Tick S := {x with log := e :: x.log}

-- Many threads read one game. Borrowed data needs no count of its references.
variable (g : @& Siege) (r : @& Rules S)

/-- The enemies of this tick enter through their gates. -/
private def enter (x : Tick S) : Tick S :=
  let w := x.world
  if w.time < w.begins then x else
  let (now,queue) := w.queue.span fun e => w.begins+e.1 ≤ w.time
  now.foldl (init := {x with world := {w with queue}}) fun x (_,foe,gate) => match r.enter x.world.land gate foe with
    | none => x
    | some way =>
      let (way,foe) := (way.copy,foe.copy)
      let walker : Walker := {foe, way, at_ := way.at_ 0, long := way.length, health := foe.health, full := foe.health}
      ({x with world := {x.world with walkers := x.world.walkers.push walker}} : Tick S).say (.entered foe.name)

/-- The skills that the player used in this tick, if they are ready. -/
private def cast (x : Tick S) : Tick S :=
  let casts := x.world.casts.reverse
  casts.foldl (init := {x with world := {x.world with casts := []}}) fun x (k,at_) => match g.skills[k]? with
    | none => x
    | some s =>
      let w := x.world
      if !(w.skills[k]?).any (· ≤ w.time) then x else
      let foes := w.walkers
      let hits := match s.spread with
        | .ball n => (List.range foes.size).filterMap fun i => (foes[i]?).bind fun e => if e.at_.within at_ n then some (i,100) else none
        | spread =>
          let first := (List.range foes.size).foldl (init := (none : Option (Nat × Nat))) fun b i => match foes[i]? with
            | some e => let d := e.at_.far at_; if b.all (d < ·.2) then some (i,d) else b
            | none => b
          reached foes spread ((first.map (·.1)).getD foes.size) (fun _ => true) fun _ => true
      let (walkers,n) := g.apply r w.time s.effect foes hits
      ({x with world := {w with walkers, skills := w.skills.set! k (w.time+s.wait)}} : Tick S).say (.cast k hits.length n)

/-- The nearest tower with health that an enemy can strike. -/
private def prey? (posts : Array Post) (e : Walker) : Option (Nat × Strike) := do
  let s ← e.foe.strike
  let near := (List.range posts.size).foldl (init := (none : Option (Nat × Nat))) fun b j => match posts[j]? with
    | some p => let d := p.at_.far e.at_; if p.hurt < p.stage.health && p.at_.within e.at_ s.range && b.all (d < ·.2) then some (j,d) else b
    | none => b
  return (← near.map (·.1),s)

/-- Each enemy strikes a tower or walks. An enemy at the goal takes lives. -/
private def move (x : Tick S) : Tick S := Id.run do
  let mut x := x
  let targets := x.world.posts.any (0 < ·.stage.health)
  let t := x.world.time
  for i in [0:x.world.walkers.size] do
    let some e := x.world.walkers[i]? | continue
    if e.health = 0 then continue
    if let some (j,s) := if targets then prey? x.world.posts e else none then
      if e.ready ≤ t then
        let p := (x.world.posts[j]?).getD default
        x := {x.say (.struck p.pad s.damage) with world := {x.world with
          posts := x.world.posts.set! j {p with hurt := p.hurt+s.damage}, walkers := x.world.walkers.set! i {e with ready := t+s.every}}}
    else
      let mood := e.foe.moods.foldl (fun m x => if e.health*100 < x.1*e.full then x.2 else m) 100
      let gone := e.gone+pace (e.foe.speed*mood/100) (if t < e.until_ then e.slow else 0) g.slowest
      if e.way.length ≤ gone then
        x := {x.say (.leaked e.foe.name e.foe.cost) with world := {x.world with
          lives := x.world.lives-e.foe.cost, walkers := x.world.walkers.set! i {e with gone, health := 0, full := 0}}}
      else x := {x with world := {x.world with walkers := x.world.walkers.set! i {e with gone, at_ := e.way.at_ gone}}}
  return {x with world := {x.world with walkers := x.world.walkers.filter (0 < ·.full)}}

/-- Towers without health fall, and the enemies look for a new way. -/
private def fall (x : Tick S) : Tick S :=
  let dead (p : Post) : Bool := 0 < p.stage.health && p.stage.health ≤ p.hurt
  if !x.world.posts.any dead then x else
  let (gone,posts) := x.world.posts.partition dead
  let posts := settle posts
  let (land,walkers) := (g.survey r x.world posts).getD (x.world.land,x.world.walkers)
  gone.foldl (fun x p => x.say (.fell p.pad)) {x with world := {x.world with posts, land, walkers}}

/-- Each tower that is ready shoots at the enemy with the greatest rank. -/
private def shoot (x : Tick S) : Tick S := Id.run do
  let mut x := x
  if x.world.walkers.isEmpty then return x
  let t := x.world.time
  for i in [0:x.world.posts.size] do
    let some p := x.world.posts[i]? | continue
    if p.stage.every = 0 || t < p.ready then continue
    let layer (e : Walker) := p.stage.layers.contains e.foe.layer
    let mut best : Option (Nat × Int) := none
    for j in [0:x.world.walkers.size] do
      if let some e := x.world.walkers[j]? then
        if 0 < e.health && p.at_.within e.at_ p.reach && layer e then
          let n := r.rank p e
          if best.all (·.2 < n) then best := some (j,n)
    if let some (j,_) := best then
      let hits := reached x.world.walkers p.stage.spread j layer fun e => p.at_.within e.at_ p.reach
      let (walkers,n) := g.apply r t {p.stage.effect with damage := p.stage.effect.damage*p.boost.damage/100} x.world.walkers hits
      x := {x.say (.shot p.pad p.tower p.level hits.length n) with world := {x.world with
        walkers, posts := x.world.posts.set! i {p with ready := t+max 1 (p.stage.every*100/max 1 p.boost.pace)}}}
  return x

/-- Count the dead enemies. Then look for the end of the wave and of the game. -/
private def finish (x : Tick S) : Tick S := Id.run do
  let foes := x.world.walkers
  let slain := foes.filter (·.health = 0)
  let mut x := slain.foldl (fun x e => x.say (.slain e.foe.name e.foe.bounty)) x
  let t := x.world.time
  let mut w : World S := {x.world with walkers := foes.filter (0 < ·.health), time := t+1}
  if w.lives = 0 then return {x with world := {w with over := some false}}.say .lost
  let empty := w.walkers.isEmpty
  if w.begins ≤ t && w.queue.isEmpty && (empty || (w.called && !w.later.isEmpty)) then
    let reward := g.clear+(w.posts.map (·.stage.income)).sum+(if empty then 0 else g.early)
    x := x.say (.cleared w.wave (w.gold+(slain.map (·.foe.bounty)).sum) reward)
    match w.later with
    | [] => return {x with world := {w with over := some true, called := false}}.say .won
    | queue :: later => w := {w with queue, later, wave := w.wave+1, begins := t+1+(if empty then g.rest else g.ready)}
  return {x with world := {w with called := false}}

/-- Play the enemies, the towers and the skills for one tick. The gold is the business of `step`, which counts the events. The newest event comes first. -/
def advance (w : World S) : World S × List Event :=
  let w := if !w.waits then w else if w.posts.isEmpty then {w with begins := w.time+1+g.rest} else {w with waits := false}
  let x : Tick S := {world := w}
  let x := if w.time = w.begins then x.say (.began w.wave) else x
  let x := g.finish (g.shoot r (g.fall r (g.move (g.cast r (enter r x)))))
  (x.world,x.log)

end Gamelib.Siege
