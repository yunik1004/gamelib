import Gamelib.Space.Blockout.Trek

/-! Let enemies patrol, give chase and fight on a level with real distances. -/

namespace Gamelib.Blockout

/-- A strong attack that is ready again after `every` seconds. It is first ready at `first`. With
`shot` it sends a missile at this speed. -/
structure Skill where
  damage : Float
  reach : Float
  every : Float
  first : Float := 0
  element : String := ""
  shot : Float := 0
  deriving Repr, Inhabited

/-- Medicine: `amount` points after `time` seconds without a move, `uses` times, below `under`
points of health. -/
structure Heal where
  amount : Float
  uses : Nat
  time : Float := 1
  under : Float
  deriving Repr, Inhabited

/-- Health, a basic attack and skills. Lengths are meters and times are seconds. An attack starts within
`reach`, hits after `windup` if the target is still within `reach`, and ends after `recover`. A
fighter prefers the first ready skill in its list. `weak` multiplies the damage of an element.
`combo` lists factors for basic attacks in a row. The pause follows the last one.
A skill ends the row, so the next basic attack has the first factor.
`shot` is the speed of the missiles of the basic attack. Without it the attack hits at once.
`drop` is the gravity of its missiles, and the fighter aims higher to match it. With `lead` the fighter
aims at the place that a target with a steady speed reaches. -/
structure Fighter where
  health : Float
  damage : Float
  reach : Float := 2
  windup : Float := 0.6
  recover : Float := 0.8
  speed : Float := 4.5
  element : String := ""
  shot : Float := 0
  drop : Float := 0
  lead : Bool := false
  skills : List Skill := []
  weak : List (String × Float) := []
  combo : List Float := [1]
  heal : Option Heal := none
  deriving Repr, Inhabited

/-- Damage after the weakness of the target. -/
def Fighter.takes (f : Fighter) (element : String) (damage : Float) : Float :=
  damage * ((f.weak.find? (·.1 == element)).map (·.2)).getD 1

/-- A hit with `second` on a target that carries `first` multiplies the damage and clears the target.
A target carries the last element for `lasts` seconds. The target cannot act or walk for `stops`
seconds, for example because it is frozen. -/
structure Reaction where
  first : String
  second : String
  factor : Float
  lasts : Float := 8
  stops : Float := 0
  deriving Repr, BEq, Inhabited

/-- The factor of a hit, the element that the target carries afterwards and the seconds of its stop. `carried` holds an
element and the time of its hit. -/
def react (rules : List Reaction) (carried : String × Float) (element : String) (now : Float) :
    Float × (String × Float) × Float :=
  if element == "" then (1,carried,0) else
  match rules.find? fun r => r.first == carried.1 && r.second == element && now - carried.2 ≤ r.lasts with
  | some r => (r.factor,("",0),r.stops)
  | none => (1,(element,now),0)

/-- A hit on a fighter: the lost health, the carried element and the end of the longest stop. -/
private def Fighter.struck (f : Fighter) (rules : List Reaction) (carried : String × Float) (frozen : Float) (element : String)
    (damage now : Float) : Float × (String × Float) × Float :=
  let (factor,carried,stops) := react rules carried element now
  (f.takes element (damage*factor),carried,max frozen (if 0 < stops then now+stops else 0))

/-- The reach, the damage and the element of the next attack at a distance, and the skill number.
`ready` lists the times at which the skills are ready. -/
private def Fighter.choose (f : Fighter) (ready : Array Float) (now distance : Float) :
    Option (Float × Float × String × Float × Option Nat) :=
  match f.skills.zipIdx.find? fun (s,i) => ready.getD i 0 ≤ now && distance ≤ s.reach*0.9 with
  | some (s,i) => some (s.reach,s.damage,s.element,s.shot,some i)
  | none => if distance ≤ f.reach*0.9 then some (f.reach,f.damage,f.element,f.shot,none) else none

/-- An enemy on patrol. It chases a player whom it sees or who comes within two meters. Behind a
wall it takes the shortest way over the ground. It gives up `lose` seconds after it last saw the player,
or `leash` meters from its patrol. Then it walks back and regains its health. -/
structure Foe where
  patrol : Guard
  fighter : Fighter
  lose : Float := 4
  leash : Float := 30
  deriving Repr, Inhabited

/-- What the player does. `follow` plays a script of a search. `visit` walks the shortest way over
the ground to each place and waits there for some seconds. `attack` runs to the nearest
enemy, strikes and steps back from `dodge` of 100 attacks. -/
inductive Stance where
  | follow (journey : Trek.Journey) (script : List Trek.Leg)
  | visit (stops : List (Vec × Float))
  | attack (dodge : Nat)
  deriving Repr, Inhabited

/-- `chased` gives the time of each new chase. `lost` counts the enemies that gave up. -/
structure Clash where
  health : Float
  kills : Nat
  chased : List Float
  lost : Nat
  time : Float
  at_ : Vec
  /-- The player has reached all marks or has no enemy left. -/
  won : Bool
  deriving Repr, Inhabited

/-- A partner who attacks the nearest enemy. -/
structure Ally where
  fighter : Fighter
  start : Vec
  dodge : Nat := 50
  deriving Repr, Inhabited

/-- Places around a point where a walker can stand, one meter apart, with the height of the ground. -/
structure Nav where
  origin : Vec
  floor : Std.HashMap (Int × Int) Float
  /-- Pairs of next places with a thin wall or a high edge between them, in both orders. -/
  shut : Std.HashSet ((Int × Int) × (Int × Int)) := ∅
  deriving Inhabited

namespace Nav
def key (n : Nav) (p : Vec) : Int × Int :=
  ((p.x - n.origin.x).round.toInt64.toInt,(p.y - n.origin.y).round.toInt64.toInt)
def place (n : Nav) (k : Int × Int) : Vec :=
  ⟨n.origin.x + .ofInt k.1,n.origin.y + .ofInt k.2,n.floor.getD k n.origin.z⟩
def around (k : Int × Int) : List (Int × Int) := [(k.1+1,k.2),(k.1-1,k.2),(k.1,k.2+1),(k.1,k.2-1)]

/-- Next places that a walker reaches in one step. -/
def links (n : Nav) (k : Int × Int) : List (Int × Int) := (around k).filter fun q => n.floor.contains q && !n.shut.contains (k,q)

/-- Steps to a place from all places of the map. -/
def field (n : Nav) (goal : Int × Int) : Std.HashMap (Int × Int) Nat := Id.run do
  if !n.floor.contains goal then return ∅
  let mut far : Std.HashMap (Int × Int) Nat := .ofList [(goal,0)]
  let mut queue := #[goal]
  let mut i := 0
  while h : i < queue.size do
    let k := queue[i]
    let d := far.getD k 0
    for q in n.links k do
      if !far.contains q then
        far := far.insert q (d+1)
        queue := queue.push q
    i := i+1
  return far

/-- The next place on the way from a point. The point itself is the result without a way. -/
def next (n : Nav) (way : Std.HashMap (Int × Int) Nat) (p : Vec) : Vec :=
  let at_ := n.key p
  let best := (n.links at_).foldl (init := (way[at_]?,at_)) fun (best,k) q =>
    match way[q]? with
    | some e => if best.all (e < ·) then (some e,q) else (best,k)
    | none => (best,k)
  if best.1.isSome && best.2 != at_ then n.place best.2 else p
end Nav

/-- Explore the ground from a point up to `radius` meters away. The walker climbs and drops at most
one meter per step. Only solids that never move count, without the `removed` ones. -/
def nav (g : Blockout) (origin : Vec) (radius : Float) (removed : List Nat := []) : Nav := Id.run do
  let still := (Scene.fixed g).filter fun c => !c.moves && c.solid.kind.stands && !removed.contains c.index
  let r := g.runner.radius
  let gap (p : Vec) : Float := still.foldl (init := 1e9) fun m c =>
    let ball := (p - c.now.at_).length - c.reach
    if m < ball then m else min m (c.solid.shape.gap (c.now.toLocal p)).1
  -- Lower a ball onto the ground, then test the rest of the body.
  let stand (x y z : Float) : Option Float := Id.run do
    let mut low := z + 1.1
    for _ in [0:40] do
      let d := gap ⟨x,y,low+r⟩ - r
      if d < 0.03 then
        if d < -0.1 then return none
        let clear := r - 0.05 ≤ gap ⟨x,y,low+g.runner.height-r+0.05⟩
        return if clear then some low else none
      low := low - d
      if low < z - 1.1 then return none
    return none
  let mut map : Nav := {origin,floor := ∅}
  let some z := stand origin.x origin.y origin.z | return map
  map := {map with floor := map.floor.insert (0,0) z}
  let mut queue := #[((0 : Int),(0 : Int))]
  let mut i := 0
  while h : i < queue.size do
    let k := queue[i]
    let p := map.place k
    for q in Nav.around k do
      if let some z := map.floor[q]? then
        let to := map.place q
        if 1.1 < (z-p.z).abs || gap ⟨(p.x+to.x)/2,(p.y+to.y)/2,max p.z z + g.runner.height/2⟩ ≤ 0.1 then
          map := {map with shut := (map.shut.insert (k,q)).insert (q,k)}
      else
        let x := origin.x + .ofInt q.1
        let y := origin.y + .ofInt q.2
        if (x-origin.x)*(x-origin.x) + (y-origin.y)*(y-origin.y) ≤ radius*radius then
          if let some z := stand x y p.z then
            -- A thin wall between the two places blocks the step.
            if 0.1 < gap ⟨(p.x+x)/2,(p.y+y)/2,max p.z z + g.runner.height/2⟩ then
              map := {map with floor := map.floor.insert q z}
              queue := queue.push q
    i := i+1
  return map

private inductive Mood where
  | patrol
  | chase
  | windup (left : Float) (dodged : Bool) (reach damage : Float) (element : String) (shot : Float)
  | recover (left : Float)
  | home
  deriving Inhabited

private structure Beast where
  player : Player
  health : Float
  mood : Mood := .patrol
  /-- The time at which the enemy last saw a player, and the number of that player. -/
  saw : Float := 0
  prey : Nat := 0
  combo : Nat := 0
  carried : String × Float := ("",0)
  /-- The time at which a stop ends. -/
  frozen : Float := 0
  ready : Array Float := #[]
  /-- The way to the last goal of a detour. -/
  goal : Int × Int := (0,0)
  way : Std.HashMap (Int × Int) Nat := ∅
  deriving Inhabited

/-- The player has number zero. Partners follow. -/
private structure Member where
  state : Trek.State
  fighter : Fighter
  dodge : Nat
  health : Float
  /-- Seconds until the attack hits, until the pause ends and until the medicine works. -/
  swing : Float := 0
  rest : Float := 0
  cure : Float := 0
  blade : Float × Float × String × Float := (0,0,"",0)
  combo : Nat := 0
  used : Nat := 0
  carried : String × Float := ("",0)
  /-- The time at which a stop ends. -/
  frozen : Float := 0
  /-- The straight line to the target is free. -/
  clear : Bool := false
  goal : Int × Int := (0,0)
  way : Std.HashMap (Int × Int) Nat := ∅
  ready : Array Float
  deriving Inhabited

/-- The start velocity of a missile over the way `to`. -/
def Fighter.launch (f : Fighter) (shot : Float) (to velocity : Vec) : Vec :=
  let time := max 0.01 (to.length/shot)
  let to := if f.lead then to + velocity.flat.scale time else to
  to.scale (1/time) + ⟨0,0,f.drop*time/2⟩

/-- A missile with its gravity `drop`. `enemy` tells who sent it, and `dodged` tells that its target steps aside. -/
private structure Missile where
  at_ : Vec
  velocity : Vec
  left : Float
  damage : Float
  element : String
  enemy : Bool
  target : Nat
  dodged : Bool := false
  drop : Float := 0
  deriving Inhabited

/-- The factor of the attack number `n` in a row, and whether it ends the row. -/
private def Fighter.row (f : Fighter) (n : Nat) : Float × Bool :=
  (f.combo.getD n 1,f.combo.length ≤ n+1)

/-- Play a meeting with enemies. All fighters walk on the solids of the level, and walls stop
them. Fighters do not block each other. A new sight is checked five times per second. An enemy goes
for the nearest fighter whom it sees. Nobody sees a player in one of the `hides`, unless an enemy
sees how the player enters. Walls stop attacks, and partners walk around them. The meeting ends if the player has no health left. -/
def Trek.clash (t : Trek) (hero : Fighter) (foes : List Foe) (start : Vec) (stance : Stance)
    (time : Float := 60) (seed : Nat := 1) (allies : List Ally := []) (hides : List Zone := [])
    (reactions : List Reaction := []) : Clash := Id.run do
  let g := t.level
  let dt := g.tick
  let pack := foes.toArray
  let last := parts (time/dt)
  let every := max 1 (parts (0.2/dt).round)
  let acts : Array Trek.Act := match stance with
    | .follow _ script => (script.flatMap fun l => List.replicate l.steps l.act).toArray
    | _ => #[]
  let marks := match stance with | .follow j _ => j.marks.toArray | _ => #[]
  let near := match stance with | .follow j _ => j.near | _ => 0
  let dodge := match stance with | .attack n => n | _ => 0
  let join (f : Fighter) (at_ : Vec) (dodge : Nat) : Member :=
    {state := t.begin_ at_,fighter := f,dodge,health := f.health,ready := (f.skills.map (·.first)).toArray}
  let mut team : Array Member := (join hero start dodge :: allies.map fun a => join a.fighter a.start a.dodge).toArray
  let mut world := g.begin_
  let mut beasts : Array Beast := pack.map fun f => {
    player := {at_ := (f.patrol.pose 0).1}, health := f.fighter.health
    ready := (f.fighter.skills.map (·.first)).toArray}
  let mut navs : Array (Option Nav) := pack.map fun _ => none
  let mut field : Option Nav := none
  let mut opened : List Nat := []
  let mut missiles : Array Missile := #[]
  let mut chased := #[]
  let mut lost := 0
  -- The player entered a hiding place without a witness.
  let mut hidden := false
  let mut rng : UInt64 := .ofNat seed
  let mut n := 0
  let mut won := false
  let stops := match stance with | .visit l => l.toArray | _ => #[]
  let wide := stops.foldl (fun m (p,_) => max m (p - start).length) 0 + 15
  let mut ground := if stops.isEmpty then default else g.nav start wide
  let mut ways := stops.map fun (p,_) => ground.field (ground.key p)
  let mut stop := 0
  let mut stay : Float := 0
  for beat in g.beats last do
    let now := n.toFloat*dt
    let some lead := team[0]? | break
    if lead.health ≤ 0 || lead.state.drowned || lead.state.player.at_.z < g.floorAt n then break
    if stance matches .follow .. then
      if lead.state.mark = marks.size then
        won := true
        break
    else if stance matches .visit .. then
      if stop = stops.size then
        won := true
        break
    else if beasts.all (·.health ≤ 0) then
      won := true
      break
    -- An open door gives new ways.
    let away := world.removed ++ world.open_
    if away != opened then
      opened := away
      navs := pack.map fun _ => none
      field := none
      beasts := beasts.map ({· with way := ∅})
      team := team.map ({· with way := ∅})
      if !stops.isEmpty then
        ground := g.nav start wide away
        ways := stops.map fun (p,_) => ground.field (ground.key p)
    -- The player and the partners.
    for k in [0:team.size] do
      let some m := team[k]? | continue
      if m.health ≤ 0 then continue
      let mut m := m
      let p := m.state.player.at_
      let mut act : Trek.Act := {}
      if k = 0 && (stance matches .follow ..) then act := acts.getD n {}
      else if k = 0 && (stance matches .visit ..) then
        if let some (a,time) := stops[stop]? then
          let to := (a - p).flat
          if to.length < 0.4 then
            stay := stay + dt
            if time ≤ stay then
              stop := stop+1
              stay := 0
          else
            let to := if to.length < 1.2 then to else ground.next (ways.getD stop ∅) p - p
            act := {input := {move := to.flat.unit}}
      else
        let target := (List.range pack.size).foldl (init := (none : Option (Nat × Float))) fun best i =>
          match beasts[i]? with
          | some b => if b.health ≤ 0 then best else
            let d := (b.player.at_ - p).length
            if best.all (d < ·.2) then some (i,d) else best
          | none => best
        if (n+k) % every = 0 then
          if let some (i,_) := target then
            m := {m with clear := g.sees (p + ⟨0,0,1.2⟩) ((beasts.getD i default).player.at_ + ⟨0,0,1.2⟩) away}
        let threat := beasts.find? fun b => 0 < b.health && b.prey = k && match b.mood with
          | .windup _ dodged reach _ _ shot => dodged && shot = 0 && (b.player.at_ - p).length < reach + 0.7
          | _ => false
        if now < m.frozen then pure ()
        else if let some b := threat then
          -- Step back and give up the own action.
          act := {input := {move := (p - b.player.at_).flat.unit}}
          m := {m with swing := 0,cure := 0,combo := 0}
        else if 0 < m.cure then
          m := {m with cure := m.cure - dt}
          if m.cure ≤ 0 then
            let more := (m.fighter.heal.map (·.amount)).getD 0
            m := {m with health := min m.fighter.health (m.health + more),used := m.used+1}
        else if let some a := missiles.find? fun a => a.enemy && a.dodged && a.target = k &&
            (a.at_ - p).length < 7 && 0 < a.velocity.dot (p - a.at_) then
          -- Step out of the line of a missile.
          let side := (Vec.up.cross a.velocity.flat).unit
          act := {input := {move := if (p - a.at_).dot side < 0 then -side else side}}
        else if 0 < m.swing then
          m := {m with swing := m.swing - dt}
          if m.swing ≤ 0 then
            let (factor,ends) := m.fighter.row m.combo
            m := if ends then {m with rest := m.fighter.recover,combo := 0} else {m with combo := m.combo+1}
            if let some (i,d) := target then
              let (_,damage,element,shot) := m.blade
              if 0 < shot then
                let from_ := p + ⟨0,0,1.2⟩
                let to := (beasts.getD i default).player.at_ + ⟨0,0,1.2⟩ - from_
                missiles := missiles.push ⟨from_,m.fighter.launch shot to (beasts.getD i default).player.velocity,1.5*m.blade.1/shot,
                  damage*factor,element,false,i,false,m.fighter.drop⟩
              else if d ≤ m.blade.1 && m.clear then
                if let some foe := pack[i]? then beasts := beasts.modify i fun b =>
                  let (loss,carried,frozen) := foe.fighter.struck reactions b.carried b.frozen element (damage*factor) now
                  {b with health := b.health - loss,carried,frozen}
        else if 0 < m.rest then m := {m with rest := m.rest - dt}
        else if m.fighter.heal.any fun h => m.health < h.under && m.used < h.uses then
          m := {m with cure := (m.fighter.heal.map (·.time)).getD 0}
        else if let some (i,d) := target then
          if let some (reach,damage,element,shot,skill) := if m.clear then m.fighter.choose m.ready now d else none then
            m := {m with swing := m.fighter.windup,blade := (reach,damage,element,shot)}
            if let some e := skill then
              m := {m with ready := m.ready.set! e (now + ((m.fighter.skills[e]?).map (·.every)).getD 0),combo := m.fighter.combo.length}
          else
            let foe := (beasts.getD i default).player.at_
            let mut to := foe - p
            if !m.clear then
              let map := field.getD (g.nav start 40 away)
              field := some map
              let goal := map.key foe
              if goal != m.goal || m.way.isEmpty then m := {m with goal,way := map.field goal}
              let next := map.next m.way p
              if next != p then to := next - p
            act := {input := {move := to.flat.unit}}
      if k = 0 && now < m.frozen then act := {}
      let s := t.move beat {m.state with world := {world with steps := n}} act
      let s := match marks[s.mark]? with
        | some a => if k = 0 && (a - s.player.at_).length < near && (s.mark+1 < marks.size || s.player.ground.isSome) then
            {s with mark := s.mark+1} else s
        | none => s
      world := {s.world with steps := n}
      team := team.set! k {m with state := s}
    -- The enemies.
    let lead := (team[0]?.map (·.state.player.at_)).getD {}
    let covered := hides.any (·.holds lead)
    let witness := (List.range pack.size).any fun i => (beasts[i]?).any fun b =>
      0 < b.health && b.prey = 0 && now - b.saw < 0.4 && !(b.mood matches .patrol) && !(b.mood matches .home)
    hidden := covered && (hidden || !witness)
    for i in [0:pack.size] do
      let some f := pack[i]? | continue
      let some b := beasts[i]? | continue
      if b.health ≤ 0 then continue
      let mut b := b
      if now < b.frozen then
        let (q,_) := g.stepPlayer (beat.at_ world) world b.player {}
        beasts := beasts.set! i {b with player := q}
        continue
      let post := (f.patrol.pose now).1
      let here := b.player.at_
      let calm := match b.mood with | .patrol => true | _ => false
      let facing := if calm then (f.patrol.pose now).2 else
        (((team[b.prey]?).map (·.state.player.at_)).getD post - here).unit
      let mut sees := false
      if (n+i) % every = 0 then
        let mut best := 1e9
        for k in [0:team.size] do
          let some m := team[k]? | continue
          if m.health ≤ 0 || (k = 0 && hidden) then continue
          let q := m.state.player.at_
          let to := q - here
          let d := to.length
          if d < best && d ≤ f.patrol.range && (d < 2 || !calm || (radians f.patrol.cone).cos ≤ facing.dot to.unit) &&
              g.sees (here + ⟨0,0,1.5⟩) (q + ⟨0,0,1.2⟩) away then
            best := d
            sees := true
            b := {b with saw := now,prey := if b.mood matches .windup .. then b.prey else k}
      let some prey := team[b.prey]? | continue
      let to := prey.state.player.at_ - here
      let d := to.length
      let mut want : Vec := {}
      match b.mood with
      | .patrol =>
        want := post - here
        if sees then
          b := {b with mood := .chase}
          chased := chased.push now
      | .chase =>
        want := to
        if 0.3 ≤ now - b.saw then
          -- Walk around the walls. The enemy knows the place of the player until it gives up.
          let map := (navs.getD i none).getD (g.nav post f.leash away)
          navs := navs.set! i (some map)
          let goal := map.key prey.state.player.at_
          if goal != b.goal || b.way.isEmpty then b := {b with goal,way := map.field goal}
          let next := map.next b.way here
          if next != here then want := next - here
        if f.lose < now - b.saw || f.leash < (here - post).length || prey.health ≤ 0 || (b.prey = 0 && hidden) then
          b := {b with mood := .home,combo := 0}
          lost := lost+1
        else if now - b.saw < 0.3 then
          if let some (reach,damage,element,shot,k) := f.fighter.choose b.ready now d then
            rng := draw rng
            let dodged := ((rng >>> 33).toNat % 100) < prey.dodge
            let factor := if k.isSome then 1 else (f.fighter.row b.combo).1
            b := {b with mood := .windup f.fighter.windup dodged reach (damage*factor) element shot}
            if let some k := k then
              b := {b with ready := b.ready.set! k (now + ((f.fighter.skills[k]?).map (·.every)).getD 0),combo := f.fighter.combo.length}
      | .windup left dodged reach damage element shot =>
        if left ≤ dt then
          if 0 < shot then
            let from_ := here + ⟨0,0,1.2⟩
            let to := prey.state.player.at_ + ⟨0,0,1.2⟩ - from_
            missiles := missiles.push ⟨from_,f.fighter.launch shot to prey.state.player.velocity,1.5*reach/shot,damage,element,true,b.prey,
              dodged,f.fighter.drop⟩
          else if d ≤ reach && g.sees (here + ⟨0,0,1.2⟩) (prey.state.player.at_ + ⟨0,0,1.2⟩) away then
            team := team.modify b.prey fun m =>
              let (loss,carried,frozen) := m.fighter.struck reactions m.carried m.frozen element damage now
              {m with health := m.health - loss,carried,frozen}
          b := if (f.fighter.row b.combo).2 then {b with mood := .recover f.fighter.recover,combo := 0}
            else {b with mood := .chase,combo := b.combo+1}
        else b := {b with mood := .windup (left-dt) dodged reach damage element shot}
      | .recover left => b := {b with mood := if left ≤ dt then .chase else .recover (left-dt)}
      | .home =>
        want := post - here
        if want.flat.length < 1.5 then b := {b with mood := .patrol,health := f.fighter.health}
        else
          -- The way back avoids walls too.
          let map := (navs.getD i none).getD (g.nav (f.patrol.pose 0).1 f.leash away)
          navs := navs.set! i (some map)
          let goal := map.key post
          if (n+i) % (4*every) = 0 || b.way.isEmpty then b := {b with goal,way := map.field goal}
          let next := map.next b.way here
          if next != here then want := next - here
        if sees && (here - post).length < f.leash/2 then b := {b with mood := .chase}
      let far := want.flat.length
      let move := if far < 0.1 then {} else want.flat.unit.scale (min 1 (far*2))
      let walk : Blockout := {g with runner := {g.runner with speed := f.fighter.speed}}
      -- Enemies jump at walls that they touch.
      let (q,_) := walk.stepPlayer (beat.at_ world) world b.player {move,jump := b.player.wall.isSome}
      beasts := beasts.set! i {b with player := q}
    -- Missiles stop at walls and at the first opponent.
    let mut flying := #[]
    for a in missiles do
      let next := a.at_ + a.velocity.scale dt
      let hit (p : Vec) : Bool :=
        let e := (next - a.at_).unit
        let along := max 0 (min (next - a.at_).length ((p + ⟨0,0,1⟩ - a.at_).dot e))
        let d := p + ⟨0,0,1⟩ - (a.at_ + e.scale along)
        d.flat.length < 0.5 && d.z.abs < 1
      if a.left ≤ 0 || !g.sees a.at_ next world.removed then continue
      if a.enemy then
        match (List.range team.size).find? fun k => (team[k]?).any fun m => 0 < m.health && hit m.state.player.at_ with
        | some k => team := team.modify k fun m =>
            let (loss,carried,frozen) := m.fighter.struck reactions m.carried m.frozen a.element a.damage now
            {m with health := m.health - loss,carried,frozen}
        | none => flying := flying.push {a with at_ := next,left := a.left - dt,velocity := a.velocity - ⟨0,0,a.drop*dt⟩}
      else
        match (List.range pack.size).find? fun k => (beasts[k]?).any fun b => 0 < b.health && hit b.player.at_ with
        | some k => beasts := beasts.modify k fun b =>
            let (loss,carried,frozen) := (pack.getD k default).fighter.struck reactions b.carried b.frozen a.element a.damage now
            {b with health := b.health - loss,carried,frozen}
        | none => flying := flying.push {a with at_ := next,left := a.left - dt,velocity := a.velocity - ⟨0,0,a.drop*dt⟩}
    missiles := flying
    world := g.stepBodies (beat.at_ world) {world with steps := n} (some beat.calm)
    n := n+1
  let kills := beasts.foldl (fun k b => if b.health ≤ 0 then k+1 else k) 0
  let lead := team.getD 0 default
  return ⟨max 0 lead.health,kills,chased.toList,lost,n.toFloat*dt,lead.state.player.at_,won⟩

/-- The smallest share of dodged attacks in steps of ten that wins in most of `tries` fights. -/
def Trek.dodgeNeeded (t : Trek) (hero : Fighter) (foes : List Foe) (start : Vec) (tries : Nat := 5)
    (time : Float := 60) : Option Nat :=
  ((List.range 11).map (·*10)).find? fun dodge =>
    tries < 2 * ((List.range' 1 tries).filter fun seed =>
      (t.clash hero foes start (.attack dodge) time seed).won).length

end Gamelib.Blockout
