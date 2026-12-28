import Gamelib.Simulation.Horde.Run

/-! Find mistakes in the data of a `Horde` game before any trial: names without an entry, options that nobody can use, attacks that nobody can answer and stages without an end. An empty list is no proof of a good game. -/

namespace Gamelib.Horde

inductive Issue where
  /-- Two entries of one list have this name. -/
  | repeated (name : String)
  /-- `place` uses a name without an entry. -/
  | unknown (place name : String)
  | noStage
  /-- A number that must be greater than zero, or an arena without room. -/
  | invalid (name : String)
  /-- No wave, no birth and no drop of the game uses this enemy or pickup. -/
  | unused (name : String)
  /-- The search finds no order of offers that gives this upgrade, for example because its needs do not fit into the room of a family. -/
  | unreachable (upgrade : String)
  /-- The upgrade changes nothing in the kit of a hero who has its needs. -/
  | idle (upgrade : String)
  /-- The weapon does no damage, gives no status and has no act. -/
  | harmless (owner weapon : String)
  /-- The shots end before they can reach a body at the range of the weapon. -/
  | short (owner weapon : String)
  /-- A hero can never pay the price of the power. -/
  | costly (weapon : String)
  /-- The attack can hit a hero at its place sooner than the time of reaction. -/
  | sudden (foe weapon : String)
  /-- The goal of the stage cannot come true, or it comes after the limit of ticks. -/
  | endless (stage : String)
  /-- Enemies whose children lead back to them. -/
  | breeds (foe : String)
  /-- Enemies of this kind stand at a fixed place from which no way leads to the first start of a stage with `paths`. -/
  | stranded (stage foe : String)
  /-- A start or a fixed place of a group is in a wall or outside of the arena. -/
  | blocked (stage name : String)
  deriving Repr, DecidableEq, Inhabited

private def twice (l : List String) : List Issue := (l.eraseDups.filter fun n => 1 < l.count n).map .repeated

private def Weapon.hurts (w : Weapon) : Bool := w.shot.hurts || w.shot.splits.any fun p => 0 < p.count && p.shard.hurts
/-- The farthest place that a shot of this weapon can hurt. -/
private def Weapon.reach (w : Weapon) : Nat :=
  let s := w.shot
  let far := match s.motion with | .orbit d _ => d | .carried => 0 | _ => (if s.accel < 0 then s.speed*min s.life (s.speed/s.accel.natAbs)/2 else s.speed*s.life+s.accel.toNat*s.life*s.life/2)
  far+w.muzzle+max (max s.radius s.length) s.blast+(s.splits.map fun p => p.shard.speed*p.shard.life+p.shard.radius).getD 0+s.leap*s.chain

/-- A hero with the needs of an upgrade. The search takes the first choice of each need that works. -/
private def earn (g : @& Horde) : Nat → Hero → String → Nat → Option Hero
  | 0,_,_,_ => none
  | n+1,h,name,rank =>
    if rank ≤ h.rank name then some h else do
      let k ← g.upgrades.findIdx? (·.name == name)
      let u := g.upgrades[k]!
      let h ← u.needs.foldlM (init := h) fun h l => l.findSome? fun (m,r) => earn g n h m r
      let rec up : Nat → Hero → Option Hero
        | 0,h => some h
        | j+1,h => if u.open_ g h then up j (h.take g 0 k) else none
      up (rank-h.rank name) h

/-- An order of offers that gives this rank of an upgrade to a hero with this kit. `none` means only that the search found no order. -/
def route? (g : @& Horde) (kit : Kit) (name : String) (rank : Nat := 1) : Option (List (String × Nat)) := (earn g (2*g.upgrades.size+2) (Hero.start g kit (0,0)) name rank).map (·.picks.toList)

private def upgradeIssues (g : @& Horde) (kits : List Kit) : List Issue := g.upgrades.toList.flatMap fun u =>
  let names := g.upgrades.toList.map (·.name)
  let bad := ((u.needs.flatten.map (·.1) ++ u.closes).filter (!names.contains ·)).map (.unknown u.name ·)
  if !bad.isEmpty then bad else
  let ranks := (List.range u.most).map fun r => kits.map fun k => (earn g (2*g.upgrades.size+2) (Hero.start g k (0,0)) u.name (r+1))
  if u.most = 0 || u.weight = 0 || ranks.any (·.all (·.isNone)) then [.unreachable u.name] else
  -- Each rank must change the kit of at least one hero.
  if ranks.zipIdx.any fun (l,r) => l.all fun h => h.all fun h => ({h with picks := h.picks.filter (· != (u.name,r+1))} : Hero).build g = h.build g then [.idle u.name] else []

private def weaponIssues (owner : String) (w : Weapon) : List Issue :=
  (if w.every = 0 || w.burst = 0 then [.invalid w.name] else []) ++
  (if w.count = 0 && w.acts.isEmpty || w.count != 0 && !w.hurts && w.acts.isEmpty then [.harmless owner w.name] else []) ++
  (if w.count != 0 && !w.drops && 0 < w.range && w.reach < w.range then [.short owner w.name] else [])

private def Foe.arms (f : Foe) : List Weapon := f.weapons.toList ++ f.phases.flatMap (·.weapons.toList)

/-- The kinds of enemies that come from the schedules and the births. -/
def present (g : @& Horde) : List String :=
  let first := (g.stages.toList.flatMap fun s => s.spawns.map (·.foe)).eraseDups
  (List.range g.foes.size).foldl (init := first) fun l _ => (l ++ l.filterMap fun n => (g.foes.find? (·.name == n)).bind (·.births.map (·.1))).eraseDups

private def stageIssues (g : @& Horde) (kits : List Kit) (s : Stage) : List Issue :=
  let kinds := g.foes.toList.map (·.name)
  let wide := kits.foldl (fun n k => max n k.radius) 0
  (s.spawns.filter (!kinds.contains ·.foe)).map (.unknown s.name ·.foe) ++
  (if s.arena.any fun b => b.high.1-b.low.1 ≤ ((2*wide : Nat) : Int) || b.high.2-b.low.2 ≤ ((2*wide : Nat) : Int) then [.invalid s.name] else []) ++
  (if s.paths.any fun n => n = 0 || s.arena.isNone then [.invalid s.name] else []) ++
  (match s.paths with
    | none => []
    | some size => (s.spawns.filterMap fun p => do
      let .at_ q _ := p.place | none
      let f ← g.foes.find? (·.name == p.foe)
      if f.flies then none else
      let m ← FlatGround.Maze.build s.toFlatGround size f.radius
      let start := s.starts.getD 0 (0,0)
      let steps := m.flood (m.around s.toFlatGround start (f.radius+wide))
      -- A place outside of the arena is no mistake, because its enemies walk in.
      if !s.free q.1 q.2 f.radius || s.sees q start f.radius || (m.around s.toFlatGround q f.radius).any (steps[·]! != 0) then none else some (.stranded s.name f.name)).eraseDups) ++
  (if s.starts.isEmpty || !s.starts.all fun p => s.free p.1 p.2 wide then [.blocked s.name "start"] else []) ++
  (s.spawns.filterMap fun p => match p.place with
    | .at_ q step => if (List.range p.count).any fun (i : Nat) => s.walls.any (·.holds (q.1+step.1*(i : Int)) (q.2+step.2*(i : Int)) ((g.foes.find? (·.name == p.foe)).map (·.radius) |>.getD 0)) then some (.blocked s.name p.foe) else none
    | _ => none).eraseDups ++
  match s.goal with
  | .survive n => if n = 0 || s.late < n then [.endless s.name] else []
  | .clear => if s.spawns.any fun p => s.late ≤ p.from_+(p.groups-1)*max 1 p.every then [.endless s.name] else []
  | .slay name => if s.spawns.any fun p => p.foe == name && p.from_ < s.late && 0 < p.count then [] else
      -- The enemy can also be a child of another one.
      if (g.foes.toList.any fun f => f.births.any (·.1 == name) && s.spawns.any (·.foe == f.name)) then [] else [.endless s.name]

/-- All problems of a game for heroes with these kits. `react` is the time of reaction in ticks for `sudden`: a shot at the place of the hero, or at the place of the enemy, needs a longer warning. -/
def issues (g : Horde) (kits : List Kit) (react : Nat := 5) : List Issue :=
  let kinds := g.foes.toList.map (·.name)
  let things := g.pickups.toList.map (·.name)
  let here := g.present
  (if g.stages.isEmpty || kits.isEmpty then [.noStage] else []) ++
  twice kinds ++ twice things ++ twice (g.upgrades.toList.map (·.name)) ++ twice (g.bases.toList.map (·.name)) ++ twice (g.affixes.toList.map (·.name)) ++
  (kits.flatMap fun k => twice (k.weapons.toList.map (·.name)) ++
    (if k.health = 0 || k.speed = 0 || k.pace = 0 then [.invalid "hero"] else []) ++
    k.weapons.toList.flatMap fun w => weaponIssues "hero" w ++
      if (w.hand == .power && w.stock.any (· = 0)) || k.fuel < w.cost || (0 < w.cost && k.refuel = 0 && g.rules.graze.2 = 0 && !g.pickups.any fun p => p.gifts.any (· matches .fuel _)) then [.costly w.name] else []) ++
  (g.foes.toList.flatMap fun f =>
    (if f.health = 0 || f.radius = 0 then [.invalid f.name] else []) ++
    ((f.drops.map (·.1)).filter (!things.contains ·)).map (.unknown f.name ·) ++
    (f.births.toList.filterMap fun (n,_) => if kinds.contains n then none else some (.unknown f.name n)) ++
    (f.arms.flatMap fun w => weaponIssues f.name w ++ if w.count != 0 && w.shot.speed = 0 && (0 < w.shot.damage && w.shot.arms < react || 0 < w.shot.blastDamage && w.shot.life < react) then [.sudden f.name w.name] else []) ++
    (if here.contains f.name then [] else [.unused f.name]) ++
    (if ((List.range g.foes.size).foldl (init := (f.births.map (·.1),false)) fun (at_,found) _ => (at_.bind fun n => (g.foes.find? (·.name == n)).bind (·.births.map (·.1)),found || at_ == some f.name)).2 then [.breeds f.name] else [])) ++
  (g.pickups.toList.filterMap fun p => if g.foes.any (·.drops.any (·.1 == p.name)) then none else some (.unused p.name)) ++
  (g.stages.toList.flatMap (stageIssues g kits)) ++ (upgradeIssues g kits).eraseDups

end Gamelib.Horde
