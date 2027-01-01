import Gamelib.Simulation.Dominion.Play

/-! Computer players for `Dominion`. A `Plan` tells what a power wants: gains, towns, an army, wars, treaties and an order of technologies. A `Skill` tells how well it plays. All of them read a
`View`, so they know no more than a person at the same screen.

The players use the functions of the rules for prices, ways and the odds of a fight. They think about the present turn only and search no later turns. Their rates compare versions of a design and
do not predict people. -/

namespace Gamelib.Dominion
open Lab (Dice Mind)

/-- What a computer player wants. -/
structure Plan where
  name : String
  /-- The worth of one point of each gain. -/
  want : Gain := {food := 3, work := 3, coin := 2, lore := 2, fame := 1}
  /-- The number of the focus for the towns. -/
  focus : Nat := 0
  /-- As many towns, and as many fighters for each town. -/
  towns : Nat := 5
  army : Nat := 1
  /-- Attack a power if the own army has at least this percent of its strength and that of its partners, from the turn `from_` on. Zero never attacks.
  A power that holds a goal is an exception: a player with `Skill.odds` attacks it in any turn with 60 percent. -/
  war : Nat := 0
  from_ : Nat := 20
  /-- Attack in the first place the power with the best score, and not the weakest one. -/
  leader : Bool := false
  /-- Ask a beaten power for its vow and not for towns. -/
  kneel : Bool := false
  /-- River mouths are worth more as places for towns and as targets. -/
  marks : Bool := false
  trade : Bool := true
  league : Bool := true
  wed : Bool := true
  /-- Give spare coin to other powers for their good opinion. -/
  gifts : Bool := false
  techs : List String := []
  builds : List String := []
  /-- A last word of the design: more orders for special rules. They come first. -/
  also : Book → View → List Order := fun _ _ => []
  deriving Inhabited

/-- How well a computer player plays. The default makes no mistakes by chance. -/
structure Skill where
  /-- So many of 100 choices about lines, research and fights are made by chance. -/
  slip : Nat := 0
  /-- Compare both sides before a fight, choose troops against those of the enemy, and pull hurt troops back. -/
  odds : Bool := true
  /-- Look after the house: name an heir, pay teachers and make treaties. -/
  court : Bool := true
  /-- Give orders to idle towns and troops only in each turn with this distance. -/
  every : Nat := 1
  deriving Repr, DecidableEq, Inhabited

namespace Mental
/-- What a player works out one time in each turn. -/
structure Thought where
  b : Book
  w : World
  me : Nat
  plan : Plan
  skill : Skill
  sees : Array Bool
  towns : List Nat
  troops : List Nat
  /-- The steps from the capital over ground that the own troops can enter. -/
  ground : Array Nat

/-- The steps from a cell over cells that a troop can enter as far as the player knows. -/
def Thought.field (x : Thought) (from_ : Nat) (roams : Bool) : Array Nat :=
  steps x.b.grid #[from_] fun c => (x.w.power x.me).seen.getD c false && enters x.b x.w x.me roams c && (let t := x.w.site.getD c 0; t = 0 || (x.w.town (t-1)).owner = x.me)

variable (x : Thought)
/-- The kind of a troop. -/
def Thought.kind (a : Nat) : Troop := x.b.troops.getD (x.w.army a).kind default
/-- The own power. -/
def Thought.power : Power := x.w.power x.me
/-- The powers that the player has met and that are not out. -/
def Thought.others : List Nat := (List.range x.w.powers.size).filter fun j => j ≠ x.me && x.w.alive j && x.power.met.getD j false
/-- The powers in a war with the player. -/
def Thought.foes : List Nat := x.others.filter fun j => (x.w.bond x.me j).war
/-- The best element of a list, and the first one of equals. -/
def pickMax {A : Type} (l : List A) (value : A → Int) : Option A := Lab.best? l.toArray value

/-- The first technology of the plan that is missing, or the next step toward it. Without one, the technology with the best worth for its price. -/
def Thought.study? : Option Nat := Id.run do
  let p := x.power
  let b := x.b
  for name in x.plan.techs do
    let some k := b.techs.findIdx? (·.name == name) | continue
    if p.known.getD k true || b.barred x.me name then continue
    let mut k := k
    for _ in [0:b.techs.size] do
      if let some n := ((b.needs.getD k #[]).filter fun n => !Book.knows p n)[0]? then k := n-1 else break
    if b.open_ x.w x.me k then return some k
  let rest := (List.range b.techs.size).filter fun k => b.open_ x.w x.me k
  -- A technology is worth what it gives and what it opens: buildings in all towns with a place for them, and troops.
  let opens (k : Nat) : Int :=
    let builds := (List.range b.buildings.size).foldl (init := (0 : Int)) fun s j =>
      let y := b.buildings.getD j default
      if b.buildTech.getD j 0 ≠ k+1 then s else
      let towns := x.towns.countP fun t => b.placed x.w t (b.buildPlace.getD j 0)
      s+(if y.one || y.wonder then min 1 towns else towns : Nat)*(y.gain.dot x.plan.want*10+y.rate.dot x.plan.want+20*y.joy)/2
    b.troops.foldl (init := (builds,0)) (fun (s,j) y => (if b.troopTech.getD j 0 = k+1 then s+(y.attack+y.guard : Nat)*(if 0 < x.plan.war then 4 else 1) else s,j+1)) |>.1
  return pickMax rest fun k =>
    let t := b.techs.getD k default
    (opens k+(t.gain.dot x.plan.want)*(x.towns.length : Nat)*10+(t.rate.dot x.plan.want)+20*t.joy+(if 0 < x.plan.war then 4 else 1)*t.might+60)*100/(b.techCost x.w x.me k+1 : Nat)

/-- The worth of a site: its cells, a river mouth and the way to it. -/
def Thought.site (c : Nat) : Int :=
  let b := x.b
  let p := x.power
  let near := (b.disc 1 c).foldl (fun s e => if x.w.owner.getD e 0 = 0 then s+(b.yield x.w p e).dot x.plan.want+(if x.w.land.find_.getD e 0 ≠ 0 then 10 else 0) else s) 0
  let mouth := (b.disc 1 c).any x.w.land.mouths.contains
  let home := x.towns.foldl (fun m t => min m (b.far (x.w.town t).cell c)) 30
  near+(if mouth then (if x.plan.marks then 60 else 25) else 0)-(6*home : Nat)
/-- All known places for a town. -/
def Thought.sites : List Nat := (List.range x.b.grid.size).filter fun c => x.power.seen.getD c false && x.b.site? x.w x.me c && enters x.b x.w x.me false c

/-- The worth of a building in a town for its price, in thousandths. -/
def Thought.worth (t k : Nat) (output : Gain) : Int :=
  let y := x.b.buildings.getD k default
  let joy := x.power.joy
  let gain := y.gain.dot x.plan.want*100+(output.rated y.rate).dot x.plan.want*100-(output.dot x.plan.want)*100+y.joy*(if joy < 2 then 1200 else if joy < 6 then 400 else 100)
  -- Walls are worth more in a town near a neighbor who is no partner, and most of all in a war.
  let near := x.w.towns.any fun z => !z.gone && z.owner ≠ x.me && !(x.w.friends x.me z.owner) && x.b.far z.cell (x.w.town t).cell ≤ 6
  let safe := (y.guard : Int)*(if !near then 5 else if x.foes.isEmpty then 25 else 120)
  (gain+safe-(y.upkeep : Int)*x.plan.want.coin*60)/(x.b.cost x.w t (.build k)+1 : Nat)

/-- The kind of fighter that the army misses most. A good player answers the tags of the troops in sight, and has one troop against walls for each two others if it wants a war. -/
def Thought.fighter? (t : Nat) : Option Nat := Id.run do
  let kinds := (List.range x.b.troops.size).filter fun k => let y := x.b.troops.getD k default; 0 < y.guard && 0 < y.attack && x.b.allowed x.w t (.raise k)
  let seen := if x.skill.odds then x.w.armies.toList.filterMap fun a => if a.gone || a.owner = x.me || !x.w.hostile x.me a.owner then none else some (x.b.troops.getD a.kind default).tag else []
  let storms (k : Nat) : Bool := 0 < (x.b.troops.getD k default).storm
  let rams := x.troops.countP fun a => storms (x.w.army a).kind
  let siege := x.skill.odds && (0 < x.plan.war || x.foes.any fun j => (x.w.bond x.me j).began) && 2 ≤ x.troops.length && 3*rams < x.troops.length
  if let some k := if siege then kinds.find? storms else none then return k
  pickMax kinds fun k =>
    let y := x.b.troops.getD k default
    let have_ := x.troops.countP fun a => (x.w.army a).kind = k
    let bonus := seen.foldl (fun s g => s+(y.versus.lookup g).getD 0) 0
    let power := (y.attack+y.guard : Nat)*(y.attack+y.guard : Nat)*(100+max (-50) (min 100 bonus)+(if x.foes.isEmpty then 0 else y.storm/2))
    power/((y.cost : Int)*(2+have_ : Nat))

/-- What an idle town makes next. -/
def Thought.make? (t : Nat) (sites : List Nat) : Option Item := Id.run do
  let b := x.b
  let w := x.w
  let y := w.town t
  let settler (k : Nat) : Bool := (b.troops.getD k default).settles
  let lines := x.towns.foldl (fun n t => n+(w.town t).line.countP fun | (.raise k,_) => settler k | _ => false) 0
  let coming := x.troops.countP (fun a => settler (w.army a).kind)+lines
  let fighters := x.troops.countP (fun a => 0 < (x.kind a).attack)+x.towns.foldl (fun n t => n+(w.town t).line.countP fun | (.raise k,_) => !settler k | _ => false) 0
  let foes := !x.foes.isEmpty
  let need := x.plan.army*x.towns.length+(if foes then x.towns.length else 0)
  if fighters = 0 || (foes && 2*fighters < need) then if let some k := x.fighter? t then return some (.raise k)
  if x.towns.length+coming < x.plan.towns && coming < 2 && 2 ≤ y.people && -1 ≤ x.power.joy && coming < sites.length then
    if let some k := (List.range b.troops.size).find? fun k => settler k && b.allowed w t (.raise k) then return some (.raise k)
  -- One scout looks for places and neighbors as long as much of the map is dark.
  let looks (k : Nat) : Bool := (b.troops.getD k default).roams
  if w.turn ≤ 30 && !(x.troops.any fun a => looks (w.army a).kind) && !(x.towns.any fun t => (w.town t).line.any fun | (.raise k,_) => looks k | _ => false) &&
      2*x.power.seen.countP id < b.grid.size then
    if let some k := (List.range b.troops.size).find? fun k => looks k && b.allowed w t (.raise k) then return some (.raise k)
  let builds := (List.range b.buildings.size).filter fun k => b.allowed w t (.build k)
  for name in x.plan.builds do
    if let some k := builds.find? fun k => (b.buildings.getD k default).name == name then return some (.build k)
  if fighters < need && (t+w.turn)%2 = 0 then if let some k := x.fighter? t then return some (.raise k)
  let out := b.output w t
  if let some k := pickMax builds fun k => x.worth t k out then if 0 < x.worth t k out then return some (.build k)
  if fighters < need+1 && 5 < x.power.income then return (x.fighter? t).map .raise
  return none

/-- The best attack of a troop, if it is worth it. -/
def Thought.strike? (a : Nat) : Option Nat :=
  let y := x.kind a
  let me := x.w.army a
  if y.attack = 0 || me.moves = 0 then none else
  let l := ((x.b.disc (min 3 y.reach) me.cell).toList.filterMap fun c => (x.b.attack? x.w a c).map (c,·))
  let value (c hit back : Nat) : Int :=
    let t := x.w.site.getD c 0
    let left := if t ≠ 0 then (x.w.town (t-1)).health else (x.w.army (x.w.at_.getD c 0-1)).health
    -- Only a troop that walks in takes a town. Shots at a town without defense are wasted.
    let near := y.reach ≤ 1
    let kill := left ≤ hit && (t = 0 || near)
    (if kill then (if t ≠ 0 then 120 else 60) else 0)-(if t ≠ 0 && !near && left ≤ 5 then 200 else 0)+(if t ≠ 0 then 25 else 0)+(hit : Nat)-(back : Nat)*3/2-(if me.health ≤ back then 60 else 0)
  if x.skill.odds then (Lab.best? l.toArray (fun (c,hit,back) => value c hit back) (some 0)).map (·.1) else (l.head?).map (·.1)

/-- The town that the army wants: near the own towns, small, and a river mouth for some plans. -/
def Thought.target? : Option Nat :=
  let l := (List.range x.w.towns.size).filter fun t => let y := x.w.town t; !y.gone && x.w.hostile x.me y.owner && x.ground.getD y.cell 0 < x.b.grid.size
  let l := if x.foes.isEmpty && x.plan.war = 0 then [] else l
  pickMax l fun t =>
    let y := x.w.town t
    let d := x.towns.foldl (fun m s => min m (x.b.far (x.w.town s).cell y.cell)) 60
    let own := !(x.power.seen.getD y.cell false)
    (if own then -1000 else 0)-(8*d : Nat)-(2*y.people : Nat)-(if y.owner < x.w.powers.size then 0 else 8)+(if x.plan.marks &&
      ((x.b.disc 1 y.cell).any x.w.land.mouths.contains) then 12 else 0)+(if (x.w.bond x.me y.owner).claims.contains t then 10 else 0)

/-- What a peace is worth asking for with `points`, for the winner `me` or for a loser who offers it. -/
def Thought.terms (winner loser : Nat) (points : Int) (kneel : Bool) : Terms := Id.run do
  let w := x.w
  let b := x.b
  if kneel && b.price w winner {loser,kneel := true} ≤ points then
    let t : Terms := {loser,kneel := true}
    if b.fits w x.me (if winner = x.me then loser else winner) (.peace t) then return t
  let mut t : Terms := {loser}
  let l := (w.townsOf loser).filter fun k => k ≠ (w.power loser).capital
  let near (k : Nat) : Nat := (w.townsOf winner).foldl (fun m s => min m (b.far (w.town s).cell (w.town k).cell)) 60
  let l := l.toArray.qsort fun a c => near a < near c || (near a = near c && a < c)
  for k in l do
    let next := {t with towns := k :: t.towns}
    if b.price w winner next ≤ points then t := next
  -- The rest of the points buys silver. A loser offers only what it has.
  let rest := (points-b.price w winner t).toNat*b.r.parley.coins
  return {t with coin := if loser = x.me then min rest (max 0 x.power.coin).toNat else rest}

/-- Treaties, wars, and answers. -/
def Thought.parley (dice : Dice) : List Order × Dice := Id.run do
  let w := x.w
  let b := x.b
  let p := x.power
  let me := x.me
  let mut out : List Order := []
  let (k,dice) := dice.roll 3
  let bond (j : Nat) := w.bond me j
  let own := max 1 (b.strength w me)
  -- Answers.
  for o in w.offers do
    if o.to = me then
      let y := bond o.from_
      let yes := match o.deal with
        | .trade => x.plan.trade && -40 ≤ y.opinion
        | .league => x.plan.league && 5 ≤ y.opinion
        | .wed => x.plan.wed && -10 ≤ y.opinion
        | .peace t =>
          if t.loser = me then b.price w o.from_ t ≤ -y.points+p.weary/2+(if own*2 < (w.power o.from_).rumor then 25 else 0)
          else if t.kneel && x.plan.kneel then true
          else if y.began && p.weary < 35 && (w.power o.from_).rumor ≤ own then y.points ≤ b.price w me t && 0 < b.price w me t else y.points ≤ b.price w me t+10+p.weary/2
      out := .answer o.from_ o.deal yes :: out
  if !x.skill.court && x.foes.isEmpty then return (out.reverse,dice)
  -- Peace for each war, one time in three turns.
  for j in x.foes do
    let y := bond j
    if (w.turn+me+j)%3 = 0 then
      let t : Option Terms :=
        if 25 ≤ y.points then some (x.terms me j y.points x.plan.kneel)
        else if y.points ≤ -20 then
          let t := x.terms j me (-y.points) (2*own < (w.power j).rumor)
          some (if t.kneel || !t.towns.isEmpty then t else {loser := me,coin := min (max 0 p.coin).toNat (b.r.parley.coins*(-y.points).toNat)})
        else if 40 < p.weary || x.target?.isNone then some (if 0 ≤ y.points then x.terms me j y.points false else x.terms j me (-y.points) false)
        else none
      if let some t := t then
        -- A winner who can still win more goes on.
        if y.points < 25 || t.kneel || 2 ≤ t.towns.length || 40 < p.weary || 60 ≤ y.points then
          out := .offer j (.peace t) :: out
  if k ≠ 0 && !x.others.any (fun j => (w.power j).streaks.any (0 < ·)) then return (out.reverse,dice)
  for j in x.others do
    let y := bond j
    if !y.war then
      if x.plan.trade && b.fits w me j .trade && -40 ≤ y.opinion then out := .offer j .trade :: out
  if x.plan.wed then
    if let some j := pickMax (x.others.filter fun j => -10 ≤ (bond j).opinion && b.fits w me j .wed) fun j => (bond j).opinion then out := .offer j .wed :: out
  if x.plan.league && x.foes.isEmpty then
    if let some j := pickMax (x.others.filter fun j => 5 ≤ (bond j).opinion && b.fits w me j .league) fun j => (bond j).opinion then out := .offer j .league :: out
  if let some l := p.lord then if 0 < (w.power l).turmoil || (w.power l).rumor < p.rumor then out := .leave l :: out
  if x.plan.gifts && 90 < p.coin then
    if let some j := pickMax (x.others.filter fun j => !(bond j).war) fun j => -(w.bond j me).opinion then out := .gift j 50 :: out
  -- War. A power that holds a goal is about to win, so everybody who can reach it attacks earlier.
  let alarm (j : Nat) : Bool := (w.power j).streaks.any (0 < ·)
  let hurry := x.skill.odds && x.others.any alarm && !p.streaks.any (0 < ·)
  if hurry then for j in x.others do if alarm j && (bond j).league then out := .leave j :: out
  if (hurry || (0 < x.plan.war && x.plan.from_ ≤ w.turn)) && x.foes.isEmpty && p.weary < 10 && 0 ≤ p.joy && p.lord.isNone then
    let side (j : Nat) : Nat := max 15 ((w.power j).rumor+(List.range w.powers.size).foldl (fun s k => if k ≠ me && k ≠ j && ((w.bond j k).league || (w.power k).lord = some j ||
      (w.power j).lord = some k) then s+(w.power k).rumor else s) 0)
    let near (j : Nat) : Nat := (w.townsOf j).foldl (fun m t => x.towns.foldl (fun m s => min m (b.far (w.town s).cell (w.town t).cell)) m) 60
    let prey := x.others.filter fun j => !(bond j).league && (bond j).truce ≤ w.turn && (w.power j).lord ≠ some me && near j ≤ 9 &&
      (if hurry && alarm j then 60*side j ≤ 100*own else 0 < x.plan.war && x.plan.war*side j ≤ 100*own)
    if let some j := pickMax prey fun j => (if alarm j then 200 else 0)-(near j*8 : Nat)-(side j : Nat)/2-(bond j).opinion/4+(if x.plan.leader then w.scores.getD j 0/4 else 0) then
      let known := (bond j).claims.any (fun t => (w.town t).owner = j) || (bond j).throne
      let t := pickMax (w.townsOf j) fun t => -(x.towns.foldl (fun m s => min m (b.far (w.town s).cell (w.town t).cell)) 60 : Nat)
      if x.skill.odds && !known && (b.r.parley.claim : Int) ≤ p.coin then if let some t := t then out := .claim t :: out
      out := .war j :: out
  return (out.reverse,dice)

/-- The house: the heir with the best traits, and a teacher if there is spare coin. -/
def Thought.house : List Order :=
  let p := x.power
  let b := x.b
  let value (t : Nat) : Int := let y := b.traits.getD t default; y.rate.dot x.plan.want+y.might*(if x.plan.war = 0 then 1 else 3)+y.charm+y.calm+4*y.joy
  let worth (h : Person) : Int := h.traits.foldl (fun s t => s+value t) 0-(if h.age < b.r.court.adult then 40 else 0)
  match pickMax (List.range p.heirs.size) fun k => worth (p.heirs.getD k default) with
  | none => []
  | some k =>
    let h := p.heirs.getD k default
    (if p.named ≠ some k && (p.named.isNone || worth (p.heirs.getD (p.named.getD 0) default)+20 < worth h) then [.name k] else []) ++
    if !h.tutored && (b.r.court.tutor+30 : Int) ≤ p.coin then match pickMax ((List.range b.traits.size).filter (!h.traits.contains ·)) value with | some t => [.tutor k t] | none => [] else []

/-- Orders for the troops: settlers, scouts and fighters. -/
def Thought.move (sites : List Nat) (dice : Dice) : List Order × Dice := Id.run do
  let w := x.w
  let b := x.b
  let mut out : List Order := []
  let mut dice := dice
  let mut taken : List Nat := x.troops.filterMap fun a => if (x.kind a).settles then (w.army a).goal else none
  let target := x.target?
  let cell (t : Nat) := (w.town t).cell
  -- Towns without a troop, those near an enemy first.
  let danger (t : Nat) : Nat := (b.disc 3 (cell t)).foldl (fun n e => let a := w.at_.getD e 0; if a ≠ 0 && w.hostile x.me (w.army (a-1)).owner then n+1 else n) 0
  let guarded (t : Nat) : Bool := w.at_.getD (cell t) 0 ≠ 0 || x.troops.any fun a => (w.army a).goal = some (cell t)
  let mut open_ := (x.towns.filter (!guarded ·)).toArray.map fun t => (danger t,t)
  let army := x.troops.filter fun a => 0 < (x.kind a).attack
  let base := match target with
    | none => none
    | some g => (pickMax x.towns fun t => -(b.far (cell t) (cell g) : Nat)).map cell
  -- The army leaves when it is large enough.
  let ready := army.countP fun a => 60 ≤ (w.army a).health && base.any fun c => b.far (w.army a).cell c ≤ 3
  let enough := match target with
    | none => false
    | some g => (if (w.town g).owner < w.powers.size then 3 else 2) ≤ ready || (x.skill.odds = false && 1 ≤ ready)
  let goes (a c : Nat) : Bool := !(way b w a c).isEmpty
  -- Troops that shoot act first, so the others can walk in in the next part of the turn.
  for a in x.troops.filter (fun a => 1 < (x.kind a).reach) ++ x.troops.filter (fun a => (x.kind a).reach ≤ 1) do
    let me := w.army a
    let y := x.kind a
    if y.settles then
      if me.goal.isNone then
        let field := x.field me.cell false
        let l := sites.filter fun c => field.getD c 0 < b.grid.size && !(c ≠ me.cell && taken.any fun d => b.far c d < b.r.town.gap)
        let value (c : Nat) : Int := x.site c-(5*field.getD c 0 : Nat)
        match pickMax l value with
        | some c => if c = me.cell then out := .settle a :: out else out := .go a c :: out; taken := c :: taken
        | none => if x.towns.length+1 < x.plan.towns && w.turn < 40 then pure () else if sites.isEmpty then out := .disband a :: out
    else if y.roams then
      if me.goal.isNone then
        let seen (c : Nat) : Bool := x.power.seen.getD c false
        let field := x.field me.cell true
        let edge (c : Nat) : Bool := field.getD c 0 < b.grid.size && c ≠ me.cell && w.at_.getD c 0 = 0 && w.site.getD c 0 = 0 && (b.near c).any fun e => e < b.grid.size && !seen e
        match pickMax ((List.range b.grid.size).filter edge) fun c => -(field.getD c 0 : Nat) with
        | some c => out := .go a c :: out
        | none => out := .disband a :: out
    else if 0 < y.attack then
      if let some c := x.strike? a then
        out := .strike a c :: out
        continue
      let here := (w.site.getD me.cell 0) ≠ 0
      if x.skill.odds && (me.health < 45 || me.hungry) && !x.foes.isEmpty then
        if !here && me.goal.isNone then
          if let some t := pickMax (x.towns.filter fun t => w.at_.getD (cell t) 0 = 0) fun t => -(b.far me.cell (cell t) : Nat) then if goes a (cell t) then out := .go a (cell t) :: out
        continue
      if me.goal.isSome then continue
      -- One troop stays in a town if an enemy is near.
      if here && 0 < danger (w.site.getD me.cell 0-1) then continue
      if let some (_,t) := pickMax open_.toList fun (n,t) => (n*20 : Nat)-(b.far me.cell (cell t) : Nat) then
        if !here && (danger t ≠ 0 || !enough) && goes a (cell t) then
          open_ := open_.filter (·.2 ≠ t)
          out := .go a (cell t) :: out
          continue
      match target,base with
      | some g,some c =>
        if enough && (b.far me.cell (cell g) ≤ 8) then
          if 1 < b.far me.cell (cell g) && goes a (cell g) then out := .go a (cell g) :: out
        else if 2 < b.far me.cell c then
          -- Meet beside the town that is nearest to the target.
          if let some e := (b.disc 2 c).find? fun e => w.at_.getD e 0 = 0 && enters b w x.me false e && w.site.getD e 0 = 0 && !taken.contains e && goes a e then
            out := .go a e :: out
            taken := e :: taken
      | _,_ => pure ()
  return (out.reverse,dice)

/-- All orders of one part of a turn. The first part has everything, and the later ones only attacks. -/
def orders (b : Book) (plan : Plan) (skill : Skill) (v : View) (dice : Dice) : List Order × Dice := Id.run do
  let w := v.world
  let me := v.seat
  let x : Thought := {b,w,me,plan,skill,sees := v.sees,towns := w.townsOf me,troops := w.armiesOf me
                      ground := if 0 < w.round || (plan.war = 0 && !w.atWar me) then #[] else steps b.grid #[(w.town (w.power me).capital).cell] fun c =>
                        let t := w.land.terrain.getD c 0
                        !(b.terrains.getD t {name := ""}).shut && Book.knows (w.power me) (b.terrainTech.getD t 0)}
  let mut dice := dice
  let mut out : Array Order := #[]
  let slips (d : Dice) : Bool × Dice := d.chance skill.slip
  if 0 < w.round then
    for a in x.troops do if let some c := x.strike? a then out := out.push (.strike a c)
    return (out.toList,dice)
  out := out ++ (plan.also b v).toArray
  if x.power.study.isNone then
    let (bad,d) := slips dice
    dice := d
    let l := (List.range b.techs.size).filter fun k => b.open_ w me k
    if bad then
      let (k,d) := dice.roll l.length
      dice := d
      if let some k := l[k]? then out := out.push (.study k)
    else if let some k := x.study? then out := out.push (.study k)
  let (l,d) := x.parley dice
  dice := d
  out := out ++ l.toArray
  if skill.court && w.turn%2 = 0 then out := out ++ x.house.toArray
  if (w.turn+me)%max 1 skill.every ≠ 0 then return (out.toList,dice)
  let settlers := x.troops.any fun a => (x.kind a).settles
  let sites := if settlers || x.towns.length < plan.towns then x.sites else []
  for t in x.towns do
    if (w.town t).focus ≠ plan.focus then out := out.push (.focus t plan.focus)
    if (w.town t).line.isEmpty then
      let (bad,d) := slips dice
      dice := d
      if bad then
        let l := ((List.range b.buildings.size).map Item.build ++ (List.range b.troops.size).map Item.raise).filter (b.allowed w t)
        let (k,d) := dice.roll l.length
        dice := d
        if let some i := l[k]? then out := out.push (.make t i)
      else if let some i := x.make? t sites then out := out.push (.make t i)
  -- Spare coin buys the dearest item that it can pay.
  let spare := x.power.coin-(if x.foes.isEmpty then 30 else 10)
  if skill.court then
    let left (t : Nat) : Nat := match (w.town t).line with | (_,n) :: _ => n | [] => 0
    if let some t := pickMax (x.towns.filter fun t => 4 < left t && (left t*b.r.town.rush : Nat) ≤ spare) fun t => (left t : Int) then out := out.push (.buy t)
  let (l,d) := x.move sites dice
  return (out.toList ++ l,d)
end Mental

/-- A computer player with a plan and a skill. -/
def Plan.player (p : Plan) (b : Book) (s : Skill := {}) : Lab.Player View (List Order) := {name := p.name,choose := fun v m => let (l,dice) := Mental.orders b p s v m.dice; (some l,{m with dice})}

end Gamelib.Dominion
