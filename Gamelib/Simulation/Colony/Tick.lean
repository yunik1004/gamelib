import Gamelib.Simulation.Colony.Basic

/-! One tick of a `Colony`: the calendar and the events, the orders of the player, the upkeep, the day of each person, and then hunger, illness, moods, moving and money.

People act one after the other, and each tick starts with another person, so nobody always eats first. A person first serves needs that are below their limit and then works for the rest of the time.
The person takes the job with the highest priority of the player, and then the best skill and the shortest way. Work without an input, without room for its result or in the wrong season is no work, so the person looks for something else. -/

namespace Gamelib.Colony

/-! ## Bills -/

/-- The product of the percents of all phases that are now. -/
def percent (l : Bill Nat) (phases : Array Bool) : Nat := l.foldl (fun n (k,p) => if phases.getD k false then n*p/100 else n) 100

namespace World
def note (w : World) (n : Note) : World := {w with notes := w.notes.push (w.time,n)}
def spend (w : World) (l : Bill Nat) (times : Nat := 1) : World :=
  {w with dirty := l.foldl (fun d x => x.1 :: d) w.dirty, stock := Supply.spend w.stock l times, stats.page.used := Supply.gain w.stats.page.used l times}
def gain (w : World) (l : Bill Nat) (times : Nat := 1) : World :=
  {w with dirty := l.foldl (fun d x => x.1 :: d) w.dirty, stock := Supply.gain w.stock l times, stats.page.made := Supply.gain w.stats.page.made l times}
def building (w : World) (b : Nat) : Building := w.buildings.getD b default
/-- Person-minutes: 0 work, 1 way, 2 waiting, 3 services, 4 idle. -/
def clock (w : World) (k minutes : Nat) : World := {w with stats.page.time := add w.stats.page.time k minutes}
end World

/-! ## Why a building stands still -/

/-- What a building did in a tick. -/
inductive Block where
  | works | hands | broken | closed | season | ground
  /-- A person with time was there and found nothing to do. -/
  | sated
  | missing (good : Nat) | full (good : Nat) | upkeep (good : Nat)
  deriving Repr, DecidableEq, Inhabited
def Block.code (goods : Nat) : Block → Nat
  | .works => 0 | .hands => 1 | .broken => 2 | .closed => 3 | .season => 4 | .ground => 5 | .sated => 6
  | .missing g => 7+g | .full g => 7+goods+g | .upkeep g => 7+2*goods+g
/-- The number of codes. -/
def Block.size (goods : Nat) : Nat := 7+3*goods
def Block.of (goods k : Nat) : Block :=
  match k with
  | 0 => .works | 1 => .hands | 2 => .broken | 3 => .closed | 4 => .season | 5 => .ground | 6 => .sated
  | k+7 => if k < goods then .missing k else if k < 2*goods then .full (k-goods) else .upkeep (k-2*goods)
theorem Block.of_code {goods : Nat} {b : Block} (ok : ∀ g, b = .missing g ∨ b = .full g ∨ b = .upkeep g → g < goods) : Block.of goods (b.code goods) = b := by
  cases b with
  | missing g => have := ok g (by simp); simp [code,of,this,Nat.add_comm 7]
  | full g => have := ok g (by simp); rw [show code goods (.full g) = (goods+g)+7 by simp [code]; omega]; simp only [of]; rw [ite_eq_right (by omega),ite_eq_left (by omega)]; congr 1; omega
  | upkeep g => have := ok g (by simp); rw [show code goods (.upkeep g) = (2*goods+g)+7 by simp [code]; omega]; simp only [of]; rw [ite_eq_right (by omega),ite_eq_right (by omega)]; congr 1; omega
  | _ => rfl

variable (g : @& Game)

def kindOf (b : Building) : Kind Nat := g.kinds.getD b.kind default
def carried (good : Nat) : Bool := (g.goods[good]?).any (·.carried)
/-- What a building can use: the common stock, or its own pile for a carried good. -/
def onHand (w : World) (b : Building) (good : Nat) : Nat := if carried g good then get b.pile good else get w.stock good
/-- The limits of all goods with the finished buildings. -/
def limits (w : World) : Array (Option Nat) :=
  let extra := w.buildings.foldl (init := Array.replicate g.goods.size 0) fun out b => if b.gone || b.work ≠ 0 then out else (kindOf g b).holds.foldl (fun out (k,n) => add out k n) out
  g.goods.mapIdx fun i x => x.limit.map (·+get extra i)

/-- Pay from the piles of a building and from the stock. -/
def useAt (w : World) (b : Nat) (l : Bill Nat) (times : Nat) : World :=
  if l.isEmpty then w else
  let (near,far) := l.partition fun (k,_) => carried g k
  let w := if far.isEmpty then w else w.spend far times
  if near.isEmpty then w else
    {w with asked := w.asked.setIfInBounds b none, buildings := w.buildings.modify b fun x => {x with pile := Supply.spend x.pile near times}
            stats.page.used := Supply.gain w.stats.page.used near times}
def giveAt (w : World) (b : Nat) (l : Bill Nat) (times : Nat) : World :=
  if l.isEmpty then w else
  let (near,far) := l.partition fun (k,_) => carried g k
  let w := if far.isEmpty then w else w.gain far times
  if near.isEmpty then w else
    {w with asked := w.asked.setIfInBounds b none, buildings := w.buildings.modify b fun x => {x with pile := Supply.gain x.pile near times}
            stats.page.made := Supply.gain w.stats.page.made near times}

/-! ## Recipes -/

/-- The room for a good that a building makes. A flow has always room. -/
def room (w : World) (b : Building) (k : Kind Nat) (good : Nat) : Option Nat :=
  let most := match w.limit.getD good none,w.ceiling.getD good none with | some a,some b => some (min a b) | some a,none => some a | none,x => x
  if carried g good then
    -- The ceiling counts the store. The pile has its own limit.
    if (w.ceiling.getD good none).any (· ≤ get w.stock good) then some 0 else some (k.pile-get b.pile good)
  else if (g.goods[good]?).any (·.flow) then none else most.map (·-get w.stock good)

/-- How many runs of a recipe the inputs, the ground and the room allow, or the reason for none. A recipe with several results stops when all of them are full. -/
def runs (w : World) (b : Building) (k : Kind Nat) (r : Recipe Nat) : Except Block Nat :=
  if percent r.rates w.phases = 0 then .error .season else
  let ground := afford (get (w.deposits.getD b.site #[])) r.digs 100000
  match Supply.runs (onHand g w b) (room g w b k) r.takes r.gives ground with
  | .error (.missing x) => .error (.missing x)
  | x => if ground = 0 then .error .ground else match x with
    | .ok n => .ok n
    | .error (.full x) => .error (.full x)
    | .error (.missing x) => .error (.missing x)

/-- The recipe for the next run: the one that the player chose, or the first one of the list that can run. -/
def nextRun (w : World) (b : Building) (k : Kind Nat) : Except Block (Recipe Nat × Nat) :=
  let known := k.recipes.zipIdx.filter fun (r,i) => r.needs.all (w.techs.getD · false) && b.recipe.all (· = i)
  match known.findSome? fun (r,_) => match runs g w b k r with | .ok n => some (r,n) | .error _ => none with
  | some x => .ok x
  | none => match known.head? with
    | none => .error .hands
    | some (r,_) => match runs g w b k r with | .error e => .error e | .ok n => .ok (r,n)
/-- The labor of one run in the present phases. -/
def Recipe.labor (r : Recipe Nat) (phases : Array Bool) : Nat := max 1 (r.minutes*100/max 1 (percent r.rates phases))

/-- Use the labor in the bank for as many runs as possible. -/
def turn (w : World) (i : Nat) : World := Id.run do
  let mut w := w
  let k := kindOf g (w.building i)
  for _ in [0:4] do
    let b := w.building i
    match nextRun g w b k with
    | .error _ => break
    | .ok (r,n) =>
      let labor := r.labor w.phases
      let n := min n (b.bank/labor)
      if n = 0 then break
      w := useAt g w i r.takes n
      w := giveAt g w i r.gives n
      w := {w with
        buildings := w.buildings.modify i fun b => {b with bank := b.bank-n*labor, did := true}
        deposits := if r.digs.isEmpty then w.deposits else w.deposits.modify b.site fun d => r.digs.foldl (fun d (x,m) => d.modify x (·-m*n)) d}
  return w

/-! ## Porters -/

/-- The best next load: a full pile first, or an input that a building misses. The answer names the building, the good, the amount, the direction and the minutes. -/
def trip? (w : World) (i : Nat) (load : Nat) : Option (Nat × Nat × Nat × Bool × Nat) := Id.run do
  let home := (w.building i).at_
  let stores := w.buildings.filter fun b => (kindOf g b).store && !b.gone && b.work = 0
  let mut best : Option (Nat × (Nat × Nat × Nat × Bool × Nat)) := none
  for h : j in [0:w.buildings.size] do
    let b := w.buildings[j]
    let k := kindOf g b
    if k.store || b.gone || b.work ≠ 0 || k.pile = 0 then continue
    let way := 2*g.rules.pace*(stores.foldl (init := none) fun (m : Option Nat) s => let d := g.rules.far s.at_ b.at_; some (min d (m.getD d))).getD (g.rules.far home b.at_)
    let inputs := (k.recipes.flatMap (·.takes) ++ k.serves.flatMap (·.uses)).map (·.1)
    for good in [0:g.goods.size] do
      if !carried g good then continue
      let have_ := get b.pile good
      let (score,n,out) := if inputs.contains good then ((k.pile-have_)*100/k.pile,min load (min (k.pile-have_) (get w.stock good)),false)
        else (have_*100/k.pile,min load (min have_ (((w.limit.getD good none).map (·-get w.stock good)).getD have_)),true)
      if 0 < n && best.all (·.1 < score) then best := some (score,(j,good,n,out,max 1 way))
  return best.map (·.2)

/-- Carry loads for the labor in the bank. -/
def haul (w : World) (i load : Nat) : World := Id.run do
  let mut w := w
  for _ in [0:200] do
    match trip? g w i load with
    | none => break
    | some (j,good,n,out,way) =>
      if (w.building i).bank < way then break
      w := {w with
        dirty := good :: w.dirty
        asked := (w.asked.setIfInBounds i none).setIfInBounds j none
        stock := w.stock.modify good fun x => if out then x+n else x-n
        buildings := (w.buildings.modify j fun b => {b with pile := b.pile.modify good fun x => if out then x-n else x+n}).modify i fun b => {b with bank := b.bank-way, did := true}}
  return w

/-! ## Work -/

def staffed (k : Kind Nat) : Bool := k.serves.any (0 < ·.labor)
/-- The minutes of labor that a building can use now. -/
def todo (w : World) (i : Nat) (b : Building) (k : Kind Nat) : Nat :=
  if b.gone then 0 else if 0 < b.work then b.work else if 0 < b.broken then b.broken else if !b.ready || k.slots = 0 then 0 else
  (if staffed k then k.slots*g.rules.span-b.staff else 0) +
  (if k.porters = 0 then 0 else match trip? g w i k.porters with | some t => max g.rules.span t.2.2.2.2-min b.bank (max g.rules.span t.2.2.2.2-1) | none => 0) +
  match nextRun g w b k with
  | .ok (r,n) => n*r.labor w.phases-b.bank
  | .error _ => 0

/-- Forget the answers of `todo` that a changed good can change. A building with porters asks again each time. -/
def refresh (w : World) : World :=
  if w.dirty.isEmpty then w else
  let kinds := w.dirty.flatMap fun x => (g.users.getD x #[]).toList
  {w with dirty := [], asked := if kinds.isEmpty then w.asked else w.asked.mapIdx fun i a => if a.isSome && kinds.contains (w.building i).kind then none else a}

/-- Put labor into a building. -/
def labor (w : World) (i minutes : Nat) : World :=
  let w := {w with asked := w.asked.setIfInBounds i none}
  let b := w.building i
  let k := kindOf g b
  let set (f : Building → Building) : World := {w with buildings := w.buildings.modify i f}
  if 0 < b.work then
    let w := set fun b => {b with work := b.work-minutes, did := true, since := w.time}
    if (w.building i).work = 0 then let w := w.note (.built k.name); {w with limit := limits g w, asked := w.asked.map fun _ => none} else w
  else if 0 < b.broken then set fun b => {b with broken := b.broken-minutes, did := true} else
  let staff := if staffed k then min minutes (k.slots*g.rules.span-b.staff) else 0
  let w := set fun b => {b with staff := b.staff+staff, bank := b.bank+(minutes-staff), did := true}
  let w := if k.porters = 0 then w else haul g w i k.porters
  turn g w i

/-- The speed of a person at a job in percent. -/
def speed (f : Folk) (job : Nat) : Nat :=
  let base := get f.skill job
  let base := if base = 0 then 0 else base+min 100 (get f.practice job*f.kin.learns/1000)
  f.ills.foldl (fun n (a,_) => n*((g.ails[a]?).map (·.work)).getD 100/100) base

def coins (w : World) : Nat := get w.stock g.coin
def lever (w : World) (l : Option Nat) (default_ : Nat) : Nat := match l with | some k => w.levers.getD k default_ | none => default_

/-- Pay `n` coins from the treasury as far as it has them. -/
def pay (w : World) (n : Nat) : World × Nat :=
  if n = 0 then (w,0) else
  let m := min n (coins g w)
  ({w.spend [(g.coin,m)] with short := w.short || m < n},m)

/-- The place where the ways of a person start. -/
def origin (w : World) (f : Folk) : Spot := if g.rules.daily then (f.home.map fun h => (w.building h).at_).getD f.at_ else f.at_
def wayTo (from_ to : Spot) : Nat := g.rules.far from_ to*g.rules.pace*(if g.rules.daily then 2 else 1)

/-- Work for the rest of the time. A group shares its people over several places. The answer has the person with the new place and purse. -/
def work (w : World) (f : Folk) (budget : Nat) : World × Folk := Id.run do
  let mut w := w
  let mut f := f
  let mut hands := f.count
  let mut left := budget
  let mut walked := 0
  for _ in [0:12] do
    if hands = 0 || left = 0 then break
    w := refresh g w
    let from_ := origin g w f
    let mut best : Option (Int × Nat × Nat × Nat × Nat) := none
    let mut rest : List Nat := []
    let buildings := w.buildings
    for h : i in [0:buildings.size] do
      let b := buildings[i]
      let k := kindOf g b
      let job := if 0 < b.work then 0 else if 0 < b.broken then 1 else g.jobs.getD b.kind 0
      let slots := if job < 2 then g.rules.crew else k.slots
      if b.gone || slots ≤ b.hands then continue
      let prio := (f.own.lookup job).getD (get w.prio job)
      let skill := speed g f job
      if prio = 0 || skill = 0 then continue
      let way := wayTo g from_ b.at_
      if left ≤ way && (g.rules.daily || hands < f.count) then continue
      let value : Int := prio*1000000+skill*20-way*20
      if best.any (value ≤ ·.1) then continue
      let need := match w.asked.getD i none with | some n => n | none => todo g w i b k
      if k.porters = 0 then w := {w with asked := w.asked.setIfInBounds i (some need)}
      if need ≠ 0 then best := some (value,i,job,way,need) else rest := i :: rest
    match best with
    | none =>
      w := {w with buildings := rest.foldl (fun l i => l.modify i ({· with sated := true})) w.buildings}
      break
    | some (_,i,job,way,need) =>
      let b := w.building i
      let k := kindOf g b
      let n := min hands ((if job < 2 then g.rules.crew else k.slots)-b.hands)
      w := {w with buildings := w.buildings.modify i fun b => {b with hands := b.hands+n}}
      if left ≤ way then
        w := w.clock 1 (left*n)
        f := {f with at_ := b.at_, debt := way-left}
        hands := hands-n
        walked := walked+n
        continue
      let skill := speed g f job
      let time := min (left-way) (max 1 ((need*100+n*skill-1)/(n*skill)))
      w := labor g w i (max 1 (time*skill*n/100))
      w := (w.clock 0 (time*n)).clock 1 (way*n)
      let wage := if 2 ≤ job then k.wage*time*n/max 1 g.rules.span else 0
      if 0 < wage then
        let tax (n : Nat) := n*lever w g.tax 0/100
        if k.outside then
          w := w.gain [(g.coin,tax wage)]
          f := {f with purse := f.purse+(wage-tax wage)/f.count}
        else
          let (v,m) := pay g w (wage-tax wage)
          w := v
          f := {f with purse := f.purse+m/f.count}
      f := {f with at_ := if g.rules.daily then f.at_ else b.at_, practice := if f.kin.learns = 0 then f.practice else add f.practice job time}
      -- The people of a small job have time for another one.
      if n = hands then
        if hands = f.count then left := left-way-time else hands := 0
      else hands := hands-n
  return (w.clock 4 (hands*left),f)

/-! ## Services -/

/-- A service that a person can use now. -/
structure Offer where
  score : Int
  place : Option Nat
  service : Service Nat
  way : Nat
  wait : Nat
  price : Nat
  deriving Repr, Inhabited

/-- The best service of those that `fits` accepts, or the number of the missing good, if possible of one that a building makes. Without a missing good the answer is the number of goods for no place, and one more for no free staff. With `must` the person takes a bad offer too. -/
def offer? (w : World) (f : Folk) (must : Bool) (fits : Service Nat → Bool) : Except Nat Offer := Id.run do
  let none_ := g.goods.size
  let mut best : Option Offer := none
  let mut why := none_
  let gain (s : Service Nat) : Int := s.fills.foldl (init := (0 : Int)) fun n (x,k) => match g.needs[x]? with
    | some need => if get f.falls x = 0 then n else n+(min k (need.most-get f.level x)*100/max 1 need.most : Nat)
    | none => n
  let likes (s : Service Nat) : Int := (s.tag.bind fun t => f.kin.likes.lookup t).getD 0
  let known (s : Service Nat) := s.needs.all (w.techs.getD · false)
  let better (a : Offer) (b : Option Offer) := (must || 0 ≤ a.score) && b.all (·.score < a.score)
  let made (x : Nat) : Bool := w.buildings.any fun b => !b.gone && (kindOf g b).recipes.any fun r => r.gives.any (·.1 = x)
  for s in g.anywhere do
    if !fits s || !known s then continue
    match lack? (get w.stock) s.uses with
    | some x => if best.isNone && (why = none_ || (made x && !made why)) then why := x
    | none =>
      let o : Offer := {score := gain s+likes s-(s.minutes*f.kin.haste/10 : Nat), place := none, service := s, way := 0, wait := 0, price := 0}
      if better o best then best := some o
  let from_ := origin g w f
  let prices := lever w g.prices 100
  for h : i in [0:w.buildings.size] do
    let b := w.buildings[i]
    let k := kindOf g b
    if k.serves.isEmpty || !b.ready then continue
    for s in k.serves do
      if !fits s || !known s || (s.home && f.home ≠ some i) then continue
      let d := g.rules.far from_ b.at_
      if s.reach.any (· < d) then continue
      let price := s.price*prices/100
      if f.purse < price then continue
      match lack? (onHand g w b) s.uses with
      | some x => if why = none_ then why := x
      | none =>
        if b.staff < s.labor then why := if why = none_ then none_+1 else why; continue
        let way := wayTo g from_ b.at_
        let o : Offer := {score := gain s+likes s-(price*f.kin.thrift : Nat)-((way+b.queue+s.minutes)*f.kin.haste/10 : Nat), place := some i, service := s, way, wait := b.queue, price}
        if better o best then best := some o
  return match best with | some o => .ok o | none => .error why

/-- Use a service. The goods and the staff can suffice for a part of a group. Then the needs of the group rise by this part. -/
def serve (w : World) (f : Folk) (o : Offer) : World × Folk :=
  let s := o.service
  let b := (o.place.map w.building).getD default
  let n := afford (match o.place with | some _ => onHand g w b | none => get w.stock) s.uses f.count
  let n := if s.labor = 0 || o.place.isNone then n else min n (b.staff/s.labor)
  let w := match o.place with | some i => useAt g w i s.uses n | none => w.spend s.uses n
  let w := if o.price = 0 then w else w.gain [(g.coin,o.price*n)]
  let queue := if s.seats = 0 then 0 else (n*s.minutes+s.seats-1)/s.seats
  let w := match o.place with
    | some i => {w with asked := w.asked.setIfInBounds i none, buildings := w.buildings.modify i fun b => {b with staff := b.staff-s.labor*n, queue := b.queue+queue, did := true}}
    | none => w
  let level := s.fills.foldl (init := f.level) fun l (x,k) => l.modify x fun v => min ((g.needs[x]?).map (·.most) |>.getD 0) (v+k*n/max 1 f.count)
  let w := ((w.clock 1 (o.way*f.count)).clock 2 (o.wait*f.count)).clock 3 (s.minutes*f.count)
  (w,{f with
    level, purse := f.purse-o.price*n/max 1 f.count, at_ := if g.rules.daily then f.at_ else (o.place.map fun _ => b.at_).getD f.at_
    ills := if s.cures.isEmpty || 2*n < f.count then f.ills else f.ills.filter fun (a,_) => !s.cures.contains a})

/-- Services without a place and without time, such as air, reach a person also during sleep, on a way or in a queue. -/
def breathe (w : World) (f : Folk) : World × Folk := Id.run do
  let mut w := w
  let mut f := f
  for s in g.anywhere do
    if s.minutes ≠ 0 || !s.fills.any (fun (n,_) => get f.falls n ≠ 0 && (g.needs[n]?).any (get f.level n < ·.seek)) || !s.needs.all (w.techs.getD · false) then continue
    if (lack? (get w.stock) s.uses).isNone then
      let (v,p) := serve g w f {score := 0, place := none, service := s, way := 0, wait := 0, price := 0}
      w := v
      f := p
  return (w,f)

/-- The tick of one person: illness and needs first, then work. -/
def live (w : World) (i : Nat) : World := Id.run do
  let some f := w.folk[i]? | return w
  let (w,f) := breathe g w f
  let span := g.rules.span
  if span ≤ f.debt then return {w.clock 1 (span*f.count) with folk := w.folk.set! i {f with debt := f.debt-span}}
  let mut w := w
  let mut f := f
  let mut left := span-f.debt
  f := {f with debt := 0}
  let mut skip : List Nat := []
  for _ in [0:2*g.needs.size+2] do
    if left = 0 then break
    -- Illness first, and then the need that is the lowest compared with its limit.
    let ill := !f.ills.isEmpty && !skip.contains g.needs.size
    let mut low : Option (Nat × Nat) := none
    for h : n in [0:g.needs.size] do
      let need := g.needs[n]
      let v := get f.level n
      if get f.falls n = 0 || need.seek ≤ v || skip.contains n then continue
      let part := v*1000/max 1 need.seek
      if low.all (part < ·.2) then low := some (n,part)
    let n := if ill then g.needs.size else (low.map (·.1)).getD (g.needs.size+1)
    if n = g.needs.size+1 then break
    let must := ill || (g.needs[n]?).any (0 < ·.harm)
    match offer? g w f must fun s => if ill then f.ills.any fun (a,_) => s.cures.contains a else s.fills.any (·.1 = n) with
    | .error why =>
      skip := n :: skip
      if !ill then w := {w with stats.page.missed := add w.stats.page.missed (n*(g.goods.size+2)+why) f.count}
    | .ok o =>
      let before := get f.level n
      let (v,p) := serve g w f o
      w := v
      f := p
      let time := o.way+o.wait+o.service.minutes
      if left < time then f := {f with debt := time-left}
      left := left-time
      -- A service that does not help is not tried again.
      if ill || get f.level n ≤ before then skip := n :: skip
  if 0 < left then
    -- The hours of work limit the time after the needs.
    let hours := span*lever w g.hours 100/100
    if f.kin.works && f.kin.breaks ≤ f.mood then
      let (v,p) := work g w f (min left hours)
      w := v
      f := p
    else w := w.clock 4 (left*f.count)
  return {w with folk := w.folk.set! i f}

/-! ## Calendar and events -/

/-- The phases of a tick: one phase of each calendar and all events that last. -/
def calendar (w : World) : Array Bool :=
  let l := g.cycles.filterMap fun c =>
    let long := (c.map (·.2)).sum
    if long = 0 then none else (c.foldl (init := (w.time%long,none)) fun (t,found) (p,n) => if found.isSome then (t,found) else if t < n then (t,some p) else (t-n,none)).2
  let l := l ++ w.running.map fun (e,_) => at? g.names.phases ((g.events[e]?).map (·.name) |>.getD "")
  l.foldl (fun a p => a.setIfInBounds p true) (Array.replicate g.names.phases.size false)

/-- A new person with the numbers of the needs and jobs. -/
def born (p : People Nat) (time : Nat) (at_ : Spot := (0,0)) (home : Option Nat := none) : Folk :=
  { kin := p, count := max 1 p.count, health := p.health, level := g.needs.map (·.start), purse := p.purse, at_, home, since := time
    falls := g.needs.mapIdx fun i n => n.falls*(p.needs.lookup i).getD 100/100
    skill := g.names.jobs.mapIdx fun i _ => (p.skills.lookup i).getD p.other, practice := Array.replicate g.names.jobs.size 0
    wounds := Array.replicate (g.needs.size+g.ails.size+g.events.size) 0 }

def enter (w : World) (p : People Nat) (home : Option Nat := none) : World :=
  let at_ := ((home.map fun h => (w.building h).at_).orElse fun _ => (w.buildings.find? (!·.gone)).map (·.at_)).getD (0,0)
  let w := w.note (.came p.name (max 1 p.count))
  {w with folk := w.folk.push (born g p w.time at_ home), stats.came := w.stats.came+max 1 p.count}

/-- The sum of a shield over all buildings that work and all people. -/
def shield (w : World) (s : Nat) : Nat :=
  (w.buildings.foldl (fun n b => if b.ready && ((kindOf g b).slots = 0 || b.did) then n+((kindOf g b).shields.lookup s).getD 0 else n) 0) + w.folk.foldl (fun n f => n+f.count*(f.kin.shields.lookup s).getD 0) 0

def harm (f : Folk) (cause n : Nat) : Folk := {f with health := f.health-n, wounds := add f.wounds cause n}

def act (w : World) (e : Nat) (share : Nat) (a : Act Nat) (dice : Lab.Dice) : World × Lab.Dice := Id.run do
  let part (n : Nat) := (n*share+99)/100
  match a with
  | .gain k n => return (w.gain [(k,n*share/100)],dice)
  | .lose k n => return (w.spend [(k,min (part n) (get w.stock k))],dice)
  | .cheer m t => return ({w with folk := w.folk.map fun f => {f with cheers := (m*(share : Int)/100,w.time+t) :: f.cheers}},dice)
  | .drain x n => return ({w with folk := w.folk.map fun f => {f with level := f.level.modify x (·-part n)}},dice)
  | .come p => return (enter g w p,dice)
  | .hurt n =>
    let mut w := w
    let mut d := dice
    let mut left := part n
    for _ in [0:left/40+1] do
      let bite := min 40 left
      let (i,d') := d.roll w.folk.size
      d := d'
      left := left-bite
      w := {w with folk := w.folk.modify i fun f => harm f (g.needs.size+g.ails.size+e) (if bite = 0 then 0 else max 1 (bite/max 1 f.count)), stats.danger := if bite = 0 then w.stats.danger else w.time}
    return (w,d)
  | .ill a n =>
    let mut w := w
    let mut d := dice
    for _ in [0:part n] do
      let (i,d') := d.roll w.folk.size
      d := d'
      w := {w with folk := w.folk.modify i fun f => if f.ills.any (·.1 = a) then f else {f with ills := (a,w.time+((g.ails[a]?).map (·.lasts)).getD 0) :: f.ills}}
    return (w,d)
  | .breaks n =>
    let mut w := w
    let mut d := dice
    for _ in [0:part n] do
      let l := (Array.range w.buildings.size).filter fun i => let b := w.building i; !b.gone && b.work = 0 && b.broken = 0 && 0 < (kindOf g b).mend
      let (i,d') := d.roll l.size
      d := d'
      if let some i := l[i]? then
        let k := kindOf g (w.building i)
        w := {w.note (.broke k.name) with buildings := w.buildings.modify i fun b => {b with broken := k.mend}}
    return (w,d)

/-- Start new events and let the due ones act. -/
def happen (w : World) (dice : Lab.Dice) : World × Lab.Dice := Id.run do
  let mut w := {w with running := w.running.filter (w.time < ·.2)}
  let mut d := dice
  for h : e in [0:g.events.size] do
    let x := g.events[e]
    let (last,times) := w.fired.getD e (0,0)
    if w.time < x.from_ || x.most.any (· ≤ times) || (0 < times && w.time+1 < last+x.gap+1) || w.coming.any (·.2.1 = e) then continue
    let odds := x.odds w
    if odds = 0 then continue
    let (k,d') := d.roll 1000
    d := d'
    if k < odds then
      w := {w with coming := w.coming ++ [(w.time+x.warn,e,x.power w)], fired := w.fired.set! e (w.time+1,times+1)}
      if 0 < x.warn then w := w.note (.warned x.name (w.time+x.warn))
  let (due,later) := w.coming.partition (·.1 ≤ w.time)
  w := {w with coming := later}
  for (_,e,power) in due do
    let some x := g.events[e]? | continue
    let share := match x.shield with
      | none => 100
      | some s => if power = 0 then 0 else (power-shield g w s)*100/power
    w := w.note (.event x.name share)
    if 0 < x.lasts then w := {w with running := w.running ++ [(e,w.time+x.lasts)]}
    if 0 < share then for a in x.acts do
      let (v,d') := act g w e share a d
      w := v
      d := d'
  return ({w with phases := calendar g w},d)

/-! ## Orders -/

/-- What the player can do. The numbers of sites, buildings and people are positions in the lists of the world. A priority goes from zero, which means never, to nine. -/
inductive Order where
  | build (kind : String) (site : Nat)
  | raze (building : Nat)
  | learn (tech : String)
  | prefer (job : String) (prio : Nat)
  | assign (person : Nat) (job : String) (prio : Nat)
  | pull (lever : String) (value : Nat)
  | ceiling (good : String) (most : Option Nat)
  | shut (building : Nat) (closed : Bool)
  | recipe (building : Nat) (recipe : Option Nat)
  | trade (deal : String) (times : Nat)
  | invite (arrival : String)
  | dismiss (person : Nat)
  | borrow (coins : Nat)
  | repay (coins : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Why the player cannot build this kind on this site now. -/
def refuses (w : World) (kind site : Nat) : Option String :=
  match g.kinds[kind]? with
  | none => some "unknown kind"
  | some k =>
    if g.sites.size ≤ site then some "unknown site"
    else if !((g.grounds.getD kind #[]).getD site false) then some "wrong ground"
    else if (w.taken.getD site none).map (fun b => (w.building b).kind) ≠ k.over then some "site"
    else if !k.needs.all (w.techs.getD · false) then some "technology"
    else if k.most.any (· ≤ w.buildings.countP fun b => b.kind = kind && !b.gone) then some "limit"
    else match lack? (get w.stock) k.cost with | some x => some (g.names.goods.getD x "good") | none => none

def removeAt (w : World) (i : Nat) : World :=
  let b := w.building i
  let w := {w with buildings := w.buildings.modify i ({· with gone := true}), taken := w.taken.set! b.site none, folk := w.folk.map fun (f : Folk) => if f.home = some i then {f with home := none} else f}
  {w with limit := limits g w}

def order (w : World) (o : Order) : World :=
  let no (reason : String) := w.note (.refused ((toString (repr o)).replace "Gamelib.Colony.Order." "") reason)
  match o with
  | .build name site =>
    let kind := at? g.names.kinds name
    match refuses g w kind site with
    | some r => no r
    | none =>
      let k := g.kinds.getD kind default
      let w := w.spend k.cost
      let i := w.buildings.size
      let b : Building := {kind, site, at_ := ((g.sites[site]?).map (·.at_)).getD (0,0), work := k.labor, pile := Array.replicate g.goods.size 0, since := w.time}
      -- An upgrade keeps the people of the old house.
      let old := w.taken.getD site none
      let w := match old with | some j => {w with buildings := w.buildings.modify j ({· with gone := true}), folk := w.folk.map fun (f : Folk) => if f.home = some j then {f with home := some i} else f} | none => w
      let w := {w with buildings := w.buildings.push b, taken := w.taken.set! site (some i)}
      if k.labor = 0 then {w.note (.built k.name) with limit := limits g w} else {w with limit := limits g w}
  | .raze i => if (w.buildings[i]?).any (!·.gone) then removeAt g w i else no "building"
  | .learn name => match g.techs[at? g.names.techs name]? with
    | none => no "unknown technology"
    | some t =>
      if w.knows name then no "known" else if !t.needs.all (w.techs.getD · false) then no "technology" else
      match lack? (get w.stock) t.cost with
      | some x => no (g.names.goods.getD x "good")
      | none => {(w.spend t.cost).note (.learned name) with techs := w.techs.set! (at? g.names.techs name) true}
  | .prefer job p => if g.names.jobs.contains job then {w with prio := w.prio.set! (at? g.names.jobs job) (min p 9)} else no "unknown job"
  | .assign i job p => if i < w.folk.size && g.names.jobs.contains job then let j := at? g.names.jobs job; {w with folk := w.folk.modify i fun f => {f with own := (j,min p 9) :: f.own.filter (·.1 ≠ j)}} else no "unknown job or person"
  | .pull name v => match g.rules.levers[at? g.names.levers name]? with
    | none => no "unknown lever"
    | some l => {w with levers := w.levers.set! (at? g.names.levers name) (max l.low (min l.high v))}
  | .ceiling good most => if g.names.goods.contains good then {w with ceiling := w.ceiling.set! (at? g.names.goods good) most} else no "unknown good"
  | .shut i closed => if (w.buildings[i]?).any (!·.gone) then {w with buildings := w.buildings.modify i ({· with closed})} else no "building"
  | .recipe i r => if (w.buildings[i]?).any (!·.gone) then {w with buildings := w.buildings.modify i ({· with recipe := r})} else no "building"
  | .trade name times => match g.deals.find? (·.name == name) with
    | none => no "unknown trade"
    | some r =>
      if !r.needs.all (w.techs.getD · false) || percent r.rates w.phases = 0 then no "not now" else
      let n := min (afford (get w.stock) r.takes times) (g.rules.trades-w.deals)
      if n = 0 then no "trade" else {(w.spend r.takes n).gain r.gives n with deals := w.deals+n}
  | .invite name => match g.arrivals.find? (·.name == name) with
    | none => no "unknown arrival"
    | some a => if !a.called then no "not on call" else match lack? (get w.stock) a.price with
      | some x => no (g.names.goods.getD x "good")
      | none => enter g (w.spend a.price) a.who
  | .dismiss i => match w.folk[i]? with
    | none => no "person"
    | some f => {w.note (.left f.kin.name "dismissed" f.count) with folk := w.folk.eraseIdxIfInBounds i}
  | .borrow n => if g.rules.credit < w.debt+n then no "credit" else {w.gain [(g.coin,n)] with debt := w.debt+n}
  | .repay n => let n := min n (min w.debt (coins g w)); {w.spend [(g.coin,n)] with debt := w.debt-n}

/-! ## The other parts of a tick -/

/-- Pay the upkeep, run the buildings without people and empty the queues. The kinds work in the order of their list, so write a power station before its users. -/
def run_ (w : World) (dice : Lab.Dice) : World × Lab.Dice := Id.run do
  let mut w := w
  let mut d := dice
  for kind in [0:g.kinds.size] do
    let k := g.kinds.getD kind default
    for i in [0:w.buildings.size] do
      let b := w.building i
      if b.kind ≠ kind || b.gone then continue
      w := {w with buildings := w.buildings.modify i fun b => {b with hands := 0, did := false, sated := false, off := none, queue := b.queue-g.rules.span}}
      if 0 < b.work || 0 < b.broken || b.closed then continue
      if 0 < k.wear then
        let (x,d') := d.roll 1000
        d := d'
        if x < k.wear then
          w := {w.note (.broke k.name) with buildings := w.buildings.modify i ({· with broken := k.mend})}
          continue
      match lack? (get w.stock) k.upkeep with
      | some x => w := {w with buildings := w.buildings.modify i ({· with off := some x}), short := w.short || x = g.coin}
      | none =>
        if !k.upkeep.isEmpty then w := w.spend k.upkeep
        if k.slots = 0 && !k.recipes.isEmpty then
          w := turn g {w with buildings := w.buildings.modify i fun b => {b with bank := b.bank+g.rules.span}} i
          -- A building that waits does not save its time.
          match nextRun g w (w.building i) k with
          | .ok _ => pure ()
          | .error _ => w := {w with buildings := w.buildings.modify i fun b => {b with bank := min b.bank g.rules.span}}
  return (w,d)

/-- Why this building did nothing in this tick. -/
def block (w : World) (b : Building) : Block :=
  let k := kindOf g b
  if b.did then .works else if 0 < b.broken then .broken else if b.closed then .closed else
  match b.off with
  | some x => .upkeep x
  | none =>
    if k.recipes.isEmpty then (if 0 < k.slots && !(staffed k && 0 < b.staff) then (if b.sated then .sated else .hands) else .works) else
    match nextRun g w b k with
    | .error e => e
    | .ok _ => if k.slots = 0 then .works else if b.sated then .sated else .hands

/-- Needs fall, and hunger, cold and ailments take health. -/
def suffer (w : World) (dice : Lab.Dice) : World × Lab.Dice := Id.run do
  let mut d := dice
  let mut w := w
  let rates := g.needs.map fun n => percent n.rates w.phases
  let ill := g.ails.mapIdx fun a _ => w.folk.countP fun f => f.ills.any (·.1 = a)
  let mut empty := w.stats.page.empty
  let mut danger := w.stats.danger
  let mut folk := w.folk
  for i in [0:folk.size] do
    let mut f := folk.getD i default
    let mut hurt := false
    for h : n in [0:g.needs.size] do
      let fall := get f.falls n*get rates n/100
      if get f.falls n = 0 then continue
      f := {f with level := f.level.modify n (·-fall)}
      if get f.level n = 0 then
        empty := add empty n f.count
        let need := g.needs[n]
        if 0 < need.harm then
          f := harm f n need.harm
          hurt := true
        if let some (a,odds) := need.sickens then
          let (x,d') := d.roll 1000
          d := d'
          if x < odds && !f.ills.any (·.1 = a) then f := {f with ills := (a,w.time+((g.ails[a]?).map (·.lasts)).getD 0) :: f.ills}
    for (a,_) in f.ills do
      let bad := ((g.ails[a]?).map (·.harm)).getD 0
      if 0 < bad then
        f := harm f (g.needs.size+a) bad
        hurt := true
    for h : a in [0:g.ails.size] do
      let spreads := g.ails[a].spreads*get ill a
      if spreads = 0 || f.ills.any (·.1 = a) then continue
      let (x,d') := d.roll 1000
      d := d'
      if x < spreads then f := {f with ills := (a,w.time+g.ails[a].lasts) :: f.ills}
    f := {f with ills := f.ills.filter (w.time < ·.2), cheers := f.cheers.filter (w.time < ·.2)}
    if hurt then danger := w.time else if f.ills.isEmpty && f.health < f.kin.health then
      -- All wounds heal by the same part.
      let (gap,rest) := (f.kin.health-f.health,f.kin.health-(f.health+g.rules.heal))
      f := {f with health := f.kin.health-rest, wounds := f.wounds.map (·*rest/gap)}
    folk := folk.set! i f
  w := {w with folk, stats.page.empty := empty, stats.danger := danger}
  return (w,d)

/-- The name of a cause: a need, an ailment or an event. -/
def causeName (k : Nat) : String :=
  let n := g.names
  if k < n.needs.size then n.needs.getD k "" else if k < n.needs.size+n.ails.size then n.ails.getD (k-n.needs.size) "" else n.events.getD (k-n.needs.size-n.ails.size) ""
def greatest (a : Array Nat) : Nat := (a.foldl (init := (0,0,0)) fun (i,best,v) x => if v < x then (i+1,i,x) else (i+1,best,v)).2.1

/-- The mood of a person from the needs, the levers, the neighborhood and the last events. -/
def moodOf (w : World) (charm : Array Int) (f : Folk) : Nat :=
  let needs := (Array.range g.needs.size).foldl (init := (0 : Int)) fun m n => match g.needs[n]? with
    | some x => if get f.falls n = 0 then m else m+(x.weight : Int)*(2*(get f.level n : Int)-x.most)/(max 1 x.most : Nat)
    | none => m
  let levers := (g.rules.levers.zipIdx.map fun (l,i) => l.mood (get w.levers i)).sum
  let home := match f.home with | some h => charm.getD h 0 | none => if f.kin.visitor then 0 else g.rules.rough
  (min 100 (max 0 (50+needs+levers+home+(f.cheers.map (·.1)).sum))).toNat

/-- The dead and the ones who go away leave. -/
def part (w : World) : World := Id.run do
  let mut w := w
  let charms := w.buildings.filter fun b => (kindOf g b).charm ≠ 0 && b.ready
  let charm := w.buildings.map fun b => charms.foldl (init := (0 : Int)) fun n c => let k := kindOf g c; if g.rules.far b.at_ c.at_ ≤ k.reach then n+k.charm else n
  let mut out := #[]
  let mut dead := 0
  let people := w.folk
  for f in people do
    let mut f := f
    if f.health = 0 then
      -- A quarter of a group dies, and the others get a quarter of their health.
      let n := max 1 (f.count/4)
      w := (w.note (.died f.kin.name (causeName g (greatest f.wounds)) n))
      w := {w with stats.deaths := w.stats.deaths+n, stats.danger := w.time}
      dead := dead+1
      if f.count ≤ n then continue
      f := {f with count := f.count-n, health := max 1 (f.kin.health/4)}
    let mood := moodOf g w charm f
    let bad := f.kin.leaves.any (mood < ·)
    f := {f with mood, sad := if bad then f.sad+1 else 0}
    let done := f.kin.stays.any (f.since+· ≤ w.time)
    if done || (bad && f.kin.patience ≤ f.sad) then
      let low := (Array.range g.needs.size).foldl (init := (0,1001)) fun best n =>
        let v := get f.level n*1000/max 1 ((g.needs[n]?).map (·.most) |>.getD 1)
        if get f.falls n ≠ 0 && v < best.2 then (n,v) else best
      let reason := if !bad then "end of the visit" else if low.2 < 500 then causeName g low.1 else if f.home.isNone && !f.kin.visitor then "no home" else "mood"
      let fame := (max 0 (min 1000 ((w.fame : Int)+((mood*10 : Nat)-(w.fame : Int))*f.count/20))).toNat
      w := w.note (.left f.kin.name reason f.count)
      w := {w with fame, stats.lost := w.stats.lost+(if bad then f.count else 0), stats.danger := if bad then w.time else w.stats.danger}
      continue
    out := out.push f
  if 0 < dead then out := out.map fun f => {f with cheers := (g.rules.grief,w.time+10) :: f.cheers}
  return {w with folk := out}

/-- Homes for people without one, and new people. -/
def settle (w : World) (dice : Lab.Dice) : World × Lab.Dice := Id.run do
  let mut w := w
  let mut d := dice
  let mut free := w.buildings.map fun b => if b.gone || b.work ≠ 0 then 0 else (kindOf g b).homes
  for f in w.folk do if let some h := f.home then free := free.modify h (·-f.count)
  let find (free : Array Nat) (n : Nat) (from_ : Spot) : Option Nat := ((Array.range free.size).foldl (init := (none : Option (Nat × Nat))) fun best i =>
    if get free i < n then best else let d := g.rules.far from_ (w.building i).at_; if best.any (·.2 ≤ d) then best else some (i,d)).map (·.1)
  for i in [0:w.folk.size] do
    let f := w.folk.getD i default
    if f.home.isNone && !f.kin.visitor then if let some h := find free f.count f.at_ then
      free := free.modify h (·-f.count)
      w := {w with folk := w.folk.modify i ({· with home := some h})}
  for a in g.arrivals do
    if a.called then continue
    let odds := a.odds w
    if odds = 0 then continue
    let (x,d') := d.roll 1000
    d := d'
    if odds ≤ x then continue
    for _ in [0:a.count w] do
      let n := max 1 a.who.count
      let home := if a.who.visitor then none else find free n (0,0)
      if home.isNone && !a.who.visitor && !a.free then break
      if let some h := home then free := free.modify h (·-n)
      w := enter g w a.who home
  return (w,d)

def closePage (w : World) : Page := {w.stats.page with stock := w.stock, heads := w.heads, mood := w.mood}
def blank_ (time : Nat) : Page :=
  let zero (n : Nat) := Array.replicate n 0
  let (goods,needs,kinds) := (g.goods.size,g.needs.size,g.kinds.size)
  {from_ := time, time := zero 5, made := zero goods, used := zero goods, blocks := zero (kinds*Block.size goods), empty := zero needs, missed := zero (needs*(goods+2))}

/-- The part of a stock that stays under its limit. -/
def clip (limit : Option Nat) (n : Nat) : Nat := match limit with | some m => min m n | none => n
/-- After a tick no stock is over its limit. -/
theorem clip_le {m n : Nat} : clip (some m) n ≤ m := Nat.min_le_left ..

/-- Interest, limits, decay, the counters and the end of the game. -/
def close (w : World) : World := Id.run do
  let mut w := w
  if 0 < w.debt then w := (pay g w ((w.debt*g.rules.interest+999)/1000)).1
  w := {w with arrears := if w.short then w.arrears+1 else 0, short := false, deals := 0}
  let kept := w.stock.mapIdx fun i n => let n := n-n*((g.goods[i]?).map (·.rots)).getD 0/1000; clip (w.limit.getD i none) n
  w := {w with
    stats.wasted := w.stats.wasted.mapIdx fun i n => n+(get w.stock i-get kept i)
    stock := kept
    deposits := w.deposits.mapIdx fun i d => match g.sites[i]? with
      | some s => if s.grows.isEmpty then d else s.grows.foldl (fun d (x,n) => let k := at? g.names.deposits x; d.modify k fun v => max v (min ((s.holds.lookup x).getD 0) (v+n))) d
      | none => d}
  let codes := w.buildings.toList.filterMap fun b => if b.gone || b.work ≠ 0 then none else some (b.kind*Block.size g.goods.size+(block g w b).code g.goods.size)
  w := {w with stats.page.blocks := codes.foldl (fun a k => add a k 1) w.stats.page.blocks, stats.most := max w.stats.most w.heads}
  w := g.rules.after w
  let time := w.time+1
  w := {w with time}
  let over := match g.rules.loses w with
    | some r => some (.error r)
    | none =>
      if g.rules.wins w then some (.ok ()) else if g.rules.coin != "" && g.rules.grace ≤ w.arrears then some (.error "bankrupt")
      else if !g.rules.people.isEmpty && w.folk.all (·.kin.visitor) then some (.error "nobody is left")
      else if g.rules.limit ≤ time then some (if g.rules.survive then .ok () else .error "out of time") else none
  w := {w with over}
  if time%max 1 g.rules.period = 0 || over.isSome then
    w := {w with stats.pages := w.stats.pages.push (closePage w), stats.page := blank_ g time}
  return w

/-- The orders of one tick. The numbers of people are those before the tick, so people leave after all other orders, the last number first. -/
def obey (w : World) (l : List Order) : World :=
  let (out,rest) := l.partition fun o => o matches .dismiss _
  let out := (out.filterMap fun | .dismiss i => some i | _ => none).eraseDups.mergeSort (fun i j => j ≤ i)
  (rest ++ out.map Order.dismiss).foldl (order g) w

/-- One tick with the orders of the player. -/
def tick (w : World) (orders : List Order) (dice : Lab.Dice) : World × Lab.Dice := Id.run do
  let (w,d) := happen g w dice
  let w := obey g w orders
  let (w,d) := run_ g w d
  let size := w.folk.size
  let w := {w with dirty := [], asked := Array.replicate w.buildings.size none}
  let w := (List.range size).foldl (fun w i => live g w ((i+w.time)%size)) w
  let (w,d) := suffer g w d
  let (w,d) := settle g (part g w) d
  return (close g w,d)

/-- The world before the first tick. The people get the first homes with room. -/
def start (g : Game) : World :=
  let c := g.rules
  let w : World := {
    names := g.names, stock := g.names.good c.stock |>.foldl (fun s (k,n) => add s k n) (Array.replicate g.goods.size 0), limit := g.goods.map (·.limit), ceiling := g.goods.map fun _ => none
    folk := (c.people.map fun p => born g (g.names.person p) 0).toArray, taken := g.sites.map fun _ => none
    deposits := g.sites.map fun s => g.names.deposits.map fun d => (s.holds.lookup d).getD 0, techs := g.techs.map fun _ => false, levers := (c.levers.map (·.start)).toArray
    prio := g.names.jobs.map fun _ => 3, phases := #[], fired := g.events.map fun _ => (0,0), stats := {period := c.period, page := blank_ g 0, wasted := Array.replicate g.goods.size 0}}
  let w := c.built.foldl (init := w) fun w (name,site) =>
    let kind := at? g.names.kinds name
    if g.kinds.size ≤ kind || g.sites.size ≤ site then w else
    {w with buildings := w.buildings.push {kind, site, at_ := ((g.sites[site]?).map (·.at_)).getD (0,0), pile := Array.replicate g.goods.size 0}, taken := w.taken.set! site (some w.buildings.size)}
  let place := ((w.buildings[0]?).map (·.at_)).getD (0,0)
  let w := {w with limit := limits g w, phases := calendar g w, folk := w.folk.map ({· with at_ := place})}
  let w := (settle {g with arrivals := #[]} w (.ofSeed 0)).1
  {w with stats.most := w.heads}

end Gamelib.Colony
