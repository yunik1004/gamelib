import Gamelib.World.Rules.PeopleBase

/-! Homes, guests, fame, patience, things that break, and goods that rot.

These are small rules for a village, a station, a ship with a crew or a server with accounts. Nobody builds here and nobody works: other rules make the homes and repair what is broken. The rules look
at the world from time to time, each `every` seconds, so a change inside of such a step stays unseen. -/

namespace Gamelib.World.Rules.People

/-- The home of somebody, if it still stands. -/
def homeOf? (w : World) (i : Id) : Option Id := (w.thing? i).bind fun t => (t.ties.find? fun (j,a,x) => a == "home" && 0 < x && (w.thing? j).isSome).map (·.1)

/-- The homes of a side that have room, with the number of people who can still live there. An empty side counts all homes. -/
def freeHomes (w : World) (side : String := "") : List (Id × Nat) :=
  let used := w.things.foldl (init := Array.replicate w.things.size 0) fun u t =>
    if t.gone then u else match t.ties.find? fun (_,a,x) => a == "home" && 0 < x with | some (j,_,_) => u.modify j (· + 1) | none => u
  w.things.zipIdx.toList.filterMap fun (t,j) => if t.gone || t.base "homes" ≤ 0 || side != "" && t.side != side then none else
    let n := (w.stat j "homes").floor.toUInt64.toNat - used.getD j 0
    if n == 0 then none else some (j,n)
/-- How many more people can live in the homes of a side. -/
def roomIn (w : World) (side : String := "") : Nat := (freeHomes w side).foldl (fun n (_,k) => n + k) 0

/-- A thing with the stat `homes` has room for so many people. Somebody of `who` without a home gets the nearest free one of the own side or of no side, as the tie `home`. If a home goes or has less
room than before, those who came last in the world lose it. Events: `housed` and `homeless`. -/
def homes (every : Float := 1) (who : Ask := Ask.stat "settler") : Rule Unit := .of "homes" fun w => if !due w every then #[] else Id.run do
  let mut out := #[]
  let mut free := w.things.mapIdx fun j t => if t.gone || t.base "homes" ≤ 0 then 0 else (w.stat j "homes").floor.toUInt64.toNat
  let mut seek : Array (Id × Thing) := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    let old := t.ties.filterMap fun (j,a,x) => if a == "home" && 0 < x then some j else none
    match old with
    | [] => if who w i then seek := seek.push (i,t)
    | j :: _ =>
      let stands := (w.thing? j).isSome
      if stands && (w.things.getD j default).base "homes" ≤ 0 then continue
      if stands && 0 < free.getD j 0 then free := free.modify j (· - 1)
      else
        out := out ++ #[setTie w i j "home" 0,.event {kind := "homeless",who := some i,whom := some j,at_ := t.at_}]
  for (i,t) in seek do
    let mut best : Option (Float × Id) := none
    for h : j in [0:w.things.size] do
      let u := w.things[j]
      if free.getD j 0 == 0 || u.side != "" && u.side != t.side then continue
      let d := (u.at_ - t.at_).length
      if best.all (d < ·.1) then best := some (d,j)
    if let some (_,j) := best then
      free := free.modify j (· - 1)
      out := out ++ #[setTie w i j "home" 1,.event {kind := "housed",who := some i,whom := some j,at_ := t.at_}]
  return out

/-- New people of a kind. `daily` is the mean number in a day by themselves. The order `summon` with the name brings one for the `price`, which `target` pays if the one who orders decides for it.
With `home` somebody comes only while the homes of `side` have room, and gets a place there at once. A guest `stays` so many seconds, and zero means for good. `next` makes the thing, and its number
is how many come before it in
this step. -/
structure Arrival where
  name : String
  daily : World → Float := fun _ => 0
  needs : World → Bool := fun _ => true
  side : String := ""
  home : Bool := false
  price : Option Bill := none
  stays : Float := 0
  next : World → Nat → Thing

/-- The meter `visit` of a guest holds the seconds that are left. At its end the guest leaves the world. Events: `summoned` and `departed`. -/
def arrivals (day every : Float) (l : List Arrival) : Rule Unit := .of "arrivals" fun w => Id.run do
  let now := due w every
  let calls := w.orders.filter (·.verb == "summon")
  if !now && calls.isEmpty then return #[]
  let mut out := #[]
  let mut dice := w.dice "arrivals"
  let mut came := 0
  let mut room : List (String × List Id) := []
  for a in l do
    if a.home && !room.any (·.1 == a.side) then room := (a.side,(freeHomes w a.side).flatMap fun (j,n) => List.replicate n j) :: room
    let make (n : Nat) (room : List (String × List Id)) : Change :=
      let t := a.next w n
      let t := match if a.home then (room.find? (·.1 == a.side)).bind (·.2.head?) else none with | some j => {t with ties := (j,"home",1) :: t.ties} | none => t
      .spawn (if 0 < a.stays then {t with meters := ("visit",⟨a.stays,a.stays,0⟩) :: t.meters} else t)
    let open_ (room : List (String × List Id)) : Bool := a.needs w && (!a.home || room.any fun (s,l) => s == a.side && !l.isEmpty)
    let fill (room : List (String × List Id)) := if a.home then room.map fun (s,l) => if s == a.side then (s,l.drop 1) else (s,l) else room
    for o in calls do
      if o.what != a.name then continue
      let payer := o.target.getD o.who
      let some bill := a.price | out := out.push (.event {kind := "unable",who := some o.who,whom := some payer,what := a.name}); continue
      if open_ room && decides w o.who payer && (w.thing? payer).any (holds · bill) then
        out := out.push (.pay (gifts (some payer) none bill) #[make came room,.event {kind := "summoned",who := some payer,what := a.name}])
        room := fill room
        came := came + 1
      else out := out.push (.event {kind := "unable",who := some o.who,whom := some payer,what := a.name})
    if !now then continue
    let (n,d) := whole dice (a.daily w*every/day)
    dice := d
    for _ in [0:n] do
      if open_ room then
        out := out.push (make came room)
        room := fill room
        came := came + 1
  if now then
    for h : i in [0:w.things.size] do
      let t := w.things[i]
      if t.gone then continue
      if let some m := t.meter? "visit" then
        out := if m.value ≤ every then out ++ #[.event {kind := "departed",who := some i,at_ := t.at_,what := "visit",amount := t.level "mood"},.remove i] else out.push (.fill i "visit" (-every))
  return out

/-- The one who stands for a side can have the meter `fame`. Each event of `kinds` about somebody of this side with the meter `mood` moves the fame by the part `gain` toward this mood. -/
def fames (gain : Float := 0.05) (kinds : List String := ["departed","quit"]) : Rule Unit := .of "fames" fun w => w.events.filterMap fun e => if !kinds.contains e.kind then none else do
  let t ← e.who.bind (w.things[·]?)
  let m ← t.meter? "mood"
  guard (t.side != "")
  let h ← w.head? t.side
  let f ← (w.thing? h).bind (·.meter? "fame")
  return .fill h "fame" ((m.value - f.value)*gain)

/-- Something that must go on for `seconds` without a break before `does` follows: a bad mood before somebody leaves, a throne that somebody holds, or a nation at the goal of the game. With `slow`
a break lets the time fall again as fast as it rose. Without it the time begins anew. -/
structure Endure where
  name : String
  who : Ask := Ask.any
  holds : Ask
  seconds : Float
  slow : Bool := false
  does : World → Id → List Change := fun _ _ => []

/-- The meter `since:NAME` holds the seconds, so others can see how near the end is. The event `endured` and `does` come once in each unbroken time. -/
def endures (name : String) (every : Float) (l : List Endure) : Rule Unit := .of s!"endures {name}" fun w => if !due w every then #[] else Id.run do
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    for e in l do
      if !e.who w i then continue
      let key := s!"since:{e.name}"
      let old := t.meter? key
      let x := (old.map (·.value)).getD 0
      if e.holds w i then
        if e.seconds ≤ x then continue
        let next := if e.seconds ≤ x + every + 1e-6 then e.seconds else x + every
        out := out.push (if old.isNone then .meter i key (some ⟨next,e.seconds,0⟩) else .fill i key (next - x))
        if e.seconds ≤ next then out := out.push (.event {kind := "endured",who := some i,at_ := t.at_,what := e.name}) ++ (e.does w i).toArray
      else if 0 < x then out := out.push (if e.slow then .fill i key (-every) else .meter i key none)
  return out

/-- At `seconds` the game ends, and the one of `who` with the highest `score` wins. Equal scores win together. The event `won` names the winner. -/
def deadline (seconds : Float) (who : Ask) (score : World → Id → Float) : Rule Unit := .of "deadline" fun w => if w.time < seconds || seconds + w.tick ≤ w.time then #[] else
  let all := w.things.zipIdx.filterMap fun (t,i) => if !t.gone && who w i then some (i,score w i) else none
  let top := all.foldl (fun m (_,x) => max m x) (-1e300)
  all.filterMap fun (i,x) => if x == top then some (.event {kind := "won",who := some i,what := "score",amount := x}) else none

/-- A thing with the stat `breaks` breaks with this chance in a day. It then has the stat `broken`, and the stats of `off` are zero, so a broken oven is no oven. To repair it, let a task take place
at `broken` and end with `Change.stat j "broken" none`. The event is `wore`. -/
def wears (day every : Float) (off : List String) : Rule Unit := .of "wears" fun w => Id.run do
  let now := due w every
  let mut out := #[]
  let mut dice := w.dice "wears"
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    if 0 < t.base "broken" then for s in off do out := out.push (.mark {who := i,stat := s,times := 0})
    else if now && 0 < t.base "breaks" then
      let (yes,d) := odds dice (1 - (1 - min 1 (w.stat i "breaks")).pow (every/day))
      dice := d
      if yes then out := out ++ #[.stat i "broken" (some 1),.event {kind := "wore",who := some i,at_ := t.at_,what := t.name}]
  return out

/-- A good that loses the part `part` of each heap in a day and becomes `into`. The stat `rot` of the holder multiplies it, for example 0.2 for a cellar. -/
structure Rot where
  good : String
  part : Float
  into : Option String := none

/-- Small heaps lose whole units by chance, and the mean is right. The stat `cap:GOOD` of a holder is the most that it can keep. The rest is lost. The event `waste` names the good and the number. -/
def rots (day every : Float) (l : List Rot) : Rule Unit := .of "rots" fun w => if !due w every then #[] else Id.run do
  let mut out := #[]
  let mut dice := w.dice "rots"
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.goods.isEmpty then continue
    for (g,n) in t.goods do
      let rot := l.find? (·.good == g)
      let (k,d) := match rot with
        | some r => whole dice (n.real*(1 - (1 - min 1 (max 0 (r.part*w.stat i "rot" 1))).pow (every/day)))
        | none => (0,dice)
      dice := d
      let k := min n k
      let cap := s!"cap:{g}"
      let over := if t.stats.any (·.1 == cap) then (n - k) - (w.stat i cap).floor.toUInt64.toNat else 0
      if k + over == 0 then continue
      out := out ++ #[.deal (⟨some i,none,g,k + over⟩ :: match rot.bind (·.into) with | some x => if k == 0 then [] else [⟨none,some i,x,k⟩] | none => []),
        .event {kind := "waste",who := some i,at_ := t.at_,what := g,amount := (k + over).real}]
  return out

end Gamelib.World.Rules.People
