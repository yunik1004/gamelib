import Gamelib.World.Rules.TurnsText

/-! Turns inside a world that runs on. A turn scene is a thing without a body. Its ties `seat` name who takes part, with the number of the seat as the amount. A thing can also hold the tie
itself, so a called beast can join. Anybody can take a seat: a person, a ship, a guild or a player who only holds cards. A seat whose health is empty, or whose fact `zone` is not `field`, waits
outside.

The rule does not do the acts. It only says who may act, by marks: `act` is 0 for everybody who waits, `asked` is 1 for everybody who shall choose now, and with the stat `hold` the waiting bodies
stand still. So each rule that obeys `act` and `pace` works in turns without a word about turns. The newest scene of a thing counts, and the older one waits, for example while others answer a
card.

The fact `turns` of the scene lists its phases, such as `around bid;each play`. Each phase has a mode and a name:
* `each`: one seat after the other. The stat `fast` above 0 sorts them by `initiative`, and `rotate` lets each round begin with the next seat.
* `around`: around the table until everybody has passed. Who passes is out of this phase.
* `answer`: until all seats pass one after the other. Then the event `settled` comes. The event `asks` tells whose answer it is, and not `turn`. The scene goes away if nothing waits in a chain.
* `sides`: all seats of one side together, and then the next side.
* `clock`: the seat with the least meter `wait` comes next. A turn costs 100 divided by `initiative`, and a slow act can add to `wait`.
* `live`: everybody acts as soon as the own meter `wait` is empty. It falls by 1 in each second, and the world goes on.
* `together`: all choose in secret. Then the orders happen by the facts `first` and `last`, which list verbs, and by `initiative`. With a stat `beat` of 0 they happen at once.

A turn ends with the order `pass`, or when the meter `acts` is empty. The stat `acts` fills it at the start of each turn, and the stat `each:NAME` does the same for the meter NAME, for example
for steps or mana. Without `acts`, one act ends the turn: an event of a kind in the fact `by`, which is `used,swing,arrived` if it is missing. The stats `beat` and `limit` are the least and the
greatest seconds of a turn. Stats of a seat: `skip` is the chance to lose a turn. The stat `still` of the scene stops all other bodies within so many meters. `ends` above 0 ends the scene when no
two seats are enemies, and `rounds` is the last round. Things with a drive go on.

The event `again` gives a seat one more turn after this one, for example after a hit at a weak place. In the mode `live` its wait is
over at once, and in `together` it gives one more secret order at the end of the phase. With the stat `pool` above 0 the scene itself holds
the meter `acts`: one for each seat that begins, and `more`. Then a side shares its acts in the mode `sides`. Let each skill pay from this meter and give a part back for a good hit. -/

namespace Gamelib.World.Rules.Turns
open Text
open Lab (Dice)

/-- A turn scene. `seats` lists the things in their order. -/
def scene (turns : String) (seats : List Id) (stats : List (String × Float) := []) (facts : List (String × String) := []) (name : String := "scene") : Thing :=
  {name,kind := "scene",stats := stats ++ [("hold",1)],facts := ("turns",turns) :: facts,ties := seats.zipIdx.map fun (i,k) => (i,"seat",k.real + 1)}

/-- An order that waits for the end of the secret choice. -/
structure Sealed where
  scene : Id
  order : Order
  deriving Repr, Inhabited

/-- The fields of a scene that the rule reads and writes. -/
private structure Table where
  now : List Id
  queue : List Id
  passed : List Id
  stage : String
  phase : Nat
  round : Nat
  clock : Float
  calm : Float
  /-- Seats that get one more turn, in the modes `live` and `together`. -/
  extra : List Id

private def busy (w : World) (i : Id) (t : Thing) : Bool := 0 < w.stat i "busy" || (t.fact? "casting").any (· != "") || (t.fact? "way").any (· != "")
private def pace100 (w : World) (i : Id) : Float := 100/max 0.01 (w.stat i "initiative" 100)
private def sorted (l : List Id) (key : Id → Float) (d : Dice) : List Id × Dice := Id.run do
  let mut d := d
  let mut rows : Array (Id × Float × Nat) := #[]
  for i in l do
    let (k,e) := d.roll 1000000
    d := e
    rows := rows.push (i,key i,k)
  return (((rows.qsort fun a b => a.2.1 < b.2.1 || a.2.1 == b.2.1 && a.2.2 < b.2.2).map (·.1)).toList,d)
/-- The list from the first entry that `p` accepts on, and then the entries before it. -/
private def turned (l : List Id) (n : Nat) : List Id := l.drop (n % max 1 l.length) ++ l.take (n % max 1 l.length)

/-- The meters that are new in each turn: `acts` from the stat `acts`, and NAME from each stat `each:NAME`. -/
private def refill (w : World) (i : Id) : Array Change :=
  let n := w.stat i "acts"
  (if 0 < n then #[Change.meter i "acts" (some ⟨n,max n 99,0⟩)] else #[]) ++ (((w.thing? i).map (·.stats)).getD []).toArray.filterMap fun (k,_) =>
    if k.startsWith "each:" then let v := w.stat i k; some (.meter i (k.drop 5).toString (some ⟨v,max v 99,0⟩)) else none

private def step_ (w : World) (s : Id) (x : Thing) (kept : Array Sealed) (dice : Dice) : Array Change × Array Sealed × Dice := Id.run do
  let phases := ((x.fact? "turns").getD "each").splitOn ";"
  -- The scene of answers waits for the next use.
  let ending : Array Change := if x.fact? "turns" == some "answer" then retire w s else #[.remove s]
  let mut out : Array Change := #[]
  let mut kept := kept
  let mut dice := dice
  let fact (k : String) : String := (x.fact? k).getD ""
  let first := (x.fact? "now").all (· == "new")
  let mut t : Table := ⟨ids (fact "now"),ids (fact "queue"),ids (fact "passed"),fact "stage",(x.level "phase").toUInt64.toNat,(x.level "round").toUInt64.toNat,x.level "clock" + w.tick,
      if w.events.any fun e => e.kind == "do" || e.kind == "lineup" then 0 else min 9 (x.level "calm" + 1),ids (fact "extra")⟩
  let old := (t.phase,t.round)
  let seats := ((seatsOf w s).filter fun i => (w.thing? i).any inPlay).toList
  let mine := seats.filter fun i => sceneOf w i == some s
  -- While a seat chooses in a newer scene, or anybody here answers something, this scene waits.
  let held := seats.any fun i => !mine.contains i && (t.now.contains i || ((sceneOf w i).bind w.thing?).any fun x => x.fact? "turns" == some "answer" || x.fact? "turns" == some "choice")
  let modeOf (k : Nat) : String := ((((phases.getD k "each").trimAscii.toString).splitOn " ").headD "each")
  let here (l : List Id) : List Id := l.filter seats.contains
  let ticks (n : Nat) : Bool := n.real*w.tick - 1e-9 ≤ t.clock
  if 0 < x.base "ends" && (first || w.events.any fun e => e.kind == "empty" || e.kind == "gone" || e.kind == "moved" || e.kind == "turned") then
    if !seats.any fun i => seats.any fun j => i < j && (w.hostile i j || w.hostile j i) then
      let side := (((seats.head?).bind w.thing?).map (·.side)).getD ""
      return (#[.event {kind := "over",who := some s,what := side}] ++ ending,kept.filter (·.scene != s),dice)
  if seats.isEmpty then return (#[.event {kind := "over",who := some s}] ++ ending,kept.filter (·.scene != s),dice)
  for e in w.events do
    if let some i := e.who then
      if e.kind == "hurry" && t.queue.contains i then t := {t with queue := i :: t.queue.filter (· != i)}
      if e.kind == "again" && mine.contains i then
        t := if modeOf t.phase == "live" || modeOf t.phase == "together" then {t with extra := t.extra ++ [i]} else {t with queue := i :: t.queue}
      -- A new link asks everybody again.
      if e.kind == "linked" && modeOf t.phase == "answer" then t := {t with passed := []}
      if e.kind == "delay" && t.queue.contains i then t := {t with queue := t.queue.filter (· != i) ++ [i]}
  let orders := w.orders.filter fun o => t.now.contains o.who && mine.contains o.who
  let pool := 0 < x.base "pool"
  let asksAll (i : Id) : Bool := pool || (w.thing? i).any fun u => 0 < w.stat i "acts" || (u.meter? "acts").isSome
  let ends := (((x.fact? "by").getD "used,swing,arrived").splitOn ",")
  -- A seat that did its one act, or that passed, is done.
  let passes := (orders.filter (·.verb == "pass")).map (·.who)
  let acted := (w.events.filterMap fun e => if ends.contains e.kind then e.who else none) ++ if t.stage == "done" then t.now.toArray else #[]
  -- The effect of an act and the reactions to it work first, so the next turn waits for two ticks.
  let works := t.calm < 2 || !(queued w).isEmpty
  if t.stage == "play" || t.stage == "" then
    t := {t with passed := (t.passed ++ (passes.toList ++ (acted.toList.filter fun i => t.now.contains i && !asksAll i && modeOf t.phase != "answer" && modeOf t.phase != "around"))).eraseDups}
  let done (t : Table) (i : Id) : Bool := !seats.contains i || (w.thing? i).all fun u => !busy w i u && (t.passed.contains i || asksAll i && (if pool then x else u).level "acts" ≤ 0 && ticks 3 ||
      ticks 3 &&
      w.stat i "act" 1 ≤ 0)
  let limit := x.base "limit"
  let late := 0 < limit && limit ≤ t.clock
  let ripe := x.base "beat" ≤ t.clock + 1e-9 && !works
  let mode := modeOf t.phase
  -- To answer is no turn: nothing counts, and no meter fills.
  let asks := mode == "answer"
  if mode == "live" then
    for i in mine do
      let some u := w.thing? i | continue
      if (u.meter? "wait").isNone then
        out := out.push (.meter i "wait" (some ⟨pace100 w i,1e6,0⟩))
        continue
      let wait := u.level "wait"
      if 0 < wait && t.extra.contains i then
        t := {t with extra := t.extra.erase i}
        out := out ++ #[.fill i "wait" (-wait),.event {kind := "turn",who := some i,whom := some s}] ++ refill w i
      else if 0 < wait then
        out := out.push (.fill i "wait" (-w.tick*w.pace i))
        if wait ≤ w.tick*w.pace i then
          out := out.push (.event {kind := "turn",who := some i,whom := some s})
          out := out ++ refill w i
        else out := out.push (.mark {who := i,stat := "act",times := 0})
      else if t.passed.contains i || passes.contains i || (acted.contains i && !asksAll i) || asksAll i && u.level "acts" ≤ 0 && !busy w i u then
        out := out ++ #[.fill i "wait" (pace100 w i),.event {kind := "turned",who := some i,whom := some s},.mark {who := i,stat := "act",times := 0}]
      else out := out.push (.mark {who := i,stat := "asked",plus := 1})
    let extra := idText t.extra
    if (x.fact? "extra").getD "" != extra then out := out.push (.learn s "extra" extra)
    return (if first then out ++ #[.learn s "now" "",.meter s "round" (some ⟨1,1e9,0⟩)] else out,kept,dice)
  let mut begin_ : List Id := []
  let mut next := false
  let mut fresh := first
  if held then t := {t with clock := t.clock - w.tick}
  else if t.stage == "settled" then
    if ticks 4 && !works then
      if !w.things.any fun u => !u.gone && u.kind == "link" && !isSpent u then return (ending,kept,dice)
      t := {t with stage := "play",passed := [],queue := seats.drop 1}
      begin_ := seats.take 1
  else if t.stage == "plan" then
    for o in w.orders do
      if t.now.contains o.who && !t.queue.contains o.who then
        t := {t with queue := t.queue ++ [o.who]}
        if o.verb != "pass" then kept := kept.push ⟨s,o⟩
    if late || (here t.now).all t.queue.contains then
      let list (k : String) : List String := (fact k).splitOn ","
      let verb (i : Id) : String := ((kept.find? fun k => k.scene == s && k.order.who == i).map (·.order.verb)).getD ""
      let key (i : Id) : Float := (if (list "first").contains (verb i) && verb i != "" then -1e6 else if (list "last").contains (verb i) && verb i != "" then 1e6 else 0) - w.stat i "initiative" 100
      let (l,d) := sorted (here t.queue) key dice
      dice := d
      t := {t with stage := "play",passed := []}
      if x.base "beat" ≤ 0 then
        t := {t with queue := []}
        begin_ := l
      else
        t := {t with queue := l.drop 1}
        begin_ := l.take 1
      if l.isEmpty then next := true
  else if !first then
    let round_ := mode == "around" || mode == "answer"
    let moved := t.now.filter fun i => passes.contains i || acted.contains i || !seats.contains i
    let stuck := t.now.all fun i => (w.thing? i).any fun u => !busy w i u && ticks 3 && w.stat i "act" 1 ≤ 0
    if round_ && works && !moved.isEmpty then t := {t with stage := "done"}
    else if round_ && (!moved.isEmpty && ripe || late || stuck) then
      if t.stage == "done" then t := {t with stage := ""}
      -- One act or one pass, and then the next seat.
      let quit := t.now.filter fun i => !acted.contains i
      t := {t with passed := if quit.isEmpty then (if mode == "answer" then [] else t.passed) else (t.passed ++ quit).eraseDups}
      if !asks then out := out ++ (t.now.toArray.map fun i => .event {kind := "turned",who := some i,whom := some s})
      let after := match t.now with | i :: _ => (turned seats ((seats.idxOf? i).getD 0 + 1)) | [] => seats
      let extra := here t.queue
      if !extra.isEmpty then t := {t with queue := extra.drop 1}
      match extra.head?.orElse fun _ => after.find? fun i => !t.passed.contains i with
      | some i => begin_ := [i]
      | none =>
        if mode == "answer" then
          out := out.push (.event {kind := "settled",who := some s})
          t := {t with stage := "settled",now := [],clock := 0}
        else next := true
    else if !round_ && (ripe || t.now.isEmpty && !works) && (late || t.now.all (done t) || t.stage == "play" && ticks 3 && t.now.all fun i => (w.thing? i).all fun u => !busy w i u) then
      out := out ++ (t.now.toArray.map fun i => .event {kind := "turned",who := some i,whom := some s})
      match here t.queue with
      | i :: l =>
        t := {t with queue := l,passed := []}
        begin_ := if mode == "sides" && !t.now.contains i then mine.filter fun j => (w.thing? j).map (·.side) == (w.thing? i).map (·.side) else [i]
      | [] => if mode == "clock" then fresh := true else next := true
  let more := if mode == "together" then here t.extra else []
  if next && !more.isEmpty then t := {t with stage := "plan",now := more.eraseDups,queue := [],passed := [],extra := [],clock := 0}
  else if next then
    fresh := true
    t := {t with phase := t.phase + 1,passed := []}
    if phases.length ≤ t.phase then t := {t with phase := 0,round := t.round + 1}
  if first then t := {t with round := 1,phase := 0}
  if fresh then
    if (first || (t.phase,t.round) != old) && t.phase == 0 then
      if 0 < x.base "rounds" && x.base "rounds" < t.round.real then return (out ++ #[.event {kind := "over",who := some s}] ++ ending,kept,dice)
      if !asks then out := out.push (.event {kind := "round",who := some s,amount := t.round.real})
    let word := phases.getD t.phase "each"
    if !asks && (first || (t.phase,t.round) != old) then out := out.push <| .event {
      kind := "phase",who := some s,what := (((word.trimAscii.toString).splitOn " ").getD 1 (modeOf t.phase)),amount := t.round.real}
    t := {t with stage := "",passed := [],queue := []}
    let order := if 0 < x.base "rotate" then turned seats (t.round - 1) else seats
    let (order,d) := if 0 < x.base "fast" then sorted order (fun i => -w.stat i "initiative" 100) dice else (order,dice)
    dice := d
    match modeOf t.phase with
    | "together" => t := {t with stage := "plan",now := seats,clock := 0}
    | "sides" =>
      let side (i : Id) : String := ((w.thing? i).map (·.side)).getD ""
      let heads := (order.map side).eraseDups.filterMap fun a => order.find? fun i => side i == a
      t := {t with queue := heads.drop 1}
      begin_ := order.filter fun i => some (side i) == (heads.head?).map side
    | "clock" =>
      let wait (i : Id) : Float := ((w.thing? i).bind (·.meter? "wait")).elim (pace100 w i) fun m => m.value + if t.now.contains i then pace100 w i else 0
      let (l,d) := sorted seats wait dice
      dice := d
      let least := (l.head?.map wait).getD 0
      for i in seats do out := out.push (.meter i "wait" (some ⟨wait i - least,1e6,0⟩))
      begin_ := l.take 1
    | "around" | "answer" => begin_ := order.take 1
    | _ =>
      t := {t with queue := order.drop 1}
      begin_ := order.take 1
  if !begin_.isEmpty then
    if pool then out := out.push (.meter s "acts" (some ⟨begin_.length.real + x.base "more",999,0⟩))
    let mut now := []
    for i in begin_ do
      if asks then
        out := out.push (.event {kind := "asks",who := some i,whom := some s})
        now := now ++ [i]
        continue
      out := out.push (.event {kind := "turn",who := some i,whom := some s})
      let (r,d) := part dice
      dice := d
      if r < w.stat i "skip" then out := out ++ #[.event {kind := "skipped",who := some i,whom := some s},.event {kind := "turned",who := some i,whom := some s}]
      else
        now := now ++ [i]
        out := out ++ refill w i
      for k in kept do if k.scene == s && k.order.who == i && now.contains i then out := out.push (.order k.order)
      kept := kept.filter fun k => k.scene != s || k.order.who != i
    t := {t with now,clock := 0}
    if (modeOf t.phase == "around" || modeOf t.phase == "answer") && now.isEmpty then t := {t with passed := (t.passed ++ begin_).eraseDups}
  -- Say it to everybody.
  let can (i : Id) : Bool := if t.stage == "plan" || t.stage == "done" then false else t.now.contains i && !t.passed.contains i
  let hold := 0 < x.base "hold"
  for i in mine do
    let some u := w.thing? i | continue
    if t.stage == "plan" then
      out := out.push (.mark {who := i,stat := "act",times := 0})
      if t.now.contains i && !t.queue.contains i then out := out.push (.mark {who := i,stat := "asked",plus := 1})
    else if can i then
      if !busy w i u && (t.stage != "play" || modeOf t.phase == "answer") then out := out.push (.mark {who := i,stat := "asked",plus := 1})
    else out := out.push (.mark {who := i,stat := "act",times := 0})
    if hold && !can i && !u.parts.isEmpty then out := out.push (.mark {who := i,stat := "pace",times := 0})
  let still := x.base "still"
  if 0 < still then
    for (u,i) in w.things.zipIdx do
      if !u.gone && 0 < u.mass && u.on.isNone && (u.at_ - x.at_).length ≤ still && !seats.contains i then out := out.push (.mark {who := i,stat := "pace",times := 0})
  let say (k v : String) : Array Change := if x.fact? k == some v then #[] else #[.learn s k v]
  let set_ (k : String) (v : Nat) : Array Change := if (x.meter? k).any (·.value == v.real) then #[] else #[.meter s k (some ⟨v.real,1e9,0⟩)]
  out := out ++ say "now" (idText t.now) ++ say "queue" (idText t.queue) ++ say "passed" (idText t.passed) ++
    (if t.extra.isEmpty && (x.fact? "extra").isNone then #[] else say "extra" (idText t.extra)) ++ say "stage" t.stage ++ set_ "round" t.round ++ set_ "phase" t.phase
  return (out.push (.meter s "clock" (some ⟨t.clock,1e9,0⟩)) |>.push (.meter s "calm" (some ⟨t.calm,9,0⟩)),kept,dice)

/-- Who may act. Nobody else can know a secret order, so only this rule remembers it. -/
def turns : Rule (Array Sealed) := .keep "turns" (fun _ => #[]) fun w kept => Id.run do
  let mut out := #[]
  let mut kept := kept
  let mut dice := w.dice "turns"
  for s in w.heads do
    let some x := w.thing? s | continue
    -- The rule `skills` asks the questions of a text.
    if (x.fact? "turns").all (· == "") || x.fact? "turns" == some "choice" || isSpent x then continue
    let (c,k,d) := step_ w s x kept dice
    out := out ++ c
    kept := k
    dice := d
  return (out,kept)

/-- A turn scene begins where enemies meet. A thing with the stat `meets` starts it when it sees an enemy within so many meters, and all things with health within `reach` meters take a seat. -/
def encounters (turns : String := "each") (reach : Float := 15) (stats : List (String × Float) := [("ends",1),("fast",1)]) : Rule Unit := .of "encounters" fun w => Id.run do
  let free (i : Id) : Bool := (sceneOf w i).isNone
  let fits (i : Id) (t : Thing) : Bool := inPlay t && (t.meter? "health").isSome && free i
  let fighters := w.all.filter fun (i,t) => !t.parts.isEmpty && fits i t
  for (i,t) in fighters do
    let far := w.stat i "meets"
    if far ≤ 0 then continue
    if fighters.any fun (j,u) => (u.at_ - t.at_).length ≤ far && w.hostile i j && w.sees i j then
      let seats := (w.near t.at_ reach fits).map (·.1)
      return #[.spawn {scene turns seats.toList stats with frame := t.frame},.event {kind := "encounter",who := some i,at_ := t.at_}] ++ seats.map fun j => .mark {who := j,stat := "act",times := 0}
  return #[]

end Gamelib.World.Rules.Turns
